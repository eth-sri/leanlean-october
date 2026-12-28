module

public import Erdos821.S34.ProbabilityDyads
public import Erdos821.S34.BilinearDecayArithmetic

@[expose] public noncomputable section

namespace Erdos821.S34Core

open Blueprint.Analytic

variable (G : PrimeGroups)

def tuplePhase (a b) (θ ζ)
    (X) (Y)  :=
  mellin (product G a X * product G b Y) ζ * e (θ * product G a X * product G b Y)

theorem tuple_norm_nonneg (k) (f) :
    0 ≤ tupleNorm G k f := Real.sqrt_nonneg _

theorem supported_tuple_bilinear (a b)
    (f) (g) (U V H θ η ζ : ℝ) (u : ℤ) (r)
    (hU : 1 ≤ U) (hV : 1 ≤ V) (hH : 0 ≤ H) (hr : 1 ≤ r)
    (hu : Nat.Coprime u.natAbs r) (hθ : θ = (u : ℝ) / r + η)
    (hη : |η| ≤ (r : ℝ) ^ (-2 : ℤ))
    (hf : ∀ X, f X ≠ 0 → U / 2 ≤ product G a X ∧ product G a X ≤ 4 * U)
    (hg : ∀ Y, g Y ≠ 0 → V / 2 ≤ product G b Y ∧ product G b Y ≤ 4 * V)
    (hρa : ∀ n, 0 < n → rho G a n ≤ H / n)
    (hρb : ∀ n, 0 < n → rho G b n ≤ H / n) :
    ‖expect G a (fun X => expect G b (fun Y => f X * g Y * tuplePhase G a b θ ζ X Y))‖ ≤
      4 * integerBilinearConstant * H * Real.sqrt (bilinearDecay U V r) *
        tupleNorm G a f * tupleNorm G b g := by
  let s := Finset.univ.filter (fun X => f X ≠ 0)
  let t := Finset.univ.filter (fun Y => g Y ≠ 0)
  have hs (X : Tuple G a) (hX : X ∈ s) := hf X (Finset.mem_filter.mp hX).2
  have ht (Y : Tuple G b) (hY : Y ∈ t) := hg Y (Finset.mem_filter.mp hY).2
  rw [show expect G a (fun X => expect G b (fun Y => f X * g Y * tuplePhase G a b θ ζ X Y)) = ∑ X ∈ s, ∑ Y ∈ t, tupleWeight G a X * tupleWeight G b Y * f X * g Y * mellin (product G a X * product G b Y) ζ * e (θ * product G a X * product G b Y) by
      unfold expect tuplePhase
      simp only [Finset.mul_sum]
      symm
      calc
        _ = _ := by
          apply Finset.sum_congr rfl
          intro X _
          apply Finset.sum_subset (Finset.filter_subset _ _)
          grind
        _ = _ := by
          apply Finset.sum_subset (Finset.filter_subset _ _)
          intro X _ hn
          simp [show f X = 0 by grind]
        _ = _ := by
          grind]
  apply (show ‖∑ X ∈ s, ∑ Y ∈ t, (tupleWeight G a X : ℂ) * (tupleWeight G b Y : ℂ) * f X * g Y * Erdos821.Blueprint.Analytic.mellin (product G a X * product G b Y) ζ * e (θ * product G a X * product G b Y)‖ ≤ integerBilinearConstant * Real.sqrt (2 * H / U) * tupleNorm G a f * Real.sqrt (2 * H / V) * tupleNorm G b g * Real.sqrt (U + (1 + V / r) * (U + r * Real.log (2 * r))) by
      let f' := fun X => f X * Erdos821.Blueprint.Analytic.mellin (product G a X) ζ
      let g' := fun Y => g Y * Erdos821.Blueprint.Analytic.mellin (product G b Y) ζ
      have hp (z : Tuple G a) (hz : z ∈ s) :
          U / 2 ≤ (product G a z : ℤ) ∧ (product G a z : ℤ) ≤ U / 2 + 4 * U := by
        norm_cast
        grind
      have hq (z : Tuple G b) (hz : z ∈ t) :
          V / 2 ≤ (product G b z : ℤ) ∧ (product G b z : ℤ) ≤ V / 2 + 4 * V := by
        norm_cast
        grind
      have hb := bilinear_reduction_restricted (tupleWeight G a) (tupleWeight G b) (Erdos821.S34.Proofs.tupleWeight_nonneg (coreGroups G) a) (Erdos821.S34.Proofs.tupleWeight_nonneg (coreGroups G) b)
        (fun X => (product G a X)) (fun Y => (product G b Y)) f' g' s t
        U V (U / 2) (V / 2) θ η u r (2 * H / U) (2 * H / V)
        hU hV hr hu hθ hη hp hq (by positivity) (by positivity)
        (atom_cap_on_range G a s U H (show 0 < U by linarith) hH (fun z hz => (hs z hz).1) hρa)
        (atom_cap_on_range G b t V H (by linarith) hH (fun z hz => (ht z hz).1) hρb)
      rw [show ∑ X ∈ s, ∑ Y ∈ t, (tupleWeight G a X : ℂ) * (tupleWeight G b Y : ℂ) * f' X * g' Y * e (θ * (product G a X : ℤ) * (product G b Y : ℤ)) = ∑ X ∈ s, ∑ Y ∈ t, (tupleWeight G a X : ℂ) * tupleWeight G b Y * f X * g Y * Erdos821.Blueprint.Analytic.mellin (product G a X * product G b Y) ζ * e (θ * product G a X * product G b Y) by
          apply Finset.sum_congr rfl
          intro X _
          apply Finset.sum_congr rfl
          intro Y _
          simp only [f', g', Erdos821.P5Core.mellin_mul _ _ ζ (show (0 : ℝ) < product G a X by grind) (show (0 : ℝ) < product G b Y by grind), Int.cast_natCast]
          ring] at hb
      have hf : weightedFrameNorm (tupleWeight G a) f' = tupleNorm G a f := by
        simp only [weightedFrameNorm, tupleNorm, f', norm_mul, Erdos821.P5Core.norm_mellin, mul_one]
      have hg : weightedFrameNorm (tupleWeight G b) g' = tupleNorm G b g := by
        simp only [weightedFrameNorm, tupleNorm, g', norm_mul, Erdos821.P5Core.norm_mellin, mul_one]
      grind).trans
  have hm := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (bilinear_scale_sqrt_bound U V r H (by linarith) (by linarith)
            (by exact_mod_cast hr) hH) integerBilinearConstant_pos.le) (tuple_norm_nonneg G a f))
        (tuple_norm_nonneg G b g)
  grind
