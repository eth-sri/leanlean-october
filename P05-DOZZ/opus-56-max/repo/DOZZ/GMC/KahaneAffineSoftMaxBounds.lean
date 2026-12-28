module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import DOZZ.GMC.FiniteChaosTestIntegrationByParts
public import Mathlib.Topology.Order.Lattice
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public noncomputable section

open Filter Topology
open scoped BigOperators

namespace DOZZ.Proofs

variable {ι : Type*} [Fintype ι] [Nonempty ι] (x : ℝ)

omit [Nonempty ι] in
/-- Entrywise covariance order and nonnegative chaos Hessian make the interpolation derivative
nonpositive when the path runs from `Y` at zero to `X` at one. -/
theorem kahaneInterpolation_derivative_nonpos_of_covariance_order [DecidableEq ι] (γ : ℝ) {t : ℝ} {covX covY : ι → ι → ℝ} (A B : ι → ℝ) (H K : ι → ι → ℝ) (D : ι → ℝ) (ht : 0 < t) (ht1 : t < 1) (hcov : ∀ i j, covX i j ≤ covY i j) (hK : ∀ i j, 0 ≤ K i j) (hXibp : ∀ i, A i = Real.sqrt t * ∑ j, covX i j * H i j) (hYibp : ∀ i, B i = Real.sqrt (1 - t) * ∑ j, covY i j * H i j) (hHessian : ∀ i j, H i j = γ ^ 2 * K i j +
      if i = j then γ ^ 2 * D i else 0) :
    (∑ i, A i) / (2 * Real.sqrt t) -
        (∑ i, B i) / (2 * Real.sqrt (1 - t)) -
        γ ^ 2 / 2 * ∑ i, (covX i i - covY i i) * D i ≤ 0 := by
  rw [show (∑ i, A i) / (2 * Real.sqrt t) - (∑ i, B i) / (2 * Real.sqrt _) - γ ^ 2 / 2 * ∑ i, (covX i i - covY i i) * D i = γ ^ 2 / 2 * ∑ i, ∑ j, (covX i j - covY i j) * K i j by
      classical
      have hsqrtOne : Real.sqrt (1 - t) ≠ 0 :=
        ne_of_gt (by positivity)
      calc
        _
          = _ := by
                rw [show (∑ i, A i) / (2 * Real.sqrt t) =
           1 / 2  * ∑ i, ∑ j, covX .. * H .. by
                    rw [show  ∑ i, A i  = ∑ i, Real.sqrt t * ∑ j, covX i j * H i j by
                      grind, show  ∑ i, Real.sqrt t * ∑ j, covX .. * H ..  =
                      Real.sqrt t * ∑ i, ∑ j, covX .. * H .. by rw [Finset.mul_sum]]
                    field_simp, show (∑ i, B i) / (2 * Real.sqrt _) =
          (1 / 2 : ℝ) * ∑ i, ∑ j, covY .. * H .. by
                    rw [show  ∑ i, B i  = ∑ i, Real.sqrt (1 - t) * ∑ j, covY i j * H i j by
                      grind, show  ∑ i, Real.sqrt _ * ∑ j, covY .. * H ..  =
                      Real.sqrt _ * ∑ i, ∑ j, covY .. * H .. by rw [Finset.mul_sum]]
                    field_simp, show  1 / 2  *  ∑ i, ∑ j, covX .. * H ..  -
                     1 / 2  *  ∑ i, ∑ j, covY .. * H ..  =
                     1 / 2  * ( ∑ i, ∑ j, covX .. * H ..  -
                       ∑ i, ∑ j, covY .. * H .. ) by ring,
                  show  ∑ i, ∑ j, covX .. * H ..  -
                     ∑ i, ∑ j, covY .. * H ..  =
                    ∑ i, ∑ j, (covX .. - covY ..) * H .. by
                    rw [← Finset.sum_sub_distrib]
                    apply Finset.sum_congr rfl
                    intro i hi
                    rw [← Finset.sum_sub_distrib]
                    apply Finset.sum_congr rfl
                    intro j hj
                    ring, show ∑ i, ∑ j, (covX .. - covY ..) * H .. =
                    γ ^ 2 * ∑ i, ∑ j, (covX i j - covY i j) * K i j +
                      γ ^ 2 * ∑ i, ∑ j, (covX i j - covY i j) *
                         if i = j then D i else 0  by
                    calc
                      _ = ∑ i, ∑ j, (γ ^ 2 * ((covX i j - covY i j) * K i j) +
                          γ ^ 2 * ((covX .. - covY ..) *
                             if i = j then D i else 0 )) := by
                            apply Finset.sum_congr rfl
                            intro i hi
                            apply Finset.sum_congr rfl
                            intro j hj
                            rw [hHessian i j]
                            by_cases hij : i = j
                            · subst j
                              simp
                              ring
                            · simp [hij]
                              ring
                      _ = _ := by
                            simp [Finset.sum_add_distrib, ← Finset.mul_sum], show ∑ i, ∑ j, (covX .. - covY ..) *
          (if i = j then D i else 0) =
          ∑ i, (covX i i - covY i i) * D i by
                    apply Finset.sum_congr rfl
                    intro i hi
                    rw [Finset.sum_eq_single i]
                    · simp
                    · intro j hj hji
                      simp [Ne.symm hji]
                    grind]
                ring]
  have hsum : ∑ i, ∑ j, (covX i j - covY i j) * K i j ≤ 0 := by
    grind [Finset.sum_nonpos, mul_nonpos_of_nonpos_of_nonneg]
  nlinarith

/-- The maximum of a nonempty finite family of affine functions. -/
def affineMax {ι : Type*} [Fintype ι] [Nonempty ι]
    (a b : ι → ℝ) (x : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => a i * x + b i)

theorem affineMax_le (a b : ι → ℝ) (i : ι) : a i * x + b i ≤ affineMax a b x := by
  classical
  exact Finset.le_sup' (fun j => a j * x + b j) (Finset.mem_univ i)

/-- Soft maxima lie between the true maximum and the maximum plus the logarithmic cardinal error. -/
theorem affineSoftMax_bounds (a b : ι → ℝ) (β : ℝ) (hβ : 0 < β) :
    affineMax a b x ≤ affineSoftMax a b β x ∧
      affineSoftMax a b β x ≤ affineMax a b x + Real.log (Fintype.card ι) / β := by
  classical
  constructor
  · apply Finset.sup'_le
    intro i hi
    have hE : _ ≤ affineSoftMaxSum a b β x := Finset.single_le_sum (f := fun j => Real.exp _)
                                                                       (fun j _ => Real.exp_nonneg _) hi
    have h := Real.log_le_log (Real.exp_pos _) hE
    rw [Real.log_exp] at h
    exact (le_div_iff₀ hβ).mpr (by linarith)
  · have hsum : affineSoftMaxSum a b β x ≤
        (Fintype.card ι) * Real.exp (β * affineMax a b x) := by
      calc
        _ ≤ ∑ i : ι, Real.exp (β * affineMax a b x) := by
          apply Finset.sum_le_sum
          intro i hi
          exact Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left (affineMax_le ..) hβ.le)
        _ = _ := by simp
    have h := Real.log_le_log (affineSoftMaxSum_pos ..) hsum
    rw [Real.log_mul (by positivity) (by positivity), Real.log_exp] at h
    apply (div_le_iff₀ hβ).mpr
    exact h.trans_eq (by grind)

/-- Finite affine maxima have at most linear growth. -/
theorem affineMax_linear_growth (a b : ι → ℝ) : ∃ C , 0 ≤ C ∧ ∀ x, ‖affineMax a b x‖ ≤ C * (‖x‖ + 1) := by
  classical
  let C  := 1 + ∑ i, |a i| + ∑ i, |b i|
  have ha i : |a i| ≤ C := by
    have h := Finset.single_le_sum (f := fun i => |a i|)
      (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    have hb := Finset.sum_nonneg fun j (_ : j ∈ (Finset.univ : Finset ι)) => abs_nonneg (b j)
    linarith
  have hb i : |b i| ≤ C := by
    have h := Finset.single_le_sum (f := fun i => |b i|)
      (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    have ha := Finset.sum_nonneg fun j (_ : j ∈ (Finset.univ : Finset ι)) => abs_nonneg (a j)
    linarith
  have hline i x : |a i * x + b i| ≤ C * (|x| + 1) := by
    calc
      _ ≤ C * |x| + C := (abs_add_le _ _).trans (Eq.trans_le (by simp) (add_le_add
(mul_le_mul_of_nonneg_right (ha i) (abs_nonneg _)) (hb i)))
      _ = _ := by ring
  refine ⟨C, by positivity, ?_⟩
  intro x
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_le]
  exact ⟨(abs_le.mp (hline (Classical.arbitrary ι) x)).1.trans (affineMax_le ..), Finset.sup'_le _ _ fun i _ => (abs_le.mp (hline ..)).2⟩

end DOZZ.Proofs
