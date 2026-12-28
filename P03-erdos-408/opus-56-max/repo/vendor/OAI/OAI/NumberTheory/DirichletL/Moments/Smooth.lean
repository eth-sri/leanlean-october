module

public import OAI.NumberTheory.DirichletL.Moments.Initial
public import OAI.NumberTheory.DirichletL.Moments.Extraction

@[expose] public noncomputable section

namespace OAI

open MeasureTheory

open scoped SchwartzMap

namespace SevenEighths.CenteredMomentSmooth

open FourierBridge EisensteinSchwartzPoisson

def rootWindow (V : ℝ → ℂ) (u)  := V u / Real.sqrt (Real.exp u)

def wholeKernel (W : 𝓢(ℝ, ℂ)) (V : Fin 4 → ℝ → ℂ)
    (R ρ x u v)  :=
  V 0 ρ * V 1 x * rootWindow (V 2) u * rootWindow (V 3) v *
    paperRadialFourier W (R * Real.exp (ρ + x - u - v))

def rowPhase (V : Fin 4 → ℝ → ℂ) (ρ x t)  :=
  V 0 ρ * logPhase t ρ * (V 1 x * logPhase t x)

def columnPhase (V) (u t)  :=
  rootWindow V u * logPhase t (-u)

def separatedKernel (V) (ρ x u v t)  :=
  rowPhase V ρ x t * columnPhase (V 2) u t * columnPhase (V 3) v t

lemma separated_integrable (b : 𝓢(ℝ, ℂ)) (V)
    (ρ x u v) (c) :
    Integrable (fun t : ℝ => c * separatedKernel V ρ x u v t * b t) := by
  let K : ℝ := ‖c‖ * ‖V 0 ρ‖ * ‖V 1 x‖ * ‖rootWindow (V 2) u‖ * ‖rootWindow (V 3) v‖
  apply (b.integrable.norm.const_mul K).mono'
  · have hρ := logPhase_continuous_left ρ
    have hx := logPhase_continuous_left x
    have hu := logPhase_continuous_left (-u)
    have hv := logPhase_continuous_left (-v)
    exact (by unfold separatedKernel rowPhase columnPhase; fun_prop : Continuous (fun t : ℝ =>
      c * separatedKernel V ρ x u v t * b t)).aestronglyMeasurable
  · filter_upwards [] with t
    simp only [separatedKernel, rowPhase, columnPhase, norm_mul, logPhase_norm, mul_one]
    linarith

theorem whole_product_pair_separation (W) (V)
    (M : Fin 4 → ℝ) (hM : ∀ i, 0 ≤ M i)
    (hV : ∀ i y, V i y ≠ 0 → |y| ≤ M i) (A J) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R → ∃ b : 𝓢(ℝ, ℂ),
      (∀ {α β : Type*} (S : Finset α) (T : Finset β) (c : α → ℂ) (d : β → ℂ)
        (u : α → ℝ) (v : β → ℝ) (ρ x : ℝ),
        ∑ i ∈ S, ∑ j ∈ T, c i * star (d j) * wholeKernel W V R ρ x (u i) (v j) =
          ∫ t : ℝ, rowPhase V ρ x t *
            (∑ i ∈ S, c i * columnPhase (V 2) (u i) t) *
            (∑ j ∈ T, star (d j) * columnPhase (V 3) (v j) t) * b t) ∧
      Integrable (fun t : ℝ => (1 + ‖t‖) ^ J * ‖b t‖) ∧
      (1 + R) ^ A * ∫ t : ℝ, (1 + ‖t‖) ^ J * ‖b t‖ ≤ C ∧
      ∀ t : ℝ, (1 + R) ^ A * (1 + ‖t‖) ^ J * ‖b t‖ ≤ C := by
  obtain ⟨C, hC, hs⟩ := show ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R → ∃ b : 𝓢(ℝ, ℂ), (∀ ρ x u v : ℝ, wholeKernel W V R ρ x u v = ∫ t : ℝ, separatedKernel V ρ x u v t * b t) ∧ Integrable (fun t : ℝ => (1 + ‖t‖) ^ J * ‖b t‖) ∧ (1 + R) ^ A * ∫ t : ℝ, (1 + ‖t‖) ^ J * ‖b t‖ ≤ C ∧ ∀ t : ℝ, (1 + R) ^ A * (1 + ‖t‖) ^ J * ‖b t‖ ≤ C by
      let U : Fin 4 → ℝ → ℂ := ![V 0, V 1, rootWindow (V 2), rootWindow (V 3)]
      let a : Fin 4 → ℝ := ![1, 1, -1, -1]
      obtain ⟨C, hC, hs⟩ := paperRadialFourier_log_separation_envelope W U a M hM (by
          intro i y hy
          fin_cases i
          · exact hV 0 y hy
          · exact hV 1 y hy
          · apply hV 2 y
            intro hz
            exact hy (by simp [U, rootWindow, hz])
          · apply hV 3 y
            intro hz
            exact hy (by simp [U, rootWindow, hz])) A J
      refine ⟨C, hC, ?_⟩
      intro R hR
      obtain ⟨b, hb, hi, hm, hp⟩ := hs R hR
      refine ⟨b, ?_, hi, hm, hp⟩
      intro ρ x u v
      simpa [U, a, wholeKernel, separatedKernel, rowPhase, columnPhase,
        Fin.prod_univ_succ, Fin.sum_univ_succ, sub_eq_add_neg, mul_assoc, add_assoc] using hb ![ρ, x, u, v]
  refine ⟨C, hC, ?_⟩
  intro R hR
  obtain ⟨b, hb, hi, hm, hp⟩ := hs R hR
  exact ⟨b, fun S T c d u v ρ x => by
      calc
        _ = ∑ i ∈ S, ∑ j ∈ T, ∫ t : ℝ,
            c i * star (d j) * separatedKernel V ρ x (u i) (v j) t * b t := by
          apply Finset.sum_congr rfl
          intro i hi
          apply Finset.sum_congr rfl
          intro j hj
          rw [hb, ← integral_const_mul]
          ring
        _ = ∫ t : ℝ, ∑ i ∈ S, ∑ j ∈ T,
            c i * star (d j) * separatedKernel V ρ x (u i) (v j) t * b t := by
          rw [integral_finsetSum _ (fun i _ => integrable_finsetSum T
            (fun j _ => separated_integrable b V ρ x _ _ _))]
          apply Finset.sum_congr rfl
          intro i hi
          rw [integral_finsetSum _ (fun j _ =>
            separated_integrable b V ρ x _ _ (c i * star (d j)))]
        _ = _ := by
          apply integral_congr_ae
          filter_upwards [] with t
          simp only [Finset.sum_mul, Finset.mul_sum, separatedKernel]
          rw [Finset.sum_comm]
          grind,
    hi, hm, hp⟩

theorem logPhase_norm_ratio (q X θ) (hq : 0 < q) (hX : 0 < X) :
    logPhase θ (-Real.log (q / X)) =
      logPhase θ (Real.log X) * q ^ (Complex.I * -(2 * Real.pi * θ)) := by
  rw [show -Real.log (q / X) = Real.log X + -Real.log q by
      rw [Real.log_div hq.ne' hX.ne']
      ring, logPhase_add]
  congr 1
  have hn := CenteredMomentLattice.logPhase_eq_normPower (-(2 * Real.pi * θ)) q hq
  rw [show -(2 * Real.pi * θ) / (2 * Real.pi) = -θ by
      have hp := Real.pi_ne_zero
      field_simp] at hn
  push_cast at hn
  rw [← hn]
  unfold logPhase
  simp
