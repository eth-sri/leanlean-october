module

public import Erdos821.P5.MellinCutoffTask
public import Erdos821.P5Mellin.FourierBridge

public section

open MeasureTheory Filter

namespace Erdos821.P5Mellin

open Erdos821.Blueprint.Analytic

noncomputable section

theorem mellinCutoffTask_proof : Erdos821.P5Core.MellinCutoffTask := by
  intro hFourier C lo hi bounds hC hlo hlohi hbounds
  let R : ℝ := |Real.log lo| + |Real.log hi| + 1
  have hR : 0 < R := by
    positivity
  let bounds₁ : ℕ → ℝ := piExpCompDerivativeConstant hi bounds
  obtain ⟨Cf, K, hCf, hK, hFourierA⟩ :=
    hFourier 1 C R hC hR bounds₁ (by
        exact fun n => mul_nonneg (by
                apply Finset.sum_nonneg
                intro c hc
                exact mul_nonneg (hbounds c.length) (pow_nonneg (le_trans (by norm_num) (le_max_left 1 hi)) _))
            (pow_nonneg (norm_nonneg coordinateEval) _))
  refine ⟨Cf, K, lt_trans hC hCf, hK, ?_⟩
  intro A hA
  obtain ⟨KA, hKA, hEvent⟩ := hFourierA A hA
  refine ⟨KA, hKA, ?_⟩
  filter_upwards [hEvent, by
      apply Filter.eventually_atTop.2
      refine ⟨Real.exp 1, ?_⟩
      intro x hx
      change 1 ≤ Real.log x
      rw [← Real.log_exp (1 : ℝ)]
      gcongr] with x hx hL
  intro Ψ hcut
  let F : (Fin 1 → ℝ) → ℂ := (Ψ ∘ Real.exp) ∘ coordinateEval
  obtain ⟨a, ha, hMass, hRepresentation, hTail⟩ :=
    hx  F (by
        exact (hcut.1.comp Real.contDiff_exp).comp_continuousLinearMap
          (g := coordinateEval)) (by
              intro y hy
              have hFne : F y ≠ 0 := Function.mem_support.mp hy
              have hinterval := hcut.2.1 (Function.mem_support.mpr (by positivity))
              have hloglo : Real.log lo ≤ y 0 := by
                calc
                  _ ≤ _ := Real.log_le_log hlo hinterval.1
                  _ = _ := Real.log_exp _
              have hloghi : y 0 ≤ Real.log hi := by
                calc
                  _ = _ := (Real.log_exp _).symm
                  _ ≤ _ := Real.log_le_log (Real.exp_pos _) hinterval.2
              have habs : |y 0| ≤ R := by
                apply abs_le.mpr
                constructor <;> dsimp [R] <;>
                  nlinarith [neg_abs_le (Real.log lo), le_abs_self (Real.log hi),
                    abs_nonneg (Real.log lo), abs_nonneg (Real.log hi)]
              apply Metric.mem_closedBall.mpr
              rw [dist_zero_right]
              apply (pi_norm_le_iff_of_nonneg (x := y) (r := R) hR.le).2
              intro i
              have hi0 : i = 0 := Subsingleton.elim i 0
              subst i
              omega) (by
        intro j y
        exact pi_exp_comp_iteratedFDeriv_bound x C lo hi bounds Ψ hC hbounds hcut hL j y)
  refine ⟨a, ha, hMass, ?_, hTail⟩
  intro t ht
  let y : Fin 1 → ℝ := fun _ => Real.log t
  calc
    _ = _ := by
      simp [F, y, coordinateEval, Real.exp_log ht]
    _ = _ := hRepresentation y
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with ξ
      rw [show e (∑ i, ξ i * y i) = mellin t (2 * Real.pi * ξ 0) by
        simpa [y] using by
            rw [Erdos821.Blueprint.Analytic.e, Erdos821.Blueprint.Analytic.mellin]
            congr 1
            simp
            ring]
