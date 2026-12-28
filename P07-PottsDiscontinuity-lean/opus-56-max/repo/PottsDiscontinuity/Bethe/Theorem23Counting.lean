module

public import PottsDiscontinuity.Bethe.DiscreteCore
public import PottsDiscontinuity.Bethe.Prop21Rho
public import PottsDiscontinuity.Bethe.Theorem23Kernel

/-! # The smooth counting function in the proof of Lemma 2.4 -/

@[expose] public section

open Set
open scoped BigOperators

namespace PottsDiscontinuity.Bethe

/-- The function `f_p` of (2.8). -/
noncomputable def betheCountingFunction (Δ : ℝ) (N n : ℕ) (p : Fin n → ℝ) (x : ℝ) : ℝ :=
  (x + (∑ j : Fin n, theta Δ x (p j)) / N) / (2 * Real.pi)

/-- The explicit derivative of the counting function. -/
noncomputable def betheCountingDerivative (Δ : ℝ) (N n : ℕ) (p : Fin n → ℝ) (x : ℝ) : ℝ :=
  (1 + (∑ j : Fin n, d1Theta Δ x (p j)) / N) / (2 * Real.pi)

theorem hasDerivAt_betheCountingFunction {Δ : ℝ} (hΔ : Δ < -1)
    (N n : ℕ) (p : Fin n → ℝ) (x : ℝ) :
    HasDerivAt (betheCountingFunction Δ N n p) (betheCountingDerivative Δ N n p x) x := ((hasDerivAt_id x).add ((HasDerivAt.fun_sum fun j _ => (analyticAt_theta_left hΔ x _).differentiableAt.hasDerivAt).div_const _)).div_const _

theorem continuous_d1Theta_left {Δ : ℝ} (hΔ : Δ < -1) (y : ℝ) :
    Continuous fun x => d1Theta Δ x y := by
  apply continuous_iff_continuousAt.2
  intro x
  have ha : AnalyticAt ℝ (fun t => thetaFirstInv _ t y) x :=
    AnalyticAt.comp (f := fun t  => (1 / Δ, t, y))
      
      (analyticAt_thetaFirstInv (abs_inverse_parameter_lt_one hΔ) x y) (by fun_prop)
  have heq : (fun t => thetaFirstInv (1 / Δ) t y) = fun t => d1Theta Δ t y :=
    by grind [d1Theta_eq_thetaFirstInv]
  rw [heq] at ha
  exact ha.continuousAt

theorem continuous_betheCountingDerivative {Δ : ℝ} (hΔ : Δ < -1)
    (N n : ℕ) (p : Fin n → ℝ) : Continuous (betheCountingDerivative Δ N n p) := (continuous_const.add
    ((continuous_finsetSum _ fun j _ => continuous_d1Theta_left hΔ _).div_const _)).div_const _

theorem densityNorm_bddAbove_of_continuous {Δ : ℝ} (hΔ : Δ < -1)
    {f : ℝ → ℝ} (hf : Continuous f) :
    BddAbove (range fun α : Icc (-Real.pi) Real.pi =>
      |Xi (lamOf Δ) α * f (kMap (lamOf Δ) α)|) := (isCompact_range (((continuous_Xi (lamOf_pos hΔ)).comp continuous_subtype_val).mul
        (hf.comp ((continuous_kMap (lamOf_pos hΔ)).comp continuous_subtype_val))).abs).bddAbove

theorem countingError_bddAbove {Δ : ℝ} (hΔ : Δ < -1)
    (N n : ℕ) (p : Fin n → ℝ) :
    BddAbove (range fun α : Icc (-Real.pi) Real.pi =>
      |Xi (lamOf Δ) α *
        (betheCountingDerivative Δ N n p (kMap (lamOf Δ) α) - rho Δ (kMap (lamOf Δ) α))|) :=
  densityNorm_bddAbove_of_continuous hΔ
    ((continuous_betheCountingDerivative hΔ N n p).sub (continuous_rho hΔ))

theorem betheCountingFunction_root_value {Δ : ℝ} {N n : ℕ} (hN : 0 < N)
    (p : Fin n → ℝ) (hBE : DiscreteBetheEquation Δ N n p) (j : Fin n) :
    betheCountingFunction Δ N n p (p j) = discreteBetheIndex n j / N := by
  have h := hBE j
  unfold betheCountingFunction
  field_simp 
  linarith

theorem betheCountingFunction_period {Δ : ℝ} {N n : ℕ} (hN : 0 < N)
    (p : Fin n → ℝ) (x : ℝ) :
    betheCountingFunction Δ N n p (x + 2 * Real.pi) =
      betheCountingFunction Δ N n p x + (N - n) / N := by
  unfold betheCountingFunction
  simp_rw [theta_add_two_pi_left]
  simp 
  field_simp 
  ring

end PottsDiscontinuity.Bethe
