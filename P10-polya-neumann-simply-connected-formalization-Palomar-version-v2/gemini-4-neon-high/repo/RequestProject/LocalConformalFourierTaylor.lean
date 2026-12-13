module

public import RequestProject.LocalConformalFourierCollar
public import RequestProject.PhysicalHardySupport
public import RequestProject.CutFourier
public import RequestProject.ArcLength
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Averaged circle coefficients, genuine Taylor data, and a smooth Fourier collar
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace PolyaNeumann

open MeasureTheory Set Metric
open scoped Topology ComplexConjugate

local instance fourierTaylorTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- A real-smooth global extension from the actual smooth circle trace.
It agrees on the whole closed disk and remains complex holomorphic inside. -/
theorem exists_smooth_holomorphic_fourier_collar_of_circleTrace
    (F : ℂ → ℂ) (hF : DiffContOnCl ℂ F (ball (0 : ℂ) 1))
    (hΓ : ContDiff ℝ (⊤ : ℕ∞) (physicalCircleTrace F)) :
    ∃ G : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) G ∧
      EqOn G F (closedBall (0 : ℂ) 1) ∧ DifferentiableOn ℂ G (ball (0 : ℂ) 1) := by
  let f := physicalCircleTrace F
  let a (n : ℕ) : ℂ := fourierCoeffOn Real.two_pi_pos f (n : ℤ)
  -- Rapid Fourier decay from repeated periodic integration by parts
  have hper (k : ℕ) : Function.Periodic (iteratedDeriv k f) (2 * Real.pi) := by
    induction k with
    | zero => simpa only [iteratedDeriv_zero] using physicalCircleTrace_periodic F
    | succ k ih => simpa only [iteratedDeriv_succ] using deriv_periodic ih
  have hcd (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv k f) := by rw [iteratedDeriv_eq_iterate]; exact ContDiff.iterate_deriv k hΓ
  have hder (k : ℕ) (θ : ℝ) : HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f θ) θ := by
    simpa only [iteratedDeriv_succ] using ((hcd k).of_le (WithTop.coe_le_coe.mpr le_top : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))).differentiable_one θ |>.hasDerivAt
  have hfc (k : ℕ) (n : ℤ) : fourierCoeffOn Real.two_pi_pos (iteratedDeriv k f) n = (Complex.I * (n : ℂ)) ^ k * fourierCoeffOn Real.two_pi_pos f n := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [fourierCoeffOn_deriv (hder k) (hcd (k + 1)).continuous (by simpa only [zero_add] using (hper k 0).symm), ih, pow_succ']; ring
  have ha : HasRapidFourierDecay a := fun k => by
    have hs := (summable_norm_fourierCoeffOn_deriv (hder k) (hder (k + 1)) (hder (k + 1 + 1)) (hcd (k + 1 + 1 + 1)).continuous
      (by simpa only [zero_add] using (hper k 0).symm) (by simpa only [zero_add] using (hper (k + 1) 0).symm)
      (by simpa only [zero_add] using (hper (k + 1 + 1) 0).symm)).comp_injective (i := fun n : ℕ => ((n + 1 : ℕ) : ℤ))
      (fun _ _ h => Nat.add_right_cancel (Int.ofNat_injective h))
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) (hs.congr (g := fun n : ℕ => ‖a (n + 1)‖ * ((n + 1 : ℕ) : ℝ) ^ (k + 1)) fun n => by
      change ‖fourierCoeffOn Real.two_pi_pos (iteratedDeriv (k + 1) f) ((n + 1 : ℕ) : ℤ)‖ = _
      rw [hfc, norm_mul, norm_pow, norm_mul, Complex.norm_I, Complex.norm_intCast, one_mul]
      simp only [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (n + 1))]; ring)
    have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    simpa only [mul_one, pow_succ, mul_assoc] using mul_le_mul_of_nonneg_left h1 (show 0 ≤ ‖a (n + 1)‖ * ((n + 1 : ℕ) : ℝ) ^ k by positivity)
  -- Identify Cauchy Taylor coefficients with averaged circle Fourier coefficients
  have hEq : EqOn (fourierCollarExtension a) F (ball (0 : ℂ) 1) := fun w hw => by
    have hcoeff (n : ℕ) : cauchyPowerSeries F 0 1 n (fun _ => w) = a n * w ^ n := by
      have hcircle : circleIntegral (fun z : ℂ => z⁻¹ ^ n * (z⁻¹ * F z)) 0 1 =
          Complex.I * ∫ θ in (0 : ℝ)..(2 * Real.pi), fourier (T := 2 * Real.pi - 0) (-(n : ℤ)) (θ : AddCircle (2 * Real.pi - 0)) * f θ := by
        rw [circleIntegral, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun θ _ => ?_
        have hz : circleMap 0 1 θ ≠ 0 := fun h => zero_ne_one (α := ℝ) (by simpa [h] using norm_circleMap_zero 1 θ)
        have hfn : fourier (T := 2 * Real.pi - 0) (-(n : ℤ)) (θ : AddCircle (2 * Real.pi - 0)) = (circleMap 0 1 θ)⁻¹ ^ n := by
          rw [fourier_neg, fourier_coe_apply, ← Complex.exp_conj]
          simp only [circleMap_zero, Complex.ofReal_one, one_mul, ← Complex.exp_neg, ← Complex.exp_nat_mul]
          congr 1; simp only [sub_zero, map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_intCast, map_natCast, Int.cast_natCast]
          have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
          push_cast; field_simp [hπ]
        change deriv (circleMap 0 1) θ • ((circleMap 0 1 θ)⁻¹ ^ n * ((circleMap 0 1 θ)⁻¹ * F (circleMap 0 1 θ))) = _
        rw [hfn]; simp only [deriv_circleMap, smul_eq_mul, f, physicalCircleTrace]; field_simp [hz]
      have hc1 : cauchyPowerSeries F 0 1 n (fun _ => (1 : ℂ)) = a n := by
        simp only [cauchyPowerSeries, ContinuousMultilinearMap.mkPiRing_apply, Fin.prod_const, one_pow, sub_zero, smul_eq_mul]
        rw [hcircle, show a n = fourierCoeffOn Real.two_pi_pos f (n : ℤ) from rfl, fourierCoeffOn_eq_integral]
        simp only [smul_eq_mul, Complex.real_smul]
        have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        push_cast; field_simp [hπ, Complex.I_ne_zero]; ring
      simp only [cauchyPowerSeries, ContinuousMultilinearMap.mkPiRing_apply, Fin.prod_const, one_pow, one_smul, smul_eq_mul, one_mul] at hc1 ⊢
      rw [hc1, mul_comm]
    have hs : HasSum (fun n : ℕ => a n * w ^ n) (F w) := by
      have h0 := (hF.hasFPowerSeriesOnBall (R := (1 : NNReal)) (by norm_num)).hasSum_sub (y := w) (by rw [Metric.eball_coe]; simpa using hw)
      simpa only [sub_zero, NNReal.coe_one, hcoeff] using h0
    rw [fourierCollarExtension_eq_taylor_on_closedDisk a (ball_subset_closedBall hw),
      ← (by simpa only [pow_zero, mul_one] using hs.summable.tsum_eq_zero_add :
        ∑' n, a n * w ^ n = a 0 + ∑' n, a (n + 1) * w ^ (n + 1)), hs.tsum_eq]
  have hEqCl : EqOn (fourierCollarExtension a) F (closedBall (0 : ℂ) 1) :=
    hEq.of_subset_closure (fourierCollarExtension_contDiff ha).continuous.continuousOn hF.continuousOn_ball ball_subset_closedBall
      (by simpa only [closure_ball (0 : ℂ) (by norm_num : (1 : ℝ) ≠ 0)] using (Subset.rfl : closedBall (0 : ℂ) 1 ⊆ closedBall (0 : ℂ) 1))
  exact exists_smooth_holomorphic_fourier_collar_of_taylor ha hF.differentiableOn fun z hz =>
    (hEqCl hz).symm.trans (fourierCollarExtension_eq_taylor_on_closedDisk a hz)

end PolyaNeumann

end
