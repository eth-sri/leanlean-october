module
public import MathCollab.Density.DetectorMellin

/-!
# The detector on the full open half-strip

Invert Gamma termwise. The cost of the interchange is just the absolute
Dirichlet series on Re(s) = Re(ρ)+1/2. No fixed horizontal margin is needed.
-/
@[expose] public section
noncomputable section
open Complex MeasureTheory MathCollab.Density
namespace Montgomery.RationalMoment.RightDetector

set_option maxHeartbeats 1000000 in
theorem right_line {ρ : ℂ} {X Y : ℝ} (hy : 0 < Y) (hβ : 1/2 < ρ.re) :
    let g := fun t : ℝ => detectorKernel ρ X Y (((1/2 : ℝ) : ℂ)+t*I)
    Integrable g ∧ smoothedDetector ρ X (1/Y) = ((1/(2*Real.pi) : ℝ):ℂ) * ∫ t, g t := by
  let z := fun t : ℝ => ((1/2:ℝ):ℂ)+t*I
  let f := mollifierDirichletCoeff X
  let F := fun (n : ℕ) (t : ℝ) => (Y:ℂ)^z t * Complex.Gamma (z t) * LSeries.term f (ρ+z t) n
  have he (t : ℝ) : detectorKernel ρ X Y (z t) = ∑' n, F n t := by
    have h : 1 < (ρ+z t).re := by simp [z]; linarith
    simp only [F,tsum_mul_left,detectorKernel,f]
    rw [show (∑' n, LSeries.term (mollifierDirichletCoeff X) (ρ+z t) n) =
        LSeries (mollifierDirichletCoeff X) (ρ+z t) from rfl,
      ← riemannZeta_mul_zetaMollifier_eq_LSeries X h]
    ring
  have ht (n : ℕ) (hn : n ≠ 0) (t : ℝ) : F n t =
      LSeries.term f ρ n * (Complex.Gamma (z t) * (((n/Y:ℝ):ℂ)^(-z t))) := by
    have hn' : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    unfold F
    rw [mul_assoc,← Gamma_mul_term_div_cpow_eq_add, GammaMellin.cpow_neg_div_eq_reverse_cpow hn' hy,
      Complex.ofReal_div,Complex.div_cpow_ofReal_nonneg hy.le hn'.le]
    ring
  have hg : Integrable (fun t => Complex.Gamma (z t)) := GammaMellin.verticalIntegrable_Gamma (by norm_num)
  have hi (n : ℕ) : Integrable (F n) := by
    by_cases hn : n = 0
    · simp [hn,F]
    simp_rw [funext (ht n hn)]
    have hp : 0 < (n:ℝ)/Y := div_pos (by positivity) hy
    refine (hg.mul_bdd (c := ((n:ℝ)/Y)^(-(1/2):ℝ)) ?_ ?_).const_mul _
    · exact (show Continuous (fun t : ℝ => (((n/Y:ℝ):ℂ)^(-z t))) by
        apply Continuous.cpow continuous_const (by unfold z; fun_prop); intro; left; simpa using hp).aestronglyMeasurable
    · filter_upwards with t
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hp]; simp [z]
  let w := ρ+z 0
  have hs : Summable fun n => ∫ t, ‖F n t‖ := by
    have hw : LSeriesSummable f w := mollifierDirichletCoeff_LSeriesSummable X (by simp [w,z]; linarith)
    refine ((summable_norm_iff.mpr hw).mul_left
      (Y^(1/2:ℝ) * ∫ t, ‖Complex.Gamma (z t)‖)).congr fun n => ?_
    have h (t : ℝ) : ‖F n t‖ = Y^(1/2:ℝ) * ‖Complex.Gamma (z t)‖ * ‖LSeries.term f w n‖ := by
      simp [F,Complex.norm_cpow_eq_rpow_re_of_pos hy,LSeries.norm_term_eq,w,z]
    simp_rw [h,integral_mul_const,integral_const_mul]
  have hg' : (fun t => detectorKernel ρ X Y (z t)) = fun t => ∑' n, F n t := funext he
  refine ⟨hg' ▸ ?_,?_⟩
  · exact integrable_tsum_of_summable_integral_norm hi hs
  change smoothedDetector ρ X (1/Y) = _ * ∫ t, detectorKernel ρ X Y (z t)
  simp_rw [he,← integral_tsum_of_summable_integral_norm hi hs,← tsum_mul_left,smoothedDetector]
  refine tsum_congr fun n => ?_
  by_cases hn : n = 0
  · simp [hn,F]
  simp_rw [ht n hn, integral_const_mul]
  have hh : Complex.exp (-((n:ℝ)*(1/Y:ℝ))) = (Real.exp (-(n/Y:ℝ)):ℂ) := by
    rw [Complex.ofReal_exp]; push_cast; congr 1; ring
  rw [hh,GammaMellin.exp_neg_eq_gamma_vertical_integral (sigma:=1/2) (by norm_num)
      (div_pos (by positivity : 0 < (n:ℝ)) hy)]
  unfold z f
  ring
end Montgomery.RationalMoment.RightDetector
