module

public import HypoellipticAleksandrov.KineticAleksandrov.LocalA.ExitL1Inversion
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import HypoellipticAleksandrov.KineticAleksandrov.LocalA.MassRepresentationApproximationBounds
import all Mathlib.Basic.Real.Basic
import all Mathlib.Basic.Complex.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.LocalA
open PDE Filter
open Reconstruction
open scoped ENNReal
open MeasureTheory Parabolic SectionTwo Set

variable (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement) {d : ℕ} (hd : 1 ≤ d) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (B : CoefficientField d) (hB : IsSectionTwoCoefficient lam Lam B) (v₀ : Vec d)

/-- Every derivative is computed from the same inverse, rather than independent witnesses. -/
theorem ballExitL1Inversion_iteratedFDeriv
    (hH : HormanderHypoellipticityStatement)
    (hLE : LiebermanEllipsoidDirichletStatement)
    {d : ℕ} (hd : 1 ≤ d) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (B : CoefficientField d) (hB : IsSectionTwoCoefficient lam Lam B)
    (v₀ : Vec d) {R : ℝ} (hR : 0 < R)
    (P : LocalBallStart v₀ R) (T : {t : ℝ // P.1.time < t})
    (hv : P.1.velocity ∈ euclideanBall v₀ (3 * R / 4))
    (hT : T.1 - P.1.time = R ^ 2 / 8) (j : ℕ) (y : Vec d) :
    let ν := ballExit hH hLE hd hlam hLam B hB v₀ hR P T
    iteratedFDeriv ℝ j (exitL1Inversion ν) y = ((2 * Real.pi) ^ d)⁻¹ •
      VectorFourier.fourierIntegral
        (E := ContinuousMultilinearMap ℝ (fun _ : Fin j => Vec d)
          (Lp ℂ 1 (exitMarginal ν))) Real.fourierChar volume
        (exitInversePairing d).toLinearMap₁₂
        (fun ξ => VectorFourier.fourierPowSMulRight
          (exitInversePairing d) (exitL1Fourier ν) ξ j) y := by
  dsimp only
  let ν := ballExit hH hLE hd hlam hLam B hB v₀ hR P T
  have hm (n : ℕ) (_hn : (n : ℕ∞) ≤ ⊤) :
      Integrable (fun ξ => ‖ξ‖ ^ n * ‖exitL1Fourier ν ξ‖) :=
    ballExitL1Fourier_integrable_moments hH hLE hd hlam hLam B hB v₀ hR P T hv hT n
  have hs := VectorFourier.contDiff_fourierIntegral (exitInversePairing d) hm
  change iteratedFDeriv ℝ j
    (fun y => ((2 * Real.pi) ^ d)⁻¹ •
      VectorFourier.fourierIntegral Real.fourierChar volume
        (exitInversePairing d).toLinearMap₁₂ (exitL1Fourier ν) y) y = _
  have hscalar := iteratedFDeriv_const_smul_apply' (𝕜 := ℝ)
    (a := (((2 * Real.pi) ^ d)⁻¹ : ℝ))
    (hf := (hs.of_le (by simp : (j : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).contDiffAt (x := y))
  refine hscalar.trans ?_
  congr 1
  exact congrFun (VectorFourier.iteratedFDeriv_fourierIntegral (exitInversePairing d)
    hm (continuous_exitL1Fourier ν).aestronglyMeasurable
    (n := j) (by simp : (j : ℕ∞) ≤ ⊤)) y

/-- The actual total-variation bound implies a raw, dimension-sensitive moment estimate. -/
theorem exitL1Fourier_moment_bound {d : ℕ} (hd : 1 ≤ d)
    (ν : Measure (Vec d × TimeVelocity d)) [IsFiniteMeasure ν]
    {C c R : ℝ} (hC : 0 ≤ C) (hc : 0 < c) (hR : 0 < R)
    (hdecay : ∀ ξ, ((exitFourier ν ξ).variation univ).toReal ≤
      C * Real.exp (-c * (R ^ 3 * vecEuclideanNorm ξ) ^ (1 / 3 : ℝ)))
    (j : ℕ) (hi : Integrable (fun ξ => ‖ξ‖ ^ j * ‖exitL1Fourier ν ξ‖)) :
    (∫ ξ, ‖ξ‖ ^ j * ‖exitL1Fourier ν ξ‖) ≤
      C * ((R ^ 3) ^ (d + j))⁻¹ * exitFrequencyMoment (d := d) c j := by
  have hi' := (integrable_exitFrequency_scaled_moment hd j hc hR).const_mul C
  have hb (ξ : Vec d) : ‖ξ‖ ^ j * ‖exitL1Fourier ν ξ‖ ≤
      C * (‖ξ‖ ^ j * Real.exp (-c * (R ^ 3 * ‖ξ‖) ^ (1 / 3 : ℝ))) := by
    rw [norm_exitL1Fourier]
    have hexp : Real.exp (-c * (R ^ 3 * vecEuclideanNorm ξ) ^ (1 / 3 : ℝ)) ≤
        Real.exp (-c * (R ^ 3 * ‖ξ‖) ^ (1 / 3 : ℝ)) := by
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hc.le)
      apply Real.rpow_le_rpow (mul_nonneg (pow_nonneg hR.le _) (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (norm_le_vecEuclideanNorm ξ)
          (pow_nonneg hR.le _)) (by norm_num)
    have hb := (hdecay ξ).trans (mul_le_mul_of_nonneg_left hexp hC)
    simpa only [mul_assoc, mul_left_comm C] using
      mul_le_mul_of_nonneg_left hb (pow_nonneg (norm_nonneg ξ) j)
  have h := integral_mono hi hi' hb
  rw [integral_const_mul, exitFrequencyMoment_scaling c j hR] at h
  exact h.trans_eq (by ring)

/-- A derivative of the actual inverse is controlled by the corresponding raw Fourier moment. -/
theorem ballExitL1Inversion_derivative_le_moment
    (hH : HormanderHypoellipticityStatement)
    (hLE : LiebermanEllipsoidDirichletStatement)
    {d : ℕ} (hd : 1 ≤ d) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (B : CoefficientField d) (hB : IsSectionTwoCoefficient lam Lam B)
    (v₀ : Vec d) {R : ℝ} (hR : 0 < R)
    (P : LocalBallStart v₀ R) (T : {t : ℝ // P.1.time < t})
    (hv : P.1.velocity ∈ euclideanBall v₀ (3 * R / 4))
    (hT : T.1 - P.1.time = R ^ 2 / 8) (j : ℕ) (y : Vec d) :
    let ν := ballExit hH hLE hd hlam hLam B hB v₀ hR P T
    ‖iteratedFDeriv ℝ j (exitL1Inversion ν) y‖ ≤
      ((2 * Real.pi) ^ d)⁻¹ * (2 * Real.pi * ‖exitInversePairing d‖) ^ j *
        ∫ ξ, ‖ξ‖ ^ j * ‖exitL1Fourier ν ξ‖ := by
  dsimp only
  let ν := ballExit hH hLE hd hlam hLam B hB v₀ hR P T
  let L := exitInversePairing d
  let F : Vec d → ContinuousMultilinearMap ℝ (fun _ : Fin j => Vec d)
      (Lp ℂ 1 (exitMarginal ν)) :=
    fun ξ => VectorFourier.fourierPowSMulRight L (exitL1Fourier ν) ξ j
  have hm (n : ℕ) (_hn : (n : ℕ∞) ≤ ⊤) :
      Integrable (fun ξ => ‖ξ‖ ^ n * ‖exitL1Fourier ν ξ‖) :=
    ballExitL1Fourier_integrable_moments hH hLE hd hlam hLam B hB v₀ hR P T hv hT n
  have hi : AEStronglyMeasurable (exitL1Fourier ν) volume :=
    (continuous_exitL1Fourier ν).aestronglyMeasurable
  have hmul := VectorFourier.integrable_fourierPowSMulRight L (hm j (by simp)) hi
  have hnon : 0 ≤ ((2 * Real.pi) ^ d)⁻¹ := by positivity
  rw [ballExitL1Inversion_iteratedFDeriv hH hLE hd hlam hLam B hB v₀ hR P T hv hT,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg hnon]
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hnon
  calc
    ‖VectorFourier.fourierIntegral Real.fourierChar volume L.toLinearMap₁₂ F y‖ ≤
        ∫ ξ, ‖F ξ‖ :=
      VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _
    _ ≤ ∫ ξ, (2 * Real.pi * ‖L‖) ^ j * (‖ξ‖ ^ j * ‖exitL1Fourier ν ξ‖) := by
      apply integral_mono_ae hmul.norm ((hm j (by simp)).const_mul _)
      apply Eventually.of_forall
      intro ξ
      convert! VectorFourier.norm_fourierPowSMulRight_le L (exitL1Fourier ν) ξ j using 1
      ring
    _ = _ := by rw [integral_const_mul]

/-- Structural constants precede coefficients and pole data in the raw derivative bound. -/
theorem ballExitL1Inversion_uniform_derivative_bound
    (hH : HormanderHypoellipticityStatement)
    (hLE : LiebermanEllipsoidDirichletStatement)
    (d : ℕ) (hd : 1 ≤ d) (lam Lam : ℝ) (hlam : 0 < lam) (hLam : lam ≤ Lam) :
    ∃ C_m : ℕ → ℝ, (∀ j, 0 ≤ C_m j) ∧
      ∀ (B : CoefficientField d) (hB : IsSectionTwoCoefficient lam Lam B)
        (v₀ : Vec d) (R : ℝ) (hR : 0 < R)
        (P : LocalBallStart v₀ R) (T : {t : ℝ // P.1.time < t}),
      P.1.velocity ∈ euclideanBall v₀ (3 * R / 4) →
      T.1 - P.1.time = R ^ 2 / 8 →
      ∀ (j : ℕ) (y : Vec d),
        ‖iteratedFDeriv ℝ j
          (exitL1Inversion (ballExit hH hLE hd hlam hLam B hB v₀ hR P T)) y‖ ≤
          C_m j * R ^ (-3 * ((d : ℝ) + (j : ℝ))) := by
  obtain ⟨C, c, hC, hc, hdecay⟩ :=
    ballExit_fourier_decay hH hLE d hd lam Lam hlam hLam
  let A (j : ℕ) := ((2 * Real.pi) ^ d)⁻¹ *
    (2 * Real.pi * ‖exitInversePairing d‖) ^ j
  let D (j : ℕ) := A j * C * exitFrequencyMoment (d := d) c j
  have hA (j : ℕ) : 0 ≤ A j := by dsimp only [A]; positivity
  refine ⟨D, fun j => mul_nonneg (mul_nonneg (hA j) hC.le)
    (exitFrequencyMoment_nonneg c j), ?_⟩
  intro B hB v₀ R hR P T hv hT j y
  let ν := ballExit hH hLE hd hlam hLam B hB v₀ hR P T
  have hi := ballExitL1Fourier_integrable_moments hH hLE hd hlam hLam B hB v₀ hR
    P T hv hT j
  have hb := exitL1Fourier_moment_bound hd ν hC.le hc hR
    (hdecay B hB v₀ R hR P T hv hT) j hi
  have hdv := ballExitL1Inversion_derivative_le_moment hH hLE hd hlam hLam B hB v₀ hR
    P T hv hT j y
  have hp : ((R ^ 3) ^ (d + j))⁻¹ = R ^ (-3 * ((d : ℝ) + (j : ℝ))) := by
    rw [neg_mul, Real.rpow_neg hR.le]
    congr 1
    rw [← Real.rpow_natCast R 3, ← Real.rpow_natCast _ (d + j),
      ← Real.rpow_mul hR.le]
    congr 1
    push_cast
    ring
  refine hdv.trans ((mul_le_mul_of_nonneg_left hb (hA j)).trans_eq ?_)
  rw [hp]
  ring

section
variable {d : ℕ} (m : Measure (TimeVelocity d)) (E : Set (TimeVelocity d))
include E

/-- Integrating an `L¹` element over any measurable exit-data set is a continuous linear map. -/
def exitL1SetIntegral :
    Lp ℂ 1 m →L[ℂ] ℂ :=
  (L1.integralCLM' ℂ).comp (LpToLpRestrictCLM (TimeVelocity d) ℂ ℂ m 1 E)

/-- The continuous linear testing map is the literal set integral of a representative. -/
theorem exitL1SetIntegral_apply (f : Lp ℂ 1 m) :
    exitL1SetIntegral m E f = ∫ z in E, f z ∂m := by
  unfold exitL1SetIntegral
  rw [ContinuousLinearMap.comp_apply, ← L1.integral_eq' ℂ, L1.integral_eq_integral]
  apply integral_congr_ae
  exact LpToLpRestrictCLM_coeFn ℂ E f

end

/-- The Fourier normalization pairing produces the physical positive inverse phase. -/
theorem exitInversePairing_phase {d : ℕ} (ξ y : Vec d) :
    (Real.fourierChar (-(exitInversePairing d ξ y)) : ℂ) =
      Complex.exp (Complex.I * (vecDot ξ y : ℂ)) := by
  rw [Real.fourierChar_apply]
  simp only [exitInversePairing, smul_apply, smul_eq_mul, exitDot_apply]
  congr 1
  push_cast
  have hp : (2 * Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (mul_ne_zero (by norm_num) Real.pi_ne_zero)
  field_simp

/-- The inverse in the complete space has the literal physical Fourier-integral formula. -/
theorem exitL1Inversion_eq_integral {d : ℕ}
    (ν : Measure (Vec d × TimeVelocity d)) [IsFiniteMeasure ν] (y : Vec d) :
    exitL1Inversion ν y = ((2 * Real.pi) ^ d)⁻¹ •
      ∫ ξ, Complex.exp (Complex.I * (vecDot ξ y : ℂ)) • exitL1Fourier ν ξ := by
  unfold exitL1Inversion VectorFourier.fourierIntegral
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall (fun ξ => by
    dsimp only
    rw [Circle.smul_def]
    exact congrArg (fun c : ℂ => c • exitL1Fourier ν ξ) (exitInversePairing_phase ξ y))

/-- Multiplication by an inverse phase preserves joint integrability. -/
theorem ballExitInverseIntegrand_integrable
    (hH : HormanderHypoellipticityStatement)
    (hLE : LiebermanEllipsoidDirichletStatement)
    {d : ℕ} (hd : 1 ≤ d) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (B : CoefficientField d) (hB : IsSectionTwoCoefficient lam Lam B)
    (v₀ : Vec d) {R : ℝ} (hR : 0 < R)
    (P : LocalBallStart v₀ R) (T : {t : ℝ // P.1.time < t})
    (hv : P.1.velocity ∈ euclideanBall v₀ (3 * R / 4))
    (hT : T.1 - P.1.time = R ^ 2 / 8) (y : Vec d) :
    let ν := ballExit hH hLE hd hlam hLam B hB v₀ hR P T
    Integrable (fun p : Vec d × TimeVelocity d =>
      Complex.exp (Complex.I * (vecDot p.1 y : ℂ)) * exitFourierRep ν p.1 p.2)
      (volume.prod (exitMarginal ν)) := by
  dsimp only
  let ν := ballExit hH hLE hd hlam hLam B hB v₀ hR P T
  have hc : Continuous (fun ξ : Vec d =>
      Complex.exp (Complex.I * (vecDot ξ y : ℂ))) := by
    unfold vecDot
    fun_prop
  have hi := ballExitFourierRep_integrable_prod hH hLE hd hlam hLam B hB v₀ hR
    P T hv hT
  change Integrable (fun p : Vec d × TimeVelocity d => exitFourierRep ν p.1 p.2)
    (volume.prod (exitMarginal ν)) at hi
  apply hi.norm.mono'
    ((hc.measurable.comp measurable_fst).mul
      (measurable_exitFourierRep ν)).aestronglyMeasurable
  apply Eventually.of_forall
  intro p
  dsimp only [Function.comp_apply, Pi.mul_apply]
  rw [norm_mul, Complex.norm_exp]
  simp

/-- The complete-space inverse agrees with the joint inverse representative on every test set. -/
theorem ballExitL1Inversion_setIntegral
    (hH : HormanderHypoellipticityStatement)
    (hLE : LiebermanEllipsoidDirichletStatement)
    {d : ℕ} (hd : 1 ≤ d) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (B : CoefficientField d) (hB : IsSectionTwoCoefficient lam Lam B)
    (v₀ : Vec d) {R : ℝ} (hR : 0 < R)
    (P : LocalBallStart v₀ R) (T : {t : ℝ // P.1.time < t})
    (hv : P.1.velocity ∈ euclideanBall v₀ (3 * R / 4))
    (hT : T.1 - P.1.time = R ^ 2 / 8) (y : Vec d)
    (E : Set (TimeVelocity d)) :
    let ν := ballExit hH hLE hd hlam hLam B hB v₀ hR P T
    (∫ z in E, (exitL1Inversion ν y : TimeVelocity d → ℂ) z ∂exitMarginal ν) =
      ((2 * Real.pi) ^ d)⁻¹ •
        ∫ z in E, vecInvIntegral (fun ξ => exitFourierRep ν ξ z) y ∂exitMarginal ν := by
  dsimp only
  let ν := ballExit hH hLE hd hlam hLam B hB v₀ hR P T
  let phase (ξ : Vec d) := Complex.exp (Complex.I * (vecDot ξ y : ℂ))
  have hp : Continuous phase := by unfold phase vecDot; fun_prop
  have hpn (ξ : Vec d) : ‖phase ξ‖ = 1 := by
    unfold phase
    rw [Complex.norm_exp]
    simp
  have hF : Integrable (exitL1Fourier ν) :=
    (integrable_norm_iff (continuous_exitL1Fourier ν).aestronglyMeasurable).mp (by
      simpa only [pow_zero, one_mul] using
        ballExitL1Fourier_integrable_moments hH hLE hd hlam hLam B hB v₀ hR P T hv hT 0)
  have hFi : Integrable (fun ξ => phase ξ • exitL1Fourier ν ξ) := by
    apply hF.norm.mono' (hp.smul (continuous_exitL1Fourier ν)).aestronglyMeasurable
    exact Eventually.of_forall (fun ξ => by
      change ‖phase ξ • exitL1Fourier ν ξ‖ ≤ ‖exitL1Fourier ν ξ‖
      rw [norm_smul, hpn, one_mul])
  have hi := ballExitInverseIntegrand_integrable hH hLE hd hlam hLam B hB v₀ hR
    P T hv hT y
  have hir : Integrable (fun p : Vec d × TimeVelocity d =>
      phase p.1 * exitFourierRep ν p.1 p.2)
      (volume.prod ((exitMarginal ν).restrict E)) :=
    hi.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  rw [← exitL1SetIntegral_apply, exitL1Inversion_eq_integral]
  rw [(exitL1SetIntegral (exitMarginal ν) E).map_smul_of_tower,
    ← (exitL1SetIntegral (exitMarginal ν) E).integral_comp_comm hFi]
  congr 1
  calc
    (∫ ξ, exitL1SetIntegral (exitMarginal ν) E (phase ξ • exitL1Fourier ν ξ)) =
        ∫ ξ, phase ξ * ∫ z in E, exitFourierRep ν ξ z ∂exitMarginal ν := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro ξ
      dsimp only
      rw [map_smul, exitL1SetIntegral_apply, smul_eq_mul]
      congr 1
      exact integral_congr_ae (ae_restrict_of_ae (coe_exitL1Fourier ν ξ))
    _ = ∫ z in E, vecInvIntegral (fun ξ => exitFourierRep ν ξ z) y
        ∂exitMarginal ν := by
      simp_rw [← integral_const_mul]
      exact integral_integral_swap hir

/-- The complete-space inverse has the explicit inverse-integral representative at every y. -/
theorem ballExitL1Inversion_coe
    (hH : HormanderHypoellipticityStatement)
    (hLE : LiebermanEllipsoidDirichletStatement)
    {d : ℕ} (hd : 1 ≤ d) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (B : CoefficientField d) (hB : IsSectionTwoCoefficient lam Lam B)
    (v₀ : Vec d) {R : ℝ} (hR : 0 < R)
    (P : LocalBallStart v₀ R) (T : {t : ℝ // P.1.time < t})
    (hv : P.1.velocity ∈ euclideanBall v₀ (3 * R / 4))
    (hT : T.1 - P.1.time = R ^ 2 / 8) (y : Vec d) :
    let ν := ballExit hH hLE hd hlam hLam B hB v₀ hR P T
    (exitL1Inversion ν y : TimeVelocity d → ℂ) =ᵐ[exitMarginal ν]
      fun z => ((2 * Real.pi) ^ d)⁻¹ •
        vecInvIntegral (fun ξ => exitFourierRep ν ξ z) y := by
  dsimp only
  let ν := ballExit hH hLE hd hlam hLam B hB v₀ hR P T
  have hi := ballExitInverseIntegrand_integrable hH hLE hd hlam hLam B hB v₀ hR
    P T hv hT y
  have hir : Integrable (fun z => ((2 * Real.pi) ^ d)⁻¹ •
      vecInvIntegral (fun ξ => exitFourierRep ν ξ z) y) (exitMarginal ν) :=
    by
      convert! hi.integral_prod_right.smul (((2 * Real.pi) ^ d)⁻¹ : ℝ) using 1
  apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ (L1.integrable_coeFn _) hir
  intro E _hE _hfin
  rw [integral_smul]
  exact ballExitL1Inversion_setIntegral hH hLE hd hlam hLam B hB v₀ hR P T hv hT y E

/-- Projection to the real part, kept in the complex carrier for the downstream `L¹` API. -/
def exitRealPart : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp Complex.reCLM

/-- The one real inverse density in the complete complex `L¹` space. -/
def exitL1Density {d : ℕ} (ν : Measure (Vec d × TimeVelocity d)) [IsFiniteMeasure ν] :
    Vec d → Lp ℂ 1 (exitMarginal ν) :=
  fun y => exitRealPart.compLp (exitL1Inversion ν y)

/-- The real inverse has the same joint density representative at every position. -/
theorem ballExitL1Density_coe
    (hH : HormanderHypoellipticityStatement)
    (hLE : LiebermanEllipsoidDirichletStatement)
    {d : ℕ} (hd : 1 ≤ d) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (B : CoefficientField d) (hB : IsSectionTwoCoefficient lam Lam B)
    (v₀ : Vec d) {R : ℝ} (hR : 0 < R)
    (P : LocalBallStart v₀ R) (T : {t : ℝ // P.1.time < t})
    (hv : P.1.velocity ∈ euclideanBall v₀ (3 * R / 4))
    (hT : T.1 - P.1.time = R ^ 2 / 8) (y : Vec d) :
    let ν := ballExit hH hLE hd hlam hLam B hB v₀ hR P T
    (exitL1Density ν y : TimeVelocity d → ℂ) =ᵐ[exitMarginal ν]
      fun z => (exitJointDensity ν (y, z) : ℂ) := by
  dsimp only
  let ν := ballExit hH hLE hd hlam hLam B hB v₀ hR P T
  have hi := ballExitL1Inversion_coe hH hLE hd hlam hLam B hB v₀ hR P T hv hT y
  change (exitRealPart.compLp (exitL1Inversion ν y) : TimeVelocity d → ℂ) =ᵐ[exitMarginal ν]
    fun z => (exitJointDensity ν (y, z) : ℂ)
  change (exitL1Inversion ν y : TimeVelocity d → ℂ) =ᵐ[exitMarginal ν]
    fun z => ((2 * Real.pi) ^ d)⁻¹ •
      vecInvIntegral (fun ξ => exitFourierRep ν ξ z) y at hi
  filter_upwards [exitRealPart.coeFn_compLp (exitL1Inversion ν y), hi] with z hz hz'
  rw [hz, hz']
  change Complex.ofReal (Complex.reCLM
    ((((2 * Real.pi) ^ d)⁻¹ : ℝ) • vecInvIntegral (fun ξ => exitFourierRep ν ξ z) y)) =
    Complex.ofReal (((2 * Real.pi) ^ d)⁻¹ *
      (vecInvIntegral (fun ξ => exitFourierRep ν ξ z) y).re)
  rw [map_smul]
  rfl

/-- One smooth real inverse function serves every derivative order simultaneously. -/
theorem ballExitL1Density_contDiff {R : ℝ} (hR : 0 < R)
    (P : LocalBallStart v₀ R) (T : {t : ℝ // P.1.time < t})
    (hv : P.1.velocity ∈ euclideanBall v₀ (3 * R / 4))
    (hT : T.1 - P.1.time = R ^ 2 / 8) :
    ContDiff ℝ (⊤ : ℕ∞)
      (exitL1Density (ballExit hH hLE hd hlam hLam B hB v₀ hR P T)) := by
  exact (exitRealPart.compLpL 1 _).contDiff.comp
    (ballExitL1Inversion_contDiff hH hLE hd hlam hLam B hB v₀ hR P T hv hT)

/-- The real-part projection is a contraction in the complex norm. -/
theorem norm_exitRealPart_le_one : ‖exitRealPart‖ ≤ 1 := by
  apply exitRealPart.opNorm_le_bound (by norm_num)
  intro z
  simp only [exitRealPart, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    Complex.reCLM_apply, Complex.norm_real, one_mul]
  exact Complex.abs_re_le_norm z

/-- Projection does not increase any derivative of the actual smooth inverse. -/
theorem ballExitL1Density_derivative_le
    (hH : HormanderHypoellipticityStatement)
    (hLE : LiebermanEllipsoidDirichletStatement)
    {d : ℕ} (hd : 1 ≤ d) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (B : CoefficientField d) (hB : IsSectionTwoCoefficient lam Lam B)
    (v₀ : Vec d) {R : ℝ} (hR : 0 < R)
    (P : LocalBallStart v₀ R) (T : {t : ℝ // P.1.time < t})
    (hv : P.1.velocity ∈ euclideanBall v₀ (3 * R / 4))
    (hT : T.1 - P.1.time = R ^ 2 / 8) (j : ℕ) (y : Vec d) :
    let ν := ballExit hH hLE hd hlam hLam B hB v₀ hR P T
    ‖iteratedFDeriv ℝ j (exitL1Density ν) y‖ ≤
      ‖iteratedFDeriv ℝ j (exitL1Inversion ν) y‖ := by
  dsimp only
  let ν := ballExit hH hLE hd hlam hLam B hB v₀ hR P T
  let L := exitRealPart.compLpL 1 (exitMarginal ν)
  have hs := ballExitL1Inversion_contDiff hH hLE hd hlam hLam B hB v₀ hR P T hv hT
  have he := L.iteratedFDeriv_comp_left
    ((hs.of_le (by simp : (j : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).contDiffAt (x := y)) le_rfl
  change ‖iteratedFDeriv ℝ j (L ∘ exitL1Inversion ν) y‖ ≤ _
  rw [he]
  have hL : ‖L‖ ≤ 1 := exitRealPart.norm_compLpL_le.trans norm_exitRealPart_le_one
  exact (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
    (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hL (norm_nonneg (iteratedFDeriv ℝ j (exitL1Inversion ν) y)))

section
variable {R : ℝ} (hR : 0 < R) (P : LocalBallStart v₀ R) (T : {t : ℝ // P.1.time < t})

/-- The Euclidean cone is contained in a compact coordinate ball of radius `R³`. -/
theorem ballExit_ae_position_bound
    (hT : T.1 - P.1.time = R ^ 2 / 8) :
    ∀ᵐ p ∂ballExit hH hLE hd hlam hLam B hB v₀ hR P T, ‖p.1‖ ≤ R ^ 3 := by
  filter_upwards [ballExit_cone hH hLE hd hlam hLam B hB v₀ hR P T] with p hp
  have ht : p.2.1 - P.1.time ≤ R ^ 2 / 8 := by linarith only [hp.2.1, hT]
  have hcone := (norm_le_vecEuclideanNorm p.1).trans hp.2.2
  have hs := mul_le_mul_of_nonneg_left ht hR.le
  have hpow : R * (R ^ 2 / 8) ≤ R ^ 3 := by
    have hnn := pow_nonneg hR.le 3
    nlinarith
  exact hcone.trans (hs.trans hpow)

/-- The smooth real inverse vanishes everywhere outside the compact reached-position ball. -/
theorem ballExitL1Density_zero_outside
    (hv : P.1.velocity ∈ euclideanBall v₀ (3 * R / 4))
    (hT : T.1 - P.1.time = R ^ 2 / 8) :
    ∀ y : Vec d, R ^ 3 < ‖y‖ →
      exitL1Density (ballExit hH hLE hd hlam hLam B hB v₀ hR P T) y = 0 := by
  let ν := ballExit hH hLE hd hlam hLam B hB v₀ hR P T
  let G := exitL1Density ν
  let U : Set (Vec d) := {y | R ^ 3 < ‖y‖}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_norm
  have hm := measurable_exitJointDensity ν
  have hs := ballExit_ae_position_bound hH hLE hd hlam hLam B hB v₀ hR P T hT
  rw [ballExit_eq_withDensity_exitJointDensity hH hLE hd hlam hLam B hB v₀ hR
    P T hv hT, ae_withDensity_iff hm.ennreal_ofReal] at hs
  have hs' := Measure.ae_ae_of_ae_prod hs
  have hnon := ballExitPositionKernel_density hH hLE hd hlam hLam B hB v₀ hR P T hv hT
  have hzero : ∀ᵐ y ∂(volume : Measure (Vec d)), y ∈ U → G y = 0 := by
    filter_upwards [hs'] with y hy
    intro hyU
    apply Lp.ext
    filter_upwards [ballExitL1Density_coe hH hLE hd hlam hLam B hB v₀ hR P T hv hT y,
      hy, hnon, Lp.coeFn_zero (E := ℂ) (p := 1) (μ := exitMarginal ν)]
      with z hz hzs hzn hz0
    have hg : exitJointDensity ν (y, z) = 0 := by
      have hge := hzn.2 y
      have hle : exitJointDensity ν (y, z) ≤ 0 := by
        apply ENNReal.ofReal_eq_zero.mp
        by_contra hne
        exact (not_le_of_gt hyU) (hzs hne)
      exact le_antisymm hle hge
    rw [hz, hg, Complex.ofReal_zero, hz0]
    rfl
  have hae :=
    (ae_restrict_iff' hU.measurableSet).mpr hzero
  have hcont := (ballExitL1Density_contDiff hH hLE hd hlam hLam B hB v₀ hR
    P T hv hT).continuous
  exact fun y hy => Measure.eqOn_open_of_ae_eq hae hU hcont.continuousOn continuousOn_const hy

end

section
variable {d : ℕ}

/-- The support bounding ball has the required raw `R^(3d)` volume. -/
theorem exitPositionBoundingBall_volume {R : ℝ} (hR : 0 < R) :
    (volume : Measure (Vec d)) (Metric.closedBall 0 (R ^ 3)) =
      ENNReal.ofReal ((2 : ℝ) ^ d * R ^ (3 * d)) := by
  rw [Real.volume_pi_closedBall _ (pow_pos hR 3).le, Fintype.card_fin,
    mul_pow, ← pow_mul]

/-- Every derivative of a compactly supported position function has the same support bound. -/
theorem exitDerivative_zero_outside {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (G : Vec d → E) (r : ℝ)
    (hzero : ∀ y, r < ‖y‖ → G y = 0) (j : ℕ) :
    ∀ y, r < ‖y‖ → iteratedFDeriv ℝ j G y = 0 := by
  have hs : Function.support G ⊆ Metric.closedBall 0 r := by
    intro y hy
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra h
    exact hy (hzero y (lt_of_not_ge h))
  have hts :=
    closure_minimal hs Metric.isClosed_closedBall
  intro y hy
  apply Function.notMem_support.mp
  intro hmem
  have hm := hts (support_iteratedFDeriv_subset j hmem)
  rw [Metric.mem_closedBall, dist_zero_right] at hm
  exact (not_le_of_gt hy) hm

/-- Raw support volume bounds the integral of any globally bounded derivative. -/
theorem exitDerivative_integral_le_volume {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (G : Vec d → E) {R : ℝ} (hR : 0 < R)
    (hzero : ∀ y, R ^ 3 < ‖y‖ → G y = 0) (j : ℕ) {M : ℝ}
    (_hM : 0 ≤ M) (hbound : ∀ y, ‖iteratedFDeriv ℝ j G y‖ ≤ M) :
    (∫ y, ‖iteratedFDeriv ℝ j G y‖) ≤ ((2 : ℝ) ^ d * R ^ (3 * d)) * M := by
  have hz := exitDerivative_zero_outside G (R ^ 3) hzero j
  have he : (∫ y in Metric.closedBall 0 (R ^ 3), ‖iteratedFDeriv ℝ j G y‖) =
      ∫ y, ‖iteratedFDeriv ℝ j G y‖ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hy
      rw [hz y hy, norm_zero])
  have hf : (volume : Measure (Vec d)) (Metric.closedBall 0 (R ^ 3)) < ⊤ :=
    (isCompact_closedBall (0 : Vec d) (R ^ 3)).measure_lt_top
  have hv := exitPositionBoundingBall_volume (d := d) hR
  have hb := norm_setIntegral_le_of_norm_le_const
    (f := fun y => ‖iteratedFDeriv ℝ j G y‖) hf (fun y _hy =>
    by simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hbound y)
  have hvr : (volume : Measure (Vec d)).real (Metric.closedBall 0 (R ^ 3)) =
      (2 : ℝ) ^ d * R ^ (3 * d) := by
    rw [Measure.real, hv, ENNReal.toReal_ofReal (by positivity)]
  rw [he, hvr, Real.norm_eq_abs] at hb
  exact ((le_abs_self _).trans hb).trans_eq (mul_comm _ _)

/-- A canonical density with a norm support bound is compactly supported. -/
theorem spatialDensity_hasCompactSupport {E : Type} [NormedAddCommGroup E]
    (G : Vec d → E) (r : ℝ) (hz : ∀ y, r < ‖y‖ → G y = 0) :
    HasCompactSupport G := by
  apply (isCompact_closedBall (0 : Vec d) r).of_isClosed_subset (isClosed_tsupport G)
  apply closure_minimal _ Metric.isClosed_closedBall
  intro y hy
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra h
  exact hy (hz y (lt_of_not_ge h))

end

/-- Structural constants bound every derivative integral of the canonical exit density. -/
theorem spatialDensity_uniform_integral_bound
    (hH : HormanderHypoellipticityStatement)
    (hLE : LiebermanEllipsoidDirichletStatement)
    (d : ℕ) (hd : 1 ≤ d) (lam Lam : ℝ) (hlam : 0 < lam) (hLam : lam ≤ Lam) :
    ∃ C : ℕ → ℝ, (∀ j, 0 ≤ C j) ∧
      ∀ (B : CoefficientField d) (hB : IsSectionTwoCoefficient lam Lam B)
        (v₀ : Vec d) (R : ℝ) (hR : 0 < R)
        (P : LocalBallStart v₀ R) (T : {t : ℝ // P.1.time < t}),
      P.1.velocity ∈ euclideanBall v₀ (3 * R / 4) →
      T.1 - P.1.time = R ^ 2 / 8 → ∀ j,
      (∫ y, ‖iteratedFDeriv ℝ j
        (exitL1Density (ballExit hH hLE hd hlam hLam B hB v₀ hR P T)) y‖) ≤
        C j * R ^ (-3 * (j : ℝ)) := by
  obtain ⟨D, hD, hb⟩ :=
    ballExitL1Inversion_uniform_derivative_bound hH hLE d hd lam Lam hlam hLam
  refine ⟨fun j => (2 : ℝ) ^ d * D j, fun j => mul_nonneg (by positivity) (hD j), ?_⟩
  intro B hB v₀ R hR P T hv hT j
  let G := exitL1Density (ballExit hH hLE hd hlam hLam B hB v₀ hR P T)
  have hbound (y : Vec d) :=
    (ballExitL1Density_derivative_le hH hLE hd hlam hLam B hB v₀ hR P T hv hT j y).trans
      (hb B hB v₀ R hR P T hv hT j y)
  have hi := exitDerivative_integral_le_volume G hR
    (ballExitL1Density_zero_outside hH hLE hd hlam hLam B hB v₀ hR P T hv hT) j
    (mul_nonneg (hD j) (Real.rpow_nonneg hR.le _)) hbound
  have hp : R ^ (3 * d) * R ^ (-3 * ((d : ℝ) + (j : ℝ))) =
      R ^ (-3 * (j : ℝ)) := by
    rw [← Real.rpow_natCast R (3 * d), ← Real.rpow_add hR]
    congr 1
    push_cast
    ring
  calc
    _ ≤ ((2 : ℝ) ^ d * R ^ (3 * d)) *
        (D j * R ^ (-3 * ((d : ℝ) + (j : ℝ)))) := hi
    _ = ((2 : ℝ) ^ d * D j) *
        (R ^ (3 * d) * R ^ (-3 * ((d : ℝ) + (j : ℝ)))) := by ring
    _ = _ := by rw [hp]

end HypoellipticAleksandrov.KineticAleksandrov.LocalA
