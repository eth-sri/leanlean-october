module

public import RequestProject.NeumannRegularSolutionAtReference
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import RequestProject.NeumannTraceInjective
public import RequestProject.NeumannResonanceDimension
public import RequestProject.NeumannConstantTrace
public import RequestProject.NeumannHerglotzBoundary
public import Mathlib.Tactic.Ring
public import RequestProject.LocalConformalHerglotz
public import RequestProject.HerglotzReduction
public import RequestProject.ObservationLp
public import RequestProject.PhysicalHardySupport
public import RequestProject.KernelFourierAction
public import RequestProject.NormalizedPeriodicRegular
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Calculus.Rademacher

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace PolyaNeumann

open Set MeasureTheory Metric Real Filter
open scoped Real InnerProductSpace ComplexConjugate

local instance regularObservationTwoPiPos : Fact (0 < 2 * π) := ⟨two_pi_pos⟩

def regularHerglotzObservationVector {γ : ℝ → ℂ} (E : ℝ)
    (W : ℝ → Ell2 →L[ℂ] Ell2) {a : ℝ → ℂ} (ha : IsDirDensity a) : Ell2 :=
  (Real.sqrt 2 : ℂ) • (herglotzVec ha (Real.sqrt E) (γ 0) +
      ContinuousLinearMap.adjoint (W (2 * π)) (herglotzVec ha (Real.sqrt E) (γ 0))) +
    cutBE W (observationAdj W (herglotzConormal (Real.sqrt E) a γ))

theorem periodicP_herglotz_eq_regularObservation {γ : ℝ → ℂ} {K : NNReal}
    (hK : LipschitzWith K γ) (hclosed : γ (2 * π) = γ 0) {E : ℝ}
    {W : ℝ → Ell2 →L[ℂ] Ell2} (hW : IsTransport γ E W)
    {a : ℝ → ℂ} (ha : IsDirDensity a) {θ : ℝ} (hθ : θ ∈ Icc 0 (2 * π)) :
    periodicP W (fun s => herglotzWave (Real.sqrt E) a (γ s)) (herglotzConormal (Real.sqrt E) a γ) θ =
      observation W (regularHerglotzObservationVector (γ := γ) E W ha) θ := by
  rw [periodicP, periodicA_herglotz_eq_observation hK hclosed hW ha hθ]
  simp only [regularHerglotzObservationVector, cutBE, observation, map_add, inner_add_right]

theorem regularHerglotzObservationVector_cutProj
    {γ : ℝ → ℂ} {K : NNReal} (hK : LipschitzWith K γ) (hclosed : γ (2 * π) = γ 0) {E : ℝ}
    {W : ℝ → Ell2 →L[ℂ] Ell2} (hW : IsTransport γ E W) (hc : cutC (W (2 * π)) (basisVec 0) ≠ 0)
    {a : ℝ → ℂ} (ha : IsDirDensity a) :
    cutProj (cutC (W (2 * π)) (basisVec 0)) (regularHerglotzObservationVector (γ := γ) E W ha) =
      regularHerglotzObservationVector (γ := γ) E W ha := by
  obtain ⟨hgm, B, hgB⟩ := herglotzConormal_bounded ha.intervalIntegrable (Real.sqrt E) hK
  have hp := periodicP_periodic (n := fun s => herglotzWave (Real.sqrt E) a (γ s))
    hK hW hc (by show herglotzWave (Real.sqrt E) a (γ (2 * π)) = _; rw [hclosed]) hgm hgB
  rw [periodicP_herglotz_eq_regularObservation hK hclosed hW ha ⟨two_pi_pos.le, le_rfl⟩,
    periodicP_herglotz_eq_regularObservation hK hclosed hW ha ⟨le_rfl, two_pi_pos.le⟩] at hp
  rw [cutProj_eq_starProjection, Submodule.starProjection_eq_self_iff,
    Submodule.mem_orthogonal_singleton_iff_inner_right, ← observation_jump hW]
  exact sub_eq_zero.mpr hp

theorem isC1TraceReparam_ae_comp {τ : ℝ → ℝ} {c : ℝ} (hτ : IsC1TraceReparam τ c) {p : ℝ → Prop}
    (hp : ∀ᵐ s ∂volume.restrict (Ioc 0 (2 * π)), p s) :
    ∀ᵐ θ ∂volume.restrict (Ioc 0 (2 * π)), p (τ θ) := by
  classical
  let q : ℝ → ℝ := fun s => if p s then 0 else 1
  have hqzero : q =ᵐ[volume.restrict (Ioc 0 (2 * π))] 0 := by
    filter_upwards [hp] with s hs; simp only [q, if_pos hs, Pi.zero_apply]
  have himage : τ '' Icc (0 : ℝ) (2 * π) = Icc (0 : ℝ) (2 * π) := by
    simpa only [hτ.zero, hτ.endpoint] using
      hτ.continuous.continuousOn.image_Icc_of_monotoneOn two_pi_pos.le (hτ.monotone.monotoneOn _)
  have hq' : IntegrableOn q (Icc 0 (2 * π)) :=
    (integrableOn_Icc_iff_integrableOn_Ioc (f := q) (by finiteness)).mpr
      ((MeasureTheory.integrable_zero ℝ ℝ _).congr hqzero.symm)
  have hj' : IntegrableOn (fun θ => deriv τ θ * q (τ θ)) (Ioc 0 (2 * π)) := by
    simpa only [smul_eq_mul] using (integrableOn_Icc_iff_integrableOn_Ioc (by finiteness)).mp
      ((integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn measurableSet_Icc
        (fun θ _ => (hτ.contDiff.differentiable_one θ).hasDerivAt.hasDerivWithinAt)
        (hτ.monotone.monotoneOn _) q).mp (by simpa only [himage] using hq'))
  have hchange := integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Icc
    (fun θ _ => (hτ.contDiff.differentiable_one θ).hasDerivAt.hasDerivWithinAt)
    (hτ.monotone.monotoneOn (Icc 0 (2 * π))) q
  have hz : (∫ θ in Ioc 0 (2 * π), deriv τ θ * q (τ θ)) = 0 := by
    rw [show (∫ θ in Ioc 0 (2 * π), deriv τ θ * q (τ θ)) = ∫ s in Ioc 0 (2 * π), q s by
      simpa only [himage, integral_Icc_eq_integral_Ioc, smul_eq_mul] using hchange.symm,
      integral_congr_ae hqzero]
    simp only [Pi.zero_apply, integral_zero]
  have hae := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun θ => mul_nonneg hτ.monotone.deriv_nonneg (by simp only [q]; split_ifs <;> norm_num)) hj').mp hz
  filter_upwards [hae, ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hτ.lower_ae] with θ hzero hlower
  by_contra hbad
  exact (hτ.lower_pos.trans_le hlower).ne' (by simpa only [q, if_neg hbad, mul_one, Pi.zero_apply] using hzero)

def localConformalHerglotzCoordinateLoad (F : ℂ → ℂ) {L : NNReal}
    (hΓLip : LipschitzWith L (physicalCircleTrace F)) {a : ℝ → ℂ} (ha : IsDirDensity a) (k : ℝ) : BoundaryL2 :=
  (memLp_herglotzConormal ha k hΓLip).toLp (herglotzConormal k a (physicalCircleTrace F))

theorem localConformalHerglotzCoordinateLoad_ae (F : ℂ → ℂ) {L : NNReal}
    (hΓLip : LipschitzWith L (physicalCircleTrace F)) {a : ℝ → ℂ} (ha : IsDirDensity a) (k : ℝ) :
    (localConformalHerglotzCoordinateLoad F hΓLip ha k : ℝ → ℂ) =ᵐ[volume.restrict (Ioc 0 (2 * π))]
      herglotzConormal k a (physicalCircleTrace F) :=
  (memLp_herglotzConormal ha k hΓLip).coeFn_toLp

theorem localConformalHerglotzBoundaryLoad_eq_coordinateLoad
    (F : ℂ → ℂ) {γ : ℝ → ℂ} (hγ : IsBoundaryParam (F '' ball (0 : ℂ) 1) γ)
    {τ : ℝ → ℝ} {c : ℝ} (hτ : IsC1TraceReparam τ c) (hcoord : ∀ θ, F (circleMap 0 1 θ) = γ (τ θ))
    {L : NNReal} (hΓLip : LipschitzWith L (physicalCircleTrace F))
    {a : ℝ → ℂ} (ha : IsDirDensity a) (k : ℝ) :
    localConformalBoundaryLoad hτ (herglotzConormalL2 hγ ha k) =
      sobolevSmoothing (1 / 2 : ℝ) (by norm_num)
        (boundaryFourier (localConformalHerglotzCoordinateLoad F hΓLip ha k)) := by
  unfold localConformalBoundaryLoad; congr 2; apply Lp.ext
  obtain ⟨Kγ, hKγ⟩ := hγ.lipschitz
  have hΓ : physicalCircleTrace F = γ ∘ τ := funext hcoord
  have hc : herglotzConormal k a (physicalCircleTrace F) =ᵐ[volume.restrict (Ioc 0 (2 * π))]
      fun θ => deriv τ θ • herglotzConormal k a γ (τ θ) := by
    rw [hΓ]
    filter_upwards [isC1TraceReparam_ae_comp hτ (ae_restrict_of_ae (hKγ.ae_differentiableAt (μ := volume)))] with θ hγdiff
    have hd := hγdiff.hasDerivAt.scomp θ (hτ.contDiff.differentiable_one θ).hasDerivAt
    rw [herglotzConormal_eq ha.intervalIntegrable, hd.deriv, herglotzConormal_eq ha.intervalIntegrable]
    simp only [Function.comp_apply, Complex.real_smul, map_mul, Complex.conj_ofReal]; ring
  filter_upwards [traceReparamConormalL2_ae hτ (herglotzConormalL2 hγ ha k),
    isC1TraceReparam_ae_comp hτ (herglotzConormalL2_ae hγ ha k), hc,
    localConformalHerglotzCoordinateLoad_ae F hΓLip ha k] with θ ht hr hc' hg
  rw [ht, hr, hg]; exact hc'.symm

private theorem regular_sawtooth_measurable : Measurable (Function.uncurry sawtoothKernel) := by
  unfold sawtoothKernel Function.uncurry
  exact (measurable_const.mul (Complex.measurable_ofReal.comp
    (measurable_real_sign.comp (measurable_fst.sub measurable_snd)))).sub
    (measurable_const.mul (((Complex.measurable_ofReal.comp measurable_fst).sub
      (Complex.measurable_ofReal.comp measurable_snd)).div_const (π : ℂ)))

private theorem regular_sawtooth_norm_le {θ s : ℝ} (hθ : θ ∈ Icc 0 (2 * π)) (hs : s ∈ Icc 0 (2 * π)) :
    ‖sawtoothKernel θ s‖ ≤ 3 := by
  have hd : |θ - s| ≤ 2 * π := abs_le.mpr ⟨by linarith [hθ.1, hs.2], by linarith [hθ.2, hs.1]⟩
  have hdiv : |(θ - s) / π| ≤ 2 := by rw [abs_div, abs_of_pos pi_pos]; exact (div_le_iff₀ pi_pos).mpr (by linarith)
  calc ‖sawtoothKernel θ s‖ ≤ ‖Complex.I * (Real.sign (θ - s) : ℂ)‖ + ‖Complex.I * (((θ - s) / π : ℝ) : ℂ)‖ := by
        simpa only [sawtoothKernel, Complex.ofReal_div, Complex.ofReal_sub] using
          norm_sub_le (Complex.I * (Real.sign (θ - s) : ℂ)) (Complex.I * (((θ - s) / π : ℝ) : ℂ))
    _ = |Real.sign (θ - s)| + |(θ - s) / π| := by simp only [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, one_mul]
    _ ≤ 3 := by linarith [abs_real_sign_le (θ - s)]

theorem memLp_sawtoothAction {f : ℝ → ℂ} (hf : Integrable f (volume.restrict (Ioc 0 (2 * π)))) :
    MemLp (fun θ => ∫ s in (0 : ℝ)..(2 * π), sawtoothKernel θ s * f s) 2 (volume.restrict (Ioc 0 (2 * π))) := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 (2 * π))
  simp_rw [intervalIntegral.integral_of_le two_pi_pos.le]
  refine MemLp.of_bound ((regular_sawtooth_measurable.aestronglyMeasurable.mul hf.aestronglyMeasurable.comp_snd).integral_prod_right')
    (3 * ∫ s, ‖f s‖ ∂μ) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
  calc ‖∫ s, sawtoothKernel θ s * f s ∂μ‖ ≤ ∫ s, 3 * ‖f s‖ ∂μ :=
        norm_integral_le_of_norm_le (hf.norm.const_mul 3) (by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right (regular_sawtooth_norm_le (Ioc_subset_Icc_self hθ) (Ioc_subset_Icc_self hs)) (norm_nonneg _))
    _ = _ := integral_const_mul _ _

def sawtoothBoundaryAction (f : BoundaryL2) : BoundaryL2 :=
  (memLp_sawtoothAction ((Lp.memLp f).integrable (by norm_num))).toLp _

def sawtoothBoundaryOperator : BoundaryL2 →L[ℂ] BoundaryL2 :=
  boundaryFourier.symm.toLinearIsometry.toContinuousLinearMap.comp
    (((sobolevSmoothing (1 / 2) (by norm_num)).comp
      ((principalNormalized - (2 : ℂ) • normalizedInverseAbsOperator).comp
        (sobolevSmoothing (1 / 2) (by norm_num)))).comp
      boundaryFourier.toLinearIsometry.toContinuousLinearMap)

theorem sawtoothBoundaryOperator_eq_action (f : BoundaryL2) :
    sawtoothBoundaryOperator f = sawtoothBoundaryAction f := by
  apply boundaryFourier.injective; apply lp.ext; funext n
  let μ : Measure ℝ := volume.restrict (Ioc 0 (2 * π))
  have hf := (Lp.memLp f).integrable (by norm_num : (1 : ENNReal) ≤ 2)
  have hmul : boundaryFourier (sawtoothBoundaryOperator f) n = (2 / (n : ℂ)) * boundaryFourier f n := by
    unfold sawtoothBoundaryOperator
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.apply_symm_apply,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      principalNormalized, normalizedInverseAbsOperator_apply, sobolevSmoothing, diagOp_apply]
    by_cases hn : n = 0
    · subst n; simp [principalSymbol, normalizedInverseAbsSymbol]
    · have hsym : principalSymbol n - 2 * normalizedInverseAbsSymbol n = (sobWeight n : ℂ) * (2 / (n : ℂ)) := by
        simp only [principalSymbol, normalizedInverseAbsSymbol, if_neg hn]; push_cast; ring
      have hsq : ((sobWeight n ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ((sobWeight n ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (sobWeight n : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Real.rpow_add (sobWeight_pos n)]
        norm_num; rw [Real.rpow_neg_one, ← Complex.ofReal_mul, inv_mul_cancel₀ (sobWeight_pos n).ne', Complex.ofReal_one]
      calc _ = (((sobWeight n ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ((sobWeight n ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) *
            (principalSymbol n - 2 * normalizedInverseAbsSymbol n) * boundaryFourier f n := by ring
        _ = (((sobWeight n ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ((sobWeight n ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (sobWeight n : ℂ)) *
            (2 / (n : ℂ)) * boundaryFourier f n := by rw [hsym]; ring
        _ = _ := by rw [hsq, one_mul]
  rw [hmul, boundaryFourier_apply, boundaryFourier_apply]
  dsimp only [sawtoothBoundaryAction]
  rw [fourierCoeffOn_congr_ae two_pi_pos (MemLp.coeFn_toLp (memLp_sawtoothAction hf))]
  have hsaw_fourier : fourierCoeffOn two_pi_pos (fun θ => ∫ s in (0 : ℝ)..(2 * π), sawtoothKernel θ s * f s) n =
      (2 / (n : ℂ)) * fourierCoeffOn two_pi_pos (f : ℝ → ℂ) n := by
    have hm : AEStronglyMeasurable (fun p : ℝ × ℝ => kernelFourierMode (-n) p.1 * sawtoothKernel p.1 p.2 * f p.2) (μ.prod μ) :=
      (((show Continuous (fun p : ℝ × ℝ => kernelFourierMode (-n) p.1) by unfold kernelFourierMode; fun_prop).measurable.aestronglyMeasurable.mul
        regular_sawtooth_measurable.aestronglyMeasurable).mul hf.aestronglyMeasurable.comp_snd)
    have hint : Integrable (fun p : ℝ × ℝ => kernelFourierMode (-n) p.1 * sawtoothKernel p.1 p.2 * f p.2) (μ.prod μ) := by
      refine ((hf.norm.comp_snd μ).const_mul 3).mono' hm ?_
      have hae : ∀ᵐ p ∂μ.prod μ, p ∈ Ioc 0 (2 * π) ×ˢ Ioc 0 (2 * π) := by
        dsimp [μ]; rw [Measure.prod_restrict]; exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
      filter_upwards [hae] with p hp
      have hnorm : ‖kernelFourierMode (-n) p.1‖ = 1 := by
        rw [← fourier_two_pi_eq_kernelFourierMode, fourier_apply]; exact Circle.norm_coe _
      simp only [norm_mul, hnorm, one_mul]
      exact mul_le_mul_of_nonneg_right (regular_sawtooth_norm_le (Ioc_subset_Icc_self hp.1) (Ioc_subset_Icc_self hp.2)) (norm_nonneg _)
    have hmode (θ : ℝ) : Complex.exp (2 * π * Complex.I * (-n : ℤ) * θ / ((2 * π : ℝ) : ℂ)) = kernelFourierMode (-n) θ := by
      simpa only [fourier_coe_apply] using fourier_two_pi_eq_kernelFourierMode (-n) θ
    rw [fourierCoeffOn_eq_integral, fourierCoeffOn_eq_integral]
    simp_rw [fourier_coe_apply]; simp only [sub_zero, Complex.real_smul, smul_eq_mul]; simp_rw [hmode]; push_cast
    simp_rw [intervalIntegral.integral_of_le two_pi_pos.le]
    change (1 / (2 * π) : ℂ) * (∫ θ, kernelFourierMode (-n) θ * (∫ s, sawtoothKernel θ s * f s ∂μ) ∂μ) = _
    rw [show (fun θ => kernelFourierMode (-n) θ * (∫ s, sawtoothKernel θ s * f s ∂μ)) =
        fun θ => ∫ s, kernelFourierMode (-n) θ * sawtoothKernel θ s * f s ∂μ from
        funext fun θ => by rw [← integral_const_mul]; exact congrArg _ (funext fun s => by ring),
      integral_integral_swap hint]
    have heq : (fun s => ∫ θ, kernelFourierMode (-n) θ * sawtoothKernel θ s * f s ∂μ) =ᵐ[μ]
        fun s => (2 / (n : ℂ)) * (kernelFourierMode (-n) s * f s) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [integral_mul_const]
      have hout : (∫ θ in (0 : ℝ)..(2 * π), kernelFourierMode (-n) θ * sawtoothKernel θ s) = (2 / (n : ℂ)) * kernelFourierMode (-n) s := by
        rw [show (fun θ => kernelFourierMode (-n) θ * sawtoothKernel θ s) = fun θ => -(sawtoothKernel s θ * kernelFourierMode (-n) θ) from
          funext fun θ => by
            have hswap : sawtoothKernel θ s = -sawtoothKernel s θ := by
              simp only [sawtoothKernel, show Real.sign (θ - s) = -Real.sign (s - θ) by rw [← Real.sign_neg, neg_sub], Complex.ofReal_neg]; ring
            rw [hswap]; ring, intervalIntegral.integral_neg]
        by_cases hn : n = 0
        · subst n; simp only [neg_zero, kernelFourierMode, Int.cast_zero, zero_mul, Complex.exp_zero, mul_one, div_zero]
          rw [integral_sawtoothKernel (Ioc_subset_Icc_self hs), neg_zero]
        · rw [show (∫ θ in (0 : ℝ)..(2 * π), sawtoothKernel s θ * kernelFourierMode (-n) θ) =
              2 / ((-n : ℤ) : ℂ) * kernelFourierMode (-n) s from
              integral_sawtoothKernel_mul_exp (Ioc_subset_Icc_self hs) (neg_ne_zero.mpr hn)]
          simp only [Int.cast_neg, div_neg, neg_mul, neg_neg]
      rw [intervalIntegral.integral_of_le two_pi_pos.le] at hout
      change (∫ θ, kernelFourierMode (-n) θ * sawtoothKernel θ s ∂μ) * f s = _
      rw [hout]; ring
    rw [integral_congr_ae heq, integral_const_mul]; ring
  rw [hsaw_fourier]; ring

def regularCorrectedBoundaryOperator {γ : ℝ → ℂ} {K : NNReal} {E : ℝ}
    {W : ℝ → Ell2 →L[ℂ] Ell2} (hK : LipschitzWith K γ) (hW : IsTransport γ E W)
    (hc : cutC (W (2 * π)) (basisVec 0) ≠ 0) : BoundaryL2 →L[ℂ] BoundaryL2 :=
  boundaryCircleUnitary.symm.toLinearIsometry.toContinuousLinearMap.comp
    ((correctedKernelL2Op hK hW hc).comp boundaryCircleUnitary.toLinearIsometry.toContinuousLinearMap)

theorem memLp_regularCorrectedAction {γ : ℝ → ℂ} {K : NNReal} {E : ℝ} {W : ℝ → Ell2 →L[ℂ] Ell2}
    (hK : LipschitzWith K γ) (hW : IsTransport γ E W) {f : ℝ → ℂ}
    (hf : Integrable f (volume.restrict (Ioc 0 (2 * π)))) :
    MemLp (fun θ => ∫ s in (0 : ℝ)..(2 * π), correctedKernel W θ s * f s) 2 (volume.restrict (Ioc 0 (2 * π))) := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 (2 * π))
  simp_rw [intervalIntegral.integral_of_le two_pi_pos.le]
  refine MemLp.of_bound (((aestronglyMeasurable_correctedKernel hW).mul hf.aestronglyMeasurable.comp_snd).integral_prod_right')
    ((4 + ‖cutBE W‖) * ∫ s, ‖f s‖ ∂μ) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
  calc ‖∫ s, correctedKernel W θ s * f s ∂μ‖ ≤ ∫ s, (4 + ‖cutBE W‖) * ‖f s‖ ∂μ :=
        norm_integral_le_of_norm_le (hf.norm.const_mul _) (by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right (norm_correctedKernel_le hK hW (Ioc_subset_Icc_self hθ) (Ioc_subset_Icc_self hs)) (norm_nonneg _))
    _ = _ := integral_const_mul _ _

section ActualPeriodicOperator

variable {R : ℝ} (hR : 1 < R) (F : ℂ → ℂ)
    (hFs : ContDiffOn ℝ (⊤ : ℕ∞) F (ball (0 : ℂ) R))
    (hL : IsLipschitzDomain (F '' ball (0 : ℂ) 1))

local notation "ΩP" => F '' ball (0 : ℂ) 1
local notation "QP" => localConformalDiskHalfTrace hR F hFs hL
local notation "TP" => localConformalDiskH1Trace hR F hFs hL

theorem localConformal_halfSmoothing_halfTrace (u : NeumannH1 ΩP) :
    sobolevSmoothing (1 / 2) (by norm_num) (QP u) = boundaryFourier (TP u) := by
  apply lp.ext; funext n
  simp only [sobolevSmoothing, diagOp_apply, localConformalDiskHalfTrace_apply]
  have hw : sobWeight n ^ (-(1 / 2 : ℝ)) * Real.sqrt (sobWeight n) = 1 := by
    rw [Real.sqrt_eq_rpow, mul_comm, sobWeight_rpow_mul_neg]
  change ((sobWeight n ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ((Real.sqrt (sobWeight n) : ℂ) * boundaryFourier (TP u) n) = _
  rw [← mul_assoc, ← Complex.ofReal_mul, hw, Complex.ofReal_one, one_mul]

def localConformalRegularPeriodicOperator (E₀ E : ℝ)
    {γ : ℝ → ℂ} {K : NNReal} {W : ℝ → Ell2 →L[ℂ] Ell2}
    (hK : LipschitzWith K γ) (hW : IsTransport γ E W)
    (hc : cutC (W (2 * π)) (basisVec 0) ≠ 0) : BoundaryL2 →L[ℂ] BoundaryL2 :=
  (2 : ℂ) • ((localConformalDiskH1Trace hR F hFs hL).comp
    ((h1RegularResolvent ΩP E₀ E).comp ((ContinuousLinearMap.adjoint QP).comp
      ((sobolevSmoothing (1 / 2) (by norm_num)).comp boundaryFourier.toLinearIsometry.toContinuousLinearMap)))) +
    sawtoothBoundaryOperator + regularCorrectedBoundaryOperator hK hW hc

theorem localConformalRegularPeriodicOperator_fourier (E₀ E : ℝ)
    {γ : ℝ → ℂ} {K : NNReal} {W : ℝ → Ell2 →L[ℂ] Ell2}
    (hK : LipschitzWith K γ) (hW : IsTransport γ E W)
    (hc : cutC (W (2 * π)) (basisVec 0) ≠ 0)
    (hbase : Summable fun p => ‖correctedRemainderMatrix W 0 0 p‖ ^ 2) (f : BoundaryL2) :
    boundaryFourier (localConformalRegularPeriodicOperator hR F hFs hL E₀ E hK hW hc f) =
      sobolevSmoothing (1 / 2) (by norm_num)
        (normalizedPeriodicRegularOperator QP E₀ E W hbase
          (sobolevSmoothing (1 / 2) (by norm_num) (boundaryFourier f))) := by
  let S : L2Z →L[ℂ] L2Z := sobolevSmoothing (1 / 2) (by norm_num)
  let b : L2Z := S (boundaryFourier f)
  let u : NeumannH1 ΩP := h1RegularResolvent ΩP E₀ E (ContinuousLinearMap.adjoint QP b)
  have hr : Summable fun p => ‖kernelIntegralMatrix (r := correctedKernel W) p‖ ^ 2 := by
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun p => ?_) hbase
    have hweight : 1 ≤ (sobWeight p.1) ^ (1 / 2 : ℝ) * (sobWeight p.2) ^ (1 / 2 : ℝ) :=
      one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (one_le_sobWeight p.1) (by norm_num))
        (Real.one_le_rpow (one_le_sobWeight p.2) (by norm_num))
    have heq : correctedRemainderMatrix W 0 0 p =
        (((sobWeight p.1) ^ (1 / 2 : ℝ) * (sobWeight p.2) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
          kernelIntegralMatrix (r := correctedKernel W) p := by
      simp only [correctedRemainderMatrix, kernelIntegralMatrix, sobWeight, mul_zero, add_zero, sub_zero, Complex.ofReal_mul]
      push_cast; ring
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hweight (norm_nonneg _)
  have hS : boundaryFourier (sawtoothBoundaryOperator f) =
      S (principalNormalized b) - (2 : ℂ) • S (normalizedInverseAbsOperator b) := by
    unfold sawtoothBoundaryOperator
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.apply_symm_apply,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, map_sub, map_smul]; rfl
  have hKern : boundaryFourier (regularCorrectedBoundaryOperator hK hW hc f) =
      hsMatrixOp (kernelIntegralMatrix (r := correctedKernel W)) hr (boundaryFourier f) := by
    change (fourierBasis (T := 2 * π)).repr (boundaryCircleUnitary (boundaryCircleUnitary.symm
      (correctedKernelL2Op hK hW hc (boundaryCircleUnitary f)))) = _
    rw [LinearIsometryEquiv.apply_symm_apply, correctedKernelL2Op_fourier_action hK hW hc hr]; rfl
  have hHS : S (hsMatrixOp (correctedRemainderMatrix W 0 0) hbase b) =
      hsMatrixOp (kernelIntegralMatrix (r := correctedKernel W)) hr (boundaryFourier f) :=
    correctedRemainderOp_half_smoothing W hbase hr (boundaryFourier f)
  change boundaryFourier ((2 : ℂ) • TP u + sawtoothBoundaryOperator f + regularCorrectedBoundaryOperator hK hW hc f) =
    S (normalizedPeriodicRegularOperator QP E₀ E W hbase b)
  rw [map_add, map_add, map_smul, hS, hKern]
  simp only [normalizedPeriodicRegularOperator, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sub_apply, map_add, map_smul, map_sub, smul_sub,
    show S (normalizedNeumannRegular QP E₀ E b) = boundaryFourier (TP u) from localConformal_halfSmoothing_halfTrace hR F hFs hL u, hHS]
  abel

end ActualPeriodicOperator

theorem normalizedPeriodicRegularOperator_herglotz_eq
    {R C : ℝ} (hR : 1 < R) (F : ℂ → ℂ) (hFs : ContDiffOn ℝ (⊤ : ℕ∞) F (ball (0 : ℂ) R))
    (hb : Bornology.IsBounded (F '' ball (0 : ℂ) 1)) (hL : IsLipschitzDomain (F '' ball (0 : ℂ) 1))
    (hhol : DifferentiableOn ℂ F (ball (0 : ℂ) 1)) (hinj : InjOn F (ball (0 : ℂ) 1))
    (hC : ∀ z ∈ ball (0 : ℂ) 1, 1 ≤ C * ‖deriv F z‖ ^ 2)
    {γ : ℝ → ℂ} (hγ : IsBoundaryParam (F '' ball (0 : ℂ) 1) γ)
    {τ : ℝ → ℝ} {c : ℝ} (hτ : IsC1TraceReparam τ c) (hcoord : ∀ θ, F (circleMap 0 1 θ) = γ (τ θ))
    {K : NNReal} (hΓLip : LipschitzWith K (physicalCircleTrace F)) {E₀ : ℝ} (hE₀ : 0 ≤ E₀)
    {W : ℝ → Ell2 →L[ℂ] Ell2} (hW : IsTransport (physicalCircleTrace F) E₀ W)
    (hc : cutC (W (2 * π)) (basisVec 0) ≠ 0) {a : ℝ → ℂ} (ha : IsDirDensity a)
    (hbase : Summable fun p => ‖correctedRemainderMatrix W 0 0 p‖ ^ 2) :
    normalizedPeriodicRegularOperator (localConformalDiskHalfTrace hR F hFs hL) E₀ E₀ W hbase
        (localConformalBoundaryLoad hτ (herglotzConormalL2 hγ ha (Real.sqrt E₀))) =
      (√(2 * π) : ℂ) • ContinuousLinearMap.adjoint (projObsDual W)
        (regularHerglotzObservationVector (γ := physicalCircleTrace F) E₀ W ha) -
      (2 : ℂ) • localConformalDiskHalfTrace hR F hFs hL
        ((h1ResonantSpace (F '' ball (0 : ℂ) 1) E₀).starProjection (herglotzWaveH1 hb ha (Real.sqrt E₀))) := by
  let ΩF := F '' ball (0 : ℂ) 1
  let QF := localConformalDiskHalfTrace hR F hFs hL
  let TF := localConformalDiskH1Trace hR F hFs hL
  let g := localConformalHerglotzCoordinateLoad F hΓLip ha (Real.sqrt E₀)
  let zΓ := regularHerglotzObservationVector (γ := physicalCircleTrace F) E₀ W ha
  let rΓ := TF ((h1ResonantSpace ΩF E₀).starProjection (herglotzWaveH1 hb ha (Real.sqrt E₀)))
  have hload := localConformalHerglotzBoundaryLoad_eq_coordinateLoad F hγ hτ hcoord hΓLip ha (Real.sqrt E₀)
  have hclosed : physicalCircleTrace F (2 * π) = physicalCircleTrace F 0 := by
    simpa only [zero_add] using physicalCircleTrace_periodic F 0
  have hreg_tr : TF (h1RegularResolvent ΩF E₀ E₀ (ContinuousLinearMap.adjoint QF
      (localConformalBoundaryLoad hτ (herglotzConormalL2 hγ ha (Real.sqrt E₀))))) =
      TF (herglotzWaveH1 hb ha (Real.sqrt E₀)) - rΓ := by
    have hu := (isNormalizedNeumannSolution_iff QF E₀ _ _).mp
      (localConformalHerglotz_isNormalizedNeumannSolution hR F hFs hb hL hhol hinj hC hγ hτ hcoord hE₀ ha)
    rw [← hu, h1RegularResolvent_form_at_reference hb hL hE₀, Submodule.starProjection_orthogonal_val, map_sub]
  have hwave_tr : (TF (herglotzWaveH1 hb ha (Real.sqrt E₀)) : ℝ → ℂ) =ᵐ[volume.restrict (Ioc 0 (2 * π))]
      fun θ => herglotzWave (Real.sqrt E₀) a (physicalCircleTrace F θ) := by
    obtain ⟨f, hfu, hfγ⟩ := exists_smoothTraceTest_herglotz hb hL hγ ha (Real.sqrt E₀)
    rw [← hfu]
    filter_upwards [localConformalDiskH1Trace_smooth_ae hR F hFs hb hL hhol hinj hC f,
      ae_restrict_mem measurableSet_Ioc] with θ ht hθ
    rw [ht, hcoord, hfγ _ (hτ.mapsTo (Ioc_subset_Icc_self hθ))]
    simpa only [physicalCircleTrace, hcoord] using (herglotzWave_eq (Real.sqrt E₀) a (γ (τ θ))).symm
  have hΓ := contDiff_physicalCircleTrace_of_neighborhood hR F (hFs.of_le (WithTop.coe_le_coe.mpr le_top))
  have hfcont : Continuous (herglotzConormal (Real.sqrt E₀) a (physicalCircleTrace F)) := by
    rw [funext (herglotzConormal_eq ha.intervalIntegrable (Real.sqrt E₀) (physicalCircleTrace F))]
    exact continuous_const.mul
      (((Complex.continuous_conj.comp hΓ.continuous_deriv_one).mul
        ((continuous_herglotzCoeff ha.intervalIntegrable (Real.sqrt E₀) (-1)).comp hΓ.continuous)).sub
        (hΓ.continuous_deriv_one.mul ((continuous_herglotzCoeff ha.intervalIntegrable (Real.sqrt E₀) 1).comp hΓ.continuous)))
  obtain ⟨_, B, hfB⟩ := herglotzConormal_bounded ha.intervalIntegrable (Real.sqrt E₀) hΓLip
  have hgf := localConformalHerglotzCoordinateLoad_ae F hΓLip ha (Real.sqrt E₀)
  have hfI := ((Lp.memLp g).ae_eq hgf).integrable (by norm_num : (1 : ENNReal) ≤ 2)
  let k : BoundaryL2 := (memLp_regularCorrectedAction hΓLip hW hfI).toLp _
  have hk : regularCorrectedBoundaryOperator hΓLip hW hc g = k := by
    apply boundaryFourier.injective; apply lp.ext; funext n
    let fC : L2Circ := (memLp_liftIco_two_pi hfcont.measurable hfB).toLp _
    have hcircle : boundaryCircleLift g = fC := Lp.ext <| (boundaryCircleLift_coe g).trans
      (((boundary_liftIoc_congr_ae hgf).trans (boundary_liftIoc_eq_liftIco_ae _)).trans (MemLp.coeFn_toLp _).symm)
    have hl : boundaryFourier (regularCorrectedBoundaryOperator hΓLip hW hc g) n =
        (√(2 * π) : ℂ) * fourierCoeffOn two_pi_pos (fun θ => ∫ s in (0 : ℝ)..(2 * π),
          correctedKernel W θ s * herglotzConormal (Real.sqrt E₀) a (physicalCircleTrace F) s) n := by
      change (fourierBasis (T := 2 * π)).repr (boundaryCircleUnitary (boundaryCircleUnitary.symm
        (correctedKernelL2Op hΓLip hW hc (boundaryCircleUnitary g)))) n = _
      rw [LinearIsometryEquiv.apply_symm_apply]
      change (fourierBasis (T := 2 * π)).repr (correctedKernelL2Op hΓLip hW hc ((√(2 * π) : ℂ) • boundaryCircleLift g)) n = _
      rw [hcircle, map_smul, map_smul]
      change (√(2 * π) : ℂ) * (fourierBasis (T := 2 * π)).repr (correctedKernelL2Op hΓLip hW hc fC) n = _
      rw [correctedKernelL2Op_toLp_fourier hΓLip hW hc hfcont.measurable hfB]
    rw [hl, boundaryFourier_apply]
    exact congrArg _ (congrFun (fourierCoeffOn_congr_ae two_pi_pos (MemLp.coeFn_toLp _)) n).symm
  have hop_eq : localConformalRegularPeriodicOperator hR F hFs hL E₀ E₀ hΓLip hW hc g =
      projectedObservationBoundary hΓLip hW zΓ - (2 : ℂ) • rΓ := by
    let t : BoundaryL2 := TF (h1RegularResolvent ΩF E₀ E₀ (ContinuousLinearMap.adjoint QF
      (sobolevSmoothing (1 / 2) (by norm_num) (boundaryFourier g))))
    have ht_eq : t = TF (herglotzWaveH1 hb ha (Real.sqrt E₀)) - rΓ := by dsimp only [t]; rw [← hload]; exact hreg_tr
    have hop : localConformalRegularPeriodicOperator hR F hFs hL E₀ E₀ hΓLip hW hc g =
        (2 : ℂ) • t + sawtoothBoundaryAction g + k := by
      change (2 : ℂ) • t + sawtoothBoundaryOperator g + regularCorrectedBoundaryOperator hΓLip hW hc g = _
      rw [sawtoothBoundaryOperator_eq_action, hk]
    have hz := regularHerglotzObservationVector_cutProj hΓLip hclosed hW hc ha
    apply Lp.ext; rw [hop]
    filter_upwards [Lp.coeFn_add ((2 : ℂ) • t + sawtoothBoundaryAction g) k,
      Lp.coeFn_add ((2 : ℂ) • t) (sawtoothBoundaryAction g), Lp.coeFn_smul (2 : ℂ) t,
      MemLp.coeFn_toLp (memLp_sawtoothAction ((Lp.memLp g).integrable (by norm_num))),
      MemLp.coeFn_toLp (memLp_regularCorrectedAction hΓLip hW hfI),
      ht_eq ▸ Lp.coeFn_sub (TF (herglotzWaveH1 hb ha (Real.sqrt E₀))) rΓ, hwave_tr,
      Lp.coeFn_sub (projectedObservationBoundary hΓLip hW zΓ) ((2 : ℂ) • rΓ),
      Lp.coeFn_smul (2 : ℂ) rΓ, projectedObservationBoundary_coe hΓLip hW zΓ,
      ae_restrict_mem measurableSet_Ioc] with θ ha1 ha2 h2s hsaw hk' htsub hw hpsub hp2 hpo hθ
    rw [ha1, Pi.add_apply, ha2, Pi.add_apply, h2s, Pi.smul_apply, smul_eq_mul,
      hpsub, Pi.sub_apply, hp2, Pi.smul_apply, smul_eq_mul, hpo, ← observation_cutProj_eq, hz]
    dsimp only [sawtoothBoundaryAction, k]; rw [hsaw, hk']
    rw [show (∫ s in (0 : ℝ)..(2 * π), sawtoothKernel θ s * g s) =
        ∫ s in (0 : ℝ)..(2 * π), sawtoothKernel θ s * herglotzConormal (Real.sqrt E₀) a (physicalCircleTrace F) s by
        simp_rw [intervalIntegral.integral_of_le two_pi_pos.le]
        exact integral_congr_ae (by filter_upwards [hgf] with s hs; rw [hs]),
      ← periodicP_eq_doubleTrace_add_kernel_integrals hW.1 (t : ℝ → ℂ) hfcont hfB (Ioc_subset_Icc_self hθ)]
    have hp := periodicP_herglotz_eq_regularObservation hΓLip hclosed hW ha (Ioc_subset_Icc_self hθ)
    simp only [periodicP, periodicA, htsub, Pi.sub_apply, hw] at hp ⊢
    linear_combination hp
  have hsm_obs : sobolevSmoothing (1 / 2) (by norm_num) ((√(2 * π) : ℂ) • ContinuousLinearMap.adjoint (projObsDual W) zΓ) =
      boundaryFourier (projectedObservationBoundary hΓLip hW zΓ) := by
    rw [projObsDual_eq hΓLip hW, rowSynth, ContinuousLinearMap.adjoint_adjoint]
    apply lp.ext; funext n
    simp only [sobolevSmoothing, diagOp_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      rowAnalysis_apply, normProjObsRow, inner_smul_left, Complex.conj_ofReal, boundaryFourier_projectedObservation]
    have hw : ((sobWeight n ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (Real.sqrt (sobWeight n) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, Real.sqrt_eq_rpow, ← Real.rpow_add (sobWeight_pos n)]; norm_num
    change ((sobWeight n ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ((√(2 * π) : ℂ) * ((Real.sqrt (sobWeight n) : ℂ) * ⟪projObsCoeffVec W n, zΓ⟫_ℂ)) = _
    calc _ = (((sobWeight n ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (Real.sqrt (sobWeight n) : ℂ)) *
          ((√(2 * π) : ℂ) * ⟪projObsCoeffVec W n, zΓ⟫_ℂ) := by ring
      _ = _ := by rw [hw, one_mul]
  have hsm : sobolevSmoothing (1 / 2) (by norm_num)
      (normalizedPeriodicRegularOperator QF E₀ E₀ W hbase (localConformalBoundaryLoad hτ (herglotzConormalL2 hγ ha (Real.sqrt E₀)))) =
      sobolevSmoothing (1 / 2) (by norm_num)
        ((√(2 * π) : ℂ) • ContinuousLinearMap.adjoint (projObsDual W) zΓ -
          (2 : ℂ) • QF ((h1ResonantSpace ΩF E₀).starProjection (herglotzWaveH1 hb ha (Real.sqrt E₀)))) := by
    rw [hload, ← localConformalRegularPeriodicOperator_fourier hR F hFs hL E₀ E₀ hΓLip hW hc hbase,
      hop_eq, map_sub, map_smul, map_sub, hsm_obs, map_smul, localConformal_halfSmoothing_halfTrace]
  apply lp.ext; funext n
  have hn := congrArg (fun v : L2Z => v n) hsm
  simp only [sobolevSmoothing, diagOp_apply] at hn
  exact mul_left_cancel₀ (by exact_mod_cast (Real.rpow_pos_of_pos (sobWeight_pos n) _).ne') hn

end PolyaNeumann

end
