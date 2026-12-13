module

public import HypoellipticAleksandrov.Parabolic.ScalarMaximum
public import HypoellipticAleksandrov.Parabolic.WeakEquation
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! # Symmetry of the scalar spatial Hessian -/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.Parabolic

/-- Spatial C² slices give the exact scalar Hessian symmetry, without time regularity. -/
theorem scalarSpatialHessian_isSymm_of_c12
    {d} {U} {u}
    (hu : IsScalarC12On u U) {z : TimeVelocity d} (hz : z ∈ U) :
    (scalarSpatialHessian u z).IsSymm := by
  have hs := hu.spatialSlice_contDiffAt hz
  ext i j
  change scalarSpatialHessian u z j i = _
  rw [scalarSpatialHessian_eq_secondFDeriv hs, scalarSpatialHessian_eq_secondFDeriv hs]
  exact hs.isSymmSndFDerivAt (by norm_num) _ _

open Set MeasureTheory
open scoped Topology

/-! # Local directional integration by parts with compact test support -/

private theorem integrable_mul_test
    {d} {U} {f ψ : TimeVelocity d → ℝ}
    (hf : ContinuousOn f U) (hψ : Continuous ψ) (hc : HasCompactSupport ψ)
    (hsub : tsupport ψ ⊆ U) : Integrable (fun z => f z * ψ z) := by
  apply (integrableOn_iff_integrable_of_support_subset ?_).mp
    (((hf.mono hsub).integrableOn_compact hc.isCompact).mul_continuousOn hψ.continuousOn hc.isCompact)
  intro z hz
  exact tsupport_mul_subset_right (subset_closure hz)

/-- Local continuous line derivatives give integration by parts against a compact smooth test. -/
theorem setIntegral_mul_directional_test
    {d} {U} {f df φ : TimeVelocity d → ℝ}
    (hf : ContinuousOn f U) (hdf : ContinuousOn df U) v
    (hd : ∀ z ∈ U, HasLineDerivAt ℝ f (df z) z v)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ)
    (hsub : tsupport φ ⊆ U) :
    (∫ z in U, f z * fderiv ℝ φ z v) = -∫ z in U, df z * φ z := by
  have hDsub : tsupport (fderiv ℝ φ · v) ⊆ tsupport φ := by
    refine (closure_mono ?_).trans (tsupport_fderiv_subset ℝ)
    intro z hz
    rw [Function.mem_support] at hz ⊢
    intro hzero
    exact hz (by simp [hzero])
  have hglobal := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.mul ℝ ℝ)
    (integrable_mul_test hdf hφ.continuous hc hsub)
    (integrable_mul_test hf ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const) (hc.fderiv_apply (𝕜 := ℝ) v) (hDsub.trans hsub))
    (integrable_mul_test hf hφ.continuous hc hsub)
    (fun z hz => hd z (hsub hz))
    (fun z _ => (hφ.differentiable (by simp) z).hasFDerivAt.hasLineDerivAt v)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => ?_),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => ?_)]
  · exact hglobal
  · rw [image_eq_zero_of_notMem_tsupport (fun h => hz (hsub h)), mul_zero]
  · rw [image_eq_zero_of_notMem_tsupport (fun h => hz ((hDsub.trans hsub) h)), mul_zero]

/-! # Distributional time derivative from anisotropic classical regularity -/

/-- An anisotropic C¹,² function has its scalar slice derivative as weak time derivative. -/
theorem IsScalarC12On.hasWeakTimeDerivOn
    {d} {U} {u : TimeVelocity d → ℝ}
    (hU : IsOpen U) (hu : IsScalarC12On u U) :
    HasWeakTimeDerivOn U u (scalarTimeDerivative u) := by
  intro φ hφ hc hsub
  apply setIntegral_mul_directional_test hu.continuousOn
    hu.continuousOn_scalarTimeDerivative (1, 0) ?_ hφ hc hsub
  intro z hz
  unfold HasLineDerivAt
  have hs := (hu.timeSlice_hasDerivAt hz).comp_of_eq 0
    ((hasDerivAt_const 0 z.1).add (hasDerivAt_id 0)) (by simp)
  convert hs using 1
  · funext t
    congr 1
    ext <;> simp [Function.comp_def]
  simp

open scoped ENNReal

/-! # Finite-p membership on compactly contained open domains -/

/-- Continuity on a neighborhood of a compact closure gives every restricted Lp bound. -/
theorem memLp_on_of_continuousOn_compact_closure
    {d} {U V} {f : TimeVelocity d → ℝ}
    (hf : ContinuousOn f U) (hV : IsOpen V)
    (hcompact : IsCompact (closure V)) (hVU : closure V ⊆ U)
    p : MemLp f p (timeVelocityVolumeOn V) := by
  obtain ⟨C, hC⟩ := hcompact.exists_bound_of_continuousOn (hf.mono hVU)
  letI : IsFiniteMeasure (timeVelocityVolumeOn V) := ⟨by
    simpa using
      lt_of_le_of_lt (measure_mono subset_closure) hcompact.measure_lt_top⟩
  apply MemLp.of_bound ((hf.mono (subset_closure.trans hVU)).aestronglyMeasurable
    hV.measurableSet) C
  filter_upwards [ae_restrict_mem hV.measurableSet] with z hz
  exact hC z (subset_closure hz)

/-! # Distributional spatial derivatives from C² time slices -/

section
variable {d : ℕ} {U : Set (TimeVelocity d)} {u : TimeVelocity d → ℝ} (hU : IsOpen U)
  (hu : IsScalarC12On u U)
include hU hu

/-- The scalar spatial gradient supplies every first distributional spatial derivative. -/
theorem IsScalarC12On.hasWeakVelocityPartialDerivOn (i : Fin d) :
    HasWeakVelocityPartialDerivOn U i u
      (fun z => scalarSpatialGradient u z i) := by
  intro φ hφ hc hsub
  apply setIntegral_mul_directional_test hu.continuousOn
    ((continuous_apply i).comp_continuousOn hu.continuousOn_scalarSpatialGradient)
    (0, PDE.basisVec i) ?_ hφ hc hsub
  intro z hz
  have hs := ((hu.spatialSlice_contDiffAt hz).differentiableAt (by norm_num)).hasFDerivAt
    |>.hasLineDerivAt (PDE.basisVec i)
  unfold HasLineDerivAt at hs ⊢
  convert hs using 1 <;> first | rfl | (funext t; congr 1; ext <;> simp)

/-- Scalar Hessian components supply second weak spatial derivatives in selected-jet order. -/
theorem IsScalarC12On.hasWeakVelocitySecondPartialDerivOn (i j : Fin d) :
    HasWeakVelocityPartialDerivOn U j
      (fun z => scalarSpatialGradient u z i)
      (fun z => scalarSpatialHessian u z i j) := by
  intro φ hφ hc hsub
  apply setIntegral_mul_directional_test
    ((continuous_apply i).comp_continuousOn hu.continuousOn_scalarSpatialGradient)
    ((continuous_apply j).comp_continuousOn
      ((continuous_apply i).comp_continuousOn hu.continuousOn_scalarSpatialHessian))
    (0, PDE.basisVec j) ?_ hφ hc hsub
  intro z hz
  have hc2 := hu.spatialSlice_contDiffAt hz
  have hd :=
    (hc2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hg := (hd.clm_apply (differentiableAt_const (PDE.basisVec i))).hasFDerivAt
    |>.hasLineDerivAt (PDE.basisVec j)
  have heq : fderiv ℝ (fun y => (fderiv ℝ (fun w => u (z.1, w)) y) (PDE.basisVec i))
      z.2 (PDE.basisVec j) = scalarSpatialHessian u z i j := by
    rw [fderiv_clm_apply hd (differentiableAt_const (PDE.basisVec i)),
      scalarSpatialHessian_eq_secondFDeriv hc2]
    simpa using hc2.isSymmSndFDerivAt (by norm_num) (PDE.basisVec j) (PDE.basisVec i)
  rw [heq] at hg
  unfold HasLineDerivAt at hg ⊢
  convert hg using 1 <;> first | rfl | (funext t; simp [HasLineDerivAt, scalarSpatialGradient])

end

/-! # Classical anisotropic solutions supply local weak parabolic jets -/

end HypoellipticAleksandrov.Parabolic
