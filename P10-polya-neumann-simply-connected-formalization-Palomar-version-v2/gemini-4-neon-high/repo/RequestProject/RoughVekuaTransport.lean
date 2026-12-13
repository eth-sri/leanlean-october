module

public import RequestProject.RoughNormalizedPrimitive
public import RequestProject.PhysicalDrivenIntegrable
public import RequestProject.PhysicalDrivenHardyRegularity
public import RequestProject.ObservationLp

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace PolyaNeumann

open MeasureTheory Set Filter Metric
open scoped InnerProductSpace ComplexConjugate Topology

local notation "μB" => volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))

private theorem rough_continuousOn_memLp_two {V : Type*} [NormedAddCommGroup V] {f : ℝ → V}
    (hf : ContinuousOn f (Icc 0 (2 * Real.pi))) : MemLp f 2 μB := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  exact MemLp.of_bound ((hf.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc) C
    (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => hC x (Ioc_subset_Icc_self hx))

private theorem rough_vec_prod_memLp {k : ℝ → Ell2} (hk : ContinuousOn k (Icc 0 (2 * Real.pi))) (p : BoundaryL2) :
    MemLp (fun θ => p θ • k θ) 2 μB := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hk
  refine (Lp.memLp p).of_le_mul (c := M) ((Lp.memLp p).aestronglyMeasurable.smul
    ((hk.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
  change ‖p θ • k θ‖ ≤ _; rw [norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hM θ (Ioc_subset_Icc_self hθ)) (norm_nonneg _)

def roughNormalizedMean : L2Z →L[ℂ] ℂ :=
  ((Real.sqrt (2 * Real.pi) : ℂ)⁻¹) • innerSL ℂ (stdBasisZ 0)

def roughVekuaRegularForce (γ : ℝ → ℂ) (E : ℝ) (p : BoundaryL2) (m : ℂ) (θ : ℝ) : Ell2 :=
  p θ • transportCoeff γ E θ (basisVec 0) + m • basisVec 0

def roughVekuaRegularCorrection (γ : ℝ → ℂ) (E : ℝ)
    (W : ℝ → Ell2 →L[ℂ] Ell2) (p : BoundaryL2) (m α : ℂ) (θ : ℝ) : Ell2 :=
  W θ (α • basisVec 0 + (-(Complex.I / (Real.sqrt 2 : ℂ))) •
    (∫ s in (0 : ℝ)..θ, ContinuousLinearMap.adjoint (W s) (roughVekuaRegularForce γ E p m s)))

def roughVekuaDrivenVector (γ : ℝ → ℂ) (E : ℝ)
    (W : ℝ → Ell2 →L[ℂ] Ell2) (p : BoundaryL2) (m α : ℂ) (θ : ℝ) : Ell2 :=
  (-(Complex.I / (Real.sqrt 2 : ℂ)) * p θ) • basisVec 0 + roughVekuaRegularCorrection γ E W p m α θ

section GenuineTransport

variable {γ : ℝ → ℂ} {K : NNReal} (hK : LipschitzWith K γ)
    (hγ : ContDiff ℝ 1 γ) {E : ℝ} {W : ℝ → Ell2 →L[ℂ] Ell2}
    (hW : IsTransport γ E W)

include hγ in
private theorem rough_transportCoeff_continuous : Continuous (transportCoeff γ E) := by
  have := hγ.continuous_deriv_one; have := Complex.continuous_conj.comp this; unfold transportCoeff; fun_prop

include hK hγ hW in
private theorem rough_integrand_memLp (p : BoundaryL2) (m : ℂ) :
    MemLp (fun θ => ContinuousLinearMap.adjoint (W θ) (roughVekuaRegularForce γ E p m θ)) 2 μB := by
  have hA : MemLp (roughVekuaRegularForce γ E p m) 2 μB :=
    (rough_vec_prod_memLp ((rough_transportCoeff_continuous (E := E) hγ).continuousOn.clm_apply continuousOn_const) p).add
      (memLp_const _)
  have hWa := (ContinuousLinearMap.adjoint.continuous.comp_continuousOn hW.1).mono Ioc_subset_Icc_self
  refine hA.of_le_mul (c := 1) ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
    ((hWa.aestronglyMeasurable measurableSet_Ioc).prodMk hA.aestronglyMeasurable)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
  refine ((ContinuousLinearMap.adjoint (W θ)).le_opNorm _).trans ?_
  rw [LinearIsometryEquiv.norm_map, one_mul]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (norm_transport_le_one (E := E) (W := W) hK hW (Ioc_subset_Icc_self hθ)) (norm_nonneg _)

include hK hγ hW in
theorem roughVekuaRegularCorrection_continuousOn (p : BoundaryL2) (m α : ℂ) :
    ContinuousOn (roughVekuaRegularCorrection γ E W p m α) (Icc 0 (2 * Real.pi)) := by
  have hi : IntegrableOn (fun θ => ContinuousLinearMap.adjoint (W θ) (roughVekuaRegularForce γ E p m θ)) (uIcc 0 (2 * Real.pi)) := by
    rw [uIcc_of_le Real.two_pi_pos.le, integrableOn_Icc_iff_integrableOn_Ioc]
    exact (rough_integrand_memLp hK hγ hW p m).integrable (by norm_num)
  have hp := intervalIntegral.continuousOn_primitive_interval hi
  rw [uIcc_of_le Real.two_pi_pos.le] at hp
  exact hW.1.clm_apply (continuousOn_const.add (ContinuousOn.const_smul hp (-(Complex.I / (Real.sqrt 2 : ℂ)))))

include hK hγ hW in
theorem roughVekuaRegularCorrection_absolutelyContinuous (p : BoundaryL2) (m α : ℂ) :
    AbsolutelyContinuousOnInterval (roughVekuaRegularCorrection γ E W p m α) 0 (2 * Real.pi) := by
  obtain ⟨L, hL⟩ := volterra_lipschitzOn (transportCoeff_aestronglyMeasurable γ E) (transportCoeff_norm_le γ E hK) hW.1 hW.2
  have hWA : AbsolutelyContinuousOnInterval W 0 (2 * Real.pi) :=
    LipschitzOnWith.absolutelyContinuousOnInterval (by simpa only [uIcc_of_le Real.two_pi_pos.le] using hL)
  have hint : IntervalIntegrable (fun θ => ContinuousLinearMap.adjoint (W θ) (roughVekuaRegularForce γ E p m θ)) volume 0 (2 * Real.pi) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mpr ((rough_integrand_memLp hK hγ hW p m).integrable (by norm_num))
  have hp := absolutelyContinuousOnInterval_intervalIntegral_banach hint (by rw [uIcc_of_le Real.two_pi_pos.le]; exact ⟨le_rfl, Real.two_pi_pos.le⟩)
  exact absolutelyContinuousOnInterval_clm_apply hWA
    (((LipschitzWith.const (α • basisVec 0)).lipschitzOnWith.absolutelyContinuousOnInterval).add (hp.const_smul _))

include hK hγ hW in
theorem roughVekuaRegularCorrection_ae_hasDerivAt (p : BoundaryL2) (m α : ℂ) :
    ∀ᵐ θ, θ ∈ Ioo 0 (2 * Real.pi) →
      HasDerivAt (roughVekuaRegularCorrection γ E W p m α)
        (transportCoeff γ E θ (roughVekuaRegularCorrection γ E W p m α θ) +
          (-(Complex.I / (Real.sqrt 2 : ℂ))) • roughVekuaRegularForce γ E p m θ) θ := by
  have hint : IntervalIntegrable (fun θ => ContinuousLinearMap.adjoint (W θ) (roughVekuaRegularForce γ E p m θ)) volume 0 (2 * Real.pi) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mpr ((rough_integrand_memLp hK hγ hW p m).integrable (by norm_num))
  filter_upwards [ae_hasDerivAt_intervalIntegral_banach Real.two_pi_pos.le hint] with θ hA hθ
  have hc := Ioo_subset_Icc_self hθ
  have hdW := (hasDerivWithinAt_transport hγ.continuous_deriv_one.continuousOn hW hc).hasDerivAt (Icc_mem_nhds hθ.1 hθ.2)
  have hd := hasDerivAt_clm_apply_real hdW ((hasDerivAt_const θ (α • basisVec 0)).add ((hA hθ).const_smul (-(Complex.I / (Real.sqrt 2 : ℂ)))))
  have hcancel : W θ (ContinuousLinearMap.adjoint (W θ) (roughVekuaRegularForce γ E p m θ)) = roughVekuaRegularForce γ E p m θ := by
    rw [← ContinuousLinearMap.mul_apply, transport_mul_adjoint hK hW hc, ContinuousLinearMap.one_apply]
  change HasDerivAt (roughVekuaRegularCorrection γ E W p m α) _ θ at hd
  refine hd.congr_deriv ?_
  simp only [roughVekuaRegularCorrection, ContinuousLinearMap.mul_apply, Pi.add_apply, Pi.smul_apply,
    map_zero, add_zero, zero_add, map_smul, hcancel]

include hW in
theorem roughVekuaRegularCorrection_zero (p : BoundaryL2) (m α : ℂ) :
    roughVekuaRegularCorrection γ E W p m α 0 = α • basisVec 0 := by
  simp [roughVekuaRegularCorrection, transport_zero_eq hW]

include hK hγ hW in
theorem roughVekuaRegularCorrection_exists_periodic_of_projObsDual_eq_zero
    (y : L2Z) (hy : projObsDual W y = 0) :
    ∃ α : ℂ,
      roughVekuaRegularCorrection γ E W (roughNormalizedPrimitive y) (roughNormalizedMean y) α 0 = α • basisVec 0 ∧
      roughVekuaRegularCorrection γ E W (roughNormalizedPrimitive y) (roughNormalizedMean y) α (2 * Real.pi) = α • basisVec 0 := by
  let Q := cutProj (cutC (W (2 * Real.pi)) (basisVec 0))
  let kern : ℝ → Ell2 := fun θ => ContinuousLinearMap.adjoint (W θ) (transportCoeff γ E θ (basisVec 0))
  have hkern : ContinuousOn kern (Icc 0 (2 * Real.pi)) :=
    (ContinuousLinearMap.adjoint.continuous.comp_continuousOn hW.1).clm_apply
      ((rough_transportCoeff_continuous (E := E) hγ).continuousOn.clm_apply continuousOn_const)
  let core : Ell2 := ∫ θ in (0 : ℝ)..(2 * Real.pi),
    ContinuousLinearMap.adjoint (W θ) (roughVekuaRegularForce γ E (roughNormalizedPrimitive y) (roughNormalizedMean y) θ)
  have hproj : Q core = (Real.sqrt (2 * Real.pi) : ℂ) • projObsDual W y := by
    have hp_int : IntervalIntegrable (fun θ => roughNormalizedPrimitive y θ • kern θ) volume 0 (2 * Real.pi) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mpr ((rough_vec_prod_memLp hkern _).integrable (by norm_num))
    have h0_int : IntervalIntegrable (fun θ => ContinuousLinearMap.adjoint (W θ) (basisVec 0)) volume 0 (2 * Real.pi) :=
      (continuousOn_adjoint_apply hW.1 (basisVec 0)).intervalIntegrable_of_Icc Real.two_pi_pos.le
    have h0_smul : IntervalIntegrable (fun θ => roughNormalizedMean y • ContinuousLinearMap.adjoint (W θ) (basisVec 0)) volume 0 (2 * Real.pi) :=
      ((continuousOn_adjoint_apply hW.1 (basisVec 0)).const_smul (roughNormalizedMean y)).intervalIntegrable_of_Icc Real.two_pi_pos.le
    have hcore_split : core = (∫ θ in (0 : ℝ)..(2 * Real.pi), roughNormalizedPrimitive y θ • kern θ) +
        roughNormalizedMean y • (∫ θ in (0 : ℝ)..(2 * Real.pi), ContinuousLinearMap.adjoint (W θ) (basisVec 0)) := by
      rw [← intervalIntegral.integral_smul, ← intervalIntegral.integral_add hp_int h0_smul]
      exact intervalIntegral.integral_congr fun θ _ => by simp only [roughVekuaRegularForce, map_add, map_smul, kern]
    apply ext_inner_left ℂ; intro v
    rw [← inner_cutProj_left, hcore_split, inner_add_right]
    let dv : ℝ → ℂ := fun θ => -⟪kern θ, Q v⟫_ℂ
    have hdv_mem : MemLp dv 2 μB := rough_continuousOn_memLp_two ((hkern.inner continuousOn_const).neg)
    have hdv_has : ∀ θ ∈ Ioo 0 (2 * Real.pi), HasDerivAt (fun t => ⟪projObsRow W t, v⟫_ℂ) (dv θ) θ := fun θ hθ => by
      have hdW := (hasDerivWithinAt_transport hγ.continuous_deriv_one.continuousOn hW (Ioo_subset_Icc_self hθ)).hasDerivAt (Icc_mem_nhds hθ.1 hθ.2)
      have hdA : HasDerivAt (fun t => ContinuousLinearMap.adjoint (W t)) (-(ContinuousLinearMap.adjoint (W θ) * transportCoeff γ E θ)) θ := by
        have hstar := hdW.star; rw [star_mul, transportCoeff_star] at hstar
        simp_rw [ContinuousLinearMap.star_eq_adjoint] at hstar
        simpa only [mul_neg] using hstar
      have hrow : HasDerivAt (fun t => ContinuousLinearMap.adjoint (W t) (basisVec 0)) (-kern θ) θ := by
        simpa only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.mul_apply, map_zero, add_zero] using
          hasDerivAt_clm_apply_real hdA (hasDerivAt_const θ (basisVec 0))
      convert ((Q.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt θ hrow).inner ℂ (hasDerivAt_const θ v) using 1 <;>
        simp [projObsRow, dv, Q, Function.comp_def, ContinuousLinearMap.coe_restrictScalars, map_neg,
          inner_zero_right, inner_neg_left, inner_cutProj_left, inner_conj_symm]
    have hobs_ac : AbsolutelyContinuousOnInterval (fun t => ⟪projObsRow W t, v⟫_ℂ) 0 (2 * Real.pi) := by
      let M : NNReal := ⟨Real.sqrt E * shiftConst * K * ‖v‖, mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) shiftConst_nonneg) K.coe_nonneg) (norm_nonneg _)⟩
      have hl : LipschitzOnWith M (fun t => ⟪projObsRow W t, v⟫_ℂ) (Icc 0 (2 * Real.pi)) :=
        LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
          rw [dist_eq_norm, ← inner_sub_left]
          calc _ ≤ ‖projObsRow W x - projObsRow W y‖ * ‖v‖ := norm_inner_le_norm _ _
            _ ≤ (Real.sqrt E * shiftConst * K * |x - y|) * ‖v‖ := mul_le_mul_of_nonneg_right (norm_projObsRow_sub_le hK hW hx hy) (norm_nonneg _)
            _ = M * dist x y := by rw [Real.dist_eq]; change _ = (Real.sqrt E * shiftConst * K * ‖v‖) * |x - y|; ring
      exact LipschitzOnWith.absolutelyContinuousOnInterval (by simpa only [uIcc_of_le Real.two_pi_pos.le] using hl)
    have hsob1 : IsSobolevSeq 1 (boundaryFourier (projectedObservationBoundary hK hW v) : ℤ → ℂ) := by
      have hr := isSobolevSeq_one_fourierCoeffOn_of_ac_ae_hasDerivAt hobs_ac hdv_mem
        (Eventually.of_forall hdv_has) (by rw [projObsRow_endpoint hW])
      rw [show (boundaryFourier (projectedObservationBoundary hK hW v) : ℤ → ℂ) =
          (Real.sqrt (2 * Real.pi) : ℂ) • fourierCoeffOn Real.two_pi_pos (fun θ => ⟪projObsRow W θ, v⟫_ℂ) from
          funext fun n => by rw [boundaryFourier_apply, fourierCoeffOn_congr_ae Real.two_pi_pos (projectedObservationBoundary_coe hK hW v)]; rfl]
      exact isSobolevSeq_smul _ hr
    have hfd : roughFourierTestDerivative (boundaryFourier (projectedObservationBoundary hK hW v)) hsob1 =
        boundaryFourier (hdv_mem.toLp dv) := lp.ext <| funext fun n => by
      rw [roughFourierTestDerivative_apply, boundaryFourier_apply, boundaryFourier_apply,
        fourierCoeffOn_congr_ae Real.two_pi_pos hdv_mem.coeFn_toLp,
        fourierCoeffOn_of_ac_ae_hasDerivAt hobs_ac hdv_mem (Eventually.of_forall hdv_has) (by rw [projObsRow_endpoint hW]),
        fourierCoeffOn_congr_ae Real.two_pi_pos (projectedObservationBoundary_coe hK hW v)]; ring
    have hpair1 : ⟪Q v, ∫ θ in (0 : ℝ)..(2 * Real.pi), roughNormalizedPrimitive y θ • kern θ⟫_ℂ =
        -⟪roughFourierTestDerivative (boundaryFourier (projectedObservationBoundary hK hW v)) hsob1,
          boundaryFourier (roughNormalizedPrimitive y)⟫_ℂ := by
      rw [hfd, boundaryFourier.inner_map_map, L2.inner_def]
      have hcomp := (innerSL ℂ (Q v)).intervalIntegral_comp_comm hp_int
      simp only [innerSL_apply_apply] at hcomp
      rw [← hcomp, intervalIntegral.integral_of_le Real.two_pi_pos.le, ← integral_neg]
      apply integral_congr_ae
      filter_upwards [hdv_mem.coeFn_toLp] with θ hθ
      simp only [innerSL_apply_apply, inner_smul_right, RCLike.inner_apply', hθ, dv, map_neg, inner_conj_symm]; ring
    have hpair2 : ⟪Q v, roughNormalizedMean y • (∫ θ in (0 : ℝ)..(2 * Real.pi), ContinuousLinearMap.adjoint (W θ) (basisVec 0))⟫_ℂ =
        ⟪sobVec (1 / 2 : ℝ) (boundaryFourier (projectedObservationBoundary hK hW v) : ℤ → ℂ)
          ((sobNormSq_mono (by norm_num : (1 / 2 : ℝ) ≤ 1) hsob1).1), zeroModeProjection y⟫_ℂ := by
      rw [inner_smul_right]
      have hcomp := (innerSL ℂ (Q v)).intervalIntegral_comp_comm h0_int
      simp only [innerSL_apply_apply] at hcomp; rw [← hcomp]; simp only [innerSL_apply_apply]
      have hinner (θ : ℝ) : ⟪Q v, ContinuousLinearMap.adjoint (W θ) (basisVec 0)⟫_ℂ = conj (⟪projObsRow W θ, v⟫_ℂ) :=
        (inner_cutProj_left _ v _).trans (inner_conj_symm v _).symm
      simp_rw [hinner]; rw [intervalIntegral_conj, zeroModeProjection_eq_single, lp.inner_single_right, RCLike.inner_apply', sobVec_apply]
      simp only [sobWeight, Int.cast_zero, abs_zero, add_zero, Real.one_rpow, Complex.ofReal_one, one_mul]
      rw [boundaryFourier_apply, fourierCoeffOn_congr_ae Real.two_pi_pos (projectedObservationBoundary_coe hK hW v), fourierCoeffOn_eq_integral]
      simp only [neg_zero, fourier_zero, one_smul, sub_zero, Complex.real_smul, map_mul, Complex.conj_ofReal]
      have hrm : roughNormalizedMean y = y 0 / (Real.sqrt (2 * Real.pi) : ℂ) := by
        have h : ⟪stdBasisZ 0, y⟫_ℂ = y 0 := by rw [stdBasisZ_apply, lp.inner_single_left]; simp
        simp only [roughNormalizedMean, ContinuousLinearMap.smul_apply, innerSL_apply_apply, h, smul_eq_mul]; ring
      rw [hrm]
      have hs : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr Real.two_pi_pos).ne'
      have hsq : (Real.sqrt (2 * Real.pi) : ℂ) ^ 2 = ((2 * Real.pi : ℝ) : ℂ) := by exact_mod_cast Real.sq_sqrt Real.two_pi_pos.le
      field_simp [hs]; rw [hsq]; push_cast; field_simp [Real.pi_ne_zero]
    have hwf : sobVec (1 / 2 : ℝ) (boundaryFourier (projectedObservationBoundary hK hW v) : ℤ → ℂ)
        ((sobNormSq_mono (by norm_num : (1 / 2 : ℝ) ≤ 1) hsob1).1) =
        (Real.sqrt (2 * Real.pi) : ℂ) • rowAnalysis (normProjObsRow W) (summable_normProjObsRow hK hW) v :=
      lp.ext <| funext fun n => by
        simp only [sobVec_apply, boundaryFourier_projectedObservation hK hW, lp.coeFn_smul, Pi.smul_apply,
          smul_eq_mul, rowAnalysis_apply, normProjObsRow, inner_smul_left, Complex.conj_ofReal]
        rw [← Real.sqrt_eq_rpow]
        change (Real.sqrt (sobWeight n) : ℂ) * ((Real.sqrt (2 * Real.pi) : ℂ) * ⟪projObsCoeffVec W n, v⟫_ℂ) =
          (Real.sqrt (2 * Real.pi) : ℂ) * ((Real.sqrt (sobWeight n) : ℂ) * ⟪projObsCoeffVec W n, v⟫_ℂ); ring
    rw [hpair1, hpair2, roughNormalizedPrimitive_weak_pairing, neg_neg, ← inner_add_right, sub_add_cancel,
      hwf, inner_smul_left, Complex.conj_ofReal, inner_smul_right, projObsDual_eq hK hW]
    exact congrArg _ (ContinuousLinearMap.adjoint_inner_right (rowAnalysis (normProjObsRow W) (summable_normProjObsRow hK hW)) v y).symm
  rw [hy, smul_zero] at hproj
  let β : ℂ := ((‖cutC (W (2 * Real.pi)) (basisVec 0)‖ ^ 2 : ℝ) : ℂ)⁻¹ * ⟪cutC (W (2 * Real.pi)) (basisVec 0), core⟫_ℂ
  have hcore : core = β • cutC (W (2 * Real.pi)) (basisVec 0) := by
    simp only [Q, cutProj, ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply,
      ContinuousLinearMap.smul_apply, InnerProductSpace.rankOne_apply, smul_smul] at hproj
    exact sub_eq_zero.mp hproj
  refine ⟨-(Complex.I / (Real.sqrt 2 : ℂ)) * β, roughVekuaRegularCorrection_zero hW _ _ _, ?_⟩
  change W (2 * Real.pi) ((-(Complex.I / (Real.sqrt 2 : ℂ)) * β) • basisVec 0 + (-(Complex.I / (Real.sqrt 2 : ℂ))) • core) = _
  rw [hcore, smul_smul, ← smul_add, show basisVec 0 + cutC (W (2 * Real.pi)) (basisVec 0) =
      ContinuousLinearMap.adjoint (W (2 * Real.pi)) (basisVec 0) by simp only [cutC]; abel,
    map_smul, ← ContinuousLinearMap.mul_apply, transport_mul_adjoint hK hW ⟨Real.two_pi_pos.le, le_rfl⟩, ContinuousLinearMap.one_apply]

theorem roughVekuaDrivenVector_positive_coord (p : BoundaryL2) (m α : ℂ) (n : ℕ) (θ : ℝ) :
    (roughVekuaDrivenVector γ E W p m α θ : ℕ → ℂ) (n + 1) =
      (roughVekuaRegularCorrection γ E W p m α θ : ℕ → ℂ) (n + 1) := by
  simp only [roughVekuaDrivenVector, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply,
    basisVec_coord, Nat.succ_ne_zero, if_false, smul_eq_mul, mul_zero, zero_add]

theorem roughVekuaRegularCorrection_derivative_eq_transportCoeff (p : BoundaryL2) (m α : ℂ) (θ : ℝ) :
    transportCoeff γ E θ (roughVekuaRegularCorrection γ E W p m α θ) +
      (-(Complex.I / (Real.sqrt 2 : ℂ))) • roughVekuaRegularForce γ E p m θ =
    transportCoeff γ E θ (roughVekuaDrivenVector γ E W p m α θ) + (-(Complex.I / (Real.sqrt 2 : ℂ)) * m) • basisVec 0 := by
  simp only [roughVekuaRegularForce, roughVekuaDrivenVector, map_add, map_smul, smul_add, smul_smul, smul_eq_mul]; abel

include hK hγ hW in
theorem roughVekuaDrivenScaledRow_succ_ae_hasDerivAt (p : BoundaryL2) (m α : ℂ) (n : ℕ) :
    ∀ᵐ θ, θ ∈ Ioo 0 (2 * Real.pi) →
      HasDerivAt (physicalDrivenScaledRow E (roughVekuaDrivenVector γ E W p m α) (n + 1))
        (deriv γ θ * physicalDrivenScaledRow E (roughVekuaDrivenVector γ E W p m α) (n + 2) θ +
          physicalDrivenQ E ^ 2 * conj (deriv γ θ) * physicalDrivenScaledRow E (roughVekuaDrivenVector γ E W p m α) n θ) θ := by
  filter_upwards [roughVekuaRegularCorrection_ae_hasDerivAt hK hγ hW p m α] with θ hθ hmem
  have hd := (((innerSL ℂ (basisVec (n + 1))).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt θ (hθ hmem)).const_mul (physicalDrivenQ E ^ (n + 1))
  simp only [ContinuousLinearMap.coe_restrictScalars', innerSL_apply_apply] at hd
  rw [roughVekuaRegularCorrection_derivative_eq_transportCoeff] at hd
  convert hd using 1
  · funext t
    simp only [Function.comp_apply, physicalDrivenScaledRow, physicalDrivenRow, Nat.succ_ne_zero, if_false, roughVekuaDrivenVector_positive_coord]
    change _ = _ * ⟪basisVec (n + 1), roughVekuaRegularCorrection γ E W p m α t⟫_ℂ; rw [inner_basisVec]
  · simp only [inner_basisVec, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      basisVec_coord, Nat.succ_ne_zero, if_false, mul_zero, add_zero]
    rw [transportCoeff_apply_coord, shiftN_apply_succ]
    cases n <;> simp [physicalDrivenScaledRow, physicalDrivenRow, physicalDrivenQ, shiftWeight, Nat.add_assoc] <;> ring

include hW in
theorem roughVekuaDrivenRow_succ_zero (p : BoundaryL2) (m α : ℂ) (n : ℕ) :
    physicalDrivenRow (roughVekuaDrivenVector γ E W p m α) (n + 1) 0 = 0 := by
  simp only [physicalDrivenRow, Nat.succ_ne_zero, if_false, roughVekuaDrivenVector_positive_coord,
    roughVekuaRegularCorrection_zero hW, lp.coeFn_smul, Pi.smul_apply, basisVec_coord, smul_eq_mul, mul_zero]

theorem roughVekuaDrivenRow_succ_endpoint (p : BoundaryL2) (m α : ℂ)
    (hα : roughVekuaRegularCorrection γ E W p m α (2 * Real.pi) = α • basisVec 0) (n : ℕ) :
    physicalDrivenRow (roughVekuaDrivenVector γ E W p m α) (n + 1) (2 * Real.pi) = 0 := by
  simp only [physicalDrivenRow, Nat.succ_ne_zero, if_false, roughVekuaDrivenVector_positive_coord,
    hα, lp.coeFn_smul, Pi.smul_apply, basisVec_coord, smul_eq_mul, mul_zero]

end GenuineTransport

end PolyaNeumann

end
