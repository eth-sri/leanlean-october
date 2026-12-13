module

public import RequestProject.NormalizedPeriodicBoundary
public import RequestProject.LocalConformalRegularObservation
public import RequestProject.LocalConformalVekuaForward
public import RequestProject.LocalConformalVekuaConormalBridge

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
namespace PolyaNeumann

open Set MeasureTheory Filter Metric Real
open scoped Topology InnerProductSpace ComplexConjugate

local instance periodicNullTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local notation "μB" => volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))

private theorem periodic_null_continuous_row_intervalIntegrable
    {a : ℝ → ℂ} (ha : ContinuousOn a (Icc 0 (2 * Real.pi))) (g : BoundaryL2)
    {s t : ℝ} (hs : s ∈ Icc 0 (2 * Real.pi)) (ht : t ∈ Icc 0 (2 * Real.pi)) :
    IntervalIntegrable (fun x => a x * g x) volume s t := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn ha
  have hi : Integrable (fun x => a x * g x) μB :=
    ((Lp.memLp g).integrable (by norm_num : (1 : ENNReal) ≤ 2)).bdd_mul (c := B)
      ((ha.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => hB x (Ioc_subset_Icc_self hx))
  exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mpr hi).mono_set'
    (uIoc_subset_uIoc_of_uIcc_subset_uIcc (by rw [uIcc_of_le Real.two_pi_pos.le]; exact uIcc_subset_Icc hs ht))

private theorem regularCorrectedBoundaryOperator_eq_integral_L2
    {γ : ℝ → ℂ} {L : NNReal} {E : ℝ} {W : ℝ → Ell2 →L[ℂ] Ell2}
    (hγLip : LipschitzWith L γ) (hW : IsTransport γ E W)
    (hc : cutC (W (2 * Real.pi)) (basisVec 0) ≠ 0) (g : BoundaryL2) :
    regularCorrectedBoundaryOperator hγLip hW hc g =
      (memLp_regularCorrectedAction hγLip hW ((Lp.memLp g).integrable (by norm_num : (1 : ENNReal) ≤ 2))).toLp _ := by
  apply boundaryFourier.injective; apply lp.ext; funext n
  have hact : boundaryFourier (regularCorrectedBoundaryOperator hγLip hW hc g) n =
      (Real.sqrt (2 * Real.pi) : ℂ) * fourierCoeffOn Real.two_pi_pos
        (fun θ => ∫ s in (0 : ℝ)..(2 * Real.pi), correctedKernel W θ s * g s) n := by
    change (fourierBasis (T := 2 * Real.pi)).repr
      (boundaryCircleUnitary (boundaryCircleUnitary.symm (correctedKernelL2Op hγLip hW hc (boundaryCircleUnitary g)))) n = _
    rw [LinearIsometryEquiv.apply_symm_apply]
    change (fourierBasis (T := 2 * Real.pi)).repr (correctedKernelL2Op hγLip hW hc ((Real.sqrt (2 * Real.pi) : ℂ) • boundaryCircleLift g)) n = _
    rw [map_smul, map_smul]
    change (Real.sqrt (2 * Real.pi) : ℂ) * (fourierBasis (T := 2 * Real.pi)).repr (correctedKernelL2Op hγLip hW hc (boundaryCircleLift g)) n = _
    congr 1; rw [fourierBasis_repr]
    change fourierCoeff ((memLp_kernelL2Action (measurable_ckPer hW) (norm_ckPer_le hγLip hW)
      (fun θ θ' s _ => ckPer_lip hγLip hW hc θ θ' s) (boundaryCircleLift g)).toLp _) n = _
    rw [fourierCoeff_congr_ae (MemLp.coeFn_toLp _), fourierCoeff_liftIco_two_pi]
    refine congrFun (fourierCoeffOn_congr_ae Real.two_pi_pos ?_) n
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    rw [kernelL2Action_eq_haar_integral]
    have he : (fun x : AddCircle (2 * Real.pi) => ckPer W θ (circRep x) * boundaryCircleLift g x) =ᵐ[AddCircle.haarAddCircle]
        AddCircle.liftIco (2 * Real.pi) 0 (fun s => ckPer W θ s * g s) := by
      filter_upwards [boundaryCircleLift_coe g, boundary_liftIoc_eq_liftIco_ae (g : ℝ → ℂ)] with x hx hrep
      rw [hx, hrep, liftIco_eq_comp, liftIco_eq_comp]
    rw [integral_congr_ae he, two_pi_mul_integral_liftIco]
    exact intervalIntegral.integral_congr fun s hs => by
      rw [uIcc_of_le Real.two_pi_pos.le] at hs; change ckPer W θ s * g s = _
      rw [ckPer_eq hγLip hW hc (Ioc_subset_Icc_self hθ) hs]
  rw [hact, boundaryFourier_apply]
  exact congrArg _ (congrFun (fourierCoeffOn_congr_ae Real.two_pi_pos (MemLp.coeFn_toLp _)) n).symm

private theorem periodicP_eq_kernel_integrals_boundaryL2
    {γ : ℝ → ℂ} {L : NNReal} {E : ℝ} {W : ℝ → Ell2 →L[ℂ] Ell2}
    (hγLip : LipschitzWith L γ) (hW : IsTransport γ E W)
    (t : ℝ → ℂ) (g : BoundaryL2) {θ : ℝ} (hθ : θ ∈ Icc 0 (2 * Real.pi)) :
    periodicP W t (g : ℝ → ℂ) θ = 2 * t θ + (∫ s in (0 : ℝ)..(2 * Real.pi), sawtoothKernel θ s * g s) +
      (∫ s in (0 : ℝ)..(2 * Real.pi), correctedKernel W θ s * g s) := by
  have h0 : (0 : ℝ) ∈ Icc 0 (2 * Real.pi) := ⟨le_rfl, Real.two_pi_pos.le⟩
  have hT : (2 * Real.pi) ∈ Icc 0 (2 * Real.pi) := ⟨Real.two_pi_pos.le, le_rfl⟩
  have hwc : ContinuousOn (fun s => volterraKernel W θ s) (Icc 0 (2 * Real.pi)) :=
    ((innerSL ℂ (basisVec 0)).comp (W θ)).continuous.comp_continuousOn (continuousOn_adjoint_apply hW.1 (basisVec 0))
  have hwi : ∀ {s t : ℝ}, s ∈ Icc 0 (2 * Real.pi) → t ∈ Icc 0 (2 * Real.pi) →
      IntervalIntegrable (fun x => volterraKernel W θ x * g x) volume s t :=
    fun hs ht => periodic_null_continuous_row_intervalIntegrable hwc g hs ht
  have hk (s : ℝ) : conj (volterraKernel W s θ) = volterraKernel W θ s := by
    simp only [volterraKernel]; rw [inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_left]
  have hv : Complex.I * (volterraOp W (g : ℝ → ℂ) θ - volterraOpAdj W (g : ℝ → ℂ) θ) =
      ∫ s in (0 : ℝ)..(2 * Real.pi), Complex.I * ((Real.sign (θ - s) : ℂ) * (volterraKernel W θ s * g s)) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral_sign_mul_of_integrable hθ (hwi h0 hθ) (hwi hθ hT)]
    simp only [volterraOp, volterraOpAdj, hk]
  have hbi : IntervalIntegrable (fun s => g s • ContinuousLinearMap.adjoint (W s) (basisVec 0)) volume 0 (2 * Real.pi) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mpr (integrable_boundary_observation_load hγLip hW g)
  let A : Ell2 →L[ℂ] ℂ := (innerSL ℂ (basisVec 0)).comp ((W θ).comp (cutBE W))
  have hobs := A.intervalIntegral_comp_comm hbi
  simp only [A, ContinuousLinearMap.comp_apply, innerSL_apply_apply, map_smul, smul_eq_mul] at hobs
  have ho : observation W (cutBE W (observationAdj W (g : ℝ → ℂ))) θ =
      ∫ s in (0 : ℝ)..(2 * Real.pi), ⟪basisVec 0, W θ (cutBE W (ContinuousLinearMap.adjoint (W s) (basisVec 0)))⟫_ℂ * g s := by
    rw [observation, observationAdj, ← hobs]; exact intervalIntegral.integral_congr fun s _ => by ring
  have hs := (intervalIntegrable_sign_mul_of_integrable hθ (hwi h0 hθ) (hwi hθ hT)).const_mul Complex.I
  have hoc : ContinuousOn (fun s => ⟪basisVec 0, W θ (cutBE W (ContinuousLinearMap.adjoint (W s) (basisVec 0)))⟫_ℂ) (Icc 0 (2 * Real.pi)) :=
    ((innerSL ℂ (basisVec 0)).comp ((W θ).comp (cutBE W))).continuous.comp_continuousOn (continuousOn_adjoint_apply hW.1 (basisVec 0))
  have hoi := periodic_null_continuous_row_intervalIntegrable hoc g h0 hT
  have hgi : ∀ {s t : ℝ}, s ∈ Icc 0 (2 * Real.pi) → t ∈ Icc 0 (2 * Real.pi) → IntervalIntegrable (fun x => (1 : ℂ) * g x) volume s t :=
    fun hs ht => periodic_null_continuous_row_intervalIntegrable continuousOn_const g hs ht
  have hsaw : IntervalIntegrable (fun s => sawtoothKernel θ s * g s) volume 0 (2 * Real.pi) :=
    (((intervalIntegrable_sign_mul_of_integrable hθ (by simpa only [one_mul] using hgi h0 hθ)
      (by simpa only [one_mul] using hgi hθ hT)).const_mul Complex.I).sub
        ((periodic_null_continuous_row_intervalIntegrable (a := fun s => (((θ - s) / Real.pi : ℝ) : ℂ)) (by fun_prop) g h0 hT).const_mul Complex.I)).congr
      fun s _ => by simp only [sawtoothKernel]; push_cast; ring
  have hcorr : IntervalIntegrable (fun s => correctedKernel W θ s * g s) volume 0 (2 * Real.pi) :=
    ((hs.add hoi).sub hsaw).congr fun s _ => by
      have he := sawtoothKernel_add_correctedKernel (W := W) θ s
      calc _ = (Complex.I * (Real.sign (θ - s) : ℂ) * volterraKernel W θ s +
            ⟪basisVec 0, W θ (cutBE W (ContinuousLinearMap.adjoint (W s) (basisVec 0)))⟫_ℂ) * g s - sawtoothKernel θ s * g s := by ring
        _ = _ := by rw [← he]; ring
  rw [periodicP_eq_doubleTrace_add_correctedVolterraAction, correctedVolterraAction, hv, ho,
    ← intervalIntegral.integral_add hs hoi, add_assoc, ← intervalIntegral.integral_add hsaw hcorr]
  congr 1; refine intervalIntegral.integral_congr fun s _ => ?_
  have he := sawtoothKernel_add_correctedKernel (W := W) θ s
  calc _ = (Complex.I * (Real.sign (θ - s) : ℂ) * volterraKernel W θ s +
        ⟪basisVec 0, W θ (cutBE W (ContinuousLinearMap.adjoint (W s) (basisVec 0)))⟫_ℂ) * g s := by ring
    _ = _ := by rw [← he]; ring

theorem localConformal_correctedRemainderMatrix_summable
    {R : ℝ} (hR : 1 < R) (F : ℂ → ℂ) (hFs : ContDiffOn ℝ (⊤ : ℕ∞) F (ball (0 : ℂ) R))
    {L : NNReal} (hΓLip : LipschitzWith L (physicalCircleTrace F)) {E : ℝ}
    {W : ℝ → Ell2 →L[ℂ] Ell2} (hW : IsTransport (physicalCircleTrace F) E W)
    (hc : cutC (W (2 * Real.pi)) (basisVec 0) ≠ 0) :
    Summable fun p => ‖correctedRemainderMatrix W 0 0 p‖ ^ 2 := by
  have hΓ2 : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) (physicalCircleTrace F) :=
    (contDiff_physicalCircleTrace_four_of_neighborhood hR F (hFs.of_le (WithTop.coe_le_coe.mpr le_top))).of_le (by norm_num)
  obtain ⟨B, hB⟩ := hΓ2.deriv'.contDiffOn.exists_lipschitzOnWith (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
    (convex_Icc 0 (2 * Real.pi)) isCompact_Icc
  exact summable_correctedRemainderMatrix hΓLip
    (fun x hx y hy => by simpa only [dist_eq_norm, Real.norm_eq_abs] using hB.dist_le_mul x hx y hy)
    hW hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem localConformalPeriodicBoundaryNull_comp_subtype
    (D : ConformalChart) {γ : ℝ → ℂ} (hγ : IsBoundaryParam D.Ω γ) {τ : ℝ → ℝ} {c : ℝ}
    (hτ : IsC1TraceReparam τ c) (hcoord : ∀ θ, D.F (circleMap 0 1 θ) = γ (τ θ))
    (Ws : ℝ → ℝ → Ell2 →L[ℂ] Ell2) {E : ℝ} (hE : 0 ≤ E)
    (hnr : ∀ j, neumannEigenvalue D.Ω j ≠ ENNReal.ofReal E)
    {L : NNReal} (hΓLip : LipschitzWith L (physicalCircleTrace D.F)) (hW : IsTransport (physicalCircleTrace D.F) E (Ws E))
    (hc : cutC (Ws E (2 * Real.pi)) (basisVec 0) ≠ 0) :
    (normalizedPeriodicBoundaryFamily (localConformalDiskHalfTrace D.hR D.F D.hFs D.hL) Ws E).comp
      ((normalizedConormal (localConformalVelocityCircle_isWL1_half D.hR D.F D.hFs)
        (localConformalHardyPrimitiveMultiplier_isWL1 D.hR D.F D.hFs)
        (localConformalCenteredCircle_isWL1_half D.hR D.F D.hFs) (E : ℂ)).comp
          nonpositiveFourierSubspace.subtypeL) = 0 := by
  let QF := localConformalDiskHalfTrace D.hR D.F D.hFs D.hL
  let TF := localConformalDiskH1Trace D.hR D.F D.hFs D.hL
  let NF := normalizedConormal (localConformalVelocityCircle_isWL1_half D.hR D.F D.hFs)
    (localConformalHardyPrimitiveMultiplier_isWL1 D.hR D.F D.hFs)
    (localConformalCenteredCircle_isWL1_half D.hR D.F D.hFs)
  have hnull_half : ∀ (b : L2Z), IsNonpositiveFourierSupport b → IsSobolevSeq (1 / 2 : ℝ) (b : ℤ → ℂ) →
      normalizedPeriodicBoundaryFamily QF Ws E (NF (E : ℂ) b) = 0 := fun b hbn hbhalf => by
    let g := localConformalVekuaForwardLoad D (E : ℂ) b hbhalf
    have hload : sobolevSmoothing (1 / 2) (by norm_num) (boundaryFourier g) = NF (E : ℂ) b :=
      localConformalVekuaForwardLoad_normalized D (E : ℂ) b hbhalf
    have hbase := localConformal_correctedRemainderMatrix_summable D.hR D.F D.hFs hΓLip hW hc
    have hreg_eq : TF (h1RegularResolvent D.Ω E E (ContinuousLinearMap.adjoint QF (NF (E : ℂ) b))) =
        TF (localConformalVekuaH1 D (D.F 1) (E : ℂ) b) := by
      apply boundaryFourier.injective
      rw [← localConformal_halfSmoothing_halfTrace D.hR D.F D.hFs D.hL,
        ← localConformal_halfSmoothing_halfTrace D.hR D.F D.hFs D.hL]
      change sobolevSmoothing (1 / 2) (by norm_num) (normalizedNeumannRegular QF E E (NF (E : ℂ) b)) = _
      rw [← normalizedNeumannBoundary_eq_regular_at_nonresonant_reference QF D.hb D.hL hE (h1HelmholtzForm_isUnit D.hb D.hL hE hnr)]
      change sobolevSmoothing (1 / 2) (by norm_num) (QF (normalizedNeumannPoisson QF E (NF (E : ℂ) b))) = _
      have hu := (isNormalizedNeumannSolution_iff QF E (NF (E : ℂ) b) _).mp
        (localConformalVekuaH1_normalizedConormal_weak_form D hγ hτ hcoord (E : ℂ) b hbn)
      have hp := (isNormalizedNeumannSolution_iff QF E (NF (E : ℂ) b) _).mp
        (normalizedNeumannPoisson_isSolution QF (h1HelmholtzForm_isUnit D.hb D.hL hE hnr) _)
      rw [h1HelmholtzForm_injective D.hb D.hL hE hnr (hu.trans hp.symm)]
    have hz : localConformalRegularPeriodicOperator D.hR D.F D.hFs D.hL E E hΓLip hW hc g = 0 := by
      let t : BoundaryL2 := TF (h1RegularResolvent D.Ω E E (ContinuousLinearMap.adjoint QF (sobolevSmoothing (1 / 2) (by norm_num) (boundaryFourier g))))
      have hfI := (Lp.memLp g).integrable (by norm_num : (1 : ENNReal) ≤ 2)
      let k : BoundaryL2 := (memLp_regularCorrectedAction hΓLip hW hfI).toLp _
      have hop : localConformalRegularPeriodicOperator D.hR D.F D.hFs D.hL E E hΓLip hW hc g = (2 : ℂ) • t + sawtoothBoundaryAction g + k := by
        change (2 : ℂ) • t + sawtoothBoundaryOperator g + regularCorrectedBoundaryOperator hΓLip hW hc g = _
        rw [sawtoothBoundaryOperator_eq_action, regularCorrectedBoundaryOperator_eq_integral_L2 hΓLip hW hc g]
      have ht_eq : t = TF (localConformalVekuaH1 D (D.F 1) (E : ℂ) b) := by dsimp only [t]; rw [hload, hreg_eq]
      apply Lp.ext; rw [hop]
      filter_upwards [Lp.coeFn_add ((2 : ℂ) • t + sawtoothBoundaryAction g) k,
        Lp.coeFn_add ((2 : ℂ) • t) (sawtoothBoundaryAction g), Lp.coeFn_smul (2 : ℂ) t,
        MemLp.coeFn_toLp (memLp_sawtoothAction hfI), MemLp.coeFn_toLp (memLp_regularCorrectedAction hΓLip hW hfI),
        ht_eq ▸ localConformalVekua_coordinate_trace_reconstruction_ae D (E : ℂ) b hbn (isSobolevSeq_one_fromL2_half_of_half_regular b hbhalf),
        Lp.coeFn_zero ℂ 2 μB, ae_restrict_mem measurableSet_Ioc] with θ ha hb' hc' hs hk ht hzero hθ
      rw [hzero, ha, Pi.add_apply, hb', Pi.add_apply, hc', Pi.smul_apply, smul_eq_mul]
      dsimp only [sawtoothBoundaryAction, k]; rw [hs, hk, ← periodicP_eq_kernel_integrals_boundaryL2 hΓLip hW (t : ℝ → ℂ) g (Ioc_subset_Icc_self hθ)]
      simpa only [periodicP, periodicA, ht, g, localConformalVekuaTraceRow, pow_zero, ContinuousLinearMap.one_apply, Pi.zero_apply] using
        localConformalVekuaForward_periodicP_eq_zero D E hE b hbn hbhalf hΓLip hW hc (Ioc_subset_Icc_self hθ)
    have hfour := localConformalRegularPeriodicOperator_fourier D.hR D.F D.hFs D.hL E E hΓLip hW hc hbase g
    rw [hload] at hfour
    have hfamily : normalizedPeriodicBoundaryFamily QF Ws E = normalizedPeriodicRegularOperator QF E E (Ws E) hbase := by
      rw [normalizedPeriodicBoundaryFamily_eq_regular_at_nonresonant_reference QF D.hb D.hL Ws hE
        (h1HelmholtzForm_isUnit D.hb D.hL hE hnr), normalizedPeriodicRegularFamily_eq QF E E Ws hbase]
    have hsm : sobolevSmoothing (1 / 2 : ℝ) (by norm_num) (normalizedPeriodicBoundaryFamily QF Ws E (NF (E : ℂ) b)) = 0 := by
      rw [hfamily, ← hfour, hz, map_zero]
    apply lp.ext; funext n
    have hn := congrArg (fun v : L2Z => v n) hsm
    simp only [sobolevSmoothing, diagOp_apply, lp.coeFn_zero, Pi.zero_apply] at hn
    exact (mul_eq_zero.mp hn).resolve_left (by exact_mod_cast (Real.rpow_pos_of_pos (sobWeight_pos n) _).ne')
  have hop : ((normalizedPeriodicBoundaryFamily QF Ws E).comp (NF (E : ℂ))).comp (1 - posProj) = 0 := by
    apply ContinuousLinearMap.ext_on ((Submodule.dense_iff_topologicalClosure_eq_top).2 stdBasisZ.dense_span)
    rintro _ ⟨n, rfl⟩
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.zero_apply]
    by_cases hn : 0 < n
    · have hzero : (1 - posProj) (stdBasisZ n) = 0 := lp.ext <| funext fun k => by
        by_cases hkn : k = n <;> simp [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply,
          posProj, diagOp_apply, stdBasisZ_apply, lp.single_apply, hn, hkn]
      rw [hzero, map_zero, map_zero]
    · have hkeep : (1 - posProj) (stdBasisZ n) = stdBasisZ n := lp.ext <| funext fun k => by
        by_cases hkn : k = n <;> simp [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply,
          posProj, diagOp_apply, stdBasisZ_apply, lp.single_apply, hn, hkn]
      rw [hkeep]
      exact hnull_half (stdBasisZ n) (fun k hk => by simp [stdBasisZ_apply, lp.single_apply, show k ≠ n by omega])
        (summable_of_ne_finset_zero (s := {n}) fun k hk => by
          simp [stdBasisZ_apply, lp.single_apply, show k ≠ n by simpa only [Finset.mem_singleton] using hk])
  apply ContinuousLinearMap.ext; intro b
  have hkeep : (1 - posProj) (b : L2Z) = b := lp.ext <| funext fun n => by
    by_cases hn : 0 < n <;> simp [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, posProj, diagOp_apply, hn, b.property n]
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.zero_apply, Submodule.subtypeL_apply, hkeep] using
    congrArg (fun T : L2Z →L[ℂ] L2Z => T (b : L2Z)) hop

end PolyaNeumann
end
