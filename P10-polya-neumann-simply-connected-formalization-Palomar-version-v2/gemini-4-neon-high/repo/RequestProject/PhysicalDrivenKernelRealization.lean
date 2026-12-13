module

public import RequestProject.PhysicalDrivenL2Reconstruction
public import RequestProject.PhysicalDrivenHardyRegularity
public import RequestProject.LocalConformalVekuaTrace
public import RequestProject.PhysicalVolterraNormalization

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace PolyaNeumann

open MeasureTheory Set Filter Metric
open scoped Topology ComplexConjugate

local instance drivenRealizationTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

private theorem driven_realization_circle_coeff (H : C(AddCircle (2 * Real.pi), ℂ)) :
    fourierCoeff H = fourierCoeffOn Real.two_pi_pos (fun θ : ℝ => H (θ : AddCircle (2 * Real.pi))) := by
  funext n
  have he : AddCircle.liftIoc (2 * Real.pi) 0 (fun θ : ℝ => H (θ : AddCircle (2 * Real.pi))) = H := by
    funext q; exact congrArg H ((AddCircle.equivIoc (2 * Real.pi) 0).symm_apply_apply q)
  simpa only [he, zero_add] using
    fourierCoeff_liftIoc_eq (T := 2 * Real.pi) (a := 0) (fun θ : ℝ => H (θ : AddCircle (2 * Real.pi))) n

def physicalDrivenKernelInput
    {γ : ℝ → ℂ} {L : NNReal} (hγLip : LipschitzWith L γ) (hγ : ContDiff ℝ 1 γ)
    {E : ℝ} {W : ℝ → Ell2 →L[ℂ] Ell2} (hW : IsTransport γ E W)
    (g : ℝ → ℂ) (hg : MemLp g 2 (volume.restrict (Ioc 0 (2 * Real.pi))))
    (hO : observationAdj W g = 0) : L2Z :=
  (Real.sqrt (2 * Real.pi) : ℂ) • sobVec (1 / 2 : ℝ)
    (fourierCoeffOn Real.two_pi_pos (physicalDrivenPeriodicGauge γ E W g 0))
    (physicalDrivenPeriodicGauge_zero_isSobolevSeq_half hγLip hγ hW g hg hO)

theorem fromL2_physicalDrivenKernelInput_isSobolevSeq_one
    {γ : ℝ → ℂ} {L : NNReal} (hγLip : LipschitzWith L γ) (hγ : ContDiff ℝ 1 γ)
    {E : ℝ} {W : ℝ → Ell2 →L[ℂ] Ell2} (hW : IsTransport γ E W)
    (g : ℝ → ℂ) (hg : MemLp g 2 (volume.restrict (Ioc 0 (2 * Real.pi))))
    (hO : observationAdj W g = 0) :
    IsSobolevSeq 1 (fromL2 (1 / 2 : ℝ) (physicalDrivenKernelInput hγLip hγ hW g hg hO)) := by
  rw [physicalDrivenKernelInput, fromL2_smul, fromL2_sobVec]
  exact isSobolevSeq_smul _ (physicalDrivenPeriodicGauge_zero_isSobolevSeq_one hγLip hγ hW g hg hO)

theorem hardyFourierTrace_physicalDrivenKernelInput
    {γ : ℝ → ℂ} {L : NNReal} (hγLip : LipschitzWith L γ) (hγ : ContDiff ℝ 1 γ)
    {E : ℝ} {W : ℝ → Ell2 →L[ℂ] Ell2} (hW : IsTransport γ E W)
    (g : ℝ → ℂ) (hg : MemLp g 2 (volume.restrict (Ioc 0 (2 * Real.pi))))
    (hO : observationAdj W g = 0) (θ : ℝ) :
    hardyFourierTrace (normalizedHardyAverage (physicalDrivenKernelInput hγLip hγ hW g hg hO)) θ =
      physicalDrivenPeriodicGauge γ E W g 0 θ := by
  let H : C(AddCircle (2 * Real.pi), ℂ) := ⟨AddCircle.liftIco (2 * Real.pi) 0
    (physicalDrivenGauge γ E (physicalDrivenVector W g) 0), by
    obtain ⟨h0, hL⟩ := physicalDrivenGauge_actual_endpoints γ E W g hO 0
    exact AddCircle.liftIco_zero_continuous (h0.trans hL.symm)
      (physicalDrivenGauge_continuousOn γ hγ.continuous E _
        (physicalDrivenVector_continuousOn_of_intervalIntegrable hW.1 g
          (intervalIntegrable_boundary_of_memLp g hg)) 0)⟩
  have hcoef : fourierCoeff H = fourierCoeffOn Real.two_pi_pos (physicalDrivenPeriodicGauge γ E W g 0) :=
    driven_realization_circle_coeff H
  have hsum : Summable (fun n => ‖fourierCoeff H n‖) := by
    rw [hcoef]
    exact (sq_tsum_norm_le (s := 0) (by norm_num) (by
      simpa only [zero_add] using physicalDrivenPeriodicGauge_zero_isSobolevSeq_one hγLip hγ hW g hg hO)).1
  have hs : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr Real.two_pi_pos).ne'
  have havg : normalizedHardyAverage (physicalDrivenKernelInput hγLip hγ hW g hg hO) = fourierCoeff H := by
    rw [hcoef]; change (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ • fromL2 (1 / 2 : ℝ) _ = _
    rw [physicalDrivenKernelInput, fromL2_smul, fromL2_sobVec, smul_smul, inv_mul_cancel₀ hs, one_smul]
  rw [havg]
  exact hardyFourierTrace_fourierCoeff H hsum θ

theorem boundaryL2_ae_hardyFourierTrace_of_H1 (v : BoundaryL2)
    (hv : IsSobolevSeq 1 (fourierCoeffOn Real.two_pi_pos (v : ℝ → ℂ))) :
    (v : ℝ → ℂ) =ᵐ[volume.restrict (Ioc 0 (2 * Real.pi))]
      hardyFourierTrace (fourierCoeffOn Real.two_pi_pos (v : ℝ → ℂ)) := by
  let c := fourierCoeffOn Real.two_pi_pos (v : ℝ → ℂ)
  have hc : Summable (fun n => ‖c n‖) := (sq_tsum_norm_le (s := 0) (by norm_num) (by simpa using hv)).1
  let H := hardyCircleReconstruction c
  let f : ℝ → ℂ := fun θ => H (θ : AddCircle (2 * Real.pi))
  have hfc : Continuous f := H.continuous.comp (AddCircle.continuous_mk' _)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hfc.continuousOn
  have hfm : MemLp f 2 (volume.restrict (Ioc 0 (2 * Real.pi))) :=
    MemLp.of_bound ((hfc.continuousOn.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc) C
      (ae_restrict_of_forall_mem measurableSet_Ioc fun θ hθ => hC θ (Ioc_subset_Icc_self hθ))
  have haw := hfm.coeFn_toLp
  have hcoef : fourierCoeffOn Real.two_pi_pos (hfm.toLp f : ℝ → ℂ) = c := by
    rw [fourierCoeffOn_congr_ae Real.two_pi_pos haw]
    change fourierCoeffOn Real.two_pi_pos (fun θ : ℝ => H (θ : AddCircle (2 * Real.pi))) = c
    rw [← driven_realization_circle_coeff, hardyCircleReconstruction_fourierCoeff hc]
  have he : v = hfm.toLp f := boundaryFourier.injective <| lp.ext <| funext fun n => by
    rw [boundaryFourier_apply, boundaryFourier_apply, hcoef]
  filter_upwards [he ▸ haw] with θ hθ
  exact hθ.trans (hardyCircleReconstruction_coe hc θ)

theorem normalizedHardyAverage_localConformalDiskHalfTrace
    {R : ℝ} (hR : 1 < R) (F : ℂ → ℂ) (hFs : ContDiffOn ℝ (⊤ : ℕ∞) F (ball (0 : ℂ) R))
    (hL : IsLipschitzDomain (F '' ball (0 : ℂ) 1)) (u : NeumannH1 (F '' ball (0 : ℂ) 1)) :
    normalizedHardyAverage (localConformalDiskHalfTrace hR F hFs hL u) =
      fourierCoeffOn Real.two_pi_pos (localConformalDiskH1Trace hR F hFs hL u) := by
  have hs : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr Real.two_pi_pos).ne'
  funext n
  change (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ * fromL2 (1 / 2 : ℝ) (localConformalDiskHalfTrace hR F hFs hL u) n = _
  rw [fromL2_half_localConformalDiskHalfTrace, boundaryFourier_apply, ← mul_assoc, inv_mul_cancel₀ hs, one_mul]

section PhysicalCoordinates

variable (D : ConformalChart)
    {L : NNReal} (hγLip : LipschitzWith L (physicalCircleTrace D.F))
    {E : ℝ} (hE : 0 < E)
    {W : ℝ → Ell2 →L[ℂ] Ell2} (hW : IsTransport (physicalCircleTrace D.F) E W)
    (g : ℝ → ℂ) (hg : MemLp g 2 (volume.restrict (Ioc 0 (2 * Real.pi))))
    (hO : observationAdj W g = 0)

local notation "hγF" => contDiff_physicalCircleTrace_of_neighborhood D.hR D.F (D.hFs.of_le (by simp))
local notation "bF" => physicalDrivenKernelInput hγLip hγF hW g hg hO

include hE in
theorem physicalDrivenKernelInput_nonpositive : IsNonpositiveFourierSupport bF := by
  have hinjc : InjOn D.F (closedBall (0 : ℂ) 1) := fun z hz w hw hzw =>
    D.e.injOn (D.hsource hz) (D.hsource hw) (by simpa only [D.he] using hzw)
  have hdnz : ∀ z ∈ closedBall (0 : ℂ) 1, fderiv ℝ D.F z 1 ≠ 0 := by
    have hc : ContinuousOn (fun z => D.C * ‖fderiv ℝ D.F z 1‖ ^ 2) (closedBall (0 : ℂ) 1) :=
      (continuousOn_const.mul ((((D.hFs.continuousOn_fderiv_of_isOpen isOpen_ball (by simp)).clm_apply
        continuousOn_const).norm).pow 2)).mono (closedBall_subset_ball D.hR)
    have hle : ∀ z ∈ ball (0 : ℂ) 1, (1 : ℝ) ≤ D.C * ‖fderiv ℝ D.F z 1‖ ^ 2 := fun z hz => by
      rw [(D.hhol.differentiableAt (isOpen_ball.mem_nhds hz)).fderiv_restrictScalars ℝ]
      change 1 ≤ D.C * ‖fderiv ℂ D.F z 1‖ ^ 2
      rw [fderiv_eq_deriv_mul, mul_one]; exact D.hC z hz
    intro z hz hzero
    have hbound : (1 : ℝ) ≤ D.C * ‖fderiv ℝ D.F z 1‖ ^ 2 :=
      le_on_closure hle continuousOn_const
        (by simpa only [closure_ball (0 : ℂ) one_ne_zero] using hc)
        (by simpa only [closure_ball (0 : ℂ) one_ne_zero] using hz)
    norm_num [hzero] at hbound
  have hs := localConformal_physicalDrivenGauge_nonpositive_of_memLp D.hb D.hL D.hR D.F D.hFs
    D.hhol hinjc hdnz rfl hγLip hE hW g hg hO 0
  intro n hn
  simp only [physicalDrivenKernelInput, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, sobVec_apply,
    hs n hn, mul_zero]

def physicalDrivenKernelH1 : NeumannH1 D.Ω :=
  localConformalVekuaH1AtBoundaryOrigin D (E : ℂ) bF

private theorem volterra_smul_congr {a h k : ℝ → ℂ} {T : ℝ} (c : ℂ)
    (he : ∀ s ∈ Icc 0 T, h s = c * k s) :
    ∀ j θ, θ ∈ Icc 0 T → volterraPrimitiveIterate a h j θ = c * volterraPrimitiveIterate a k j θ := by
  intro j; induction j with
  | zero => exact fun θ hθ => he θ hθ
  | succ j ih =>
      intro θ hθ
      change ∫ s in (0 : ℝ)..θ, a s * volterraPrimitiveIterate a h j s =
        c * ∫ s in (0 : ℝ)..θ, a s * volterraPrimitiveIterate a k j s
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le hθ.1] at hs
      rw [ih s ⟨hs.1, hs.2.trans hθ.2⟩]; ring

include hE in
theorem physicalDrivenKernelH1_coordinate_trace_ae :
    (localConformalDiskH1Trace D.hR D.F D.hFs D.hL
      (physicalDrivenKernelH1 D hγLip hW g hg hO) : ℝ → ℂ)
      =ᵐ[volume.restrict (Ioc 0 (2 * Real.pi))]
        physicalDrivenRow (physicalDrivenVector W g) 0 := by
  let u := physicalDrivenKernelH1 D hγLip hW g hg hO
  have hbn := physicalDrivenKernelInput_nonpositive D hγLip hE hW g hg hO
  have hreg := fromL2_physicalDrivenKernelInput_isSobolevSeq_one hγLip hγF hW g hg hO
  have havg : IsSobolevSeq 1 (normalizedHardyAverage (localConformalVekuaBoundary D (E : ℂ) bF)) :=
    isSobolevSeq_smul _ (localConformalVekuaBoundary_raw_H1 D (E : ℂ) bF hbn hreg)
  have hcoef : normalizedHardyAverage (localConformalVekuaBoundary D (E : ℂ) bF) =
      fourierCoeffOn Real.two_pi_pos (localConformalDiskH1Trace D.hR D.F D.hFs D.hL u) :=
    normalizedHardyAverage_localConformalDiskHalfTrace D.hR D.F D.hFs D.hL u
  have htrace := boundaryL2_ae_hardyFourierTrace_of_H1
    (localConformalDiskH1Trace D.hR D.F D.hFs D.hL u) (hcoef ▸ havg)
  rw [← hcoef] at htrace
  have hcne : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr Real.two_pi_pos).ne'
  filter_upwards [htrace, ae_restrict_mem measurableSet_Ioc] with θ ht hθ
  refine ht.trans ?_
  have hθc : θ ∈ Icc 0 (2 * Real.pi) := Ioc_subset_Icc_self hθ
  have hsmul : ∀ (a : L2Z) (t : ℝ), hardyFourierTrace (normalizedHardyAverage a) t =
      (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ * hardyFourierTrace (fromL2 (1 / 2 : ℝ) a) t := fun a t => by
    simp only [hardyFourierTrace, normalizedHardyAverage, Pi.smul_apply, smul_eq_mul, mul_assoc, tsum_mul_left]
  have hs := (localConformalVekuaBoundary_volterra_hasSum_of_H1 D (E : ℂ) bF hbn hreg θ).const_smul
    (Real.sqrt (2 * Real.pi) : ℂ)⁻¹
  have hbase : ∀ s ∈ Icc 0 (2 * Real.pi),
      hardyFourierTrace (fromL2 (1 / 2 : ℝ) bF) s =
        (Real.sqrt (2 * Real.pi) : ℂ) *
          physicalDrivenGauge (physicalCircleTrace D.F) E (physicalDrivenVector W g) 0 s := fun s hs' => by
    have h1 := hardyFourierTrace_physicalDrivenKernelInput hγLip hγF hW g hg hO s
    rw [hsmul, physicalDrivenPeriodicGauge_eqOn _ E W g hO 0 hs'] at h1
    calc _ = (Real.sqrt (2 * Real.pi) : ℂ) * ((Real.sqrt (2 * Real.pi) : ℂ)⁻¹ *
          hardyFourierTrace (fromL2 (1 / 2 : ℝ) bF) s) := by rw [← mul_assoc, mul_inv_cancel₀ hcne, one_mul]
      _ = _ := by rw [h1]
  have hcenter : D.F (circleMap 0 1 θ) - D.F 1 = physicalDrivenCentered (physicalCircleTrace D.F) θ := by
    simp [physicalDrivenCentered, physicalCircleTrace, circleMap_zero]
  rw [hsmul, ← smul_eq_mul, ← hs.tsum_eq,
    physicalDrivenRow_eq_volterraVekua_of_nonnegative_of_memLp hγLip hγF hE.le hW g hg hθc]
  refine tsum_congr fun j => ?_
  rw [volterra_smul_congr (Real.sqrt (2 * Real.pi) : ℂ) hbase j θ hθc, hcenter]
  simp only [smul_eq_mul, physicalVekuaCoeff]
  have hcc : (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ * (Real.sqrt (2 * Real.pi) : ℂ) = 1 := inv_mul_cancel₀ hcne
  linear_combination ((-(E : ℂ) / 4) ^ j / (j.factorial : ℂ) * physicalDrivenCentered (physicalCircleTrace D.F) θ ^ j *
    volterraPrimitiveIterate (fun s => conj (deriv (physicalCircleTrace D.F) s))
      (physicalDrivenGauge (physicalCircleTrace D.F) E (physicalDrivenVector W g) 0) j θ) * hcc

end PhysicalCoordinates

end PolyaNeumann

end
