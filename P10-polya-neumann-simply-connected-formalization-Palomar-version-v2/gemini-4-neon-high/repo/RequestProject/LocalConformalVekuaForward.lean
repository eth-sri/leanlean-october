module

public import RequestProject.LocalConformalReducedCoercivity
public import RequestProject.PeriodicForm

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace PolyaNeumann

open Set MeasureTheory Filter Metric
open scoped Topology ComplexConjugate InnerProductSpace

local instance forwardTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

private theorem eq_add_integral_of_L2_periodic_fourier_derivative
    {v : ℝ → ℂ} (hv : Continuous v) (hvper : Function.Periodic v (2 * Real.pi)) (d : BoundaryL2)
    (hcoeff : ∀ n : ℤ, fourierCoeffOn Real.two_pi_pos (d : ℝ → ℂ) n =
      (Complex.I * (n : ℂ)) * fourierCoeffOn Real.two_pi_pos v n)
    {θ : ℝ} (hθ : θ ∈ Icc 0 (2 * Real.pi)) :
    v θ = v 0 + ∫ s in (0 : ℝ)..θ, d s := by
  let P : ℝ → ℂ := fun t => ∫ s in (0 : ℝ)..t, d s
  have hPi := intervalIntegrable_boundaryL2 d
  have hPAC : AbsolutelyContinuousOnInterval P 0 (2 * Real.pi) :=
    absolutelyContinuousOnInterval_intervalIntegral_banach hPi
      (by rw [uIcc_of_le Real.two_pi_pos.le]; exact ⟨le_rfl, Real.two_pi_pos.le⟩)
  have hPC : ContinuousOn P (Icc 0 (2 * Real.pi)) := by simpa only [uIcc_of_le Real.two_pi_pos.le] using hPAC.continuousOn
  have hP0 : P 0 = 0 := by simp [P]
  have hPT : P (2 * Real.pi) = 0 := integral_eq_zero_of_periodic_fourier_derivative hcoeff
  have hPc (n : ℤ) := fourierCoeffOn_of_ac_ae_hasDerivAt hPAC (Lp.memLp d)
    (ae_hasDerivAt_intervalIntegral_banach Real.two_pi_pos.le hPi) (hP0.trans hPT.symm) n
  let f : ℝ → ℂ := fun t => v t - P t
  have hfe : f 0 = f (2 * Real.pi) := by
    dsimp only [f]; rw [hP0, hPT, sub_zero, sub_zero]; simpa only [zero_add] using (hvper 0).symm
  let F : ℝ → ℂ := fun t => AddCircle.liftIco (2 * Real.pi) 0 f (t : AddCircle (2 * Real.pi))
  have hFc : Continuous F := (AddCircle.liftIco_zero_continuous hfe (hv.continuousOn.sub hPC)).comp (AddCircle.continuous_mk' _)
  have hFp : Function.Periodic F (2 * Real.pi) := fun t => by dsimp only [F]; rw [AddCircle.coe_add_period]
  have hFf : EqOn F f (Icc 0 (2 * Real.pi)) := fun t ht => by
    by_cases htT : t = 2 * Real.pi
    · subst t; dsimp only [F]
      have hz : AddCircle.liftIco (2 * Real.pi) 0 f (0 : AddCircle (2 * Real.pi)) = f 0 :=
        AddCircle.liftIco_zero_coe_apply ⟨le_rfl, Real.two_pi_pos⟩
      rw [AddCircle.coe_period, hz, hfe]
    · exact AddCircle.liftIco_zero_coe_apply ⟨ht.1, lt_of_le_of_ne ht.2 htT⟩
  have hconst := eq_at_zero_of_periodic_nonzero_fourier_eq_zero hFc hFp
    (fun n hn => by
      rw [fourierCoeffOn_congr_Icc hFf n, fourierCoeffOn_sub_of_continuousOn hv.continuousOn hPC n,
        mul_left_cancel₀ (mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hn)) ((hcoeff n).symm.trans (hPc n)), sub_self]) θ
  rw [hFf hθ, hFf ⟨le_rfl, Real.two_pi_pos.le⟩] at hconst
  change v θ - P θ = v 0 - P 0 at hconst
  rw [hP0, sub_zero] at hconst
  simpa only [add_comm] using sub_eq_iff_eq_add.mp hconst

theorem isSobolevSeq_one_fromL2_half_of_half_regular (b : L2Z)
    (hb : IsSobolevSeq (1 / 2 : ℝ) (b : ℤ → ℂ)) :
    IsSobolevSeq 1 (fromL2 (1 / 2 : ℝ) b) := by
  have he (n : ℤ) : (sobWeight n ^ (1 : ℝ) * ‖fromL2 (1 / 2 : ℝ) b n‖) ^ 2 = (sobWeight n ^ (1 / 2 : ℝ) * ‖b n‖) ^ 2 := by
    rw [fromL2, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (sobWeight_pos n) _),
      ← mul_assoc, ← Real.rpow_add (sobWeight_pos n), show (1 : ℝ) + -(1 / 2 : ℝ) = 1 / 2 by ring]
  simpa only [IsSobolevSeq, he] using hb

theorem normalizedConormal_preserves_half_regular
    {β a g : ℤ → ℂ} (hβ : IsWL1 (1 / 2 : ℝ) β) (ha : IsWL1 (1 / 2 : ℝ) a) (hg : IsWL1 (1 / 2 : ℝ) g)
    (E : ℂ) (b : L2Z) (hb : IsSobolevSeq (1 / 2 : ℝ) (b : ℤ → ℂ)) :
    IsSobolevSeq (1 / 2 : ℝ) (normalizedConormal hβ ha hg E b : ℤ → ℂ) := by
  have he := congrArg (fun A : L2Z →L[ℂ] L2Z => A b) (normalizedConormal_sub_one_eq hβ ha hg E)
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, ContinuousLinearMap.comp_apply] at he
  have hr : IsSobolevSeq (1 / 2 : ℝ) (sobolevSmoothing 1 zero_le_one (conormalRemOp (by norm_num) hβ ha hg E b - b) : ℤ → ℂ) :=
    (sobNormSq_mono (by norm_num : (1 / 2 : ℝ) ≤ 1) (isSobolevSeq_fromL2 1 _)).1
  have hsum := isSobolevSeq_add hb hr
  rw [show normalizedConormal hβ ha hg E b = b + sobolevSmoothing 1 zero_le_one (conormalRemOp (by norm_num) hβ ha hg E b - b) by
    rw [← he]; abel]
  simpa only [lp.coeFn_add] using hsum

private theorem driven_eq_transport_add_physicalDrivenVector_boundaryL2
    {γ : ℝ → ℂ} {L : NNReal} (hγLip : LipschitzWith L γ) (hγ : ContDiff ℝ 1 γ) {E : ℝ}
    {W : ℝ → Ell2 →L[ℂ] Ell2} (hW : IsTransport γ E W) (g : BoundaryL2)
    {y : ℝ → Ell2} (hy : ContinuousOn y (Icc 0 (2 * Real.pi)))
    (hyint : ∀ θ ∈ Icc 0 (2 * Real.pi),
      y θ = y 0 + ∫ s in (0 : ℝ)..θ, transportCoeff γ E s (y s) + (-(Complex.I / (Real.sqrt 2 : ℂ)) * g s) • basisVec 0)
    {θ : ℝ} (hθ : θ ∈ Icc 0 (2 * Real.pi)) :
    y θ = W θ (y 0) + physicalDrivenVector W (g : ℝ → ℂ) θ := by
  let Y := physicalDrivenVector W (g : ℝ → ℂ)
  let f : ℝ → Ell2 := fun s => (-(Complex.I / (Real.sqrt 2 : ℂ)) * g s) • basisVec 0
  have hg := intervalIntegrable_boundaryL2 g
  have hY := physicalDrivenVector_continuousOn_of_intervalIntegrable hW.1 (g : ℝ → ℂ) hg
  have hC : Continuous (transportCoeff γ E) := by
    have := hγ.continuous_deriv_one; have := Complex.continuous_conj.comp this; unfold transportCoeff; fun_prop
  have hfi : IntegrableOn f (Icc 0 (2 * Real.pi)) := by
    have hgi : IntegrableOn (g : ℝ → ℂ) (Icc 0 (2 * Real.pi)) := by
      rw [integrableOn_Icc_iff_integrableOn_Ioc]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp hg
    exact (hgi.const_mul _).smul_const _
  have hyi := ((hC.continuousOn.clm_apply hy).integrableOn_Icc).add hfi
  have hYi := ((hC.continuousOn.clm_apply hY).integrableOn_Icc).add hfi
  have hdiff (t : ℝ) (ht : t ∈ Icc 0 (2 * Real.pi)) :
      (y t - Y t) = (y 0 - Y 0) + ∫ s in (0 : ℝ)..t, transportCoeff γ E s (y s - Y s) + (0 : Ell2) := by
    have hsub : uIoc 0 t ⊆ Icc 0 (2 * Real.pi) := by
      rw [uIoc_of_le ht.1]; exact fun s hs => ⟨hs.1.le, hs.2.trans ht.2⟩
    have hi1 : IntervalIntegrable (fun s => transportCoeff γ E s (y s) + f s) volume 0 t :=
      intervalIntegrable_iff.mpr (hyi.mono_set hsub)
    have hi2 : IntervalIntegrable (fun s => transportCoeff γ E s (Y s) + f s) volume 0 t :=
      intervalIntegrable_iff.mpr (hYi.mono_set hsub)
    dsimp only [Y]
    rw [hyint t ht, physicalDrivenVector_integral_eq_of_intervalIntegrable hγLip hγ hW (g : ℝ → ℂ) hg ht]
    simp only [physicalDrivenVector_zero, sub_zero]
    rw [show (fun s => transportCoeff γ E s (y s - Y s) + (0 : Ell2)) =
      fun s => (transportCoeff γ E s (y s) + f s) - (transportCoeff γ E s (Y s) + f s) by funext s; rw [map_sub]; abel,
      intervalIntegral.integral_sub hi1 hi2]; abel
  have hd := driven_eq_transport hγLip hW
    (continuous_const.aestronglyMeasurable : AEStronglyMeasurable (fun _ : ℝ => (0 : Ell2)) volume)
    (B := 0) (fun _ => by simp) (hy.sub hY) hdiff θ hθ
  have heq : y θ - Y θ = W θ (y 0) := by
    simpa only [Y, physicalDrivenVector_zero, sub_zero, map_zero, Pi.sub_apply, intervalIntegral.integral_zero, add_zero] using hd
  simpa only [Y, add_comm] using sub_eq_iff_eq_add.mp heq

private theorem inner_transport_integral_boundaryL2
    {γ : ℝ → ℂ} {L : NNReal} (hγLip : LipschitzWith L γ) {E : ℝ}
    {W : ℝ → Ell2 →L[ℂ] Ell2} (hW : IsTransport γ E W) (g : BoundaryL2)
    {θ : ℝ} (hθ : θ ∈ Icc 0 (2 * Real.pi)) :
    ⟪basisVec 0, W θ (∫ s in (0 : ℝ)..θ, g s • ContinuousLinearMap.adjoint (W s) (basisVec 0))⟫_ℂ =
      volterraOp W (g : ℝ → ℂ) θ := by
  have hi : IntervalIntegrable (fun s => g s • ContinuousLinearMap.adjoint (W s) (basisVec 0)) volume 0 θ :=
    intervalIntegrable_iff.mpr (MeasureTheory.IntegrableOn.mono_set (integrable_boundary_observation_load hγLip hW g)
      (by rw [uIoc_of_le hθ.1]; exact Ioc_subset_Ioc le_rfl hθ.2))
  have h := ((innerSL ℂ (basisVec 0)).comp (W θ)).intervalIntegral_comp_comm hi
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply] at h
  rw [← h, volterraOp]
  exact intervalIntegral.integral_congr fun s _ => by simp only [map_smul, inner_smul_right, volterraKernel]; ring

section PhysicalCoordinates

variable (D : ConformalChart)

local notation "JF" => localConformalHardyPrimitive D
local notation "VF" => localConformalVekuaH1 D
local notation "TF" => localConformalDiskH1Trace D.hR D.F D.hFs D.hL
local notation "UR" => localConformalVekuaTraceRow D
local notation "YF" => localConformalVekuaTransportVector D
local notation "hβF" => localConformalVelocityCircle_isWL1_half D.hR D.F D.hFs
local notation "haF" => localConformalHardyPrimitiveMultiplier_isWL1 D.hR D.F D.hFs
local notation "hgF" => localConformalCenteredCircle_isWL1_half D.hR D.F D.hFs
local notation "NF" => normalizedConormal hβF haF hgF

def localConformalVekuaForwardLoad (E : ℂ) (b : L2Z)
    (hbhalf : IsSobolevSeq (1 / 2 : ℝ) (b : ℤ → ℂ)) : BoundaryL2 :=
  halfRegularCoordinateLoad (NF E b) (normalizedConormal_preserves_half_regular hβF haF hgF E b hbhalf)

theorem localConformalVekuaForwardLoad_normalized (E : ℂ) (b : L2Z)
    (hbhalf : IsSobolevSeq (1 / 2 : ℝ) (b : ℤ → ℂ)) :
    sobolevSmoothing (1 / 2 : ℝ) (by norm_num) (boundaryFourier (localConformalVekuaForwardLoad D E b hbhalf)) = NF E b :=
  halfRegularCoordinateLoad_normalized _ _

private theorem forward_transport_eq (E : ℝ) (hE : 0 ≤ E) (b : L2Z)
    (hbn : IsNonpositiveFourierSupport b) (hbhalf : IsSobolevSeq (1 / 2 : ℝ) (b : ℤ → ℂ))
    {L : NNReal} (hΓLip : LipschitzWith L (physicalCircleTrace D.F))
    {W : ℝ → Ell2 →L[ℂ] Ell2} (hW : IsTransport (physicalCircleTrace D.F) E W)
    {θ : ℝ} (hθ : θ ∈ Icc 0 (2 * Real.pi)) :
    YF E b θ = W θ (YF E b 0) + physicalDrivenVector W (localConformalVekuaForwardLoad D (E : ℂ) b hbhalf : ℝ → ℂ) θ := by
  have hb1 := isSobolevSeq_one_fromL2_half_of_half_regular b hbhalf
  have hΓ := contDiff_physicalCircleTrace_of_neighborhood D.hR D.F (D.hFs.of_le (WithTop.coe_le_coe.mpr le_top))
  let g := localConformalVekuaForwardLoad D (E : ℂ) b hbhalf
  let G : BoundaryL2 := boundaryContinuousMultiplier (localConformalVelocityCircle D.F) (TF (VF (D.F 1) (E : ℂ) (JF b)))
  let LD : BoundaryL2 := (2 * (-(E : ℂ) / 4)) • G - Complex.I • g
  have ht0 : (TF (VF (D.F 1) (E : ℂ) b) : ℝ → ℂ) =ᵐ[volume.restrict (Ioc 0 (2 * Real.pi))] UR (E : ℂ) b 0 := by
    unfold localConformalVekuaTraceRow
    simpa only [pow_zero, ContinuousLinearMap.one_apply] using
      localConformalVekua_coordinate_trace_reconstruction_ae D (E : ℂ) b hbn hb1
  have hfour (n : ℤ) : fourierCoeffOn Real.two_pi_pos (LD : ℝ → ℂ) n =
      (Complex.I * (n : ℂ)) * fourierCoeffOn Real.two_pi_pos (UR (E : ℂ) b 0) n := by
    have hNC := localConformalVekua_normalizedConormal_fourier D (E : ℂ) b hbn hb1 n
    have hload := congrArg (fun v : L2Z => v n) (localConformalVekuaForwardLoad_normalized D (E : ℂ) b hbhalf)
    change ((sobWeight n ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * boundaryFourier g n = NF (E : ℂ) b n at hload
    simp only [localConformalVekuaGradientA_apply, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at hNC
    have hw : (((sobWeight n ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) ≠ 0 := by
      exact_mod_cast (Real.rpow_pos_of_pos (sobWeight_pos n) _).ne'
    have hn : -(n : ℂ) * boundaryFourier (TF (VF (D.F 1) (E : ℂ) b)) n - 2 * Complex.I * ((-(E : ℂ) / 4) * boundaryFourier G n) =
        boundaryFourier g n := mul_left_cancel₀ hw (hNC.symm.trans hload.symm)
    have hs0 : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr Real.two_pi_pos).ne'
    apply mul_left_cancel₀ hs0
    rw [← boundaryFourier_apply LD n,
      show (Real.sqrt (2 * Real.pi) : ℂ) * (Complex.I * (n : ℂ) * fourierCoeffOn Real.two_pi_pos (UR (E : ℂ) b 0) n) =
        (Complex.I * (n : ℂ)) * ((Real.sqrt (2 * Real.pi) : ℂ) * fourierCoeffOn Real.two_pi_pos (UR (E : ℂ) b 0) n) by ring,
      ← fourierCoeffOn_congr_ae Real.two_pi_pos ht0, ← boundaryFourier_apply]
    simp only [LD, map_sub, map_smul, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    rw [← hn]; ring_nf; simp [Complex.I_sq]
  have hLDae : (LD : ℝ → ℂ) =ᵐ[volume.restrict (Ioc 0 (2 * Real.pi))]
      fun t => 2 * (-(E : ℂ) / 4) * deriv (physicalCircleTrace D.F) t * UR (E : ℂ) b 1 t - Complex.I * g t := by
    have ht1 := localConformalVekua_coordinate_trace_reconstruction_ae D (E : ℂ) (JF b)
      (localConformalHardyPrimitive_nonpositive D b hbn)
      (by simpa only [pow_one] using localConformalHardyPrimitive_pow_raw_H1 D b hb1 1)
    filter_upwards [Lp.coeFn_sub ((2 * (-(E : ℂ) / 4)) • G) (Complex.I • g),
      Lp.coeFn_smul (2 * (-(E : ℂ) / 4)) G, Lp.coeFn_smul Complex.I g,
      boundaryContinuousMultiplier_ae (localConformalVelocityCircle D.F) (TF (VF (D.F 1) (E : ℂ) (JF b))), ht1]
      with t hsub hs ht hG htrace
    rw [hsub, Pi.sub_apply, hs, ht]
    simp only [Pi.smul_apply, smul_eq_mul, G, g, hG, htrace, localConformalVelocityCircle_apply D.hR D.F D.hFs,
      localConformalVekuaTraceRow, pow_one]; ring
  have hy := localConformalVekuaTransportVector_continuousOn D E b hbn hb1
  refine driven_eq_transport_add_physicalDrivenVector_boundaryL2 hΓLip hΓ hW g hy (fun t ht => ?_) hθ
  let y := YF E b
  let p := localConformalVekuaPositiveTransportVector D E b
  let z : ℝ → ℂ := fun s => UR (E : ℂ) b 0 s / (Real.sqrt 2 : ℂ)
  let Cg := fun s => transportCoeff (physicalCircleTrace D.F) E s (y s)
  let a : ℝ → ℂ := fun s => (2 * (-(E : ℂ) / 4) * deriv (physicalCircleTrace D.F) s * UR (E : ℂ) b 1 s - Complex.I * g s) / (Real.sqrt 2 : ℂ)
  have hCoeff : Continuous (transportCoeff (physicalCircleTrace D.F) E) := by
    have := hΓ.continuous_deriv_one; have := Complex.continuous_conj.comp this; unfold transportCoeff; fun_prop
  have hCg : ContinuousOn Cg (Icc 0 (2 * Real.pi)) := hCoeff.continuousOn.clm_apply hy
  have hC0 : ContinuousOn (fun s => (Cg s : ℕ → ℂ) 0) (Icc 0 (2 * Real.pi)) := by
    convert (innerSL ℂ (basisVec 0)).continuous.continuousOn.comp hCg (fun _ _ => Set.mem_univ _) using 1
    funext s; simp only [Function.comp_apply, innerSL_apply_apply, inner_basisVec]
  have hsplit (s : ℝ) (hs : s ∈ Icc 0 (2 * Real.pi)) : y s = z s • basisVec 0 + p s :=
    localConformalVekuaTransportVector_zero_add_positive D E b hbn hb1 hs
  have hp : ContinuousOn p (Icc 0 (2 * Real.pi)) :=
    (hy.sub (((localConformalVekuaTraceRow_continuous D (E : ℂ) b hbn hb1 0).div_const _).continuousOn.smul continuousOn_const)).congr
      fun s hs => by change p s = y s - z s • basisVec 0; rw [hsplit s hs]; abel
  have hsub : Icc 0 t ⊆ Icc 0 (2 * Real.pi) := Icc_subset_Icc le_rfl ht.2
  have hpi : IntervalIntegrable (fun s => Cg s - ((Cg s : ℕ → ℂ) 0) • basisVec 0) volume 0 t :=
    ((hCg.sub (hC0.smul continuousOn_const)).mono (by simpa only [uIcc_of_le ht.1] using hsub)).intervalIntegrable
  have hip := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 (hp.mono hsub)
    (fun s hs => (localConformalVekuaPositiveTransportVector_hasDerivAt D E b hbn hb1 ⟨hs.1, hs.2.trans_le ht.2⟩).congr_deriv
      (localConformalVekuaPositiveTransportDerivative_tsum_eq D E hE b hbn hb1 ⟨hs.1.le, hs.2.le.trans ht.2⟩)) hpi
  have hzp : z t = z 0 + ∫ s in (0 : ℝ)..t, a s := by
    have h0 := eq_add_integral_of_L2_periodic_fourier_derivative
      (localConformalVekuaTraceRow_continuous D (E : ℂ) b hbn hb1 0) (localConformalVekuaTraceRow_periodic D (E : ℂ) b 0) LD hfour ht
    have hint : (∫ s in (0 : ℝ)..t, LD s) = ∫ s in (0 : ℝ)..t, 2 * (-(E : ℂ) / 4) * deriv (physicalCircleTrace D.F) s * UR (E : ℂ) b 1 s - Complex.I * g s := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp hLDae] with s hs hmem
      rw [uIoc_of_le ht.1] at hmem; exact hs ⟨hmem.1, hmem.2.trans ht.2⟩
    rw [hint] at h0
    simpa only [z, a, g, add_div, intervalIntegral.integral_div] using congrArg (fun v : ℂ => v / (Real.sqrt 2 : ℂ)) h0
  have hai : IntervalIntegrable a volume 0 t :=
    (((((continuous_const.mul hΓ.continuous_deriv_one).mul
      (localConformalVekuaTraceRow_continuous D (E : ℂ) b hbn hb1 1)).intervalIntegrable 0 t).sub
        (((intervalIntegrable_boundaryL2 g).mono_set' (by simp only [uIoc_of_le ht.1, uIoc_of_le Real.two_pi_pos.le]; exact Ioc_subset_Ioc le_rfl ht.2)).const_mul Complex.I)).div_const _)
  have hai' : IntervalIntegrable (fun s => a s • basisVec 0) volume 0 t := ⟨hai.1.smul_const _, hai.2.smul_const _⟩
  calc y t = z t • basisVec 0 + p t := hsplit t ht
    _ = (z 0 • basisVec 0 + p 0) + ((∫ s in (0 : ℝ)..t, a s) • basisVec 0 + ∫ s in (0 : ℝ)..t, Cg s - ((Cg s : ℕ → ℂ) 0) • basisVec 0) := by
        rw [hzp, sub_eq_iff_eq_add.mp hip.symm, add_smul]; abel
    _ = y 0 + ∫ s in (0 : ℝ)..t, (a s • basisVec 0 + (Cg s - ((Cg s : ℕ → ℂ) 0) • basisVec 0)) := by
        rw [← hsplit 0 ⟨le_rfl, Real.two_pi_pos.le⟩, ← intervalIntegral.integral_smul_const, ← intervalIntegral.integral_add hai' hpi]
    _ = _ := by
        congr 1; apply intervalIntegral.integral_congr; intro s hs
        rw [uIcc_of_le ht.1] at hs
        have hzero : (2 * (-(E : ℂ) / 4) * deriv (physicalCircleTrace D.F) s * UR (E : ℂ) b 1 s) / (Real.sqrt 2 : ℂ) = (Cg s : ℕ → ℂ) 0 := by
          rw [transportCoeff_coord_zero, localConformalVekuaTransportVector_coord D E b hbn hb1 ⟨hs.1, hs.2.trans ht.2⟩ 1]
          simp only [localConformalVekuaTransportCoordinate, if_false, Nat.one_ne_zero, pow_one]
          change _ = physicalDrivenQ E * _; rw [← physicalDrivenQ_sq hE]
          have h2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
          have hs0 : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
          field_simp [hs0]
          linear_combination -(physicalDrivenQ E ^ 2 * deriv (physicalCircleTrace D.F) s * UR (E : ℂ) b 1 s) * h2
        have haeq : a s = (Cg s : ℕ → ℂ) 0 - (Complex.I / (Real.sqrt 2 : ℂ)) * g s := by dsimp only [a]; rw [sub_div, hzero]; ring
        change a s • basisVec 0 + (Cg s - ((Cg s : ℕ → ℂ) 0) • basisVec 0) = Cg s + (-(Complex.I / (Real.sqrt 2 : ℂ)) * g s) • basisVec 0
        rw [haeq, sub_smul]; simp only [neg_mul, neg_smul]; abel

private theorem forward_observationAdj_eq_cut (E : ℝ) (hE : 0 ≤ E) (b : L2Z)
    (hbn : IsNonpositiveFourierSupport b) (hbhalf : IsSobolevSeq (1 / 2 : ℝ) (b : ℤ → ℂ))
    {L : NNReal} (hΓLip : LipschitzWith L (physicalCircleTrace D.F))
    {W : ℝ → Ell2 →L[ℂ] Ell2} (hW : IsTransport (physicalCircleTrace D.F) E W) :
    observationAdj W (localConformalVekuaForwardLoad D (E : ℂ) b hbhalf : ℝ → ℂ) =
      (Complex.I * hardyFourierTrace (normalizedHardyAverage b) 0) • cutC (W (2 * Real.pi)) (basisVec 0) := by
  have hb1 := isSobolevSeq_one_fromL2_half_of_half_regular b hbhalf
  let y := YF E b; let g := localConformalVekuaForwardLoad D (E : ℂ) b hbhalf
  let h0 := hardyFourierTrace (normalizedHardyAverage b) 0
  have hT : (2 * Real.pi) ∈ Icc 0 (2 * Real.pi) := ⟨Real.two_pi_pos.le, le_rfl⟩
  have hform : y (2 * Real.pi) = W (2 * Real.pi) (y 0) + (-(Complex.I / (Real.sqrt 2 : ℂ))) • W (2 * Real.pi) (observationAdj W (g : ℝ → ℂ)) :=
    forward_transport_eq D E hE b hbn hbhalf hΓLip hW hT
  rw [show y (2 * Real.pi) = y 0 by simpa only [zero_add] using localConformalVekuaTransportVector_periodic D E b 0] at hform
  have hu : ContinuousLinearMap.adjoint (W (2 * Real.pi)) * W (2 * Real.pi) = 1 := by
    have hm := transport_mem_unitary hΓLip hW hT; rw [Unitary.mem_iff, ContinuousLinearMap.star_eq_adjoint] at hm; exact hm.1
  have hadj := congrArg (fun z : Ell2 => ContinuousLinearMap.adjoint (W (2 * Real.pi)) z) hform
  change ContinuousLinearMap.adjoint (W (2 * Real.pi)) (y 0) =
    ContinuousLinearMap.adjoint (W (2 * Real.pi)) (W (2 * Real.pi) (y 0) + (-(Complex.I / (Real.sqrt 2 : ℂ))) • W (2 * Real.pi) (observationAdj W (g : ℝ → ℂ))) at hadj
  rw [map_add, map_smul, ← ContinuousLinearMap.mul_apply, hu, ContinuousLinearMap.one_apply,
    ← ContinuousLinearMap.mul_apply, hu, ContinuousLinearMap.one_apply] at hadj
  have hs0 : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hcancel : (Real.sqrt 2 : ℂ) * Complex.I * -(Complex.I / (Real.sqrt 2 : ℂ)) = 1 := by field_simp [hs0]; simp [Complex.I_sq]
  have hO : observationAdj W (g : ℝ → ℂ) = ((Real.sqrt 2 : ℂ) * Complex.I) • (ContinuousLinearMap.adjoint (W (2 * Real.pi)) (y 0) - y 0) := by
    rw [show ContinuousLinearMap.adjoint (W (2 * Real.pi)) (y 0) - y 0 = (-(Complex.I / (Real.sqrt 2 : ℂ))) • observationAdj W (g : ℝ → ℂ) by rw [hadj]; abel,
      smul_smul, hcancel, one_smul]
  rw [hO]; dsimp only [y]
  rw [localConformalVekuaTransportVector_origin D E b hbn hb1, map_smul, ← smul_sub, smul_smul]
  rw [show (Real.sqrt 2 : ℂ) * Complex.I * (h0 / (Real.sqrt 2 : ℂ)) = Complex.I * h0 by field_simp [hs0]]; rfl

theorem localConformalVekuaForward_periodicP_eq_zero
    (E : ℝ) (hE : 0 ≤ E) (b : L2Z) (hbn : IsNonpositiveFourierSupport b)
    (hbhalf : IsSobolevSeq (1 / 2 : ℝ) (b : ℤ → ℂ))
    {L : NNReal} (hΓLip : LipschitzWith L (physicalCircleTrace D.F))
    {W : ℝ → Ell2 →L[ℂ] Ell2} (hW : IsTransport (physicalCircleTrace D.F) E W)
    (hc : cutC (W (2 * Real.pi)) (basisVec 0) ≠ 0) {θ : ℝ} (hθ : θ ∈ Icc 0 (2 * Real.pi)) :
    periodicP W (UR (E : ℂ) b 0) (localConformalVekuaForwardLoad D (E : ℂ) b hbhalf : ℝ → ℂ) θ = 0 := by
  have hb1 := isSobolevSeq_one_fromL2_half_of_half_regular b hbhalf
  let g := localConformalVekuaForwardLoad D (E : ℂ) b hbhalf
  let h0 := hardyFourierTrace (normalizedHardyAverage b) 0
  have htrace : UR (E : ℂ) b 0 θ = h0 * observation W (basisVec 0) θ - Complex.I * volterraOp W (g : ℝ → ℂ) θ := by
    have hinner := congrArg (fun v : Ell2 => ⟪basisVec 0, v⟫_ℂ) (forward_transport_eq D E hE b hbn hbhalf hΓLip hW hθ)
    rw [inner_add_right, show ⟪basisVec 0, YF E b θ⟫_ℂ = UR (E : ℂ) b 0 θ / (Real.sqrt 2 : ℂ) by
        simpa only [inner_basisVec, localConformalVekuaTransportCoordinate, if_true] using
          localConformalVekuaTransportVector_coord D E b hbn hb1 hθ 0,
      localConformalVekuaTransportVector_origin D E b hbn hb1, map_smul, inner_smul_right,
      physicalDrivenVector, inner_smul_right, inner_transport_integral_boundaryL2 hΓLip hW g hθ] at hinner
    have hs0 : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    apply (div_left_inj' hs0).mp; rw [hinner]; dsimp only [observation, h0, g]; ring
  have hsum : volterraOp W (g : ℝ → ℂ) θ + volterraOpAdj W (g : ℝ → ℂ) θ = observation W (observationAdj W (g : ℝ → ℂ)) θ := by
    have hk (s : ℝ) : conj (volterraKernel W s θ) = volterraKernel W θ s := by
      simp only [volterraKernel]; rw [inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_left]
    have hkc : ContinuousOn (fun s => volterraKernel W θ s) (Icc 0 (2 * Real.pi)) :=
      ((innerSL ℂ (basisVec 0)).comp (W θ)).continuous.comp_continuousOn (continuousOn_adjoint_apply hW.1 (basisVec 0))
    have hint := (intervalIntegrable_boundaryL2 g).continuousOn_mul (by simpa only [uIcc_of_le Real.two_pi_pos.le] using hkc)
    simp only [volterraOp, volterraOpAdj, hk]
    rw [intervalIntegral.integral_add_adjacent_intervals
      (hint.mono_set' (by simp only [uIoc_of_le hθ.1, uIoc_of_le Real.two_pi_pos.le]; exact Ioc_subset_Ioc le_rfl hθ.2))
      (hint.mono_set' (by simp only [uIoc_of_le hθ.2, uIoc_of_le Real.two_pi_pos.le]; exact Ioc_subset_Ioc hθ.1 le_rfl)),
      observation, observationAdj]
    have hi : IntervalIntegrable (fun s => g s • ContinuousLinearMap.adjoint (W s) (basisVec 0)) volume 0 (2 * Real.pi) :=
      intervalIntegrable_iff.mpr (by simpa only [IntegrableOn, uIoc_of_le Real.two_pi_pos.le] using integrable_boundary_observation_load hΓLip hW g)
    have h := ((innerSL ℂ (basisVec 0)).comp (W θ)).intervalIntegral_comp_comm hi
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply] at h; rw [← h]
    exact intervalIntegral.integral_congr fun s _ => by simp only [map_smul, inner_smul_right, volterraKernel]; ring
  have hO : observationAdj W (g : ℝ → ℂ) = (Complex.I * h0) • cutC (W (2 * Real.pi)) (basisVec 0) :=
    forward_observationAdj_eq_cut D E hE b hbn hbhalf hΓLip hW
  have hS : cutS (W (2 * Real.pi)) (basisVec 0) = (2 : ℂ) • basisVec 0 + cutC (W (2 * Real.pi)) (basisVec 0) := by
    simp only [cutS, cutC]; rw [two_smul]; abel
  have hA : periodicA W (UR (E : ℂ) b 0) (g : ℝ → ℂ) θ = h0 * observation W (cutS (W (2 * Real.pi)) (basisVec 0)) θ := by
    rw [hO] at hsum; rw [periodicA, htrace, hS]
    simp only [observation, map_add, map_smul, inner_add_right, inner_smul_right] at hsum ⊢
    linear_combination (-Complex.I) * hsum - Complex.I_sq * (h0 * ⟪basisVec 0, W θ (cutC (W (2 * Real.pi)) (basisVec 0))⟫_ℂ)
  have hBc := (cutB_transport (transport_mem_unitary hΓLip hW ⟨Real.two_pi_pos.le, le_rfl⟩) (basisVec 0) hc).2
  rw [periodicP, hA, hO, map_smul, hBc, smul_smul]
  simp only [observation, map_smul, inner_smul_right]
  linear_combination Complex.I_sq * (h0 * ⟪basisVec 0, W θ (cutS (W (2 * Real.pi)) (basisVec 0))⟫_ℂ)

theorem localConformalVekuaForward_projObsDual_eq_zero
    (E : ℝ) (hE : 0 ≤ E) {L : NNReal} (hΓLip : LipschitzWith L (physicalCircleTrace D.F))
    {W : ℝ → Ell2 →L[ℂ] Ell2} (hW : IsTransport (physicalCircleTrace D.F) E W)
    (b : L2Z) (hbn : IsNonpositiveFourierSupport b) :
    projObsDual W (NF (E : ℂ) b) = 0 := by
  have hop : (projObsDual W).comp ((NF (E : ℂ)).comp (1 - posProj)) = 0 := by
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
      have hhalf : IsSobolevSeq (1 / 2 : ℝ) (stdBasisZ n : ℤ → ℂ) := summable_of_ne_finset_zero (s := {n}) fun k hk => by
        simp [stdBasisZ_apply, lp.single_apply, show k ≠ n by simpa only [Finset.mem_singleton] using hk]
      have hnb : IsNonpositiveFourierSupport (stdBasisZ n : ℤ → ℂ) := fun k hk => by
        simp [stdBasisZ_apply, lp.single_apply, show k ≠ n by omega]
      have h := projObsDual_boundary_normalized hΓLip hW (localConformalVekuaForwardLoad D (E : ℂ) (stdBasisZ n) hhalf)
      rw [localConformalVekuaForwardLoad_normalized, map_smul,
        forward_observationAdj_eq_cut D E hE (stdBasisZ n) hnb hhalf hΓLip hW, map_smul,
        cutProj_eq_starProjection, Submodule.starProjection_orthogonal_apply_eq_zero (Submodule.mem_span_singleton_self _), smul_zero] at h
      exact (smul_eq_zero.mp h).resolve_left (by exact_mod_cast (Real.sqrt_pos.mpr Real.two_pi_pos).ne')
  have hkeep : (1 - posProj) b = b := lp.ext <| funext fun n => by
    by_cases hn : 0 < n <;> simp [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, posProj, diagOp_apply, hn, hbn n]
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.zero_apply, hkeep] using congrArg (fun A : L2Z →L[ℂ] Ell2 => A b) hop

end PhysicalCoordinates

end PolyaNeumann

end
