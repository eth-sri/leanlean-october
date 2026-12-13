module

public import RequestProject.PhysicalDrivenKernelRealization
public import RequestProject.PhysicalDrivenRowsReconstruction
public import RequestProject.LocalConformalVekuaConormalBridge

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace PolyaNeumann

open MeasureTheory Set Metric Filter
open scoped Topology ComplexConjugate InnerProductSpace

local instance kernelConormalTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

private def kernel_conormal_eval (n : ℤ) : BoundaryL2 →L[ℂ] ℂ :=
  (innerSL ℂ (stdBasisZ n)).comp boundaryFourier.toLinearIsometry.toContinuousLinearMap

private theorem kernel_conormal_eval_apply (n : ℤ) (v : BoundaryL2) :
    kernel_conormal_eval n v = boundaryFourier v n := by
  change ⟪stdBasisZ n, boundaryFourier v⟫_ℂ = _
  rw [stdBasisZ_apply, lp.inner_single_left]; simp

private theorem kernel_conormal_memLp {f : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 (2 * Real.pi))) :
    MemLp f 2 (volume.restrict (Ioc 0 (2 * Real.pi))) := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  exact MemLp.of_bound ((hf.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc) B
    (ae_restrict_of_forall_mem measurableSet_Ioc fun θ hθ => hB θ (Ioc_subset_Icc_self hθ))

private theorem kernel_conormal_coeff_ae {f : ℝ → ℂ} (v : BoundaryL2)
    (hv : (v : ℝ → ℂ) =ᵐ[volume.restrict (Ioc 0 (2 * Real.pi))] f) (n : ℤ) :
    boundaryFourier v n = (Real.sqrt (2 * Real.pi) : ℂ) * fourierCoeffOn Real.two_pi_pos f n := by
  rw [boundaryFourier_apply, fourierCoeffOn_congr_ae Real.two_pi_pos hv]

section CoordinateTerms

variable (D : ConformalChart)

local notation "ΓF" => physicalCircleTrace D.F
local notation "hΓF" => contDiff_physicalCircleTrace_of_neighborhood D.hR D.F (D.hFs.of_le (by simp))
local notation "UF" => localConformalHardyH1Extension D
local notation "JF" => localConformalHardyPrimitive D
local notation "MF" => neumannH1AffineMultiplier D.hb (D.F 1)
local notation "TF" => localConformalDiskH1Trace D.hR D.F D.hFs D.hL
local notation "QF" => localConformalDiskHalfTrace D.hR D.F D.hFs D.hL
local notation "VF" => localConformalVekuaH1 D
local notation "AF" => localConformalVekuaGradientA D
local notation "BF" => localConformalVekuaGradientB D
local notation "RF" => localConformalVekuaRemainder D
local notation "VelF" => boundaryContinuousMultiplier (localConformalVelocityCircle D.F)
local notation "BarVelF" => boundaryContinuousMultiplier (localConformalPrimitiveCircle D.F)
local notation "hβF" => localConformalVelocityCircle_isWL1_half D.hR D.F D.hFs
local notation "haF" => localConformalHardyPrimitiveMultiplier_isWL1 D.hR D.F D.hFs
local notation "hgF" => localConformalCenteredCircle_isWL1_half D.hR D.F D.hFs
local notation "NCF" => normalizedConormal hβF haF hgF

private theorem kernel_conormal_primitive_H1 (b : L2Z)
    (hb1 : IsSobolevSeq 1 (fromL2 (1 / 2 : ℝ) b)) (j : ℕ) :
    IsSobolevSeq 1 (normalizedHardyAverage ((JF ^ j) b)) := by
  rw [normalizedHardyAverage_localConformalHardyPrimitive_pow]
  exact (antiPrimIter_bound (by norm_num : (0 : ℝ) ≤ 1)
    (physicalCircleTrace_fourier_weights_of_smooth_neighborhood D.hR D.F D.hFs).1
    (isSobolevSeq_smul _ hb1) j).1

theorem localConformalVekua_coordinate_trace_reconstruction_ae (E : ℂ) (b : L2Z)
    (hbn : IsNonpositiveFourierSupport b) (hb1 : IsSobolevSeq 1 (fromL2 (1 / 2 : ℝ) b)) :
    (TF (VF (D.F 1) E b) : ℝ → ℂ) =ᵐ[volume.restrict (Ioc 0 (2 * Real.pi))]
      hardyFourierTrace (normalizedHardyAverage (localConformalVekuaBoundary D E b)) := by
  have hreg := localConformalVekuaBoundary_raw_H1 D E b hbn hb1
  have hcoef : normalizedHardyAverage (localConformalVekuaBoundary D E b) =
      fourierCoeffOn Real.two_pi_pos (TF (VF (D.F 1) E b)) :=
    normalizedHardyAverage_localConformalDiskHalfTrace D.hR D.F D.hFs D.hL (VF (D.F 1) E b)
  have ht := boundaryL2_ae_hardyFourierTrace_of_H1 (TF (VF (D.F 1) E b)) (hcoef ▸ isSobolevSeq_smul _ hreg)
  rwa [← hcoef] at ht

theorem localConformalHardy_affine_primitive_trace_ae (b : L2Z)
    (hbn : IsNonpositiveFourierSupport b) (hb1 : IsSobolevSeq 1 (fromL2 (1 / 2 : ℝ) b)) (j k : ℕ) :
    (TF ((MF ^ j) (UF ((JF ^ k) b))) : ℝ → ℂ) =ᵐ[volume.restrict (Ioc 0 (2 * Real.pi))]
      fun θ => (ΓF θ - D.F 1) ^ j * hardyFourierTrace (normalizedHardyAverage ((JF ^ k) b)) θ := by
  have hcoef := normalizedHardyAverage_localConformalDiskHalfTrace D.hR D.F D.hFs D.hL (UF ((JF ^ k) b))
  rw [localConformalDiskHalfTrace_hardyExtension_eq_of_nonpositive D _
    (localConformalHardyPrimitive_pow_nonpositive D b hbn k)] at hcoef
  have hu := boundaryL2_ae_hardyFourierTrace_of_H1 (TF (UF ((JF ^ k) b)))
    (hcoef ▸ kernel_conormal_primitive_H1 D b hb1 k)
  rw [← hcoef] at hu
  rw [localConformalDiskH1Trace_affineMultiplier_pow]
  filter_upwards [hu, boundaryContinuousMultiplier_ae ((localConformalCenteredCircle D.hR D.F D.hFs) ^ j)
    (TF (UF ((JF ^ k) b)))] with θ hu hm
  rw [hm, hu]; simp only [ContinuousMap.pow_apply, localConformalCenteredCircle_apply, physicalCircleTrace]

private theorem kernel_conormal_trace_term_fourier_derivative (b : L2Z)
    (hbn : IsNonpositiveFourierSupport b) (hb1 : IsSobolevSeq 1 (fromL2 (1 / 2 : ℝ) b)) (j : ℕ) (n : ℤ) :
    (Complex.I * (n : ℂ)) * boundaryFourier (TF ((MF ^ (j + 1)) (UF ((JF ^ (j + 1)) b)))) n =
      boundaryFourier ((((j + 1 : ℕ) : ℂ) • VelF (TF ((MF ^ j) (UF ((JF ^ (j + 1)) b))))) +
        BarVelF (TF ((MF ^ (j + 1)) (UF ((JF ^ j) b))))) n := by
  let hj (k : ℕ) : ℝ → ℂ := hardyFourierTrace (normalizedHardyAverage ((JF ^ k) b))
  let f : ℝ → ℂ := fun θ => (ΓF θ - D.F 1) ^ (j + 1) * hj (j + 1) θ
  let d : ℝ → ℂ := fun θ => ((j + 1 : ℕ) : ℂ) * deriv ΓF θ * ((ΓF θ - D.F 1) ^ j * hj (j + 1) θ) +
    conj (deriv ΓF θ) * ((ΓF θ - D.F 1) ^ (j + 1) * hj j θ)
  have hA : IsWL1 1 (fourierCoeff (localConformalPrimitiveCircle D.F)) := by
    rw [localConformalPrimitiveCircle_coeff D.hR D.F D.hFs]
    exact (physicalCircleTrace_fourier_weights_of_smooth_neighborhood D.hR D.F D.hFs).1
  have hAn : IsStrictNegativeFourierSupport (fourierCoeff (localConformalPrimitiveCircle D.F)) := by
    rw [localConformalPrimitiveCircle_coeff D.hR D.F D.hFs]
    exact localConformalHardyPrimitiveMultiplier_strictNegative D.hR D.F D.hFs D.hhol
  have hbn' : IsNonpositiveFourierSupport (normalizedHardyAverage b) := fun m hm => by
    simp [normalizedHardyAverage, fromL2, hbn m hm]
  have hprim : ∀ θ, HasDerivAt (hj (j + 1)) (conj (deriv ΓF θ) * hj j θ) θ := fun θ => by
    have hnorm : IsSobolevSeq 1 (normalizedHardyAverage b) := isSobolevSeq_smul _ hb1
    have hder := hasDerivAt_hardyFourierTrace_antiPrimIter_succ (localConformalPrimitiveCircle D.F)
      hA hnorm hAn hbn' j θ
    rwa [localConformalPrimitiveCircle_coeff D.hR D.F D.hFs,
      ← normalizedHardyAverage_localConformalHardyPrimitive_pow D (j + 1) b,
      ← normalizedHardyAverage_localConformalHardyPrimitive_pow D j b,
      localConformalPrimitiveCircle_apply D.hR D.F D.hFs] at hder
  have hc (k : ℕ) : Continuous (hj k) := continuous_hardyFourierTrace
    (sq_tsum_norm_le (s := 0) (by norm_num) (by simpa using kernel_conormal_primitive_H1 D b hb1 k)).1
  have hd (θ : ℝ) : HasDerivAt f (d θ) θ := by
    convert ((((hΓF).differentiable (by simp) θ).hasDerivAt.sub_const (D.F 1)).pow (j + 1)).mul (hprim θ) using 1
    dsimp only [f, d, hj]; simp only [Nat.add_sub_cancel, Pi.pow_apply]; ring_nf
  have hdc : Continuous d :=
    (((continuous_const.mul (hΓF).continuous_deriv_one).mul
      (((hΓF).continuous.sub continuous_const).pow j |>.mul (hc (j + 1)))).add
      ((Complex.continuous_conj.comp (hΓF).continuous_deriv_one).mul
        (((hΓF).continuous.sub continuous_const).pow (j + 1) |>.mul (hc j))))
  have hf1 : ContDiff ℝ 1 f := contDiff_one_iff_deriv.mpr
    ⟨fun θ => (hd θ).differentiableAt, (funext fun θ => (hd θ).deriv) ▸ hdc⟩
  obtain ⟨B, hB⟩ := hf1.contDiffOn.exists_lipschitzOnWith (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
    (convex_Icc 0 (2 * Real.pi)) isCompact_Icc
  have hp : f 0 = f (2 * Real.pi) := by
    have hΓ := physicalCircleTrace_periodic D.F 0
    have hh := hardyFourierTrace_periodic (normalizedHardyAverage ((JF ^ (j + 1)) b)) 0
    simp only [zero_add] at hΓ hh; dsimp only [f, hj]; rw [hΓ, hh]
  have hibp := fourierCoeffOn_of_ac_ae_hasDerivAt
    (LipschitzOnWith.absolutelyContinuousOnInterval (by simpa only [uIcc_of_le Real.two_pi_pos.le] using hB))
    (kernel_conormal_memLp hdc.continuousOn) (Eventually.of_forall fun θ _ => hd θ) hp n
  let v1 : BoundaryL2 := ((j + 1 : ℕ) : ℂ) • VelF (TF ((MF ^ j) (UF ((JF ^ (j + 1)) b))))
  let v2 : BoundaryL2 := BarVelF (TF ((MF ^ (j + 1)) (UF ((JF ^ j) b))))
  have hdv : ((v1 + v2 : BoundaryL2) : ℝ → ℂ) =ᵐ[volume.restrict (Ioc 0 (2 * Real.pi))] d := by
    filter_upwards [Lp.coeFn_add v1 v2, Lp.coeFn_smul (((j + 1 : ℕ) : ℂ)) (VelF (TF ((MF ^ j) (UF ((JF ^ (j + 1)) b))))),
      boundaryContinuousMultiplier_ae (localConformalVelocityCircle D.F) (TF ((MF ^ j) (UF ((JF ^ (j + 1)) b)))),
      boundaryContinuousMultiplier_ae (localConformalPrimitiveCircle D.F) (TF ((MF ^ (j + 1)) (UF ((JF ^ j) b)))),
      localConformalHardy_affine_primitive_trace_ae D b hbn hb1 j (j + 1),
      localConformalHardy_affine_primitive_trace_ae D b hbn hb1 (j + 1) j] with θ ha hs hβ hα hx hy
    rw [ha]; simp only [v1, v2, Pi.add_apply, hs, Pi.smul_apply, smul_eq_mul, hβ, hα, hx, hy,
      localConformalVelocityCircle_apply D.hR D.F D.hFs, localConformalPrimitiveCircle_apply D.hR D.F D.hFs, d, hj]; ring
  rw [kernel_conormal_coeff_ae _ (localConformalHardy_affine_primitive_trace_ae D b hbn hb1 (j + 1) (j + 1)) n,
    kernel_conormal_coeff_ae (v1 + v2) hdv n, hibp]; ring

theorem localConformalVekua_normalizedConormal_fourier (E : ℂ) (b : L2Z)
    (hbn : IsNonpositiveFourierSupport b) (hb1 : IsSobolevSeq 1 (fromL2 (1 / 2 : ℝ) b)) (n : ℤ) :
    NCF E b n = ((sobWeight n ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      (-(n : ℂ) * boundaryFourier (TF (VF (D.F 1) E b)) n -
        2 * Complex.I * boundaryFourier (VelF (TF (AF (D.F 1) E b))) n) := by
  have hdiff : (Complex.I * (n : ℂ)) * boundaryFourier (TF (RF (D.F 1) E b)) n =
      boundaryFourier (VelF (TF (AF (D.F 1) E b)) + BarVelF (TF (BF (D.F 1) E b))) n := by
    let P := (VelF).comp TF; let Q := (BarVelF).comp TF
    have hl := ((kernel_conormal_eval n).hasSum ((TF).hasSum (localConformalVekuaRemainder_hasSum D (D.F 1) E b))).mul_left (Complex.I * (n : ℂ))
    have hr := (kernel_conormal_eval n).hasSum
      ((P.hasSum (localConformalVekuaGradientA_hasSum D (D.F 1) E b)).add
        (Q.hasSum (localConformalVekuaGradientB_hasSum D (D.F 1) E b)))
    have hl' := hl.congr_fun (g := fun j : ℕ => kernel_conormal_eval n
      (P ((physicalVekuaCoeff E (j + 1) * ((j + 1 : ℕ) : ℂ)) • ((MF ^ j) (UF ((JF ^ (j + 1)) b)))) +
        Q (physicalVekuaCoeff E (j + 1) • ((MF ^ (j + 1)) (UF ((JF ^ j) b)))))) fun j => by
      symm
      simp only [kernel_conormal_eval_apply, P, Q, ContinuousLinearMap.comp_apply, map_add, map_smul, smul_eq_mul]
      have hterm := kernel_conormal_trace_term_fourier_derivative D b hbn hb1 j n
      simp only [map_add, map_smul, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at hterm
      linear_combination physicalVekuaCoeff E (j + 1) * hterm
    simpa only [P, Q, ContinuousLinearMap.comp_apply, kernel_conormal_eval_apply] using hl'.unique hr
  have hbase : boundaryFourier (TF (UF b)) = fromL2 (1 / 2 : ℝ) b := by
    rw [← fromL2_half_localConformalDiskHalfTrace,
      localConformalDiskHalfTrace_hardyExtension_eq_of_nonpositive D b hbn]
  simp only [localConformalVekuaRemainder_apply, map_sub, lp.coeFn_sub, Pi.sub_apply,
    map_add, lp.coeFn_add, Pi.add_apply, hbase] at hdiff
  have hdiff' := congrArg (fun z : ℂ => Complex.I * z) hdiff
  simp only [mul_sub, ← mul_assoc, Complex.I_mul_I, neg_one_mul] at hdiff'
  have hprin : normalizedConormalPrincipal b n =
      ((sobWeight n ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (-(n : ℂ) * fromL2 (1 / 2 : ℝ) b n) := by
    by_cases hn : 0 < n
    · simp only [normalizedConormal_principal_apply, hbn n hn, mul_zero, fromL2]
    · have habs : |(n : ℝ)| = -(n : ℝ) := abs_of_nonpos (by exact_mod_cast le_of_not_gt hn)
      have hw : sobWeight n ^ (-(1 / 2 : ℝ)) * sobWeight n ^ (-(1 / 2 : ℝ)) = (sobWeight n)⁻¹ := by
        rw [← Real.rpow_add (sobWeight_pos n), show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by ring, Real.rpow_neg_one]
      have hcast : ((|(n : ℝ)| / (1 + |(n : ℝ)|) : ℝ) : ℂ) = -(n : ℂ) * ((sobWeight n)⁻¹ : ℝ) := by
        rw [habs, sobWeight, habs]; push_cast; ring
      rw [normalizedConormal_principal_apply, fromL2, hcast, ← hw, Complex.ofReal_mul]; ring
  change normalizedConormalPrincipal b n +
    sobolevSmoothing 1 zero_le_one (conormalRemOp (by norm_num) hβF haF hgF E b) n = _
  rw [← localConformalVekuaCoordinateConormalRemainder_eq_conormalRemOp D E b hbn, sobolevSmoothing, diagOp_apply,
    localConformalVekuaCoordinateConormalRemainder, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, map_add, map_smul,
    lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hprin]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply, map_smul,
    lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  ring_nf at hdiff' ⊢
  rw [show sobWeight n ^ ((-1 : ℝ) / 2) = sobWeight n ^ (-(1 / 2 : ℝ)) by congr 1; ring]
  linear_combination -((sobWeight n ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * hdiff'

end CoordinateTerms

section DrivenCoordinates

variable (D : ConformalChart)
    {L : NNReal} (hΓLip : LipschitzWith L (physicalCircleTrace D.F))
    {E : ℝ} (hE : 0 < E)
    {W : ℝ → Ell2 →L[ℂ] Ell2} (hW : IsTransport (physicalCircleTrace D.F) E W)
    (g : ℝ → ℂ) (hg : MemLp g 2 (volume.restrict (Ioc 0 (2 * Real.pi))))
    (hO : observationAdj W g = 0)

local notation "ΓF" => physicalCircleTrace D.F
local notation "hΓF" => contDiff_physicalCircleTrace_of_neighborhood D.hR D.F (D.hFs.of_le (by simp))
local notation "bF" => physicalDrivenKernelInput hΓLip hΓF hW g hg hO
local notation "JF" => localConformalHardyPrimitive D
local notation "TF" => localConformalDiskH1Trace D.hR D.F D.hFs D.hL
local notation "VF" => localConformalVekuaH1 D
local notation "AF" => localConformalVekuaGradientA D
local notation "hβF" => localConformalVelocityCircle_isWL1_half D.hR D.F D.hFs
local notation "haF" => localConformalHardyPrimitiveMultiplier_isWL1 D.hR D.F D.hFs
local notation "hgF" => localConformalCenteredCircle_isWL1_half D.hR D.F D.hFs
local notation "NCF" => normalizedConormal hβF haF hgF

def physicalDrivenKernelCoordinateLoad : BoundaryL2 := hg.toLp g

private theorem kernel_conormal_volterra_eqOn {T : ℝ} {a f h : ℝ → ℂ}
    (he : EqOn f h (Icc 0 T)) (j : ℕ) :
    EqOn (volterraPrimitiveIterate a f j) (volterraPrimitiveIterate a h j) (Icc 0 T) := by
  induction j with
  | zero => exact he
  | succ j ih =>
    intro θ hθ
    exact intervalIntegral.integral_congr fun s hs => by
      rw [uIcc_of_le hθ.1] at hs; rw [ih (Icc_subset_Icc le_rfl hθ.2 hs)]

include hE in
theorem physicalDrivenKernelH1_normalizedConormal_eq_coordinateLoad :
    NCF (E : ℂ) bF = sobolevSmoothing (1 / 2 : ℝ) (by norm_num)
      (boundaryFourier (physicalDrivenKernelCoordinateLoad g hg)) := by
  have hbn := physicalDrivenKernelInput_nonpositive D hΓLip hE hW g hg hO
  have hb1 := fromL2_physicalDrivenKernelInput_isSobolevSeq_one hΓLip hΓF hW g hg hO
  have hJbn := localConformalHardyPrimitive_nonpositive D bF hbn
  have hJ1 : IsSobolevSeq 1 (fromL2 (1 / 2 : ℝ) (JF bF)) := by
    rw [← pow_one JF, fromL2_localConformalHardyPrimitive_pow]
    exact (antiPrimIter_bound (by norm_num : (0 : ℝ) ≤ 1)
      (physicalCircleTrace_fourier_weights_of_smooth_neighborhood D.hR D.F D.hFs).1 hb1 1).1
  have hprim : EqOn (hardyFourierTrace (normalizedHardyAverage (JF bF)))
      (volterraPrimitiveIterate (fun s => star (deriv ΓF s))
        (physicalDrivenGauge ΓF E (physicalDrivenVector W g) 0) 1) (Icc 0 (2 * Real.pi)) := fun θ hθ => by
    have hJ := localConformalHardyPrimitive_pow_volterra_of_H1 D bF hbn (isSobolevSeq_smul _ hb1) 1 θ
    simp only [pow_one] at hJ; rw [hJ]
    exact kernel_conormal_volterra_eqOn (fun s hs => by
      rw [hardyFourierTrace_physicalDrivenKernelInput, physicalDrivenPeriodicGauge_eqOn _ E W g hO 0 hs]) 1 hθ
  have hgradA : (TF (AF (D.F 1) (E : ℂ) bF) : ℝ → ℂ) =ᵐ[volume.restrict (Ioc 0 (2 * Real.pi))]
      physicalDrivenScaledRow E (physicalDrivenVector W g) 1 := by
    rw [localConformalVekuaGradientA_apply, map_smul]
    filter_upwards [Lp.coeFn_smul (-(E : ℂ) / 4) (TF (VF (D.F 1) (E : ℂ) (JF bF))),
      localConformalVekua_coordinate_trace_reconstruction_ae D (E : ℂ) (JF bF) hJbn hJ1,
      ae_restrict_mem measurableSet_Ioc] with θ hs ht hθ
    rw [hs]; simp only [Pi.smul_apply, smul_eq_mul, ht]
    have hθc := Ioc_subset_Icc_self hθ
    have hsum := localConformalVekuaBoundary_average_volterra_hasSum_of_H1 D (E : ℂ) (JF bF) hJbn hJ1 θ
    have hr := physicalDrivenScaledRow_eq_volterraVekua_of_intervalIntegrable hΓLip hΓF
      hE.le hW g (intervalIntegrable_boundary_of_memLp g hg) 1 hθc
    simp only [pow_one] at hr; rw [← hsum.tsum_eq, hr]
    congr 1; refine tsum_congr fun j => ?_
    rw [kernel_conormal_volterra_eqOn hprim j hθc]
    simp [physicalDrivenCentered, physicalCircleTrace, circleMap_zero]
  let A : BoundaryL2 := boundaryContinuousMultiplier (localConformalVelocityCircle D.F) (TF (AF (D.F 1) (E : ℂ) bF))
  have hA : (A : ℝ → ℂ) =ᵐ[volume.restrict (Ioc 0 (2 * Real.pi))]
      fun θ => deriv ΓF θ * physicalDrivenScaledRow E (physicalDrivenVector W g) 1 θ := by
    filter_upwards [boundaryContinuousMultiplier_ae (localConformalVelocityCircle D.F)
      (TF (AF (D.F 1) (E : ℂ) bF)), hgradA] with θ hm hr
    rw [hm, hr, localConformalVelocityCircle_apply D.hR D.F D.hFs]
  let d : BoundaryL2 := (2 : ℂ) • A - Complex.I • physicalDrivenKernelCoordinateLoad g hg
  have hd : (d : ℝ → ℂ) =ᵐ[volume.restrict (Ioc 0 (2 * Real.pi))]
      fun θ => 2 * deriv ΓF θ * physicalDrivenScaledRow E (physicalDrivenVector W g) 1 θ - Complex.I * g θ := by
    filter_upwards [Lp.coeFn_sub ((2 : ℂ) • A) (Complex.I • physicalDrivenKernelCoordinateLoad g hg),
      Lp.coeFn_smul (2 : ℂ) A, Lp.coeFn_smul Complex.I (physicalDrivenKernelCoordinateLoad g hg),
      hA, hg.coeFn_toLp] with θ hs h2 hi hA hg'
    rw [hs]; simp only [Pi.sub_apply, h2, hi, Pi.smul_apply, smul_eq_mul, hA]
    rw [show (physicalDrivenKernelCoordinateLoad g hg : ℝ → ℂ) θ = g θ from hg']; ring
  have hrow_mem : MemLp (fun θ => 2 * deriv ΓF θ *
      physicalDrivenScaledRow E (physicalDrivenVector W g) 1 θ - Complex.I * g θ)
      2 (volume.restrict (Ioc 0 (2 * Real.pi))) := by
    have hy := physicalDrivenVector_continuousOn_of_intervalIntegrable hW.1 g (intervalIntegrable_boundary_of_memLp g hg)
    exact (kernel_conormal_memLp ((continuousOn_const.mul (hΓF).continuous_deriv_one.continuousOn).mul
      (continuousOn_const.mul (physicalDrivenRow_continuousOn _ hy 1)))).sub (hg.const_mul Complex.I)
  have ht := physicalDrivenKernelH1_coordinate_trace_ae D hΓLip hE hW g hg hO
  apply lp.ext; funext n
  have hrow := fourierCoeffOn_of_ac_ae_hasDerivAt
    (physicalDrivenScaledRow_absolutelyContinuous_of_intervalIntegrable hΓLip hW g
      (intervalIntegrable_boundary_of_memLp g hg) 0) hrow_mem
    (physicalDrivenScaledRow_zero_ae_hasDerivAt_of_intervalIntegrable hΓLip hΓF hW g
      (intervalIntegrable_boundary_of_memLp g hg))
    (by simp [physicalDrivenScaledRow, physicalDrivenRow,
      physicalDrivenVector_zero, physicalDrivenVector_endpoint W g hO]) n
  rw [show physicalDrivenScaledRow E (physicalDrivenVector W g) 0 = physicalDrivenRow (physicalDrivenVector W g) 0
    from funext fun _ => by simp only [physicalDrivenScaledRow, pow_zero, one_mul]] at hrow
  have hf' : boundaryFourier d n = (Complex.I * (n : ℂ)) * boundaryFourier (TF (VF (D.F 1) (E : ℂ) bF)) n := by
    dsimp only [physicalDrivenKernelH1] at ht
    rw [kernel_conormal_coeff_ae d hd n, kernel_conormal_coeff_ae (TF (VF (D.F 1) (E : ℂ) bF)) ht n, hrow]; ring
  simp only [d, map_sub, map_smul, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at hf'
  have hi := congrArg (fun z : ℂ => Complex.I * z) hf'
  simp only [mul_sub, ← mul_assoc, Complex.I_mul_I, neg_one_mul] at hi
  rw [localConformalVekua_normalizedConormal_fourier D (E : ℂ) bF hbn hb1 n]
  change _ = ((sobWeight n ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * boundaryFourier (physicalDrivenKernelCoordinateLoad g hg) n
  dsimp only [A] at hi
  linear_combination -((sobWeight n ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * hi

end DrivenCoordinates

end PolyaNeumann

end
