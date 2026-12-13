module

public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Algebra.Lie.OfAssociative
public import RequestProject.RoughVekuaTransport
public import RequestProject.LocalConformalRoughHardySupport
public import RequestProject.LocalConformalReducedCoercivity
public import RequestProject.LocalConformalFourierComplement
public import RequestProject.LocalConformalRoughGaugeRegularity

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace PolyaNeumann

open Set MeasureTheory Filter Metric
open scoped Topology InnerProductSpace ComplexConjugate

local notation "μB" => volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))
local notation "H₀" => nonpositiveFourierSubspace

theorem exists_localConformal_fixed_fourier_complement_projectedObservation_injective
    (D : ConformalChart) {L : NNReal} (hΓLip : LipschitzWith L (physicalCircleTrace D.F))
    {E₀ : ℝ} (hE₀ : 0 < E₀) {W : ℝ → Ell2 →L[ℂ] Ell2}
    (hW : IsTransport (physicalCircleTrace D.F) E₀ W)
    (hcut : cutC (W (2 * Real.pi)) (basisVec 0) ≠ 0) :
    ∃ (d : ℕ) (u : Fin d → H₀ᗮ) (v : Fin d → L2Z),
      (∀ r, (Function.support ((u r : L2Z) : ℤ → ℂ)).Finite) ∧
      (∀ r, (Function.support (v r : ℤ → ℂ)).Finite) ∧
      Function.Injective ((projObsDual W).comp (finiteFourierChart u v)) ∧
      ∃ U ∈ 𝓝 E₀,
        (∀ E ∈ U, IsUnit ((normalizedConormal (localConformalVelocityCircle_isWL1_half D.hR D.F D.hFs)
          (localConformalHardyPrimitiveMultiplier_isWL1 D.hR D.F D.hFs)
          (localConformalCenteredCircle_isWL1_half D.hR D.F D.hFs) (E : ℂ)).comp (H₀).subtypeL ∘L (H₀).orthogonalProjection +
          (finiteFourierChart u v) ∘L H₀ᗮ.orthogonalProjection)) ∧
        ContinuousOn (fun E : ℝ => Ring.inverse
          ((normalizedConormal (localConformalVelocityCircle_isWL1_half D.hR D.F D.hFs)
            (localConformalHardyPrimitiveMultiplier_isWL1 D.hR D.F D.hFs)
            (localConformalCenteredCircle_isWL1_half D.hR D.F D.hFs) (E : ℂ)).comp (H₀).subtypeL ∘L (H₀).orthogonalProjection +
            (finiteFourierChart u v) ∘L H₀ᗮ.orthogonalProjection)) U := by
  obtain ⟨d, u, v, hu, hv, U, hU, hunit, hcont⟩ :=
    exists_localConformal_fixed_fourier_complement_of_cutC_ne_zero D hE₀.le hW hcut
  refine ⟨d, u, v, hu, hv, ?_, U, hU, hunit, hcont⟩
  intro z z' heq
  suffices h0 : z - z' = 0 from sub_eq_zero.mp h0
  set w := z - z'
  have hobs : projObsDual W (finiteFourierChart u v w) = 0 := by
    rw [map_sub, map_sub]
    change (projObsDual W).comp (finiteFourierChart u v) z - (projObsDual W).comp (finiteFourierChart u v) z' = 0
    rw [heq, sub_self]
  let y : L2Z := finiteFourierChart u v w
  have hΓ : ContDiff ℝ 1 (physicalCircleTrace D.F) := contDiff_physicalCircleTrace_of_neighborhood D.hR D.F (D.hFs.of_le (by simp))
  obtain ⟨α, _, hαT⟩ := roughVekuaRegularCorrection_exists_periodic_of_projObsDual_eq_zero hΓLip hΓ hW y hobs
  have hH2 := roughVekuaGauge_zero_memLp hΓLip hΓ hW (roughNormalizedPrimitive y) (roughNormalizedMean y) α
  have hHn := localConformal_physicalMoments_nonpositive_of_memLp_of_smoothInverse
    D.hR D.F D.hFs D.hb D.hL D.hhol D.e D.he D.hsource D.hes _ hH2 fun k => by
      simpa only [physicalDrivenMoment, physicalDrivenCentered, map_sub, mul_assoc] using
        roughVekuaGauge_physicalMoment_eq_zero hΓLip hΓ hW hE₀ (roughNormalizedPrimitive y) (roughNormalizedMean y) α hαT 0 k
  have hK2 := roughVekuaGauge_regular_memLp hΓLip hΓ hW (roughNormalizedPrimitive y) (roughNormalizedMean y) α 0
  have hK1 := roughVekuaGauge_regular_isSobolevSeq_one hΓLip hΓ hW (roughNormalizedPrimitive y) (roughNormalizedMean y) α hαT
  have hpos1 : IsSobolevSeq 1 (posProj (boundaryFourier (roughNormalizedPrimitive y)) : ℤ → ℂ) := by
    let H := hH2.toLp _; let K := hK2.toLp _
    have hsplit : H = -Complex.I • roughNormalizedPrimitive y + K := by
      apply Lp.ext
      filter_upwards [hH2.coeFn_toLp, hK2.coeFn_toLp, Lp.coeFn_add (-Complex.I • roughNormalizedPrimitive y) K,
        Lp.coeFn_smul (-Complex.I) (roughNormalizedPrimitive y)] with θ hh hk ha hm
      rw [hh, ha, Pi.add_apply, hm, Pi.smul_apply, smul_eq_mul, hk]
      exact roughVekuaGauge_zero_split (roughNormalizedPrimitive y) (roughNormalizedMean y) α θ
    have hzero : posProj (boundaryFourier H) = 0 := lp.ext <| funext fun n => by
      by_cases hn : 0 < n
      · dsimp only [H]
        simp only [posProj, diagOp_apply, if_pos hn, boundaryFourier_apply,
          fourierCoeffOn_congr_ae Real.two_pi_pos hH2.coeFn_toLp, hHn n hn, mul_zero, lp.coeFn_zero, Pi.zero_apply]
      · simp only [posProj, diagOp_apply, if_neg hn, zero_mul, lp.coeFn_zero, Pi.zero_apply]
    have hs := congrArg (fun B : BoundaryL2 => posProj (boundaryFourier B)) hsplit
    rw [hzero, map_add, map_smul, map_add, map_smul] at hs
    have hi := congrArg (fun B : L2Z => Complex.I • B) hs
    simp only [smul_zero, smul_add, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul] at hi
    have hp : posProj (boundaryFourier (roughNormalizedPrimitive y)) = -Complex.I • posProj (boundaryFourier K) := by
      simpa only [neg_smul] using eq_neg_of_add_eq_zero_left hi.symm
    have hKB : IsSobolevSeq 1 (boundaryFourier K : ℤ → ℂ) := by
      have heq : (boundaryFourier K : ℤ → ℂ) = (Real.sqrt (2 * Real.pi) : ℂ) •
          fourierCoeffOn Real.two_pi_pos (physicalDrivenGauge (physicalCircleTrace D.F) E₀
            (roughVekuaRegularCorrection (physicalCircleTrace D.F) E₀ W (roughNormalizedPrimitive y) (roughNormalizedMean y) α) 0) :=
        funext fun n => by rw [boundaryFourier_apply, fourierCoeffOn_congr_ae Real.two_pi_pos hK2.coeFn_toLp]; rfl
      rw [heq]; exact isSobolevSeq_smul _ hK1
    change posProj (boundaryFourier (roughNormalizedPrimitive y)) ∈ fourierSobolevSubmodule 1
    rw [hp]; exact (fourierSobolevSubmodule 1).smul_mem _ (isSobolevSeq_posProj hKB)
  exact localConformal_fixed_complement_half_regular_kernel_eq_zero D hΓLip hE₀ hW (finiteFourierChart u v)
    (hunit E₀ (mem_of_mem_nhds hU)) w (finiteFourierChart_half_of_rough_primitive_pos_one u v hv w hpos1).1 hobs

end PolyaNeumann

end
