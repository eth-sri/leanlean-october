module

public import RequestProject.LocalConformalVekuaTransport
public import RequestProject.LocalConformalHardySubspace
public import RequestProject.LocalConformalRadialVekua
public import RequestProject.ObservationLp
public import RequestProject.ReducedForm

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace PolyaNeumann

open Set MeasureTheory Filter
open scoped Topology InnerProductSpace

def halfRegularCoordinateLoad (y : L2Z) (hy : IsSobolevSeq (1 / 2 : ℝ) (y : ℤ → ℂ)) : BoundaryL2 :=
  boundaryFourier.symm (sobVec (1 / 2 : ℝ) (y : ℤ → ℂ) hy)

theorem halfRegularCoordinateLoad_normalized (y : L2Z) (hy : IsSobolevSeq (1 / 2 : ℝ) (y : ℤ → ℂ)) :
    sobolevSmoothing (1 / 2 : ℝ) (by norm_num) (boundaryFourier (halfRegularCoordinateLoad y hy)) = y := by
  rw [halfRegularCoordinateLoad, boundaryFourier.apply_symm_apply]
  apply lp.ext; funext n
  exact congrFun (fromL2_sobVec (1 / 2 : ℝ) (y : ℤ → ℂ) hy) n

local notation "H₀" => nonpositiveFourierSubspace

theorem localConformal_fixed_complement_half_regular_kernel_eq_zero
    (D : ConformalChart) {L : NNReal} (hΓLip : LipschitzWith L (physicalCircleTrace D.F))
    {E : ℝ} (hE : 0 < E) {W : ℝ → Ell2 →L[ℂ] Ell2} (hW : IsTransport (physicalCircleTrace D.F) E W)
    (T : H₀ᗮ →L[ℂ] L2Z)
    (hunit : IsUnit ((normalizedConormal (localConformalVelocityCircle_isWL1_half D.hR D.F D.hFs)
      (localConformalHardyPrimitiveMultiplier_isWL1 D.hR D.F D.hFs)
      (localConformalCenteredCircle_isWL1_half D.hR D.F D.hFs) (E : ℂ)).comp (H₀).subtypeL ∘L
        (H₀).orthogonalProjection + T ∘L H₀ᗮ.orthogonalProjection))
    (z : H₀ᗮ) (hz : IsSobolevSeq (1 / 2 : ℝ) (T z : ℤ → ℂ))
    (hobs : projObsDual W (T z) = 0) : z = 0 := by
  let g : BoundaryL2 := halfRegularCoordinateLoad (T z) hz
  have hproj : cutProj (cutC (W (2 * Real.pi)) (basisVec 0)) (observationAdj W (g : ℝ → ℂ)) = 0 := by
    have h := projObsDual_boundary_normalized hΓLip hW g
    rw [halfRegularCoordinateLoad_normalized, map_smul, hobs, smul_zero] at h; exact h.symm
  let c : Ell2 := cutC (W (2 * Real.pi)) (basisVec 0)
  let α : ℂ := (((‖c‖ ^ 2 : ℝ) : ℂ)⁻¹ * ⟪c, observationAdj W (g : ℝ → ℂ)⟫_ℂ)
  let t : ℂ := -Complex.I * α
  let r : BoundaryL2 := localConformalRadialCoordinateLoad D.F hΓLip E
  have hspan : observationAdj W (g : ℝ → ℂ) = α • c := by
    simp only [cutProj, ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply,
      ContinuousLinearMap.smul_apply, InnerProductSpace.rankOne_apply, smul_smul] at hproj
    exact sub_eq_zero.mp hproj
  have hrad : observationAdj W (r : ℝ → ℂ) = Complex.I • c :=
    localConformalRadialCoordinateLoad_observationAdj D.F hΓLip hW
  let g₀ : BoundaryL2 := g - t • r
  have hO : observationAdj W (g₀ : ℝ → ℂ) = 0 := by
    have hsub : observationAdj W (g₀ : ℝ → ℂ) = observationAdj W (g : ℝ → ℂ) - t • observationAdj W (r : ℝ → ℂ) := by
      have hg := integrable_boundary_observation_load hΓLip hW g
      have hr := integrable_boundary_observation_load hΓLip hW r
      rw [observationAdj, observationAdj, observationAdj, intervalIntegral.integral_of_le Real.two_pi_pos.le,
        intervalIntegral.integral_of_le Real.two_pi_pos.le, intervalIntegral.integral_of_le Real.two_pi_pos.le]
      calc _ = ∫ θ in Ioc (0 : ℝ) (2 * Real.pi),
            g θ • ContinuousLinearMap.adjoint (W θ) (basisVec 0) -
              t • (r θ • ContinuousLinearMap.adjoint (W θ) (basisVec 0)) := by
            apply integral_congr_ae
            filter_upwards [Lp.coeFn_sub g (t • r), Lp.coeFn_smul t r] with θ hs ht
            dsimp only [g₀]
            simp only [hs, ht, Pi.sub_apply, Pi.smul_apply, sub_smul, smul_smul, smul_eq_mul]
        _ = _ := by
            have hsp := integral_sub hg (hr.smul t)
            simp only [Pi.smul_apply] at hsp; rw [integral_smul] at hsp; simpa only [smul_smul] using hsp
    have hti : t * Complex.I = α := by dsimp only [t]; linear_combination -α * Complex.I_sq
    rw [hsub, hspan, hrad, smul_smul, hti, sub_self]
  let hΓF := contDiff_physicalCircleTrace_of_neighborhood D.hR D.F (D.hFs.of_le (WithTop.coe_le_coe.mpr le_top))
  let b₀ : L2Z := physicalDrivenKernelInput hΓLip hΓF hW (g₀ : ℝ → ℂ) (Lp.memLp g₀) hO
  have hb₀ : IsNonpositiveFourierSupport b₀ :=
    physicalDrivenKernelInput_nonpositive D hΓLip hE hW (g₀ : ℝ → ℂ) (Lp.memLp g₀) hO
  let NF := normalizedConormal (localConformalVelocityCircle_isWL1_half D.hR D.F D.hFs)
    (localConformalHardyPrimitiveMultiplier_isWL1 D.hR D.F D.hFs)
    (localConformalCenteredCircle_isWL1_half D.hR D.F D.hFs)
  have hNC₀ : NF (E : ℂ) b₀ = sobolevSmoothing (1 / 2 : ℝ) (by norm_num) (boundaryFourier g₀) := by
    simpa only [b₀, physicalDrivenKernelCoordinateLoad, Lp.toLp_coeFn] using
      physicalDrivenKernelH1_normalizedConormal_eq_coordinateLoad D hΓLip hE hW (g₀ : ℝ → ℂ) (Lp.memLp g₀) hO
  have hNCr : NF (E : ℂ) radialVekuaInput = sobolevSmoothing (1 / 2 : ℝ) (by norm_num) (boundaryFourier r) :=
    localConformalRadial_normalizedConormal_eq_coordinateLoad D hΓLip hE
  let a : H₀ := ⟨b₀ + t • radialVekuaInput, fun n hn => by
    simp only [lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, hb₀ n hn,
      radialVekuaInput_nonpositive n hn, smul_zero, add_zero]⟩
  have heq : T z = (NF (E : ℂ)).comp (H₀).subtypeL a := by
    change T z = NF (E : ℂ) (b₀ + t • radialVekuaInput)
    rw [map_add, map_smul, hNC₀, hNCr]
    dsimp only [g₀]; rw [map_sub, map_smul, map_sub, map_smul, sub_add_cancel]
    exact (halfRegularCoordinateLoad_normalized (T z) hz).symm
  have hinj : Function.Injective ((NF (E : ℂ)).comp (H₀).subtypeL ∘L (H₀).orthogonalProjection +
      T ∘L H₀ᗮ.orthogonalProjection) := by
    obtain ⟨u, hu⟩ := hunit; rw [← hu]
    intro x y hxy
    simpa only [← ContinuousLinearMap.mul_apply, Units.inv_mul, ContinuousLinearMap.one_apply] using
      congrArg (fun w : L2Z => (↑u⁻¹ : L2Z →L[ℂ] L2Z) w) hxy
  exact (chart_range_inter_eq_zero H₀ ((NF (E : ℂ)).comp (H₀).subtypeL) T hinj a z heq).1

end PolyaNeumann

end
