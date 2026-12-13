module

public import RequestProject.LocalConformalRoughChartInjectivity
public import RequestProject.LocalConformalPeriodicBoundaryNull
public import RequestProject.LocalConformalNormalizedResidueBasis
public import RequestProject.FiniteFourierChartCompact
public import RequestProject.ReducedFormCentre

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace PolyaNeumann
open Set Metric Filter Topology ContinuousLinearMap
open scoped InnerProductSpace
local notation "H₀" => nonpositiveFourierSubspace

theorem exists_localConformal_normalized_reduced_boundary_bound
    (D : ConformalChart) {γ : ℝ → ℂ} (hγ : IsBoundaryParam D.Ω γ)
    {τ : ℝ → ℝ} {c : ℝ} (hτ : IsC1TraceReparam τ c)
    (hcoord : ∀ θ, D.F (circleMap 0 1 θ) = γ (τ θ))
    {L : NNReal} (hΓLip : LipschitzWith L (physicalCircleTrace D.F))
    (Ws : ℝ → ℝ → Ell2 →L[ℂ] Ell2) (hWs : ∀ E, IsTransport (physicalCircleTrace D.F) E (Ws E))
    {E₀ : ℝ} (hE₀ : 0 < E₀) (hcut : cutC (Ws E₀ (2 * Real.pi)) (basisVec 0) ≠ 0) :
    ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ ∀ E, 0 < E → |E - E₀| < δ →
      (∀ j, neumannEigenvalue D.Ω j ≠ ENNReal.ofReal E) →
      ∃ ℓ : L2Z →ₗ[ℂ] (Fin (originalNeumannMultiplicity D.Ω E₀) → ℂ),
        ∀ y : L2Z, ℓ y = 0 →
          -(A * ‖projObsDual (Ws E) y‖ ^ 2) ≤
            (⟪y, normalizedPeriodicBoundaryFamily (localConformalDiskHalfTrace D.hR D.F D.hFs D.hL) Ws E y⟫_ℂ).re := by
  let QF := localConformalDiskHalfTrace D.hR D.F D.hFs D.hL
  let NF := normalizedConormal (localConformalVelocityCircle_isWL1_half D.hR D.F D.hFs)
    (localConformalHardyPrimitiveMultiplier_isWL1 D.hR D.F D.hFs)
    (localConformalCenteredCircle_isWL1_half D.hR D.F D.hFs)
  obtain ⟨d, u, v, _, hv, hinjS, Vchart, hVchart, hchart, _⟩ :=
    exists_localConformal_fixed_fourier_complement_projectedObservation_injective D hΓLip hE₀ (hWs E₀) hcut
  let T : H₀ᗮ →L[ℂ] L2Z := finiteFourierChart u v
  let J : ℝ → H₀ →L[ℂ] L2Z := fun E => (NF (E : ℂ)).comp (H₀).subtypeL
  let P : ℝ → L2Z →L[ℂ] L2Z := normalizedPeriodicBoundaryFamily QF Ws
  let Preg : ℝ → L2Z →L[ℂ] L2Z := normalizedPeriodicRegularFamily QF E₀ Ws
  let S : ℝ → L2Z →L[ℂ] Ell2 := fun E => projObsDual (Ws E)
  let w := normalizedNeumannResonanceMode QF D.hb D.hL hE₀.le
  obtain ⟨Vcomp, hVcomp, hcomp, _⟩ := h1ComplementForm_isUnit_near D.hb D.hL hE₀.le
  have hcutCont : ContinuousAt (fun E => cutC (Ws E (2 * Real.pi)) (basisVec 0)) E₀ :=
    (((continuous_eval_const (basisVec 0)).tendsto _).comp
      (((ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := Ell2) (F := Ell2)).continuous.tendsto _).comp
        (tendsto_transport_energy hΓLip hWs E₀ ⟨Real.two_pi_pos.le, le_rfl⟩))).sub tendsto_const_nhds
  let Vbase : Set ℝ := Vchart ∩ Vcomp ∩ {E | cutC (Ws E (2 * Real.pi)) (basisVec 0) ≠ 0}
  have hVbase : Vbase ∈ 𝓝 E₀ := inter_mem (inter_mem hVchart hVcomp) (hcutCont.eventually_ne hcut)
  let U : Set ℝ := {E | E ∈ Vbase ∧ 0 < E ∧ ∀ j, neumannEigenvalue D.Ω j ≠ ENNReal.ofReal E}
  have hbase (E : ℝ) (hEU : E ∈ U) := localConformal_correctedRemainderMatrix_summable D.hR D.F D.hFs hΓLip (hWs E) hEU.1.2
  have hΓ2 : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) (physicalCircleTrace D.F) :=
    (contDiff_physicalCircleTrace_four_of_neighborhood D.hR D.F (D.hFs.of_le (WithTop.coe_le_coe.mpr le_top))).of_le (by norm_num)
  obtain ⟨B, hB⟩ := hΓ2.deriv'.contDiffOn.exists_lipschitzOnWith (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
    (convex_Icc 0 (2 * Real.pi)) isCompact_Icc
  have hΓ' : ∀ x ∈ Icc 0 (2 * Real.pi), ∀ y ∈ Icc 0 (2 * Real.pi),
      ‖deriv (physicalCircleTrace D.F) x - deriv (physicalCircleTrace D.F) y‖ ≤ B * |x - y| := fun x hx y hy => by
    simpa only [dist_eq_norm, Real.norm_eq_abs] using hB.dist_le_mul x hx y hy
  have hu₀ := h1ComplementForm_isUnit D.hb D.hL hE₀.le
  have hbase₀ := localConformal_correctedRemainderMatrix_summable D.hR D.F D.hFs hΓLip (hWs E₀) hcut
  obtain ⟨Kcomp, hKcomp, hreg⟩ := localConformal_finiteFourierChart_regular_compression
    D.hR D.F D.hFs D.hb D.hL D.hhol D.hinj D.hC D.e D.he D.hsource D.hes hE₀.le hu₀ (Ws E₀) hbase₀ u v
  obtain ⟨A, hA, V, hV, hbound⟩ := chart_reduced_boundary_bound_on_energy_set H₀ J T E₀ U
    (fun E hEU => hchart E hEU.1.1.1) P Preg S w
    (fun E hEU => normalizedPeriodicBoundaryFamily_isSelfAdjoint QF Ws hΓLip (hWs E) (hbase E hEU))
    (fun E hEU => localConformalPeriodicBoundaryNull_comp_subtype D hγ hτ hcoord Ws hEU.2.1.le hEU.2.2 hΓLip (hWs E) hEU.1.2)
    (fun E hEU => ContinuousLinearMap.ext fun b =>
      localConformalVekuaForward_projObsDual_eq_zero D E hEU.2.1.le hΓLip (hWs E) (b : L2Z) b.property)
    (fun E hEU => by
      change normalizedPeriodicBoundaryFamily QF Ws E = _
      rw [normalizedPeriodicBoundaryFamily_eq_pole_add_regular QF D.hb D.hL Ws hE₀.le
        (h1HelmholtzForm_isUnit D.hb D.hL hEU.2.1.le hEU.2.2) (hcomp E hEU.1.1.2),
        normalizedNeumannResidue_eq_original_basis QF D.hb D.hL hE₀.le])
    (continuousAt_normalizedPeriodicRegularFamily QF hu₀ hΓLip hΓ' hWs hcut)
    (tendsto_projObsDual_energy hΓLip hWs E₀ hcut) 4 (by norm_num) Kcomp hKcomp
    (by change adjoint T ∘L normalizedPeriodicRegularFamily QF E₀ Ws E₀ ∘L T = _
        rw [normalizedPeriodicRegularFamily_eq QF E₀ E₀ Ws hbase₀]; exact hreg)
    (fun z _ hz => hinjS (by change projObsDual (Ws E₀) (T z) = projObsDual (Ws E₀) (T 0); rw [map_zero, map_zero]; exact hz))
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hV hVbase)
  refine ⟨A, δ, hA, hδ, fun E hE hnear hnr => ?_⟩
  obtain ⟨hEV, hEbase⟩ := hδsub (mem_ball.mpr (by simpa only [Real.dist_eq] using hnear))
  exact hbound E hEV ⟨hEbase, hE, hnr⟩

end PolyaNeumann
end
