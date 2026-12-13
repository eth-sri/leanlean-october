module

public import RequestProject.LocalConformalNormalizedResidueBasis
public import RequestProject.HerglotzReparam
public import RequestProject.ObservationLp
public import RequestProject.PhysicalHardyWeights
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace PolyaNeumann

open Set MeasureTheory Filter Metric Real
open scoped InnerProductSpace ComplexConjugate Topology

local notation "μB" => volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))

theorem exists_uniform_originalHerglotz_bound_of_normalized
    {R C : ℝ} (hR : 1 < R) (F : ℂ → ℂ) (hFs : ContDiffOn ℝ (⊤ : ℕ∞) F (ball (0 : ℂ) R))
    (hb : Bornology.IsBounded (F '' ball (0 : ℂ) 1)) (hL : IsLipschitzDomain (F '' ball (0 : ℂ) 1))
    (hhol : DifferentiableOn ℂ F (ball (0 : ℂ) 1)) (hinj : InjOn F (ball (0 : ℂ) 1))
    (hC : ∀ z ∈ ball (0 : ℂ) 1, 1 ≤ C * ‖deriv F z‖ ^ 2)
    {γ : ℝ → ℂ} (hγ : IsBoundaryParam (F '' ball (0 : ℂ) 1) γ)
    {τ : ℝ → ℝ} {c : ℝ} (hτ : IsC1TraceReparam τ c) (hcoord : ∀ θ, F (circleMap 0 1 θ) = γ (τ θ))
    {KΓ : NNReal} (hΓLip : LipschitzWith KΓ (physicalCircleTrace F))
    (Ws : ℝ → ℝ → Ell2 →L[ℂ] Ell2) (hWs : ∀ E, IsTransport (physicalCircleTrace F) E (Ws E))
    (E₀ : ℝ) (hc : cutC (Ws E₀ (2 * Real.pi)) (basisVec 0) ≠ 0)
    (hbound : ∃ A₀ δ₀ : ℝ, 0 < A₀ ∧ 0 < δ₀ ∧ ∀ E, 0 < E → |E - E₀| < δ₀ →
      (∀ j, neumannEigenvalue (F '' ball (0 : ℂ) 1) j ≠ ENNReal.ofReal E) →
      ∃ ℓ : L2Z →ₗ[ℂ] (Fin (originalNeumannMultiplicity (F '' ball (0 : ℂ) 1) E₀) → ℂ),
        ∀ b : L2Z, ℓ b = 0 → -(A₀ * ‖projObsDual (Ws E) b‖ ^ 2) ≤
          (⟪b, normalizedPeriodicBoundaryFamily (localConformalDiskHalfTrace hR F hFs hL) Ws E b⟫_ℂ).re) :
    ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ ∀ E, 0 < E → |E - E₀| < δ →
      (∀ j, neumannEigenvalue (F '' ball (0 : ℂ) 1) j ≠ ENNReal.ofReal E) →
      ∀ Wγ : ℝ → Ell2 →L[ℂ] Ell2, IsTransport γ E Wγ →
        ∃ L : (ℝ → ℂ) →ₗ[ℂ] (Fin (originalNeumannMultiplicity (F '' ball (0 : ℂ) 1) E₀) → ℂ),
          ∀ a, IsDirDensity a → L a = 0 →
            -(A * ‖observationAdj Wγ (herglotzConormal (Real.sqrt E) a γ)‖ ^ 2) ≤
              herglotzForm Wγ γ E a := by
  let ΩF := F '' ball (0 : ℂ) 1
  let ΓF := physicalCircleTrace F
  let QF := localConformalDiskHalfTrace hR F hFs hL
  obtain ⟨A₀, δ₀, hA₀, hδ₀, hnormalized⟩ := hbound
  have hB : ∀ᶠ E in 𝓝 E₀, ‖cutBE (Ws E)‖ ≤ ‖cutBE (Ws E₀)‖ + 1 :=
    ((tendsto_cutBE_energy hΓLip hWs E₀ hc).norm.eventually (gt_mem_nhds (by linarith))).mono fun _ h => h.le
  obtain ⟨ρ, hρ, hsub⟩ := Metric.mem_nhds_iff.mp ((eventually_cutC_ne hΓLip hWs E₀ hc).and hB)
  have hΓ2 : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) ΓF :=
    (contDiff_physicalCircleTrace_four_of_neighborhood hR F (hFs.of_le (WithTop.coe_le_coe.mpr le_top))).of_le (by norm_num)
  obtain ⟨M, hM⟩ := hΓ2.deriv'.contDiffOn.exists_lipschitzOnWith (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
    (convex_Icc 0 (2 * Real.pi)) isCompact_Icc
  have hdiff : ∀ x ∈ Icc 0 (2 * Real.pi), ∀ y ∈ Icc 0 (2 * Real.pi), ‖deriv ΓF x - deriv ΓF y‖ ≤ M * |x - y| :=
    fun x hx y hy => by simpa only [dist_eq_norm, Real.norm_eq_abs] using hM.dist_le_mul x hx y hy
  let B := ‖cutBE (Ws E₀)‖ + 1
  refine ⟨A₀ / (2 * Real.pi) + B, min δ₀ ρ, add_pos (div_pos hA₀ Real.two_pi_pos) (by positivity), lt_min hδ₀ hρ,
    fun E hE hnear hnr Wγ hWγ => ?_⟩
  obtain ⟨hcE, hBE⟩ := hsub (mem_ball.mpr (by simpa only [Real.dist_eq] using lt_of_lt_of_le hnear (min_le_right δ₀ ρ)))
  obtain ⟨ℓ, hℓ⟩ := hnormalized E hE (lt_of_lt_of_le hnear (min_le_left δ₀ ρ)) hnr
  let hconLin : dirDensities →ₗ[ℂ] BoundaryL2 :=
    { toFun := fun a => herglotzConormalL2 hγ a.property (Real.sqrt E)
      map_add' := fun a b => Lp.ext (by
        filter_upwards [herglotzConormalL2_ae hγ (a + b).property (Real.sqrt E),
          herglotzConormalL2_ae hγ a.property (Real.sqrt E), herglotzConormalL2_ae hγ b.property (Real.sqrt E),
          Lp.coeFn_add (herglotzConormalL2 hγ a.property (Real.sqrt E)) (herglotzConormalL2 hγ b.property (Real.sqrt E))]
          with θ hab ha hb hs
        rw [hab, hs]; simp only [Pi.add_apply, ha, hb]
        exact congrFun (herglotzConormal_add_density a.property b.property (Real.sqrt E) γ) θ)
      map_smul' := fun c a => Lp.ext (by
        filter_upwards [herglotzConormalL2_ae hγ (c • a).property (Real.sqrt E),
          herglotzConormalL2_ae hγ a.property (Real.sqrt E),
          Lp.coeFn_smul c (herglotzConormalL2 hγ a.property (Real.sqrt E))] with θ hca ha hs
        simp only [RingHom.id_apply]; rw [hca, hs]; simp only [Pi.smul_apply, ha, smul_eq_mul]
        exact congrFun (herglotzConormal_smul_density a.property c (Real.sqrt E) γ) θ) }
  let hrepLin : BoundaryL2 →ₗ[ℂ] BoundaryL2 :=
    { toFun := traceReparamConormalL2 hτ
      map_add' := fun g h => Lp.ext (by
        filter_upwards [traceReparamConormalL2_ae hτ (g + h), traceReparamConormalL2_ae hτ g,
          traceReparamConormalL2_ae hτ h, Lp.coeFn_add (traceReparamConormalL2 hτ g) (traceReparamConormalL2 hτ h),
          isC1TraceReparam_ae_comp hτ (Lp.coeFn_add g h)] with θ hab hg hh hs hc'
        rw [hab, hs]; simp only [Pi.add_apply, hg, hh, hc', smul_add])
      map_smul' := fun a g => Lp.ext (by
        filter_upwards [traceReparamConormalL2_ae hτ (a • g), traceReparamConormalL2_ae hτ g,
          Lp.coeFn_smul a (traceReparamConormalL2 hτ g),
          isC1TraceReparam_ae_comp hτ (Lp.coeFn_smul a g)] with θ hag hg hs hc'
        simp only [RingHom.id_apply]; rw [hag, hs]; simp only [Pi.smul_apply, hg, hc']
        exact smul_comm (deriv τ θ) a (g (τ θ))) }
  obtain ⟨L, hLext⟩ := LinearMap.exists_extend
    (ℓ.comp (((sobolevSmoothing (1 / 2 : ℝ) (by norm_num)).toLinearMap.comp
      (boundaryFourier.toLinearMap.comp hrepLin)).comp hconLin))
  obtain ⟨Kγ, hKγ⟩ := hγ.lipschitz; obtain ⟨Kτ, hKτ⟩ := hτ.lipschitz
  have hΓ : ΓF = γ ∘ τ := funext hcoord
  have hWcomp : IsTransport (γ ∘ τ) E (Ws E) := hΓ ▸ hWs E
  refine ⟨L, herglotz_density_lower_bound_of_comp hKγ (by simpa only [zero_add] using hγ.periodic 0)
    hτ.monotone hKτ hτ.zero hτ.endpoint hWγ hWcomp L ?_⟩
  rw [← hΓ]; intro a ha hLa
  have hbase := summable_correctedRemainderMatrix (δ := 0) (s := 0) hΓLip hdiff (hWs E) hcE (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hclosed : ΓF (2 * Real.pi) = ΓF 0 := by simpa only [zero_add] using physicalCircleTrace_periodic F 0
  let b := localConformalBoundaryLoad hτ (herglotzConormalL2 hγ ha (Real.sqrt E))
  have hobs : (Real.sqrt (2 * Real.pi) : ℂ) • projObsDual (Ws E) b =
      cutProj (cutC (Ws E (2 * Real.pi)) (basisVec 0)) (observationAdj (Ws E) (herglotzConormal (Real.sqrt E) a ΓF)) := by
    dsimp only [b]; rw [localConformalHerglotzBoundaryLoad_eq_coordinateLoad F hγ hτ hcoord hΓLip ha, ← map_smul]
    have h := projObsDual_boundary_normalized hΓLip (hWs E) (localConformalHerglotzCoordinateLoad F hΓLip ha (Real.sqrt E))
    have hae : observationAdj (Ws E) (localConformalHerglotzCoordinateLoad F hΓLip ha (Real.sqrt E) : ℝ → ℂ) =
        observationAdj (Ws E) (herglotzConormal (Real.sqrt E) a ΓF) := by
      rw [observationAdj, observationAdj, intervalIntegral.integral_of_le Real.two_pi_pos.le,
        intervalIntegral.integral_of_le Real.two_pi_pos.le]
      exact integral_congr_ae (by filter_upwards [localConformalHerglotzCoordinateLoad_ae F hΓLip ha (Real.sqrt E)] with θ hθ; rw [hθ])
    rwa [hae] at h
  have hnorm_sq : ‖projObsDual (Ws E) b‖ ^ 2 =
      ‖cutProj (cutC (Ws E (2 * Real.pi)) (basisVec 0)) (observationAdj (Ws E) (herglotzConormal (Real.sqrt E) a ΓF))‖ ^ 2 /
        (2 * Real.pi) := by
    apply (eq_div_iff Real.two_pi_pos.ne').mpr
    have hn := congrArg (fun v : Ell2 => ‖v‖ ^ 2) hobs
    rw [mul_comm]
    simpa only [norm_smul, Complex.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt Real.two_pi_pos.le] using hn
  have hinner : ⟪b, normalizedPeriodicBoundaryFamily QF Ws E b⟫_ℂ =
      l2Inner (herglotzConormal (Real.sqrt E) a ΓF)
        (periodicP (Ws E) (fun θ => herglotzWave (Real.sqrt E) a (ΓF θ)) (herglotzConormal (Real.sqrt E) a ΓF)) := by
    have hunit := h1HelmholtzForm_isUnit hb hL hE.le hnr
    rw [normalizedPeriodicBoundaryFamily_eq_regular_at_nonresonant_reference QF hb hL Ws hE.le hunit,
      normalizedPeriodicRegularFamily_eq QF E E Ws hbase]
    dsimp only [b]
    rw [normalizedPeriodicRegularOperator_herglotz_eq hR F hFs hb hL hhol hinj hC hγ hτ hcoord hΓLip hE.le (hWs E) hcE ha hbase,
      h1Resonant_starProjection_eq_zero_of_form_isUnit hunit, map_zero, smul_zero, sub_zero,
      inner_smul_right, ContinuousLinearMap.adjoint_inner_right]
    have h1 : (Real.sqrt (2 * Real.pi) : ℂ) * ⟪projObsDual (Ws E) b, regularHerglotzObservationVector (γ := ΓF) E (Ws E) ha⟫_ℂ =
        ⟪observationAdj (Ws E) (herglotzConormal (Real.sqrt E) a ΓF), regularHerglotzObservationVector (γ := ΓF) E (Ws E) ha⟫_ℂ := by
      rw [← Complex.conj_ofReal, ← inner_smul_left, hobs, inner_cutProj_left,
        regularHerglotzObservationVector_cutProj hΓLip hclosed (hWs E) hcE ha]
    rw [h1]
    obtain ⟨hgm, _, hgB⟩ := herglotzConormal_bounded ha.intervalIntegrable (Real.sqrt E) hΓLip
    rw [inner_observationAdj (hWs E).1 hgm hgB, l2Inner]
    exact intervalIntegral.integral_congr fun θ hθ => by
      rw [uIcc_of_le Real.two_pi_pos.le] at hθ
      change _ = conj (herglotzConormal (Real.sqrt E) a ΓF θ) * periodicP (Ws E) _ _ θ
      rw [periodicP_herglotz_eq_regularObservation hΓLip hclosed (hWs E) ha hθ]
  have hbnd := hℓ b ((congrArg (fun T => T ⟨a, ha⟩) hLext).symm.trans hLa)
  rw [hnorm_sq, hinner] at hbnd
  have hlow := herglotzForm_lower_of_periodicP_lower hΓLip hclosed (hWs E) ha (div_nonneg hA₀.le Real.two_pi_pos.le)
    (by convert hbnd using 1; ring)
  have hm := mul_le_mul_of_nonneg_right hBE (sq_nonneg ‖observationAdj (Ws E) (herglotzConormal (Real.sqrt E) a ΓF)‖)
  nlinarith

end PolyaNeumann
end
