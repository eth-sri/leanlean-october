module

public import RequestProject.PhysicalCauchyBase
public import RequestProject.LocalConformalBoundaryLipschitz
public import RequestProject.LocalConformalBoundaryGeometry
public import Mathlib.Topology.Piecewise

/-!
# All-approach physical Cauchy boundary extension
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace PolyaNeumann

open MeasureTheory Set Filter Metric
open scoped ComplexConjugate Topology

local instance physicalBoundaryExtensionTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- Actual physical antiholomorphic moments yield an actual continuous
holomorphic extension of the conjugated primitive.  The inverse collar
supplies the proved density chord bound, while the given physical domain
supplies the Jordan winding and exterior connectedness theorems. -/
theorem exists_localConformal_physicalMomentPrimitive_extension
    {Ω : Set ℂ} (hb : Bornology.IsBounded Ω) (hΩ : IsLipschitzDomain Ω)
    {R : ℝ} (hR : 1 < R) (F : ℂ → ℂ)
    (hFs : ContDiffOn ℝ (⊤ : ℕ∞) F (ball (0 : ℂ) R))
    (hhol : DifferentiableOn ℂ F (ball (0 : ℂ) 1))
    (hinj : InjOn F (closedBall (0 : ℂ) 1))
    (hnz : ∀ z ∈ closedBall (0 : ℂ) 1, fderiv ℝ F z 1 ≠ 0)
    (himage : F '' ball (0 : ℂ) 1 = Ω)
    (H : ℝ → ℂ) (hH : Continuous H)
    (hpH : Function.Periodic H (2 * Real.pi))
    (hmom : ∀ m : ℕ, (∫ θ in (0 : ℝ)..(2 * Real.pi),
      (conj (deriv (physicalCircleTrace F) θ) * H θ) *
        (conj (physicalCircleTrace F θ) - conj (physicalCircleTrace F 0)) ^ m) = 0) :
    ∃ G : ℂ → ℂ, DiffContOnCl ℂ G Ω ∧
      ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
        G (physicalCircleTrace F θ) =
          conj (physicalMomentPrimitive (physicalCircleTrace F) H θ) := by
  classical
  let γ := physicalCircleTrace F
  let K0 := physicalMomentPrimitive γ H
  let K : ℝ → ℂ := fun θ => conj (K0 θ)
  have hγ : ContDiff ℝ 1 γ := contDiff_physicalCircleTrace_of_neighborhood hR F (hFs.of_le (WithTop.coe_le_coe.mpr le_top))
  have hpγ : Function.Periodic γ (2 * Real.pi) := physicalCircleTrace_periodic F
  have hK0 : ContDiff ℝ 1 K0 := contDiff_physicalMomentPrimitive γ H hγ hH
  have hK : Continuous K := Complex.continuous_conj.comp hK0.continuous
  have hpK0 : Function.Periodic K0 (2 * Real.pi) :=
    physicalMomentPrimitive_periodic γ H hγ hH hpγ hpH (by simpa only [pow_zero, mul_one] using hmom 0)
  have him : γ '' Icc (0 : ℝ) (2 * Real.pi) = frontier Ω := by
    simpa only [himage] using localConformal_circleTrace_image_frontier hR F hFs hinj (himage.symm ▸ hΩ.1.1)
  have hfc : IsPreconnected (frontier Ω) := him ▸ isPreconnected_Icc.image γ hγ.continuous.continuousOn
  have hinjγ : InjOn γ (Ico (0 : ℝ) (2 * Real.pi)) := physicalCircleTrace_injOn_of_closedDisk_inj F hinj
  obtain ⟨L, hL, hchord0⟩ := exists_localConformal_boundaryDensity_chord_bound_of_nonzeroDifferential hR F hFs hhol hinj hnz K0 hK0 hpK0
  have hchord (θ τ : ℝ) : ‖K θ - K τ‖ ≤ L * ‖γ θ - γ τ‖ := by rw [show K θ - K τ = conj (K0 θ - K0 τ) by simp [K], Complex.norm_conj]; exact hchord0 θ τ
  have hzero (w : ℂ) (hw : w ∉ closure Ω) : physicalWeightedCauchy γ K w = 0 := by
    have h0 : physicalOrdinaryCauchy γ K0 w = 0 := by
      rw [physicalOrdinaryCauchy_eq_conj, physicalMomentPrimitive_exterior_eq_zero hb hΩ hfc γ H hγ hH him hmom w hw, map_zero]
    rw [physicalOrdinaryCauchy_eq_neg_weighted] at h0; exact neg_eq_zero.mp h0
  -- Nearest boundary parameter and density
  have hex (w : ℂ) : ∃ τ ∈ Icc (0 : ℝ) (2 * Real.pi), ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), ‖γ τ - w‖ ≤ ‖γ θ - w‖ :=
    isCompact_Icc.exists_isMinOn ⟨0, le_rfl, Real.two_pi_pos.le⟩ (hγ.continuous.sub continuous_const).norm.continuousOn
  let τ (w : ℂ) : ℝ := Classical.choose (hex w)
  have hτch (w : ℂ) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) (2 * Real.pi)) : ‖γ θ - γ (τ w)‖ ≤ 2 * ‖γ θ - w‖ := by
    have hm := (Classical.choose_spec (hex w)).2 θ hθ
    calc ‖γ θ - γ (τ w)‖ = ‖(γ θ - w) + (w - γ (τ w))‖ := by congr 1; ring
      _ ≤ ‖γ θ - w‖ + ‖γ (τ w) - w‖ := (norm_add_le _ _).trans_eq (by rw [norm_sub_rev w])
      _ ≤ 2 * ‖γ θ - w‖ := by linarith
  let N (w : ℂ) : ℂ := K (τ w)
  have hNle (w : ℂ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (2 * Real.pi)) : ‖N w - K t‖ ≤ (2 * L) * ‖w - γ t‖ := by
    rw [norm_sub_rev (N w), norm_sub_rev w]
    exact (hchord t (τ w)).trans ((mul_le_mul_of_nonneg_left (hτch w ht) hL).trans_eq (by ring))
  have hNtend {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (2 * Real.pi)) : Tendsto N (𝓝 (γ t)) (𝓝 (K t)) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) (fun w => hNle w ht)
      (by simpa only [mul_zero] using (tendsto_const_nhds.mul ((continuous_id.sub continuous_const).norm.tendsto' (γ t) 0 (by simp [γ])) :
        Tendsto (fun w : ℂ => (2 * L) * ‖w - γ t‖) (𝓝 (γ t)) (𝓝 ((2 * L) * 0)))))
  -- Nearest-point Cauchy commutator
  let C (w : ℂ) : ℂ := ∫ θ in (0 : ℝ)..(2 * Real.pi), (deriv γ θ * (K θ - N w)) / (γ θ - w)
  have hdecomp {w : ℂ} (hav : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), γ θ ≠ w) :
      physicalWeightedCauchy γ K w = C w + (2 * Real.pi * Complex.I) * N w * windingNumber γ w := by
    have hf : IntervalIntegrable (fun θ => (deriv γ θ * (K θ - N w)) / (γ θ - w)) volume 0 (2 * Real.pi) :=
      ContinuousOn.intervalIntegrable_of_Icc Real.two_pi_pos.le
        ((hγ.continuous_deriv_one.mul (hK.sub continuous_const)).continuousOn.div (hγ.continuous.sub continuous_const).continuousOn fun θ hθ => sub_ne_zero.mpr (hav θ hθ))
    have hq : IntervalIntegrable (fun θ => deriv γ θ / (γ θ - w)) volume 0 (2 * Real.pi) :=
      ContinuousOn.intervalIntegrable_of_Icc Real.two_pi_pos.le
        (hγ.continuous_deriv_one.continuousOn.div (hγ.continuous.sub continuous_const).continuousOn fun θ hθ => sub_ne_zero.mpr (hav θ hθ))
    have ha : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    rw [show (2 * Real.pi * Complex.I) * N w * windingNumber γ w = N w * ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv γ θ / (γ θ - w) by
        rw [windingNumber]; change (2 * Real.pi * Complex.I) * N w * ((2 * Real.pi * Complex.I)⁻¹ * _) = _; field_simp [ha],
      physicalWeightedCauchy, show (fun θ => (deriv γ θ * K θ) / (γ θ - w)) = fun θ => (deriv γ θ * (K θ - N w)) / (γ θ - w) + N w * (deriv γ θ / (γ θ - w)) by funext _; ring,
      intervalIntegral.integral_add hf (hq.const_mul _), intervalIntegral.integral_const_mul]
  obtain ⟨_, hLip⟩ := exists_periodic_C1_density_lipschitz γ hγ hpγ
  obtain ⟨σ, hσ, hinside, houtside⟩ := windingNumber_pm_one_of_jordan hb hΩ hLip hpγ hinjγ him (isConnected_compl_closure_of_frontier hb hΩ hfc)
  have hσC : (σ : ℂ) ≠ 0 := by rcases hσ with rfl | rfl <;> simp
  have hA : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  let a : ℂ := (2 * Real.pi * Complex.I) * (σ : ℂ)
  let G : ℂ → ℂ := fun w => if w ∈ Ω then physicalWeightedCauchy γ K w / a else N w
  have hΩo : IsOpen Ω := hΩ.1.1
  have hav {w : ℂ} (hw : w ∉ frontier Ω) : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), γ θ ≠ w := fun θ hθ he =>
    hw (him ▸ he ▸ mem_image_of_mem γ hθ)
  have hdiff {w : ℂ} (hw : w ∈ Ω) : DifferentiableAt ℂ G w := by
    have hd0 : DifferentiableAt ℂ (physicalWeightedCauchy γ K) w := by
      rw [show physicalWeightedCauchy γ K = fun z => -physicalOrdinaryCauchy γ K0 z from funext fun z => by
        rw [physicalOrdinaryCauchy_eq_neg_weighted]; simp [K]]
      exact (physicalOrdinaryCauchy_hasDerivAt γ K0 hγ hK0.continuous (hav fun hf => (hΩo.frontier_eq ▸ hf).2 hw)).differentiableAt.neg
    exact (hd0.div_const a).congr_of_eventuallyEq (by filter_upwards [hΩo.mem_nhds hw] with z hz; simp only [G, if_pos hz])
  have htrace (θ : ℝ) (hθ : θ ∈ Icc (0 : ℝ) (2 * Real.pi)) : G (γ θ) = K θ := by
    have hp : γ θ ∈ frontier Ω := him ▸ mem_image_of_mem γ hθ
    rw [show G (γ θ) = N (γ θ) by simp only [G, if_neg (hΩo.frontier_eq ▸ hp).2]]
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by simpa using hNle (γ θ) hθ) (norm_nonneg _)))
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) (2 * Real.pi)) hγ.continuous_deriv_one.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, Real.two_pi_pos.le⟩)
  refine ⟨G, ⟨fun w hw => (hdiff hw).differentiableWithinAt, fun p hpcl => ?_⟩, htrace⟩
  by_cases hpΩ : p ∈ Ω
  · exact (hdiff hpΩ).continuousAt.continuousWithinAt
  · have hpfront : p ∈ frontier Ω := hΩo.frontier_eq.symm ▸ ⟨hpcl, hpΩ⟩
    obtain ⟨t, ht, rfl⟩ : ∃ t ∈ Ico (0 : ℝ) (2 * Real.pi), γ t = p := by
      obtain ⟨t, ht, he⟩ := him.symm ▸ hpfront
      by_cases htL : t = 2 * Real.pi
      · exact ⟨0, ⟨le_rfl, Real.two_pi_pos⟩, by rw [← he, htL]; simpa only [zero_add] using (hpγ 0).symm⟩
      · exact ⟨t, ⟨ht.1, lt_of_le_of_ne ht.2 htL⟩, he⟩
    have hNt := hNtend (Ico_subset_Icc_self ht)
    -- Dominated convergence for commutator `C`, and exterior vanishing forces its limit to 0
    have hClim : Tendsto C (𝓝 (γ t)) (𝓝 (∫ θ in (0 : ℝ)..(2 * Real.pi), (deriv γ θ * (K θ - K t)) / (γ θ - γ t))) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume) (bound := fun _ => M * (2 * L))
        (Eventually.of_forall fun w => ((hγ.continuous_deriv_one.measurable.mul (hK.measurable.sub measurable_const)).div
          (hγ.continuous.measurable.sub measurable_const)).aestronglyMeasurable)
        (Eventually.of_forall fun w => Eventually.of_forall fun θ hθ => by
          rw [uIoc_of_le Real.two_pi_pos.le] at hθ
          by_cases hd : γ θ - w = 0
          · rw [hd, div_zero, norm_zero]; positivity
          · rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hd), norm_mul]
            have hKθ : ‖K θ - N w‖ ≤ (2 * L) * ‖γ θ - w‖ := (hchord θ (τ w)).trans ((mul_le_mul_of_nonneg_left (hτch w ⟨hθ.1.le, hθ.2⟩) hL).trans_eq (by ring))
            exact (mul_le_mul_of_nonneg_right (hM θ ⟨hθ.1.le, hθ.2⟩) (norm_nonneg _)).trans ((mul_le_mul_of_nonneg_left hKθ hM0).trans_eq (by ring)))
        intervalIntegrable_const ?_
      filter_upwards [volume.ae_ne t, volume.ae_ne (2 * Real.pi)] with θ hθt hθL hθ
      rw [uIoc_of_le Real.two_pi_pos.le] at hθ
      exact (tendsto_const_nhds.mul (tendsto_const_nhds.sub hNt)).div ((continuous_const.sub continuous_id).tendsto (γ t))
        (sub_ne_zero.mpr fun he => hθt (hinjγ ⟨hθ.1.le, lt_of_le_of_ne hθ.2 hθL⟩ ht he))
    haveI : (𝓝[(closure Ω)ᶜ] (γ t)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (by
      obtain ⟨V, B, _, hpV, _, hBE, _, hcl⟩ := exists_exterior_box hΩ hpfront; exact closure_mono hBE (hcl _ ⟨hpfront, hpV⟩))
    have hC0 : Tendsto C (𝓝 (γ t)) (𝓝 0) := by
      have hout : Tendsto C (𝓝[(closure Ω)ᶜ] (γ t)) (𝓝 0) := tendsto_const_nhds.congr' (by
        filter_upwards [self_mem_nhdsWithin] with w hw
        have heq := hdecomp (hav fun hf => hw (frontier_subset_closure hf))
        rw [hzero w hw, houtside w hw, mul_zero, add_zero] at heq; exact heq)
      rwa [tendsto_nhds_unique (hClim.mono_left nhdsWithin_le_nhds) hout] at hClim
    have hf : Tendsto (fun w => physicalWeightedCauchy γ K w / a) (𝓝[closure Ω ∩ Ω] (γ t)) (𝓝 (K t)) :=
      ((by simpa only [zero_div, zero_add] using (hC0.div_const a).add hNt : Tendsto (fun w => C w / a + N w) (𝓝 (γ t)) (𝓝 (K t))).mono_left nhdsWithin_le_nhds).congr' (by
        filter_upwards [self_mem_nhdsWithin] with w hw
        rw [hdecomp (hav fun hf => (hΩo.frontier_eq ▸ hf).2 hw.2), hinside w hw.2]; dsimp only [a]; field_simp [hA, hσC])
    change Tendsto G (𝓝[closure Ω] (γ t)) (𝓝 (G (γ t))); rw [htrace t (Ico_subset_Icc_self ht)]
    exact hf.if_nhdsWithin (p := fun w => w ∈ Ω) (hNt.mono_left nhdsWithin_le_nhds)

end PolyaNeumann

end
