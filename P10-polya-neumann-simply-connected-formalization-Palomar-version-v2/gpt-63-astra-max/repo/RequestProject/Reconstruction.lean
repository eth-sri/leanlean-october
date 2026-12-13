module

public import RequestProject.BoundaryLift
public import RequestProject.NeumannTraceInjective
public import RequestProject.ReconCompat
public import RequestProject.ReconFourier
public import RequestProject.GlobalJet

/-!
# Neumann traces and the energy circle

The trace here is only an L² class with an H¹ lift. It need not be
Lipschitz. Vanishing against all Herglotz conormals permits us to solve
for an H¹ correction to the lift by Fourier transform. The correction
vanishes in the exterior, so it does not change the trace.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate Real FourierTransform

noncomputable section

namespace PolyaNeumann

/-! ### Generalities -/

/-! ### Geometry of the domain -/


variable {Ω : Set ℂ} {γ : ℝ → ℂ}

lemma volume_frontier_eq_zero (hγ : IsBoundaryParam Ω γ) : volume (frontier Ω) = 0 := by
  obtain ⟨K, hK⟩ := hγ.lipschitz
  rw [← hγ.image]
  exact volume_image_Icc_eq_zero hK 0 (2 * π)

lemma isPreconnected_exterior (hL : IsLipschitzDomain Ω)
    (hγ : IsBoundaryParam Ω γ) : IsPreconnected (closure Ω)ᶜ := by
  obtain ⟨K, hK⟩ := hγ.lipschitz
  refine isPreconnected_compl_closure_of_frontier hL ?_
  rw [← hγ.image]
  exact isPreconnected_Icc.image γ hK.continuous.continuousOn

lemma exists_exterior_radius (hb : Bornology.IsBounded Ω) :
    ∃ R : ℝ, ∀ z : ℂ, R < ‖z‖ → z ∈ (closure Ω)ᶜ := by
  obtain ⟨R, hR⟩ := hb.closure.subset_ball (0 : ℂ)
  refine ⟨R, fun z hz hzc => ?_⟩
  have := hR hzc
  rw [Metric.mem_ball, dist_zero_right] at this
  linarith

/-- Almost every point is in `Ω` or in the exterior. -/
lemma ae_mem_or_mem_exterior (hγ : IsBoundaryParam Ω γ) (hΩo : IsOpen Ω) :
    ∀ᵐ z ∂(volume : Measure ℂ), z ∈ Ω ∨ z ∈ (closure Ω)ᶜ := by
  have h0 := volume_frontier_eq_zero hγ
  have : ∀ᵐ z ∂(volume : Measure ℂ), z ∉ frontier Ω := measure_eq_zero_iff_ae_notMem.mp h0
  filter_upwards [this] with z hz
  by_cases hzc : z ∈ closure Ω
  · left
    rw [frontier, hΩo.interior_eq] at hz
    by_contra hzΩ
    exact hz ⟨hzc, hzΩ⟩
  · right; exact hzc

variable {E : ℝ}
open scoped InnerProductSpace
lemma hasCompactSupport_indicator_of_bounded {Ω : Set ℂ} (hb : Bornology.IsBounded Ω)
    (f : ℂ → ℂ) : HasCompactSupport (Ω.indicator f) :=
  IsCompact.of_isClosed_subset hb.isCompact_closure (isClosed_tsupport _)
    (closure_mono (support_indicator_subset))

lemma integral_indicator_combo {Ω : Set ℂ} (hΩ : MeasurableSet Ω) (V : ℂ → ℂ)
    (G' : Fin 2 → ℂ → ℂ) (L : ℂ → ℂ) (M : Fin 2 → ℂ → ℂ) :
    ∫ z, (Ω.indicator V z * L z + ∑ i : Fin 2, Ω.indicator (G' i) z * M i z) =
      ∫ z in Ω, (V z * L z + ∑ i : Fin 2, G' i z * M i z) := by
  rw [← integral_indicator hΩ]
  congr 1
  funext z
  by_cases hz : z ∈ Ω <;> simp [hz]

/-- A function vanishing a.e. off `Ω̄` integrates to its integral over `Ω`. -/
lemma integral_eq_setIntegral_of_exterior (hγ : IsBoundaryParam Ω γ) (hΩo : IsOpen Ω)
    {f : ℂ → ℂ} (hf : ∀ᵐ z ∂(volume.restrict (closure Ω)ᶜ), f z = 0) :
    ∫ z, f z = ∫ z in Ω, f z := by
  refine (setIntegral_eq_integral_of_ae_compl_eq_zero ?_).symm
  have hf' := (ae_restrict_iff' isClosed_closure.isOpen_compl.measurableSet).mp hf
  filter_upwards [hf', ae_mem_or_mem_exterior hγ hΩo] with z h1 h2 h3
  rcases h2 with h2 | h2
  · exact absurd h2 h3
  · exact h1 h2

/-- `L²` functions are locally integrable. -/
lemma MemLp.locallyIntegrable_two {f : ℂ → ℂ} (hf : MemLp f 2 volume) :
    LocallyIntegrable f volume :=
  hf.locallyIntegrable (by norm_num)
variable {w : ℂ → ℂ}
  {gw : Fin 2 → ℂ → ℂ}

/-- The weak gradient of `w` vanishes outside `Ω̄` when `w` does. -/
lemma gw_ae_eq_zero_exterior (hwg : IsWeakGradOn univ w gw) (hgw : ∀ i, MemLp (gw i) 2 volume)
    (hw0 : ∀ᵐ z ∂(volume.restrict (closure Ω)ᶜ), w z = 0) (i : Fin 2) :
    ∀ᵐ z ∂(volume.restrict (closure Ω)ᶜ), gw i z = 0 := by
  have hU : IsOpen (closure Ω)ᶜ := isClosed_closure.isOpen_compl
  refine ae_eq_zero_of_integral_mul_test hU (MemLp.locallyIntegrable_two (hgw i)) (fun φ hφ => ?_)
  have e := hwg φ hφ.univ' i
  have hz : ∫ z, w z * fderiv ℝ φ z (coordDir i) = 0 := by
    rw [integral_congr_ae (g := fun _ => (0 : ℂ)), integral_zero]
    have hw0' := (ae_restrict_iff' hU.measurableSet).mp hw0
    filter_upwards [hw0'] with z hz
    by_cases hzU : z ∈ (closure Ω)ᶜ
    · rw [hz hzU, zero_mul]
    · have : z ∉ tsupport φ := fun h' => hzU (hφ.2.2 h')
      simp [fderiv_of_notMem_tsupport (𝕜 := ℝ) this]
  rw [hz, eq_comm, neg_eq_zero] at e
  exact e

/-- A whole-plane H¹ function supported on the closure has zero trace. -/
lemma supported_lift (hb : Bornology.IsBounded Ω) (hL : IsLipschitzDomain Ω)
    (hγ : IsBoundaryParam Ω γ) (hw : MemLp w 2 volume) (hg : ∀ i, MemLp (gw i) 2 volume)
    (hwg : IsWeakGradOn univ w gw) (hw0 : ∀ᵐ z ∂(volume.restrict (closure Ω)ᶜ), w z = 0) :
    ∃ u, h1BoundaryTrace hb hL hγ u = 0 ∧ ∀ᵐ z ∂(volume.restrict Ω), h1Value Ω u z = w z := by
  let F := (hw.restrict Ω).toLp _
  let G (i) := ((hg i).restrict Ω).toLp _
  have hi (f g : ℂ → ℂ) (h : MemLp f 2 volume)
      (h0 : ∀ᵐ z ∂(volume.restrict (closure Ω)ᶜ), f z = 0) :
      (∫ z in Ω, (h.restrict Ω).toLp f z * g z) = ∫ z, f z * g z := by
    rw [integral_eq_setIntegral_of_exterior hγ hL.1.1
      (f := fun z => f z * g z) (by filter_upwards [h0] with z hz; simp [hz])]
    apply integral_congr_ae
    filter_upwards [(h.restrict Ω).coeFn_toLp] with z hz using congrArg (· * g z) hz
  have hweak (φ) (hφ : TestFunction univ φ) (i) :
      (∫ z in Ω, F z * dirD φ (coordDir i) z) = -∫ z in Ω, G i z * φ z := by
    unfold F G
    rw [hi _ _ hw hw0, hi _ _ (hg i) (gw_ae_eq_zero_exterior hwg hg hw0 i)]
    exact hwg _ hφ i
  let u : NeumannH1 Ω := ⟨_,globalJet hb hL.1.1.measurableSet hw hg hwg⟩
  have hu : h1Value Ω u = F := rfl
  have hd i : h1Gradient Ω i u = G i := rfl
  refine ⟨u, boundary_separation hγ fun φ hφ => ?_, (hw.restrict Ω).coeFn_toLp⟩
  rw [← h1_firstOrder_green hb hL hγ hφ, hu, hd, hd,
    hweak _ hφ, hweak _ hφ]
  ring

/-- A trace satisfying the compatibility condition is the trace of a
Neumann solution at that same energy. -/
theorem compatible_lift (hb : Bornology.IsBounded Ω) (hL : IsLipschitzDomain Ω)
    (hγ : IsBoundaryParam Ω γ) (hE : 0 < E) (v : NeumannH1 Ω)
    (hc : Compatible hγ E (h1BoundaryTrace hb hL hγ v)) :
    ∃ u, h1HelmholtzForm Ω E u = 0 ∧ h1BoundaryTrace hb hL hγ u = h1BoundaryTrace hb hL hγ v := by
  have ho := hL.1.1
  let G := extZero Ω (h1Value Ω v)
  let D i := extZero Ω (h1Gradient Ω i v)
  have hG : MemLp G 2 volume := memLp_extZero ho.measurableSet _
  have ht (φ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
      ∫ z, (G z * lap φ z + ∑ i, D i z * dirD φ (coordDir i) z) =
        doubleLayer γ (h1BoundaryTrace hb hL hγ v) φ :=
    (integral_indicator_combo ho.measurableSet _ (fun i => h1Gradient Ω i v) _ _).trans
      (h1_layer hb hL hγ v hφ)
  obtain ⟨w, gw, hw, hg, hwg, he⟩ := exists_helmholtz_solution hE hG
    (hasCompactSupport_indicator_of_bounded hb _) (G' := D) (fun i => memLp_extZero ho.measurableSet _)
    (fun i => hasCompactSupport_indicator_of_bounded hb _) (fun ξ hξ =>
      (ht _ (contDiff_ePlane ξ)).trans (doubleLayer_ePlane_eq_zero hγ hc hξ))
  have hsol (φ) (hφ : TestFunction univ φ) := (he _ hφ).trans (ht _ hφ.1)
  obtain ⟨R,hR⟩ := exists_exterior_radius hb
  have hU : IsOpen (closure Ω)ᶜ := isClosed_closure.isOpen_compl
  have hz : ∀ᵐ z ∂(volume.restrict (closure Ω)ᶜ), (G+w) z = 0 := by
    refine ae_eq_zero_of_helmholtz hE hU (isPreconnected_exterior hL hγ) hR (hG.add hw)
      (fun φ hφ => (hsol φ hφ.univ').trans ?_)
    unfold doubleLayer
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℂ)), intervalIntegral.integral_zero]
    intro θ _
    have hnot : γ θ ∉ tsupport φ := fun h' => hφ.2.2 h'
      (frontier_subset_closure (hγ.mem_frontier θ))
    simp [fderiv_of_notMem_tsupport (𝕜 := ℝ) hnot]
  have hw0 : ∀ᵐ z ∂(volume.restrict (closure Ω)ᶜ), w z = 0 := by
    filter_upwards [hz, ae_restrict_mem hU.measurableSet] with z hz hx
    simpa [G, extZero, show z ∉ Ω from fun h => hx (subset_closure h)] using hz
  obtain ⟨y, hy, hyv⟩ := supported_lift hb hL hγ hw hg hwg hw0
  refine ⟨v + y, ?_, by simp [hy]⟩
  apply (helmholtz_kernel_iff hb hL hγ _ _).mpr
  intro φ hφ
  rw [map_add (h1BoundaryTrace hb hL hγ), hy, add_zero, ← hsol φ hφ,
    integral_eq_setIntegral_of_exterior hγ ho (f := fun z => (G z + w z) * (lap φ z + E * φ z)) (by
      filter_upwards [hz] with z hz using mul_eq_zero_of_left hz _)]
  rw [map_add]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_add (h1Value Ω v) (h1Value Ω y), hyv, ae_restrict_mem ho.measurableSet]
    with z h1 h2 h3
  simp only [h1, Pi.add_apply, h2, G, extZero, indicator_of_mem h3]

/-- Zero Cauchy data extend by zero to a whole-plane solution. The
Fourier transform is then supported on the energy circle, a null set. -/
lemma kernel_trace_zero (hb : Bornology.IsBounded Ω) (hL : IsLipschitzDomain Ω)
    (hγ : IsBoundaryParam Ω γ) (hE : 0 ≤ E) {u : NeumannH1 Ω}
    (hu : h1HelmholtzForm Ω E u = 0) (ht : h1BoundaryTrace hb hL hγ u = 0) : u = 0 := by
  have ho := hL.1.1.measurableSet
  let G := extZero Ω (h1Value Ω u)
  have hG : Integrable G := integrable_of_memLp_two_hasCompactSupport
    (memLp_extZero ho _) (hasCompactSupport_indicator_of_bounded hb _)
  have hz : ∀ᵐ ξ, 𝓕 G ξ = 0 := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp
      (Measure.addHaar_sphere volume (0:ℂ) (Real.sqrt E / (2*π)))] with ξ hξ
    have hn : (E : ℂ) - 4 * π^2 * ‖ξ‖^2 ≠ 0 := by
      rw [sub_ne_zero]; intro he; apply hξ
      rw [Metric.mem_sphere,dist_zero_right]
      have h : E = 4 * π^2 * ‖ξ‖^2 := by exact_mod_cast he
      rw [h,show 4 * π^2 * ‖ξ‖^2 = (2*π*‖ξ‖)^2 by ring,
        Real.sqrt_sq (by positivity),mul_div_cancel_left₀ _ Real.two_pi_pos.ne']
    apply (mul_eq_zero_iff_right hn).mp
    obtain ⟨f,hf⟩ := smooth_cut hb (contDiff_ePlane ξ)
    have hl := (helmholtz_kernel_iff hb hL hγ E u).mp hu _ f.property
    rw [ht,doubleLayer,intervalIntegral.integral_of_le Real.two_pi_pos.le,
      integral_eq_zero_of_ae (f := fun θ => (0:BoundaryL2) θ * _)] at hl
    · rw [fourier_eq_ePlane]; unfold G extZero; simp_rw [← indicator_mul_right]; rw [integral_indicator ho,
        ← integral_mul_const, ← hl]
      refine setIntegral_congr_fun ho fun z hx => ?_
      rw [lap_congr (hf _ (subset_closure hx)), (hf _ (subset_closure hx)).eq_of_nhds,lap_ePlane]
      ring
    · filter_upwards [Lp.coeFn_zero ℂ 2 (volume.restrict (Ioc 0 (2*π)))] with t h using
        mul_eq_zero_of_left h _
  have hv : ∀ᵐ z ∂(volume.restrict Ω), G z = 0 := by
    refine ae_eq_zero_of_integral_mul_test hL.1.1 hG.locallyIntegrable fun φ hφ => ?_
    rw [← integral_fourier_mul_fourierInv hG hφ.univ']
    exact integral_eq_zero_of_ae (hz.mono fun ξ h => mul_eq_zero_of_left h _)
  apply h1Value_injective hL.1.1
  rw [map_zero]
  apply Lp.ext
  filter_upwards [hv, ae_restrict_mem ho, Lp.coeFn_zero ℂ 2 (volume.restrict Ω)]
    with z hz hm h0
  rw [h0]; simpa [G,extZero, hm] using hz

end PolyaNeumann
end
