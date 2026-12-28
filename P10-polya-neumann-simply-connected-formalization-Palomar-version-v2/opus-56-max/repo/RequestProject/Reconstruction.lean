module

public import RequestProject.ReconGreen
public import RequestProject.ReconFourier
public import RequestProject.ReconVanish
public import RequestProject.ReconDensity
public import RequestProject.NeumannEigenspace

/-!
# Neumann eigenfunctions from `H¹` data annihilating the plane waves

Let `Ω` be a bounded Lipschitz domain with connected boundary curve `γ`, `E > 0`, and let
`V ∈ H¹(Ω)` have weak gradient `g`.  If the functional `T(φ) = ∫_Ω (V Δφ + g · ∇φ)` vanishes on the
plane waves of energy `E`, there is a Neumann eigenfunction `p` of energy `E` with the same boundary
trace as `V`, i.e. `∫_Ω (V ∂ᵢφ + gᵢ φ) = ∫_Ω (p ∂ᵢφ + ∂ᵢp φ)` for all test functions `φ` on `ℂ`
(`exists_neumannEigenspace_same_trace`).

The solution `u ∈ L²(ℝ²)` of `(Δ + E) u = T` is obtained by Fourier transform with
`u - 1_Ω V ∈ H¹(ℝ²)` (`exists_helmholtz_solution`); it vanishes outside `Ω̄`
(`ae_eq_zero_of_helmholtz`), and `p = u|_Ω`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate Real

noncomputable section

namespace PolyaNeumann

/-! ### Geometry of the domain -/

section Geometry

variable {Ω : Set ℂ} {γ : ℝ → ℂ}

lemma volume_frontier_eq_zero (hγ : IsBoundaryParam Ω γ) : volume (frontier Ω) = 0 := by
  obtain ⟨K, hK⟩ := hγ.lipschitz
  rw [← hγ.image]
  exact volume_image_Icc_eq_zero hK 0 (2 * π)

lemma isConnected_exterior (hb : Bornology.IsBounded Ω) (hL : IsLipschitzDomain Ω)
    (hγ : IsBoundaryParam Ω γ) : IsConnected (closure Ω)ᶜ := by
  obtain ⟨K, hK⟩ := hγ.lipschitz
  refine isConnected_compl_closure_of_frontier hb hL ?_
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

end Geometry

section Recon

variable {Ω : Set ℂ} {γ : ℝ → ℂ} {E : ℝ} {w : ℂ → ℂ} {gw : Fin 2 → ℂ → ℂ}

lemma contDiff_ePlane (ξ : ℂ) : ContDiff ℝ (⊤ : ℕ∞) (ePlane ξ) := by
  unfold ePlane
  exact Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
    (Complex.reCLM.contDiff.comp (Complex.conjCLE.contDiff.mul contDiff_const))))

lemma hasCompactSupport_indicator_of_bounded {Ω : Set ℂ} (hb : Bornology.IsBounded Ω)
    (f : ℂ → ℂ) : HasCompactSupport (Ω.indicator f) :=
  IsCompact.of_isClosed_subset hb.isCompact_closure (isClosed_tsupport _)
    (closure_mono (support_indicator_subset))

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

lemma coordDir_zero : coordDir 0 = 1 := rfl
lemma coordDir_one : coordDir 1 = Complex.I := rfl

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


lemma integral_extZero_mul (hΩ : MeasurableSet Ω) (V : L2 Ω) (f : ℂ → ℂ) :
    ∫ z, extZero Ω V z * f z = ∫ z in Ω, V z * f z := by
  rw [← integral_indicator hΩ]
  congr 1
  funext z
  by_cases hz : z ∈ Ω <;> simp [extZero, hz]

theorem exists_neumannEigenspace_same_trace (hb : Bornology.IsBounded Ω) (hL : IsLipschitzDomain Ω)
    (hγ : IsBoundaryParam Ω γ) (hE : 0 < E) {V : L2 Ω} {g : Fin 2 → L2 Ω}
    (hg : IsWeakGradient Ω V g)
    (hvan : ∀ ξ : ℂ, 4 * π ^ 2 * ‖ξ‖ ^ 2 = E →
      (∫ z in Ω, V z * lap (ePlane ξ) z) +
        ∑ i : Fin 2, ∫ z in Ω, g i z * dirD (ePlane ξ) (coordDir i) z = 0) :
    ∃ p ∈ neumannEigenspace Ω E, ∃ gp, IsWeakGradient Ω p gp ∧ ∀ φ, TestFunction univ φ → ∀ i,
      (∫ z in Ω, V z * fderiv ℝ φ z (coordDir i)) + ∫ z in Ω, g i z * φ z =
        (∫ z in Ω, p z * fderiv ℝ φ z (coordDir i)) + ∫ z in Ω, gp i z * φ z := by
  have hΩo : IsOpen Ω := hL.1.1
  have hΩm : MeasurableSet Ω := hΩo.measurableSet
  have hUm : MeasurableSet (closure Ω)ᶜ := isClosed_closure.isOpen_compl.measurableSet
  have hf2 : ∀ {f : ℂ → ℂ}, Continuous f → MemLp f 2 (volume.restrict Ω) := fun hf => by
    have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hb.measure_lt_top⟩
    obtain ⟨C, hC⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hf.continuousOn
    exact MemLp.of_bound hf.aestronglyMeasurable C
      ((ae_restrict_mem hΩm).mono fun z hz => hC z (subset_closure hz))
  have hiΩ : ∀ (U : L2 Ω) {f : ℂ → ℂ}, Continuous f →
      Integrable (fun z => U z * f z) (volume.restrict Ω) := fun U f hf =>
    (Lp.memLp U).integrable_mul (hf2 hf)
  have hi : ∀ (U : L2 Ω) {f : ℂ → ℂ}, Continuous f → Integrable (fun z => extZero Ω U z * f z) :=
    fun U f hf => ((integrable_indicator_iff hΩm).2 (hiΩ U hf)).congr
      (Eventually.of_forall fun z => by by_cases hz : z ∈ Ω <;> simp [extZero, hz])
  have hc : ∀ {L : ℂ → ℂ} {M : Fin 2 → ℂ → ℂ}, Continuous L → (∀ i, Continuous (M i)) →
      ∫ z, (extZero Ω V z * L z + ∑ i, extZero Ω (g i) z * M i z) =
        (∫ z in Ω, V z * L z) + ∑ i, ∫ z in Ω, g i z * M i z := fun hL hM => by
    rw [integral_add (hi V hL) (integrable_finsetSum _ fun i _ => hi (g i) (hM i)),
      integral_finsetSum _ fun i _ => hi (g i) (hM i)]
    simp only [integral_extZero_mul hΩm]
  have hdc : ∀ {φ : ℂ → ℂ}, ContDiff ℝ (⊤ : ℕ∞) φ → ∀ v, ContDiff ℝ (⊤ : ℕ∞) (dirD φ v) :=
    fun hφ v => (hφ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
  have hlc : ∀ {φ : ℂ → ℂ}, ContDiff ℝ (⊤ : ℕ∞) φ → Continuous (lap φ) := fun hφ =>
    (hdc (hdc hφ _) _).continuous.add (hdc (hdc hφ _) _).continuous
  obtain ⟨w, gw, hw, hgw, hwg, heq⟩ := exists_helmholtz_solution hE (memLp_extZero hΩm V)
    (hasCompactSupport_indicator_of_bounded hb _) (fun i => memLp_extZero hΩm (g i))
    (fun i => hasCompactSupport_indicator_of_bounded hb _) (fun ξ hξ =>
      (hc (hlc (contDiff_ePlane ξ)) fun i => (hdc (contDiff_ePlane ξ) _).continuous).trans (hvan ξ hξ))
  -- the solution vanishes in the exterior
  obtain ⟨R, hR⟩ := exists_exterior_radius hb
  have hw0 : ∀ᵐ z ∂(volume.restrict (closure Ω)ᶜ), w z = 0 := by
    filter_upwards [ae_eq_zero_of_helmholtz hE isClosed_closure.isOpen_compl
      (isConnected_exterior hb hL hγ) hR ((memLp_extZero hΩm V).add hw) fun φ hφ => by
        refine (heq φ hφ.univ').trans ((integral_congr_ae (Eventually.of_forall fun z => ?_)).trans
          (integral_zero _ _))
        by_cases hz : z ∈ Ω
        · have h0 : ∀ {f : ℂ → ℂ}, TestFunction (closure Ω)ᶜ f → f z = 0 := fun hf =>
            image_eq_zero_of_notMem_tsupport fun h' => hf.2.2 h' (subset_closure hz)
          simp [h0 hφ.lap, h0 (hφ.dirD _)]
        · simp [extZero, hz], ae_restrict_mem hUm] with z h1 h2
    have hzΩ : z ∉ Ω := fun h' => h2 (subset_closure h')
    simpa [extZero, hzΩ] using h1
  have hgw0 := gw_ae_eq_zero_exterior hwg hgw hw0
  have hext : ∀ {f φ : ℂ → ℂ}, (∀ᵐ z ∂(volume.restrict (closure Ω)ᶜ), f z = 0) →
      ∫ z, f z * φ z = ∫ z in Ω, f z * φ z := fun hf =>
    integral_eq_setIntegral_of_exterior hγ hΩo (hf.mono fun z hz => by rw [hz, zero_mul])
  set w' : L2 Ω := (hw.restrict Ω).toLp w
  set gw' : Fin 2 → L2 Ω := fun i => ((hgw i).restrict Ω).toLp (gw i)
  have hw'e : ∀ φ : ℂ → ℂ, ∫ z in Ω, w' z * φ z = ∫ z, w z * φ z := fun φ =>
    (integral_congr_ae ((hw.restrict Ω).coeFn_toLp.mono fun z hz => congrArg (· * φ z) hz)).trans (hext hw0).symm
  have hgw'e : ∀ i (φ : ℂ → ℂ), ∫ z in Ω, gw' i z * φ z = ∫ z, gw i z * φ z := fun i φ =>
    (integral_congr_ae (((hgw i).restrict Ω).coeFn_toLp.mono fun z hz => congrArg (· * φ z) hz)).trans
      (hext (hgw0 i)).symm
  have hzt : ∀ φ, TestFunction univ φ → ∀ i, ∫ z in Ω, w' z * fderiv ℝ φ z (coordDir i) =
      -∫ z in Ω, gw' i z * φ z := fun φ hφ i => by rw [hw'e, hgw'e, hwg φ hφ i]
  have hadd : ∀ (U U' : L2 Ω) {φ : ℂ → ℂ}, Continuous φ → ∫ z in Ω, (U + U' : L2 Ω) z * φ z =
      (∫ z in Ω, U z * φ z) + ∫ z in Ω, U' z * φ z := fun U U' φ hφ => by
    rw [← integral_add (hiΩ U hφ) (hiΩ U' hφ)]
    exact integral_congr_ae ((Lp.coeFn_add U U').mono fun z hz => by
      simp only [hz, Pi.add_apply, add_mul])
  refine ⟨V + w', ⟨g + gw', hg.add fun φ hφ i => hzt φ hφ.univ' i, ?_⟩, g + gw',
    hg.add fun φ hφ i => hzt φ hφ.univ' i, fun φ hφ i => ?_⟩
  · intro v hv hvg
    -- the weak equation against test functions
    have hkey : ∀ ψ, TestFunction univ ψ →
        ∑ i, ∫ z in Ω, (g + gw') i z * dirD ψ (coordDir i) z = E * ∫ z in Ω, (V + w' : L2 Ω) z * ψ z :=
      fun ψ hψ => by
        have h1 := (heq ψ hψ).trans (hc (hlc hψ.1) fun i => (hdc hψ.1 _).continuous)
        have hψE : Continuous fun z => (E : ℂ) * ψ z := continuous_const.mul hψ.1.continuous
        have e : ∀ z, (extZero Ω V z + w z) * (lap ψ z + E * ψ z) = (extZero Ω V z * lap ψ z +
            extZero Ω V z * (E * ψ z)) + (w z * lap ψ z + w z * (E * ψ z)) := fun z => by ring
        have e0 := hwg (dirD ψ 1) (hψ.dirD 1) 0
        have e1 := hwg (dirD ψ Complex.I) (hψ.dirD Complex.I) 1
        have hw1 := integrable_mul_test hw ((hψ.dirD 1).dirD 1)
        have hw2 := integrable_mul_test hw ((hψ.dirD Complex.I).dirD Complex.I)
        have e2 : ∫ z, w z * lap ψ z = (∫ z, w z * dirD (dirD ψ 1) 1 z) +
            ∫ z, w z * dirD (dirD ψ Complex.I) Complex.I z := by
          rw [← integral_add hw1 hw2]; simp only [lap, mul_add]
        have hE : ∀ U : ℂ → ℂ, ∫ z, U z * (E * ψ z) = E * ∫ z, U z * ψ z := fun U => by
          rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun z => by
            simp only; ring)
        simp only [e] at h1
        rw [integral_add (f := fun z => extZero Ω V z * lap ψ z + extZero Ω V z * (E * ψ z))
          (g := fun z => w z * lap ψ z + w z * (E * ψ z)) ((hi V (hlc hψ.1)).add (hi V hψE))
          ((integrable_mul_test hw hψ.lap).add (integrable_mul_test hw (hψ.const_mul _))),
          integral_add (hi V (hlc hψ.1)) (hi V hψE), integral_add (integrable_mul_test hw hψ.lap) (integrable_mul_test hw (hψ.const_mul _)),
          integral_extZero_mul hΩm, hE, hE, integral_extZero_mul hΩm, e2] at h1
        simp only [Fin.sum_univ_two, Pi.add_apply, hadd _ _ (hdc hψ.1 _).continuous,
          hadd _ _ hψ.1.continuous, hgw'e, hw'e] at h1 ⊢
        simp only [dirD, coordDir_zero, coordDir_one] at h1 e0 e1 ⊢
        rw [e0, e1] at h1
        linear_combination -h1
    -- density of the test functions
    obtain ⟨φ, hφ, hconv, hdconv⟩ := exists_testFunction_approx hb hL hvg
    have hm := fun n => (hφ n).memLp' 2 (μ := volume.restrict Ω)
    have hdm := fun n i => ((hφ n).dirD (coordDir i)).memLp' 2 (μ := volume.restrict Ω)
    have ht : ∀ {f : ℕ → ℂ → ℂ} (hf : ∀ n, MemLp (f n) 2 (volume.restrict Ω)) (U : L2 Ω),
        Tendsto (fun n => eLpNorm (fun z => f n z - U z) 2 (volume.restrict Ω)) atTop (𝓝 0) →
          Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 U) := fun hf U h => by
      rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
      exact h.congr fun n => eLpNorm_congr_ae ((hf n).coeFn_toLp.mono fun z hz => by
        simp only [Pi.sub_apply, hz])
    have hin : ∀ {f : ℂ → ℂ} (hf : MemLp f 2 (volume.restrict Ω)) (U : L2 Ω),
        inner ℂ (hf.toLp f) U = ∫ z in Ω, U z * conj (f z) := fun hf U => by
      rw [L2.inner_def]
      exact integral_congr_ae (hf.coeFn_toLp.mono fun z hz => by
        simp only [RCLike.inner_apply, hz])
    refine tendsto_nhds_unique ((tendsto_finsetSum _ fun i _ => ((ht (hdm · i) _ (hdconv i)).inner
      tendsto_const_nhds)).congr fun n => ?_) (((ht hm _ hconv).inner tendsto_const_nhds).const_mul _)
    simp only [hin]
    refine (Finset.sum_congr rfl fun i _ => integral_congr_ae (Eventually.of_forall fun z => ?_)).trans
      (hkey _ (hφ n).conj)
    simp only [dirD_conj ((hφ n).1.of_le (by exact_mod_cast le_top))]
  · rw [hadd V w' (φ := fun z => fderiv ℝ φ z (coordDir i)) (hdc hφ.1 _).continuous, Pi.add_apply, hadd _ _ hφ.1.continuous, hzt φ hφ]
    ring

end Recon
end PolyaNeumann
end
