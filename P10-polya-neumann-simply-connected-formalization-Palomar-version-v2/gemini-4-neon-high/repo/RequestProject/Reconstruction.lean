module

public import RequestProject.ReconGreen
public import RequestProject.ReconChordArc
public import RequestProject.ReconCompat
public import RequestProject.ReconFourier
public import RequestProject.ReconVanish
public import RequestProject.ReconDensity
public import RequestProject.ReconTrace

/-!
# Cauchy reconstruction with zero conormal data (Lemmas 4.8 and 4.9)
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate Real

noncomputable section

namespace PolyaNeumann

private def IsReconSol (γ : ℝ → ℂ) (E : ℝ) (h : ℝ → ℂ) (u : Lp ℂ 2 (volume : Measure ℂ)) : Prop :=
  ∀ φ : ℂ → ℂ, TestFunction univ φ → ∫ z, u z * (lap φ z + E * φ z) = doubleLayer γ h φ

private lemma recon_unique {γ : ℝ → ℂ} {E : ℝ} (hE : 0 < E) {h : ℝ → ℂ}
    {u u' : Lp ℂ 2 (volume : Measure ℂ)} (hu : IsReconSol γ E h u) (hu' : IsReconSol γ E h u') : u = u' := by
  have hz := ae_eq_zero_of_helmholtz hE isOpen_univ isConnected_univ (R := 0)
    (fun z _ => mem_univ z) (Lp.memLp (u - u')) fun φ hφ => by
      have hi (v : Lp ℂ 2 (volume : Measure ℂ)) : Integrable fun z => v z * (lap φ z + E * φ z) :=
        integrable_mul_test (Lp.memLp v) (hφ.helm E)
      rw [integral_congr_ae (g := fun z => u z * (lap φ z + E * φ z) - u' z * (lap φ z + E * φ z))
          (by filter_upwards [Lp.coeFn_sub u u'] with z hz; rw [hz, Pi.sub_apply, sub_mul]),
        integral_sub (hi u) (hi u'), hu φ hφ, hu' φ hφ, sub_self]
  rw [Measure.restrict_univ] at hz; rw [← sub_eq_zero]
  exact Lp.ext (by filter_upwards [hz, Lp.coeFn_zero ℂ 2 (volume : Measure ℂ)] with z h1 h2; rw [h1, h2]; rfl)

private def restrictL2 (Ω : Set ℂ) : Lp ℂ 2 (volume : Measure ℂ) →ₗ[ℂ] L2 Ω where
  toFun u := MemLp.toLp u ((Lp.memLp u).restrict Ω)
  map_add' u v := Lp.ext (by
    filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (u + v)).restrict Ω),
      Lp.coeFn_add (MemLp.toLp u ((Lp.memLp u).restrict Ω)) (MemLp.toLp v ((Lp.memLp v).restrict Ω)),
      MemLp.coeFn_toLp ((Lp.memLp u).restrict Ω), MemLp.coeFn_toLp ((Lp.memLp v).restrict Ω),
      ae_restrict_of_ae (Lp.coeFn_add u v)] with z h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply])
  map_smul' c u := Lp.ext (by
    filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (c • u)).restrict Ω),
      Lp.coeFn_smul c (MemLp.toLp u ((Lp.memLp u).restrict Ω)),
      MemLp.coeFn_toLp ((Lp.memLp u).restrict Ω),
      ae_restrict_of_ae (Lp.coeFn_smul c u)] with z h1 h2 h3 h4
    rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3, h4, Pi.smul_apply])

private lemma recon_exists {Ω : Set ℂ} {γ : ℝ → ℂ} {E : ℝ} (hb : Bornology.IsBounded Ω)
    (hL : IsLipschitzDomain Ω) (hγ : IsBoundaryParam Ω γ) (hE : 0 < E)
    {h : ℝ → ℂ} (hh : h ∈ compatibleTraces γ E) :
    ∃ u : Lp ℂ 2 (volume : Measure ℂ), IsReconSol γ E h u ∧
      restrictL2 Ω u ∈ neumannEigenspace Ω E ∧
      (restrictL2 Ω u = 0 → ∀ θ ∈ Icc 0 (2 * π), h θ = 0) := by
  have hΩo : IsOpen Ω := hL.1.1
  have hΩm : MeasurableSet Ω := hΩo.measurableSet
  have hUm : MeasurableSet (closure Ω)ᶜ := isClosed_closure.isOpen_compl.measurableSet
  haveI : IsFiniteMeasure (volume.restrict Ω) := ⟨by rw [Measure.restrict_apply_univ]; exact hb.measure_lt_top⟩
  obtain ⟨K, hK⟩ := hγ.lipschitz
  have hae_or : ∀ᵐ z ∂(volume : Measure ℂ), z ∈ Ω ∨ z ∈ (closure Ω)ᶜ := by
    have h0 : volume (frontier Ω) = 0 := by rw [← hγ.image]; exact volume_image_Icc_eq_zero hK 0 (2 * π)
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp h0] with z hz
    by_cases hzc : z ∈ closure Ω
    · left; rw [frontier, hΩo.interior_eq] at hz; exact by_contra fun hzΩ => hz ⟨hzc, hzΩ⟩
    · exact Or.inr hzc
  have hint_ext {f : ℂ → ℂ} (hf : ∀ᵐ z ∂(volume.restrict (closure Ω)ᶜ), f z = 0) : ∫ z, f z = ∫ z in Ω, f z :=
    (setIntegral_eq_integral_of_ae_compl_eq_zero (by
      filter_upwards [(ae_restrict_iff' hUm).mp hf, hae_or] with z h1 h2 h3
      exact h2.elim (fun h => absurd h h3) h1)).symm
  have hbdd_test {f : ℂ → ℂ} {μ : Measure ℂ} [IsFiniteMeasureOnCompacts μ]
      (hf : AEStronglyMeasurable f μ) {C : ℝ} (hC : ∀ z, ‖f z‖ ≤ C) {D : Set ℂ} {φ : ℂ → ℂ}
      (hφ : TestFunction D φ) : Integrable (fun z => f z * φ z) μ :=
    (hφ.1.continuous.integrable_of_hasCompactSupport hφ.2.1).bdd_mul hf (Eventually.of_forall hC)
  obtain ⟨⟨Kh, hKh⟩, hper, -⟩ := id hh
  obtain ⟨V, ⟨KV, hV⟩, hVc, hVh⟩ := exists_lipschitz_extension_of_trace hL hγ hKh hper
  obtain ⟨CV, hCV⟩ := hVc.exists_bound_of_continuous hV.continuous
  have hDVb (v z : ℂ) : ‖dirD V v z‖ ≤ KV * ‖v‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hV) (norm_nonneg _))
  have hDVm (v : ℂ) {μ : Measure ℂ} : AEStronglyMeasurable (dirD V v) μ :=
    (measurable_fderiv_apply_const ℝ V v).aestronglyMeasurable
  have hind_lp {f : ℂ → ℂ} (hf : AEStronglyMeasurable f volume) {C : ℝ} (hC : ∀ z, ‖f z‖ ≤ C) : MemLp (Ω.indicator f) 2 volume :=
    (memLp_indicator_iff_restrict hΩm).mpr (MemLp.of_bound hf.restrict C (Eventually.of_forall hC))
  have hind_cs (f : ℂ → ℂ) : HasCompactSupport (Ω.indicator f) :=
    IsCompact.of_isClosed_subset hb.isCompact_closure (isClosed_tsupport _) (closure_mono support_indicator_subset)
  set G : ℂ → ℂ := Ω.indicator V
  set G' : Fin 2 → ℂ → ℂ := fun i => Ω.indicator (dirD V (coordDir i))
  have hGm : MemLp G 2 volume := hind_lp hV.continuous.aestronglyMeasurable hCV
  have hG'm (i : Fin 2) : MemLp (G' i) 2 volume := hind_lp (hDVm _) (hDVb _)
  have hgreen (φ : ℂ → ℂ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
      ∫ z, (G z * lap φ z + ∑ i : Fin 2, G' i z * dirD φ (coordDir i) z) = doubleLayer γ h φ := by
    rw [show ∫ z, (G z * lap φ z + ∑ i : Fin 2, G' i z * dirD φ (coordDir i) z) =
        ∫ z in Ω, (V z * lap φ z + ∑ i : Fin 2, dirD V (coordDir i) z * dirD φ (coordDir i) z) by
      rw [← integral_indicator hΩm]; congr 1; funext z; by_cases hz : z ∈ Ω <;> simp [G, G', hz]]
    exact (doubleLayer_eq_integral hb hL hγ hV hVc hVh hφ).symm
  obtain ⟨w, gw, hw, hgw, hwg, heq⟩ := exists_helmholtz_solution hE hGm (hind_cs V) hG'm (fun i => hind_cs _) fun ξ hξ => by
    have hce : ContDiff ℝ (⊤ : ℕ∞) (ePlane ξ) := Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
      (Complex.reCLM.contDiff.comp (Complex.conjCLE.contDiff.mul contDiff_const))))
    rw [hgreen _ hce]; exact doubleLayer_ePlane_eq_zero hK hE hh hξ
  set u : Lp ℂ 2 (volume : Measure ℂ) := (hGm.add hw).toLp _
  have hue : (u : ℂ → ℂ) =ᵐ[volume] fun z => G z + w z := MemLp.coeFn_toLp _
  have hru : (restrictL2 Ω u : ℂ → ℂ) =ᵐ[volume.restrict Ω] u := MemLp.coeFn_toLp ((Lp.memLp u).restrict Ω)
  have hu : IsReconSol γ E h u := fun φ hφ => by
    rw [integral_congr_ae (g := fun z => (G z + w z) * (lap φ z + E * φ z)) (by filter_upwards [hue] with z hz; rw [hz]),
      heq φ hφ, hgreen φ hφ.1]
  have hext : ∀ᵐ z ∂(volume.restrict (closure Ω)ᶜ), u z = 0 := by
    obtain ⟨R, hR⟩ := hb.closure.subset_ball (0 : ℂ)
    refine ae_eq_zero_of_helmholtz hE isClosed_closure.isOpen_compl
      (isConnected_compl_closure_of_frontier hb hL (hγ.image ▸ isPreconnected_Icc.image γ hK.continuous.continuousOn))
      (R := R) (fun z hz hzc => by have := hR hzc; rw [Metric.mem_ball, dist_zero_right] at this; linarith) (Lp.memLp u) fun φ hφ => ?_
    rw [hu φ hφ.univ']
    rw [doubleLayer, intervalIntegral.integral_congr (g := fun _ => (0 : ℂ)) fun θ hθ => by
      rw [uIcc_of_le (by positivity)] at hθ
      have hnot : γ θ ∉ tsupport φ := fun h' => hφ.2.2 h' (frontier_subset_closure (hγ.image ▸ mem_image_of_mem γ hθ))
      simp [fderiv_of_notMem_tsupport (𝕜 := ℝ) hnot], intervalIntegral.integral_zero]
  have hw0 : ∀ᵐ z ∂(volume.restrict (closure Ω)ᶜ), w z = 0 := by
    filter_upwards [hext, ae_restrict_of_ae hue, ae_restrict_mem hUm] with z h1 h2 h3
    have hzΩ : z ∉ Ω := fun h' => h3 (subset_closure h')
    rw [h2] at h1; simpa [G, hzΩ] using h1
  have hgw0 (i : Fin 2) : ∀ᵐ z ∂(volume.restrict (closure Ω)ᶜ), gw i z = 0 :=
    ae_eq_zero_of_integral_mul_test isClosed_closure.isOpen_compl ((hgw i).locallyIntegrable (by norm_num)) fun φ hφ => by
      have e := hwg φ hφ.univ' i
      have hz : ∫ z, w z * fderiv ℝ φ z (coordDir i) = 0 := by
        rw [integral_congr_ae (g := fun _ => (0 : ℂ)) (by
          filter_upwards [(ae_restrict_iff' hUm).mp hw0] with z hz
          by_cases hzU : z ∈ (closure Ω)ᶜ
          · rw [hz hzU, zero_mul]
          · simp [fderiv_of_notMem_tsupport (𝕜 := ℝ) (fun h' => hzU (hφ.2.2 h'))]), integral_zero]
      rw [hz, eq_comm, neg_eq_zero] at e; exact e
  refine ⟨u, hu, ?_, ?_⟩
  · -- `restrictL2 Ω u ∈ neumannEigenspace Ω E`
    have hgm (i : Fin 2) : MemLp (fun z => dirD V (coordDir i) z + gw i z) 2 (volume.restrict Ω) :=
      (MemLp.of_bound (hDVm _) _ (Eventually.of_forall (hDVb _))).add ((hgw i).restrict Ω)
    set g : Fin 2 → L2 Ω := fun i => (hgm i).toLp _
    have hUe : (restrictL2 Ω u : ℂ → ℂ) =ᵐ[volume.restrict Ω] fun z => V z + w z := by
      filter_upwards [hru, ae_restrict_of_ae hue, ae_restrict_mem hΩm] with z h1 h2 h3
      rw [h1, h2]; simp [G, h3]
    refine ⟨g, fun φ hφ i => ?_, fun v hv hvg => ?_⟩
    · have hφ' := hφ.univ'
      have e1 : ∫ z in Ω, (restrictL2 Ω u : ℂ → ℂ) z * fderiv ℝ φ z (coordDir i) =
          ∫ z, (V z * fderiv ℝ φ z (coordDir i) + w z * fderiv ℝ φ z (coordDir i)) := by
        rw [integral_congr_ae (g := fun z => V z * fderiv ℝ φ z (coordDir i) + w z * fderiv ℝ φ z (coordDir i))
          (by filter_upwards [hUe] with z hz; rw [hz, add_mul])]
        exact setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by simp [fderiv_of_notMem_tsupport (𝕜 := ℝ) (fun h' => hz (hφ.2.2 h'))]
      have e2 : ∫ z in Ω, (g i : ℂ → ℂ) z * φ z = ∫ z, (dirD V (coordDir i) z * φ z + gw i z * φ z) := by
        rw [integral_congr_ae (g := fun z => dirD V (coordDir i) z * φ z + gw i z * φ z)
          (by filter_upwards [MemLp.coeFn_toLp (hgm i)] with z hz; change (hgm i).toLp _ z * _ = _; rw [hz, add_mul])]
        exact setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by simp [image_eq_zero_of_notMem_tsupport (fun h' => hz (hφ.2.2 h'))]
      have hiV : Integrable fun z => V z * fderiv ℝ φ z (coordDir i) := hbdd_test hV.continuous.aestronglyMeasurable hCV (hφ'.dirD (coordDir i))
      have hiw : Integrable fun z => w z * fderiv ℝ φ z (coordDir i) := integrable_mul_test hw (hφ'.dirD (coordDir i))
      rw [e1, e2, integral_add hiV hiw,
        integral_add (hbdd_test (hDVm _) (hDVb _) hφ') (integrable_mul_test (hgw i) hφ'),
        integral_mul_fderiv_of_lipschitz hV (hφ.1.of_le (by exact_mod_cast le_top)) hφ.2.1, hwg φ hφ' i, neg_add]; rfl
    · obtain ⟨φ, hφ, hconv, hdconv⟩ := exists_testFunction_approx hb hL hvg
      set Φ : ℕ → L2 Ω := fun n => ((hφ n).memLp' 2).toLp (φ n)
      set DΦ : ℕ → Fin 2 → L2 Ω := fun n i => (((hφ n).dirD (coordDir i)).memLp' 2).toLp _
      have hkey (n : ℕ) : ∑ i, inner ℂ (DΦ n i) (g i) = (E : ℂ) * inner ℂ (Φ n) (restrictL2 Ω u) := by
        have hψ : TestFunction univ (fun z => conj (φ n z)) := (hφ n).conj
        set ψ := fun z => conj (φ n z)
        have h1 := hu ψ hψ; rw [doubleLayer_eq_integral hb hL hγ hV hVc hVh hψ.1] at h1
        rw [show (fun z => u z * (lap ψ z + E * ψ z)) = fun z => u z * lap ψ z + u z * (E * ψ z) from funext fun z => mul_add _ _ _,
          integral_add (integrable_mul_test (Lp.memLp u) hψ.lap) (integrable_mul_test (Lp.memLp u) (hψ.const_mul _))] at h1
        have hlap : ∫ z, u z * lap ψ z = (∫ z in Ω, V z * lap ψ z) - ∑ i : Fin 2, ∫ z in Ω, gw i z * dirD ψ (coordDir i) z := by
          have hiV : Integrable (fun z => G z * lap ψ z) := hbdd_test (hV.continuous.aestronglyMeasurable.indicator hΩm)
            (C := CV) (fun z => by by_cases hz : z ∈ Ω <;> [simp [hz, hCV z]; (simp [hz]; exact (norm_nonneg _).trans (hCV z))]) hψ.lap
          rw [integral_congr_ae (g := fun z => G z * lap ψ z + w z * lap ψ z) (by filter_upwards [hue] with z hz; rw [hz, add_mul]),
            integral_add hiV (integrable_mul_test hw hψ.lap),
            show ∫ z, G z * lap ψ z = ∫ z in Ω, V z * lap ψ z by rw [← integral_indicator hΩm]; congr 1; funext z; by_cases hz : z ∈ Ω <;> simp [G, hz],
            show ∫ z, w z * lap ψ z = -∑ i : Fin 2, ∫ z, gw i z * dirD ψ (coordDir i) z by
              have e0 := hwg (dirD ψ 1) (hψ.dirD 1) 0; have e1 := hwg (dirD ψ Complex.I) (hψ.dirD Complex.I) 1
              rw [show coordDir 0 = 1 from rfl] at e0; rw [show coordDir 1 = Complex.I from rfl] at e1
              unfold lap; simp_rw [mul_add]
              rw [integral_add (integrable_mul_test hw ((hψ.dirD 1).dirD 1)) (integrable_mul_test hw ((hψ.dirD _).dirD _)), Fin.sum_univ_two,
                show coordDir 0 = 1 from rfl, show coordDir 1 = Complex.I from rfl]
              unfold dirD at e0 e1 ⊢; rw [e0, e1]; ring, ← sub_eq_add_neg]
          congr 1; exact Finset.sum_congr rfl fun i _ => hint_ext (by filter_upwards [hgw0 i] with z hz; rw [hz, zero_mul])
        have hEu : ∫ z, u z * (E * ψ z) = E * ∫ z in Ω, ψ z * u z := by
          rw [hint_ext (by filter_upwards [hext] with z hz; rw [hz, zero_mul]), ← integral_const_mul]; congr 1; funext z; ring
        have hiVd (i : Fin 2) : Integrable (fun z => dirD V (coordDir i) z * dirD ψ (coordDir i) z) (volume.restrict Ω) :=
          hbdd_test (hDVm _) (hDVb _) (hψ.dirD _)
        rw [hlap, hEu, integral_add (hbdd_test hV.continuous.aestronglyMeasurable hCV hψ.lap) (integrable_finset_sum _ fun i _ => hiVd i),
          integral_finset_sum _ fun i _ => hiVd i] at h1
        have hcomb : ∑ i : Fin 2, ∫ z in Ω, dirD ψ (coordDir i) z * (dirD V (coordDir i) z + gw i z) = E * ∫ z in Ω, ψ z * u z := by
          have hsp (i : Fin 2) : ∫ z in Ω, dirD ψ (coordDir i) z * (dirD V (coordDir i) z + gw i z) =
              (∫ z in Ω, dirD V (coordDir i) z * dirD ψ (coordDir i) z) + ∫ z in Ω, gw i z * dirD ψ (coordDir i) z := by
            rw [integral_congr_ae (g := fun z => dirD V (coordDir i) z * dirD ψ (coordDir i) z + gw i z * dirD ψ (coordDir i) z)
              (Eventually.of_forall fun z => by ring), integral_add (hiVd i) (integrable_mul_test ((hgw i).restrict Ω) (hψ.dirD _))]
          simp only [hsp, Finset.sum_add_distrib]; linear_combination -h1
        simp only [L2.inner_def, RCLike.inner_apply']
        convert hcomb using 1
        · exact Finset.sum_congr rfl fun i _ => integral_congr_ae (by
            filter_upwards [MemLp.coeFn_toLp (((hφ n).dirD (coordDir i)).memLp' 2 (μ := volume.restrict Ω)), MemLp.coeFn_toLp (hgm i)] with z h1 h2
            rw [h1, h2, dirD_conj ((hφ n).1.of_le (by exact_mod_cast le_top))])
        · congr 1; exact integral_congr_ae (by
            filter_upwards [MemLp.coeFn_toLp ((hφ n).memLp' 2 (μ := volume.restrict Ω)), hru] with z h1 h2
            rw [h1, h2])
      have hΦt : Tendsto Φ atTop (𝓝 v) := by
        rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
        exact hconv.congr fun n => eLpNorm_congr_ae (by filter_upwards [MemLp.coeFn_toLp ((hφ n).memLp' 2 (μ := volume.restrict Ω))] with z hz; simp only [Pi.sub_apply, Φ, hz])
      have hDΦt (i : Fin 2) : Tendsto (fun n => DΦ n i) atTop (𝓝 (hv i)) := by
        rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
        exact (hdconv i).congr fun n => eLpNorm_congr_ae (by filter_upwards [MemLp.coeFn_toLp (((hφ n).dirD (coordDir i)).memLp' 2 (μ := volume.restrict Ω))] with z hz; simp only [Pi.sub_apply, DΦ, hz]; rfl)
      exact tendsto_nhds_unique ((tendsto_finset_sum _ fun i _ => (hDΦt i).inner tendsto_const_nhds).congr hkey)
        ((hΦt.inner tendsto_const_nhds).const_mul _)
  · -- If `restrictL2 Ω u = 0`, then `h = 0` on `[0, 2π]`
    intro h0
    have hΩ0 : ∀ᵐ z ∂(volume.restrict Ω), u z = 0 := by
      filter_upwards [hru, Lp.coeFn_zero ℂ 2 (volume.restrict Ω)] with z h1 h2
      rw [← h1, h0, h2]; rfl
    have hwV : ∀ᵐ z ∂(volume : Measure ℂ), w z = -G z := by
      filter_upwards [(ae_restrict_iff' hΩm).mp hΩ0, (ae_restrict_iff' hUm).mp hext, hae_or, hue] with z h1 h2 h3 h4
      have hu0 : u z = 0 := h3.elim h1 h2
      rw [h4] at hu0; linear_combination hu0
    have hgV (i : Fin 2) : ∀ᵐ z ∂(volume.restrict Ω), gw i z + dirD V (coordDir i) z = 0 := by
      refine ae_eq_zero_of_integral_mul_test hΩo (((hgw i).locallyIntegrable (by norm_num)).add
        ((memLp_top_of_bound (hDVm _) _ (Eventually.of_forall (hDVb _))).locallyIntegrable le_top)) fun χ hχ => ?_
      have hχ' := hχ.univ'
      have e1 := hwg χ hχ' i
      have e2 := integral_mul_fderiv_of_lipschitz hV (hχ.1.of_le (by exact_mod_cast le_top)) hχ.2.1 (coordDir i)
      have e3 : ∫ z, w z * fderiv ℝ χ z (coordDir i) = -∫ z, V z * fderiv ℝ χ z (coordDir i) := by
        rw [← integral_neg]; exact integral_congr_ae (by
          filter_upwards [hwV] with z hz; rw [hz]
          by_cases hzΩ : z ∈ Ω
          · simp [G, hzΩ]
          · simp [fderiv_of_notMem_tsupport (𝕜 := ℝ) (fun h' => hzΩ (hχ.2.2 h'))])
      rw [show (fun z => (gw i z + dirD V (coordDir i) z) * χ z) = fun z => gw i z * χ z + dirD V (coordDir i) z * χ z from funext fun _ => add_mul _ _ _,
        integral_add (integrable_mul_test (hgw i) hχ') (hbdd_test (hDVm _) (hDVb _) hχ')]
      unfold dirD; rw [e3, e2, neg_neg] at e1; linear_combination e1
    have hstar (φ : ℂ → ℂ) (hφ : TestFunction univ φ) (i : Fin 2) :
        ∫ z in Ω, (V z * fderiv ℝ φ z (coordDir i) + dirD V (coordDir i) z * φ z) = 0 := by
      have e1 := hwg φ hφ i
      have e2 : ∫ z, w z * fderiv ℝ φ z (coordDir i) = -∫ z in Ω, V z * fderiv ℝ φ z (coordDir i) := by
        rw [← integral_neg, ← integral_indicator hΩm]
        exact integral_congr_ae (by filter_upwards [hwV] with z hz; rw [hz]; by_cases hzΩ : z ∈ Ω <;> simp [G, hzΩ])
      have e3 : ∫ z, gw i z * φ z = -∫ z in Ω, dirD V (coordDir i) z * φ z := by
        rw [hint_ext (by filter_upwards [hgw0 i] with z hz; rw [hz, zero_mul]), ← integral_neg]
        exact integral_congr_ae (by filter_upwards [hgV i] with z hz; rw [eq_neg_of_add_eq_zero_left hz]; ring)
      have hiV : Integrable (fun z => V z * fderiv ℝ φ z (coordDir i)) (volume.restrict Ω) := hbdd_test hV.continuous.aestronglyMeasurable hCV (hφ.dirD (coordDir i))
      rw [integral_add hiV (hbdd_test (hDVm _) (hDVb _) hφ)]
      rw [e2, e3] at e1; linear_combination -e1
    refine eq_zero_of_integral_comp_mul_deriv hγ hKh.continuousOn fun φ hφ => ?_
    obtain ⟨Cφ, hCφ⟩ := hφ.2.1.exists_bound_of_continuous hφ.1.continuous
    obtain ⟨Kφ, hKφ⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hφ.2.1 hφ.1 (by simp)
    obtain ⟨Kp, hKp⟩ := lipschitzWith_mul_of_bounded hV hKφ hCV hCφ
    have hg := integral_boundary_eq_dbar hb hL hγ hKp hVc.mul_right
    have hiV (i : Fin 2) : Integrable (fun z => V z * fderiv ℝ φ z (coordDir i) + dirD V (coordDir i) z * φ z) (volume.restrict Ω) :=
      (hbdd_test hV.continuous.aestronglyMeasurable hCV (hφ.dirD (coordDir i))).add (hbdd_test (hDVm _) (hDVb _) hφ)
    have hdbar : ∫ z in Ω, dbar (fun z => V z * φ z) z = 0 := by
      rw [integral_congr_ae (g := fun z => ((V z * fderiv ℝ φ z (coordDir 0) + dirD V (coordDir 0) z * φ z) +
          Complex.I * (V z * fderiv ℝ φ z (coordDir 1) + dirD V (coordDir 1) z * φ z)) / 2) (ae_restrict_of_ae (by
          filter_upwards [hV.ae_differentiableAt] with z hz
          unfold dbar dirD; rw [fderiv_fun_mul hz ((hφ.1.differentiable (by simp)) z), show coordDir 0 = 1 from rfl, show coordDir 1 = Complex.I from rfl]
          simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]; ring)),
        integral_div, integral_add (hiV 0) ((hiV 1).const_mul _), integral_const_mul, hstar φ hφ 0, hstar φ hφ 1]; simp
    rw [hdbar, mul_zero] at hg; rw [← hg]
    exact intervalIntegral.integral_congr fun θ hθ => by rw [uIcc_of_le (by positivity)] at hθ; simp only [hVh θ hθ]

/-- Lemma 4.8 with zero conormal data and the uniqueness of Lemma 4.9: a linear reconstruction
map from compatible traces to Neumann eigenfunctions that only kills traces vanishing on
`[0, 2π]`. -/
theorem neumann_reconstruction_of_compatible {Ω : Set ℂ} {γ : ℝ → ℂ} {E : ℝ}
    (hb : Bornology.IsBounded Ω) (hL : IsLipschitzDomain Ω) (hγ : IsBoundaryParam Ω γ)
    (hE : 0 < E) :
    ∃ R : compatibleTraces γ E →ₗ[ℂ] neumannEigenspace Ω E,
      ∀ h, R h = 0 → ∀ θ ∈ Icc 0 (2 * π), (h : ℝ → ℂ) θ = 0 := by
  obtain ⟨K, hK⟩ := hγ.lipschitz
  choose F hspec hmem hzero using fun h : compatibleTraces γ E => recon_exists hb hL hγ hE h.2
  have hdl_i (h : compatibleTraces γ E) {φ : ℂ → ℂ} (hφ : ContDiff ℝ 1 φ) :
      IntervalIntegrable (fun θ => (h : ℝ → ℂ) θ * fderiv ℝ φ (γ θ) (-(Complex.I * deriv γ θ))) volume 0 (2 * π) := by
    have hc : Continuous fun θ => fderiv ℝ φ (γ θ) := (hφ.continuous_fderiv one_ne_zero).comp hK.continuous
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).exists_bound_of_continuousOn hc.continuousOn
    have hf : IntervalIntegrable (fun θ => fderiv ℝ φ (γ θ) (-(Complex.I * deriv γ θ))) volume 0 (2 * π) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).mpr
        (Measure.integrableOn_of_bounded (M := M * K) measure_Ioc_lt_top.ne
          (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
            (hc.aestronglyMeasurable.prodMk ((measurable_deriv γ).const_mul _).neg.aestronglyMeasurable))
          (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
              exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hM θ (Ioc_subset_Icc_self hθ))
                (by rw [norm_neg, norm_mul, Complex.norm_I, one_mul]; exact norm_deriv_le_of_lipschitz hK)
                (norm_nonneg _) ((norm_nonneg _).trans (hM 0 ⟨le_rfl, by positivity⟩)))))
    obtain ⟨⟨Kh, hKh⟩, -, -⟩ := h.2
    exact hf.continuousOn_mul (by rw [uIcc_of_le (by positivity)]; exact hKh.continuousOn)
  let Flin : compatibleTraces γ E →ₗ[ℂ] Lp ℂ 2 (volume : Measure ℂ) :=
    { toFun := F
      map_add' := fun h₁ h₂ => recon_unique hE (hspec (h₁ + h₂)) fun φ hφ => by
        have hi (u : Lp ℂ 2 (volume : Measure ℂ)) : Integrable fun z => u z * (lap φ z + E * φ z) :=
          integrable_mul_test (Lp.memLp u) (hφ.helm E)
        rw [integral_congr_ae (g := fun z => F h₁ z * (lap φ z + E * φ z) + F h₂ z * (lap φ z + E * φ z))
            (by filter_upwards [Lp.coeFn_add (F h₁) (F h₂)] with z hz; rw [hz, Pi.add_apply, add_mul]),
          integral_add (hi _) (hi _), hspec h₁ φ hφ, hspec h₂ φ hφ, Submodule.coe_add,
          show doubleLayer γ (↑h₁ + ↑h₂) φ = doubleLayer γ h₁ φ + doubleLayer γ h₂ φ by
            unfold doubleLayer
            rw [← intervalIntegral.integral_add (hdl_i h₁ (hφ.1.of_le (by exact_mod_cast le_top)))
              (hdl_i h₂ (hφ.1.of_le (by exact_mod_cast le_top)))]
            congr 1; funext θ; simp only [Pi.add_apply]; ring]
      map_smul' := fun c h => recon_unique hE (hspec (c • h)) fun φ hφ => by
        rw [integral_congr_ae (g := fun z => c * (F h z * (lap φ z + E * φ z)))
            (by filter_upwards [Lp.coeFn_smul c (F h)] with z hz; rw [RingHom.id_apply, hz, Pi.smul_apply, smul_eq_mul, mul_assoc]),
          integral_const_mul, hspec h φ hφ, Submodule.coe_smul,
          show doubleLayer γ (c • (h : ℝ → ℂ)) φ = c * doubleLayer γ h φ by
            unfold doubleLayer; rw [← intervalIntegral.integral_const_mul]; congr 1; funext θ; simp only [Pi.smul_apply, smul_eq_mul]; ring] }
  exact ⟨((restrictL2 Ω).comp Flin).codRestrict (neumannEigenspace Ω E) hmem, fun h h0 => hzero h (congrArg Subtype.val h0)⟩

end PolyaNeumann

end