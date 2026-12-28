module

public import RequestProject.ReconBasic

/-!
# Boundary densities orthogonal to all smooth functions

If `h` is integrable on `[0, 2π]` and `∫₀^{2π} h φ(γ) γ' = 0` for every smooth compactly supported
`φ`, then `h = 0` almost everywhere: push `h γ' dθ` forward by the injective curve `γ`.
-/

@[expose] public section

open MeasureTheory Set
open scoped Real

noncomputable section
namespace PolyaNeumann

theorem ae_eq_zero_of_integral_comp_mul_deriv {Ω : Set ℂ} {γ : ℝ → ℂ} (hγ : IsBoundaryParam Ω γ)
    {h : ℝ → ℂ} (hh : IntegrableOn h (Ioc 0 (2 * π)))
    (horth : ∀ φ : ℂ → ℂ, TestFunction univ φ →
      ∫ θ in (0 : ℝ)..(2 * π), h θ * φ (γ θ) * deriv γ θ = 0) :
    ∀ᵐ θ ∂(volume.restrict (Ioc 0 (2 * π))), h θ = 0 := by
  obtain ⟨K, hK⟩ := hγ.lipschitz
  obtain ⟨c, hc, hspeed⟩ := hγ.const_speed
  have e : volume.restrict (Ioc (0 : ℝ) (2 * π)) = volume.restrict (Ico 0 (2 * π)) :=
    Measure.restrict_congr_set (Ioo_ae_eq_Ioc.symm.trans Ioo_ae_eq_Ico)
  rw [IntegrableOn, e] at hh
  rw [e]
  have hS : MeasurableSet (Ico (0 : ℝ) (2 * π)) := measurableSet_Ico
  have : StandardBorelSpace (Ico (0 : ℝ) (2 * π)) := hS.standardBorel
  have hι : MeasurableEmbedding fun s : Ico (0 : ℝ) (2 * π) => γ s :=
    (hK.continuous.comp continuous_subtype_val).measurable.measurableEmbedding
      (injOn_iff_injective.1 hγ.injOn)
  have hF : IntegrableOn (fun θ => h θ * deriv γ θ) (Ico 0 (2 * π)) :=
    hh.mul_bdd (c := K) (measurable_deriv γ).aestronglyMeasurable
      (Filter.Eventually.of_forall fun θ => norm_deriv_le_of_lipschitz hK)
  have hz := ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (μ := Measure.map (fun s : Ico (0 : ℝ) (2 * π) => γ s) (volume.comap Subtype.val))
    (f := Function.extend (fun s : Ico (0 : ℝ) (2 * π) => γ s) (fun s => h s * deriv γ s) 0)
    (Integrable.locallyIntegrable ?_) fun g hg hgc => ?_
  · rw [hι.ae_map_iff] at hz
    simp only [hι.injective.extend_apply] at hz
    rw [ae_restrict_iff_subtype hS]
    filter_upwards [hz, (ae_restrict_iff_subtype hS).1 (ae_restrict_of_ae hspeed)] with s h1 h2
    exact (mul_eq_zero.1 h1).resolve_right fun h0 => hc.ne (by rw [← h2, h0, norm_zero])
  · rw [hι.integrable_map_iff]
    simpa only [Function.comp_def, hι.injective.extend_apply] using
      (integrableOn_iff_comap_subtypeVal hS).1 hF
  · rw [hι.integral_map]
    simp only [hι.injective.extend_apply]
    have h1 := horth (fun z => (g z : ℂ)) ⟨Complex.ofRealCLM.contDiff.comp hg,
      hgc.comp_left (g := fun x : ℝ => (x : ℂ)) Complex.ofReal_zero, subset_univ _⟩
    rw [intervalIntegral.integral_of_le (by positivity), e, ← integral_subtype_comap hS] at h1
    exact (integral_congr_ae (Filter.Eventually.of_forall fun s => by
      simp only [Complex.real_smul]; ring)).trans h1

end PolyaNeumann
end
