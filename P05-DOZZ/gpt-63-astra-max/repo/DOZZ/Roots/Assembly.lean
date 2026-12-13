/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.ShiftEquations.Assembly.ResidualFactor

public section

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set TopologicalSpace Topology
open scoped Distributions _root_.ENNReal _root_.NNReal

/-! # DOZZ on the extended Seiberg domain

The normalized formula first holds on a small cube when the square of the coupling is
irrational. Continue in the charges and then use continuity in the coupling. Finally,
continuity of the unit-volume constant gives the limit even at poles of `Γ(s)`. -/

/-- **DOZZ formula** ([KRV, Theorem 2.4]). -/
theorem _root_.DOZZ.dozz_main (γ μ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (hμ : 0 < μ)
    (α₁ α₂ α₃ : ℝ) (hα : ExtendedSeiberg3 γ α₁ α₂ α₃)
    (hs : ∀ n : ℕ, sExp γ α₁ α₂ α₃ ≠ -n)
    (U : ℂ → ℂ) (hU : IsUpsilon γ U)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (M : Ω → Measure ℂ) (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M) :
    (structureConstant P M γ μ α₁ α₂ α₃ : ℂ) = dozzFormula γ μ U α₁ α₂ α₃ := by
  obtain ⟨N, hNγ, hN⟩ := roots_GMC_family_through P X hX γ M hM
  obtain ⟨V, hVγ, hV⟩ := roots_Upsilon_family_through γ U hU
  have heq : ∃ᶠ g : ℝ in 𝓝 γ,
      (structureConstant P (N g) g μ α₁ α₂ α₃ : ℂ) = dozzFormula g μ (V g) α₁ α₂ α₃ := by
    apply ((roots_frequently_irrational_sq γ hγ).and_eventually
      ((roots_extended_parameters_nhds hγ hγ2 hα).and
        (roots_poleFree_gamma_nhds γ α₁ α₂ α₃ hγ.ne' hs))).mono
    rintro g ⟨hirr, ⟨hg, hg₂, hgα⟩, hgs⟩
    obtain ⟨η, hη, -, hshift, hQ⟩ := roots_small_cube g hg hg₂
    have hv := hV g ⟨hg, hg₂⟩
    have hn := hN g hg hg₂
    obtain ⟨_, _, -, -, _, rfl, hcube⟩ := unitVolume_residual_factor_eq_one
      P X _ g μ η _ hg hg₂ hirr hμ ⟨hη, hshift, hQ⟩ hX hn hv
    simp only [one_mul] at hcube
    exact roots_structureConstant_of_unitVolume_value P _ g μ _ _ _ hμ hgs _
      (roots_unitVolume_of_cube P X _ g μ η hg hg₂ hμ hη hQ _ hv hX hn hcube _ _ _ hgα hgs)
  have he := tendsto_nhds_unique_of_frequently_eq (Complex.continuous_ofReal.continuousAt.comp
    (roots_structureConstant_gamma_continuousAt P X N hX hN γ μ α₁ α₂ α₃ hγ hγ2 hμ hα hs)).tendsto
    (roots_dozzFormula_gamma_continuousAt V hV γ μ α₁ α₂ α₃ hγ hγ2 hμ hα hs).tendsto heq
  simpa [hNγ, hVγ] using he

/-- **Unit-volume companion**: on all of `U₃`, including `s ∈ −ℕ`, `C̄` is the limit of
`μ^s C^{DOZZ} / Γ(s)` along pole-free points of `U₃`. -/
theorem _root_.DOZZ.dozz_unitVolume (γ μ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (hμ : 0 < μ)
    (α₁ α₂ α₃ : ℝ) (hα : ExtendedSeiberg3 γ α₁ α₂ α₃)
    (U : ℂ → ℂ) (hU : IsUpsilon γ U)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (M : Ω → Measure ℂ) (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M) :
    Tendsto
      (fun a =>
        (μ ^ (sExp γ a.1 a.2.1 a.2.2 : ℂ) / Complex.Gamma (sExp γ a.1 a.2.1 a.2.2)) *
          dozzFormula γ μ U a.1 a.2.1 a.2.2)
      (𝓝[{a | ExtendedSeiberg3 γ a.1 a.2.1 a.2.2 ∧
              ∀ n : ℕ, sExp γ a.1 a.2.1 a.2.2 ≠ -n}] (α₁, α₂, α₃))
      (𝓝 (unitVolumeStructureConstant P M γ α₁ α₂ α₃ : ℂ)) := by
  obtain ⟨V, hVo, hVα, f, hfd, hfv⟩ :=
    unitVolumeStructureConstant_holomorphic_near_extended_domain P X M γ hγ hγ2 hX hM
  let A (a : ℝ × ℝ × ℝ) := complexifyNCharges ![a.1, a.2.1, a.2.2]
  have hA : Continuous A := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [A, complexifyNCharges] <;> fun_prop
  have hc : ContinuousAt (fun a => f (A a)) (α₁, α₂, α₃) :=
    (hfd.continuousOn.continuousAt (hVo.mem_nhds (hVα ![α₁, α₂, α₃] hα))).comp (f := A) hA.continuousAt
  have he : f (A (α₁, α₂, α₃)) = (unitVolumeStructureConstant P M γ α₁ α₂ α₃ : ℂ) := hfv _ hα
  rw [← he]
  apply (hc.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with a ha
  rw [show f (A a) = (unitVolumeStructureConstant P M γ a.1 a.2.1 a.2.2 : ℂ) from
    hfv ![a.1, a.2.1, a.2.2] ha.1, ← roots_unitVolume_normalization P M γ μ _ _ _ hμ ha.2,
    dozz_main γ μ hγ hγ2 hμ _ _ _ ha.1 ha.2 U hU P X M hX hM]

end DOZZ.Proofs
