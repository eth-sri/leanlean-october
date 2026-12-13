/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GMC.Assembly.AdmissibleGMC
public import DOZZ.Upsilon.FullShifts
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Topology.Instances.Complex

public section

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set TopologicalSpace Topology
open scoped Distributions _root_.ENNReal _root_.NNReal

/-!
# Existence of Upsilon and an equator GFF with its GMC

Assemble the entire Upsilon construction and the circle GMC of the concrete scale-space
white-noise equator field. The sample space is in `Type`, as required by `DOZZ.dozz_existence`.
-/

/-- Upsilon and a probability space carrying an equator GFF with its circle GMC exist for every
`0 < γ < 2`: proof of `DOZZ.dozz_existence`. -/
theorem _root_.DOZZ.dozz_existence (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) :
    (∃ U : ℂ → ℂ, IsUpsilon γ U) ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : Ω → Distr) (M : Ω → Measure ℂ),
        IsEquatorGFF P X ∧ IsGMCOf P X γ M := by
  refine ⟨exists_IsUpsilon hγ hγ2, ?_⟩
  obtain ⟨_, M, _, hM⟩ := equatorGFF_circle_average_GMC_exists
    _ equatorGFFDistribution
    isEquatorGFF_equatorGFFDistribution γ hγ hγ2
  exact ⟨GaussianFields.ScaleSpaceWhiteNoiseSpace 2, inferInstance,
    GaussianFields.scaleSpaceWhiteNoiseMeasure 2, equatorGFFDistribution, M,
    isEquatorGFF_equatorGFFDistribution, hM⟩

/-! # Characterized parameter families through an arbitrary supplied model -/

/-- GMC existence supplies a subcritical family taking the prescribed value at the current parameter. -/
theorem roots_GMC_family_through {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M) :
    ∃ N : ℝ → Ω → Measure ℂ, N γ = M ∧
      ∀ g, 0 < g → g < 2 → IsGMCOf P X g (N g) := by
  classical
  have hex : ∀ g ∈ Ioo (0 : ℝ) 2, ∃ N : Ω → Measure ℂ, IsGMCOf P X g N := by
    intro g hg
    obtain ⟨Xc, N, _hc, hN⟩ := equatorGFF_circle_average_GMC_exists P X hX g hg.1 hg.2
    exact ⟨N, hN⟩
  refine ⟨fun g => if g = γ then M else (fun g => if hg : g ∈ Ioo 0 2 then Classical.choose (hex g hg) else fun _ => 0) g, by simp, ?_⟩
  grind
/-- Upsilon existence supplies a subcritical family taking the prescribed entire function at gamma. -/
theorem roots_Upsilon_family_through (γ : ℝ) (U : ℂ → ℂ) (hU : IsUpsilon γ U) :
    ∃ V : ℝ → ℂ → ℂ, V γ = U ∧ ∀ g ∈ Ioo 0 2, IsUpsilon g (V g) := by
  classical
  let V := fun g => if hg : g ∈ Ioo 0 2 then
    Classical.choose (exists_IsUpsilon hg.1 hg.2) else fun _ => 0
  refine ⟨fun g => if g = γ then U else V g, by simp, ?_⟩
  grind

/-! # Continuing a local charge identity along a connected complex neighborhood -/

/-- A local equality of meromorphic functions continues to every regular point of a connected domain. -/
theorem roots_eq_of_meromorphic_continuation (V : Set ℂ) (hV : IsPreconnected V)
    (f g : ℂ → ℂ) (hf : MeromorphicOn f V) (hg : MeromorphicOn g V)
    (a b : ℂ) (ha : a ∈ V) (hb : b ∈ V) (he : f =ᶠ[nhds a] g)
    (hfc : ContinuousAt f b) (hgc : ContinuousAt g b) : f b = g b := by
  have hfg : MeromorphicOn (fun z => f z - g z) V := hf.sub hg
  have hzero : ∀ᶠ z in nhdsWithin a {a}ᶜ, f z - g z = 0 :=
    (he.filter_mono nhdsWithin_le_nhds).mono fun z => sub_eq_zero.mpr
  have horder := meromorphicOrderAt_eq_top_iff.mpr hzero
  have hzerob := meromorphicOrderAt_eq_top_iff.mp (hfg.meromorphicOrderAt_eq_top_of_isPreconnected hV ha hb horder)
  have heqb : (fun z => f z - g z) =ᶠ[nhdsWithin b {b}ᶜ] (fun _ => 0) := hzerob
  have hlim : Tendsto (fun z => f z - g z) (nhdsWithin b {b}ᶜ) (nhds 0) :=
    tendsto_const_nhds.congr' heqb.symm
  exact sub_eq_zero.mp (tendsto_nhds_unique
    ((hfc.sub hgc).tendsto.mono_left nhdsWithin_le_nhds) hlim)

end DOZZ.Proofs
