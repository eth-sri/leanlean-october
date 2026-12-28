module

public import DOZZ.ShiftEquations.Gluing.BandLine
public import DOZZ.ShiftEquations.Strip.Representative
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
import DOZZ.ShiftEquations.Shift.ShiftGluing
import DOZZ.ShiftEquations.Shift.Reflection
public import DOZZ.ShiftEquations.Residual.Calibration
import DOZZ.Complex.Basic
public import DOZZ.Brownian.Reflection.RtheorIdentification
public import DOZZ.Statements.FourPoint.GammaHalfMoment
public import DOZZ.Statements.Correlations.ComplexifyNCharges
public import DOZZ.Statements.Complex.ComplexPolydisc

public section

open MeasureTheory Filter Topology Set

namespace DOZZ.Proofs

/-- Punctured germs are transported by the reflection `w ↦ c - w`. -/
theorem eventually_comp_reflect {p : ℂ → Prop} {z : ℂ} (c : ℂ)
    (h : ∀ᶠ w in 𝓝[≠] (c - z), p w) : ∀ᶠ w in 𝓝[≠] z, p (c - w) := by
  have htend : Tendsto (fun w  => c - w) (𝓝[≠] z) (𝓝[≠] (c - z)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuous_const.sub continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun w hw => by
        grind)
  exact htend.eventually h

/-- Two germs that agree on a punctured neighbourhood and are continuous at the point agree at
the point. -/
theorem eq_of_eventuallyEq_nhdsNE_of_continuousAt {f g : ℂ → ℂ} {z : ℂ}
    (h : f =ᶠ[𝓝[≠] z] g) (hf : ContinuousAt f z) (hg : ContinuousAt g z) : f z = g z :=
  tendsto_nhds_unique (hf.tendsto.mono_left nhdsWithin_le_nhds)
    ((hg.tendsto.mono_left nhdsWithin_le_nhds).congr' h.symm)

variable {γ μ η b c : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) (hμ : 0 < μ) (hη : 0 < η ∧ Q γ - 2 * η > γ)
  (hb : Q γ - η < b ∧ b < Q γ) (hc : Q γ - η < c ∧ c < Q γ) {V₃ : Set (Fin 3 → ℂ)}
  (hV₃ : IsOpen V₃)
  (hV₃mem : ∀ α : Fin 3 → ℝ, ExtendedSeiberg3 γ (α 0) (α 1) (α 2) → complexifyNCharges α ∈ V₃)
  {f₃ : (Fin 3 → ℂ) → ℂ} (hf₃ : DifferentiableOn ℂ f₃ V₃) {x : ℝ} (hx₁ : 2 * η < x)
  (hx₂ : x < Q γ)

include hγ hγ2 hμ hη hb hc hV₃ hV₃mem hf₃ hx₁ hx₂

/-- **A meromorphic function on a strip that equals the physical slice on `(2η, Q)` has the germs
of the continued slice there.** -/
theorem eventuallyEq_structureConstantH_of_physical {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : Ω → Measure ℂ} (hf₃eq : ∀ α , ExtendedSeiberg3 γ (α 0) (α 1) (α 2) →
      f₃ (complexifyNCharges α) =  unitVolumeStructureConstant P M γ (α 0) (α 1) (α 2) ) {h : ℝ} (hh : 0 < h) {C : ℂ → ℂ} (hCm : MeromorphicOn C (horizontalStrip h)) (hCv : ∀ α , 2 * η < α → α < Q γ → C α =  structureConstant P M γ μ α b c ) :
    C =ᶠ[𝓝[≠] (x : ℂ)] fun z => structureConstantH f₃ γ μ (tripleFirst b c z) := by
  obtain ⟨hη0, hηγ⟩ := hη
  set g : ℂ → ℂ := fun z => structureConstantH .. with hg
  set D : Set ℂ := horizontalStrip h ∩ tripleFirst b c ⁻¹' V₃ with hD
  have hES (t : ℝ) : 2 * η < t → _ := fun h1 => extendedSeiberg3_slice hγ hγ2 ⟨hη0, hηγ⟩ hb hc
                     (lt_of_lt_of_le' h1 (by
                       grind))
  have hDmem : ∀ t : ℝ, 2 * η < t → t < Q γ → (t : ℂ) ∈ D := fun t h1 h2 => by
    refine ⟨?_, ?_⟩
    · change _ < h
      simpa using hh
    · change _ ∈ V₃
      rw [tripleFirst_ofReal]
      tauto
  have hgval (t : ℝ) : _ → _ → g t = (structureConstant P M γ μ t b c) := fun h1 h2 => by
        change structureConstantH .. = _
        rw [tripleFirst_ofReal]
        exact structureConstantH_complexify hμ (hf₃eq _ (hES t h1 h2))
  set W := connectedComponentIn D (x : ℂ) with hW
  have hWsub : W ⊆ D := connectedComponentIn_subset ..
  have hxW  := mem_connectedComponentIn (hDmem x hx₁ hx₂)
  exact ShiftGluing.meromorphicOn_eventuallyEq_of_frequently
    (fun z hz => (fun z hz => hCm z hz.1) z (hWsub hz)) (fun z hz => (fun z hz =>
                    meromorphicOn_structureConstantH_comp hV₃ hf₃ hμ (differentiable_tripleFirst) z hz.2) z (hWsub hz))
    isPreconnected_connectedComponentIn hxW hxW
    ((tendsto_ofReal_nhdsNE x).frequently (eventually_nhdsWithin_of_eventually_nhds (eventually_of_mem (Ioo_mem_nhds hx₁ hx₂)
                                                   fun t ht => (hCv t ht.1 ht.2).trans (hgval t ht.1 ht.2).symm)).frequently)

/-- The continued slice is analytic at real points of `(2η, Q)` (there `s > 0`). -/
theorem analyticAt_structureConstantH_slice :
    AnalyticAt ℂ (fun z => structureConstantH f₃ γ μ (tripleFirst b c z)) x := by
  have hES  :=
    extendedSeiberg3_slice hγ hγ2 hη hb hc
      (lt_of_lt_of_le' hx₁ (by
        grind)) hx₂
  refine analyticAt_structureConstantH_comp hV₃ hf₃ hμ  differentiable_tripleFirst  ?_ ?_
  · rw [tripleFirst_ofReal]
    tauto
  · intro n hn
    rw [tripleFirst_ofReal, sExpC_complexify] at hn
    have hs : 0 < sExp γ x b c := by
      unfold sExp
      bound
    have hn' : sExp γ x b c = -n := by exact_mod_cast hn
    grind

end DOZZ.Proofs
