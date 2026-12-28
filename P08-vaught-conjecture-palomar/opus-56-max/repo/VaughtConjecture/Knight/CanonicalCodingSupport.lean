/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.HighLayerBountiful
public import VaughtConjecture.Knight.GradeCutLayerRows
public import VaughtConjecture.Knight.CanonicalFieldLayer
public import VaughtConjecture.Knight.SeparatedSourceLayerCarrier
public import VaughtConjecture.Knight.PairedSlotComparison
public import VaughtConjecture.Knight.NormalForm
public import VaughtConjecture.Knight.Reduction
public import VaughtConjecture.Knight.VisibilityAlgebra
public import VaughtConjecture.Knight.Domain
public import VaughtConjecture.Knight.CappedLifting
public import VaughtConjecture.Knight.PairedCoupledSections
public import VaughtConjecture.Knight.SourcePrefixLayer
public import VaughtConjecture.Knight.SourceBlockLocalityTransport
public import VaughtConjecture.Knight.AmbientGradeCharts
public import VaughtConjecture.Knight.CanonicalPairedInverse
public import VaughtConjecture.Knight.RowFactorization
public import VaughtConjecture.Knight.ScopedSourcePrefixLayer
public import VaughtConjecture.Knight.GradeSplice
public import VaughtConjecture.Knight.WitnessSplice
public import VaughtConjecture.Knight.EffectiveGradeLifting

/-! # Coding from finite canonical fields and supported orbits

Shortness alone does not bound the ordinal block. These lemmas use the
actual coded field inventory and grid, and retain coding under replacement.
-/

@[expose] public section

set_option autoImplicit false
namespace VaughtConjecture.Knight.CanonicalCodingSupport
open Transform Value ExtOrd PairedSlotComparison SourcePrefixRows
noncomputable section

theorem replacement {k i x} (hx : x.IsCodedLabel k) (hi : i ≤ k) :
    IsCodedLabel k (extVisibilityReplace x k i) := by
  rcases hx with rfl | ⟨b, j, hj, rfl⟩
  · exact Or.inl rfl
  by_cases j < k
  · rw [extVisibilityReplace_ofOrd, visibilityReplace,
      ite_eq_left (by rwa [finitePart_mul_add]), ordinalReplace, limitPart_mul_add]
    exact Or.inr (by grind)
  rw [extVisibilityReplace_of_le_finitePart (by grind [finitePart_mul_add])]
  exact Or.inr (by grind)

theorem supported {X k G} {p : X → ExtOrd}
    (hG : ∀ x ∈ G, IsCodedLabel k x) (hp : ∀ d, IsCodedLabel k (p d))
    {x} (hx : OrbitPrefixSupport.Supported k G p x) : x.IsCodedLabel k := by
  rcases hx with rfl | hx | ⟨d, i, hi, rfl⟩
  · exact Or.inl rfl
  all_goals grind [replacement]

theorem grid (k B) {x} (hx : x ∈ sourceGrid k B) : x.IsCodedLabel k := by
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact Or.inl rfl
  exact Or.inr (by grind)

variable {ι : Type*} [DecidableEq ι] {A : Finset ι}

/-- Coding transport over an appended layer uses the actual inherited row
equivalences; no consistency or catalogue equivalence is substituted. -/
theorem layer (D : CellScheme A) (Q) [Fintype Q]
    (k hk hA hs)
    (sem : Semantics D) (out : Semantics _)
    (hc : sem.IsCoded)
    (hold : ∀ c d, out.E _
      (SeparatedSourceLayerCarrier.ownerEquiv D Q k hk hA hs c d) = sem.E c d)
    (hnew : ∀ q d, IsCodedLabel k
      (out.E (SourceLayerCarrier.toCell D Q k hk hA (.inr q)) d)) : out.IsCoded := by
  intro c d
  obtain ⟨x, rfl⟩ := (SourceLayerCarrier.enumeration D Q k hk hA).surjective c
  change IsCodedLabel ((SourceLayerCarrier.scheme D Q k hk hA).grade
    (SourceLayerCarrier.toCell D Q k hk hA x))
    (out.E (SourceLayerCarrier.toCell D Q k hk hA x) d)
  rw [CellScheme.grade, SourceLayerCarrier.cell_toCell]
  cases x with
  | inl c =>
    obtain ⟨e, rfl⟩ := (SeparatedSourceLayerCarrier.ownerEquiv D Q k hk hA hs c).surjective d
    rw [hold]
    exact hc c e
  | inr q => exact hnew q d

end
end VaughtConjecture.Knight.CanonicalCodingSupport
