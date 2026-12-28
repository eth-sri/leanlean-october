/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.SeparatedSourceLayerCarrier
public import VaughtConjecture.Knight.PairedSlotComparison
public import VaughtConjecture.Knight.NormalForm
public import VaughtConjecture.Knight.Reduction
public import VaughtConjecture.Knight.VisibilityAlgebra
public import VaughtConjecture.Knight.Domain
public import VaughtConjecture.Knight.CappedLifting

/-! # Coupling paired controller layers on their actual carriers

The upper source family remains indexed by the original proper boundary.
Its readings at every lower controller are constructed by the lower paired
section operator. No lower-section existence, agreement or future locality
hypothesis is supplied. Both original long rows and the lower controller rows
remain literal. This is a two-layer construction, not arbitrary-ambient lifting.
-/

@[expose] public section

set_option autoImplicit false

namespace VaughtConjecture.Knight.PairedCoupledSections

open Transform Value ExtOrd SourcePrefixRows SharpWitnessComposition
open PairedSlotEncoding PairedSlotComparison

noncomputable section

theorem short_replace {k i x} (hx : Short k x) (hi : i ≤ k) :
    Short k (extVisibilityReplace x k i) := by
  rcases hx with rfl | rfl | ⟨a, rfl, ha⟩
  · exact Or.inl rfl
  · exact Or.inr (by simp)
  by_cases hk : finitePart a < k
  · rw [extVisibilityReplace_of_finitePart_lt hk]
    exact Or.inr (by grind [finitePart_limitPart_add_nat])
  rw [extVisibilityReplace_of_le_finitePart (not_lt.mp hk)]
  exact Or.inr (by grind)

theorem supported_short {X k} {G : Finset ExtOrd} {p : X → ExtOrd}
    (hG : ∀ z ∈ G, Short k z) (hp : ∀ x, Short k (p x))
    {v} (hv : OrbitPrefixSupport.Supported k G p v) : Short k v := by
  rcases hv with rfl | hv | ⟨d, i, hi, rfl⟩
  · exact Or.inl rfl
  all_goals grind [short_replace]

end
end VaughtConjecture.Knight.PairedCoupledSections
