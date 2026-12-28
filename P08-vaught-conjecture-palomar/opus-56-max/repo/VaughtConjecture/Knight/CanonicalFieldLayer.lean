/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.CanonicalPairedProfiles
public import VaughtConjecture.Knight.SeparatedSourceLayerCarrier
public import VaughtConjecture.Knight.PairedCoupledSections

/-! # Canonical controllers normalized over the complete field inventory

`X` retains all fields, including fields not yet present at this grade. Both
normalization and controller agreement cuts use all of `X`. Only the actual
occurrence map is projected when checking inherited-row lawfulness. The new
controller family and its selected sections are constructed, not supplied.
-/

@[expose] public section

set_option autoImplicit false
namespace VaughtConjecture.Knight.CanonicalFieldLayer
open Transform Value ExtOrd SourcePrefixRows SharpWitnessComposition
open PairedSlotEncoding PairedSlotComparison
noncomputable section

variable {ι : Type*} [DecidableEq ι] {A : Finset ι} {D : CellScheme A}
variable (sem : Semantics D) (j : ℕ) (X : Type*) [Fintype X] (occ : Cell D → X)

def ceiling : ExtOrd := ofOrd (Ordinal.omega0 * (2 * Fintype.card X + 1 : ) + j)

theorem grid_bound {h} (hh : h ∈ sourceGrid j (Fintype.card X)) :
    h ≤ ceiling j X := by
  classical
  rcases Finset.mem_insert.mp hh with rfl | hh
  · simp
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hh
  have hb' : b ≤ 2 * Fintype.card X + 1 := by
    grind
  exact ofOrd_le_ofOrd.mpr (add_le_add (by gcongr) le_rfl)

theorem grid_short {h} (hh : h ∈ sourceGrid j (Fintype.card X)) :
    Short j h := by
  classical
  rcases Finset.mem_insert.mp hh with rfl | hh
  · exact Or.inl rfl
  obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hh
  exact Or.inr (by simp [finitePart_mul_add])

end
end VaughtConjecture.Knight.CanonicalFieldLayer
