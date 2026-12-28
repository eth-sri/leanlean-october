/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.OrbitPrefixSupport

/-! # Support substitution at one fixed external threshold

The ordinary receiving renderer is composed across point scopes. Its intermediate
auxiliaries are genuine values, not additional original fields. Substitution
below proves that their replacement orbits remain supported by the original
fields and the same visible grid. The endpoint offset is treated separately:
replacing an endpoint again leaves that endpoint, not the new offset.
-/

@[expose] public section

set_option autoImplicit false
namespace VaughtConjecture.Knight.OrbitPrefixSupport
open Transform Value ExtOrd

/-- Literal fields themselves have support, even if they are invisible. -/
theorem supported_field {X} (K G p) (d : X) :
    Supported K G p (p d) := by
  rcases ExtOrd.cases _ with he | he | ⟨a, he⟩
  · exact Or.inl he
  · exact Or.inr (Or.inr ⟨d, K, le_rfl, by simp_all⟩)
  refine Or.inr (Or.inr ⟨d, min (finitePart a) K, by omega, ?_⟩)
  rw [he, extVisibilityReplace_ofOrd, ofOrd_inj, visibilityReplace]
  split_ifs with h
  · rw [min_eq_left h.le]
    exact (decomposition a).symm
  rfl

end VaughtConjecture.Knight.OrbitPrefixSupport
