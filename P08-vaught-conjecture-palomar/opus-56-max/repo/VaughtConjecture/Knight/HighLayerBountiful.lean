/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.SeparatedSourceLayerCarrier
public import VaughtConjecture.Knight.EffectiveGradeLifting

/-! # Bountifulness survives a strictly higher full-scope layer

Only literal old rows and old bountifulness are required. A proper prescription
has no new-grade occurrences: lift below the old grade ceiling, then paste the
new upper tail at the original permitted cap. This does not cover prescribed
proper owners of the new grade, nor force positive upper continuation.
-/

@[expose] public section

set_option autoImplicit false
namespace VaughtConjecture.Knight.HighLayerBountiful
open Transform Value ExtOrd CoatomBoundaryExtension AmalgamationPlan SourceLayerCarrier
noncomputable section

variable {ι : Type*} [DecidableEq ι] {A : Finset ι}
variable (D : CellScheme A) (Q : Type*) [Fintype Q] (l : ℕ) (hl : 0 < l) (hlA : l ≤ A.card)

abbrev old (d) := toCell D Q l hl hlA (.inl d)

/-- Exact domains whenever the new index is absent: proper scopes and low
full-scope cuts are handled by the same equivalence. -/
def equiv (J) (hJ : ¬ GradedLe (A, l) J) :
    D.below J ≃ (scheme D Q l hl hlA).below J :=
  Equiv.ofBijective (fun d => ⟨old D Q l hl hlA d.1, by
    grind [cell_toCell, index]⟩) ⟨fun d e h => Subtype.ext ((old_order D Q l hl hlA).injective (by grind)), by
      intro d
      cases he : toOcc D Q l hl hlA d.1 with
      | inl c =>
        refine ⟨⟨c, by
          grind [cell_eq, index]⟩, Subtype.ext ?_⟩
        grind [toCell_toOcc]
      | inr => grind [cell_eq, index]⟩

theorem equiv_cell (J hJ d) :
    (scheme D Q l hl hlA).cell (equiv D Q l hl hlA J hJ d).1 = D.cell d.1 :=
  cell_toCell ..

end
end VaughtConjecture.Knight.HighLayerBountiful
