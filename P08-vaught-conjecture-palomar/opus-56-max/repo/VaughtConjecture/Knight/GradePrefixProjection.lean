/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.FullScopeBountiful
public import VaughtConjecture.Knight.RowReadback
public import VaughtConjecture.Knight.FreeDiagonal
public import VaughtConjecture.Knight.MixedGradeInterpolation

/-! # Lawful projection from lawful grade-capped prefixes

The raw vector need not be lawful or belong to a single admitted catalogue.
It suffices that its cap at each grade is lawful through that grade, with
antitone heights. The projected vector uses the height at each cell's own
grade. This is the finite semantic observation of new72 §5.
-/

@[expose] public section

set_option autoImplicit false
namespace VaughtConjecture.Knight.GradePrefixProjection
open Transform Value ExtOrd AmalgamationPlan
variable {ι : Type*} [DecidableEq ι] {A : Finset ι} {D : CellScheme A}
  {sem : Semantics D} {BJ : Finset ι × ℕ} {ρ : Cell D → ExtOrd} {H : ℕ → ExtOrd}

/-- At an owner the projected locality target is exactly the target of its
lawful grade prefix; availability also stays within that single grade. -/
theorem respectsBelow (ha : Antitone H)
    (hp : ∀ j ≤ BJ.2, RespectsSemanticsBelow sem (BJ.1, j)
      fun d => min (ρ d.1) (H j)) :
    RespectsSemanticsBelow sem BJ fun d => min (ρ d.1) (H (D.grade d.1)) where
  orderly d := (hp _ d.2.2).orderly ⟨d.1, d.2.1, le_rfl⟩
  locality c := by
    refine transformsTo_congr rfl rfl ?_ ((hp (D.grade c.1) c.2.2).locality ⟨c.1, c.2.1, le_rfl⟩)
    funext d
    change min (min (ρ d.1) _) _ =
      min (min (ρ d.1) (H (D.grade d.1))) _
    have hdc : H (D.grade c.1) ≤ H (D.grade d.1) := ha d.2.2
    grind
  availability c e hs hg := by
    obtain ⟨w, hw, hle⟩ := (hp _ c.2.2).availability
      ⟨c.1, c.2.1, le_rfl⟩ ⟨e.1, e.2.1, hg.symm.le⟩ hs hg
    refine ⟨⟨w.1, w.2.1, w.2.2.trans c.2.2⟩, hw, ?_⟩
    simp_all

end VaughtConjecture.Knight.GradePrefixProjection
