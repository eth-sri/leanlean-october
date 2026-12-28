/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.RelativeLadderLayer

/-! # Rendering a new numerical table on a retained ladder anchor

Only field ranks are identified. The installed rows continue to use the birth
catalogue, while the rendered vector reads the incoming numerical values.
-/

@[expose] public section

set_option autoImplicit false
namespace VaughtConjecture.Knight.RelativeLadderLayer
open Transform Value ExtOrd LadderScalarRendering
noncomputable section
variable {ι X Q : Type*} [DecidableEq ι] [Fintype X] [Fintype Q] {A : Finset ι}
variable (D : CellScheme A) (sem : Semantics D) (hA : 0 < A.card)
  (field : Cell D → X) (fields : Q → X → ExtOrd) (hp : ∀ d, D.scope d ≠ A)

def renderWith (a : Q) (p : X → ExtOrd) (C : ExtOrd) :
    Cell (carrier D hA (X := X) (Q := Q)) → ExtOrd :=
  image D hA field fields a (LadderScalarRendering.level (values p) C)

theorem renderWith_old (a p C)
    (hr : ∀ x, ranks fields a x = fieldRank p x) (d) :
    renderWith D hA field fields a p C (old D hA d) = p (field d) := by
  simp_all [renderWith, image, field_readback]

theorem renderWith_bound (a p) {C}
    (hC : ∀ x, p x ≤ C) (d) :
    renderWith D hA field fields a p C d ≤ C := level_le (values_bound hC) _

theorem renderWith_respects {j} (a p) {C}
    (hr : ∀ x, ranks fields a x = fieldRank p x)
    (hC : ∀ x, p x ≤ C) (hv : ∀ x, SelfVis 1 (p x)) (hvis : SelfVis 1 C)
    (ha : RespectsSemanticsBelow sem (A, j) fun d => p (field d.1)) :
    RespectsSemanticsBelow (rows D sem hA field fields hp) (A, j)
      fun d => renderWith D hA field fields a p C d.1 := by
  by_cases C = ⊥
  · have he (d ) :
        renderWith D hA field fields a p C d = ⊥ :=
      by grind [renderWith_bound]
    simp_all
    exact ⟨fun _ => rfl, by grind [TransformsTo.to_bot],
      by grind⟩
  apply image_respects D sem hA field fields hp a _ (level_mono (values_bound hC))
    (level_zero ..) (level_visible hv hvis)
    (by grind [level_pos, bot_not_values, values_bound])
  grind [field_readback]

/-- Agreement includes unused rungs and shadows of every retained anchor. -/
theorem renderWith_agreement {a b p q C h}
    (hra : ∀ x, ranks fields a x = fieldRank p x)
    (hrb : ∀ x, ranks fields b x = fieldRank q x)
    (ha : ∀ x, p x ≤ C) (hb : ∀ x, q x ≤ C) (hC : h ≤ C)
    (hag : ∀ x, min (p x) h = min (q x) h)
    (d) :
    min (renderWith D hA field fields a p C d) h =
      min (renderWith D hA field fields b q C d) h := by
  rcases cell_cases D hA d with ⟨d, rfl⟩ | ⟨v, rfl⟩
  · grind [renderWith_old]
  have hh := render_cap_agreement _ le_rfl hra hrb ha hb hC hag v
  change min (LadderScalarRendering.level _ C
    _) h = _
  rw [rankIndex_added]
  change min _ h =
    min (LadderScalarRendering.level _ C
      _) h
  rwa [rankIndex_added]

theorem renderWith_supported (a p C d) :
    renderWith D hA field fields a p C d = ⊥ ∨
      (∃ x, renderWith D hA field fields a p C d = p x) ∨
      renderWith D hA field fields a p C d = C := by
  rcases level_supported _ C _ with hz | hm | hc
  · aesop
  · obtain ⟨_, x, hx⟩ := mem_values.mp hm
    exact Or.inr (Or.inl ⟨x, hx.symm⟩)
  aesop

end
end VaughtConjecture.Knight.RelativeLadderLayer
