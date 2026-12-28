/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.WholeDonorBoundary
public import VaughtConjecture.Knight.RequestAttachment

/-! # Literal ordered restrictions of the inherited boundary

An occurrence-exact semantic face with a strictly increasing occurrence map
and the correct plan restricts literally to its input cell scheme. The
restricted occurrence map is the installed map, even when the input is not
an initial segment. Rows are recovered on every original lower-domain argument.

Both faces of `WholeDonorBoundary` satisfy these hypotheses. No legality of
the incomplete boundary, or of a future mixed completion, is assumed.
-/

@[expose] public section

set_option autoImplicit false

namespace VaughtConjecture.Knight.OrderedFaceRestriction

open AmalgamationPlan Transform Value ExtOrd
open CellScheme.restrictFace (toCell belowMap)

variable {m n : ℕ} {B : Finset (Fin n)}
variable (D : SemScheme m) (K : CellScheme (ι := Fin n) Finset.univ)
  (sem : Semantics K) (f : Fin m ↪ Fin n) (hB : Finset.univ.image f = B)
  (F : ExactSemanticFace (PointImageSemantics.rows D.scheme f hB D.rows) sem)
  (hmono : StrictMono F.map)
  (hplan : Plan.restrictPlan K.plan B = D.scheme.plan.image (Finset.image f))

include hB hplan in
theorem visible : Finset.univ.image f ∈ K.plan := hB ▸ (Finset.mem_inter.mp (show B ∈ Plan.restrictPlan K.plan B by
    rw [hplan, ← hB]
    exact Finset.mem_image.mpr ⟨_, D.scheme.isPlan.domain_mem, rfl⟩)).1

theorem scope_map (c : Cell D.scheme) : K.scope (F.map c) ⊆ Finset.univ.image f := by
  change (K.cell _).1 ⊆ _
  rw [F.index c]
  exact Finset.image_subset_image (Finset.subset_univ _)

include F hmono in
theorem card_face :
    (K.restrictFace f (visible D K f hB hplan)).card = D.scheme.card :=
  CellScheme.restrictFace.card_restrictFace_of_emb K f _
    hmono (by simp [scope_map])
    fun d hd => F.exhaustive d (by grind)

theorem toCell_eq (c : Cell D.scheme) :
    toCell K f _
      (Fin.cast (card_face D K sem f hB F hmono hplan).symm c) = F.map c :=
  CellScheme.restrictFace.toCell_cast_eq_of_emb K f _
    hmono (by grind [scope_map]) (card_face D K sem f hB F hmono hplan) c

include F hmono in
/-- Literal cell-scheme equality, not just an equivalence of lawful sections. -/
theorem scheme_eq : K.restrictFace f (visible D K f hB hplan) = D.scheme := by
  refine CellScheme.ext_of_components ?_ (by grind [card_face]) ?_
  · grind [Finset.image_injective, image_restrictFace_plan]
  intro c
  rw [CellScheme.restrictFace.cell_eq, toCell_eq D K sem f hB F hmono hplan]
  apply Prod.ext
  · apply Finset.image_injective f.injective
    rw [K.image_pullCell_fst f (by simp [scope_map])]
    exact congrArg Prod.fst (F.index c)
  change K.grade _ = D.scheme.grade c
  exact congrArg Prod.snd (F.index c)

private theorem E_congr {c c'} (h : c = c') (x) :
    sem.E c x = sem.E c' ⟨x.1, h ▸ x.2⟩ := by
  aesop

/-- Every restricted row argument is exactly the corresponding original argument. -/
theorem row_eq (c : Cell D.scheme) (d) :
    (sem.restrictFace f _).E
      (Fin.cast (card_face D K sem f hB F hmono hplan).symm c)
      ⟨Fin.cast (card_face D K sem f hB F hmono hplan).symm d.1, by
        rw [CellScheme.cell_cast_of_eq (scheme_eq D K sem f hB F hmono hplan) d.1,
          CellScheme.cell_cast_of_eq (scheme_eq D K sem f hB F hmono hplan) c]
        exact d.2⟩ = D.rows.E c d := by
  refine (E_congr K sem (toCell_eq D K sem f hB F hmono hplan c) _).trans ?_
  refine (congrArg _ (Subtype.ext ?_)).trans (F.row c (PointImageSemantics.belowEquiv D.scheme f hB c d))
  exact toCell_eq D K sem f hB F hmono hplan d.1

/-- An ordered exact face of a legal output is the literal semantic restriction. -/
theorem restrict_eq {a b} (D) (E : SemScheme b) (f : Fin a ↪ Fin b)
    {T} (hf : Finset.univ.image f = T)
    (G : ExactSemanticFace (PointImageSemantics.rows D.scheme f hf D.rows) E.rows)
    (hm : StrictMono G.map)
    (hp) :
    E.restrictFace f (visible D E.scheme f hf hp) = D := by
  have he := scheme_eq D E.scheme E.rows f hf G hm hp
  exact SemScheme.ext_of_components (congrArg CellScheme.plan he) (congrArg CellScheme.card he)
    (CellScheme.cell_cast_of_eq he) (row_eq D E.scheme E.rows f hf G hm hp)

end VaughtConjecture.Knight.OrderedFaceRestriction
