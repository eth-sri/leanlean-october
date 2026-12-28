/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.LowOnlyCompleteFields
public import VaughtConjecture.Knight.PartialSections

/-! # Literal common-root transport for the gate-free LOW family

The input records occurrence and row identities, not a supplied repair or a
lawfulness-transport conclusion. The latter and opposite-face installation are
derived from those identities and the two original schemes' bountifulness.
-/

@[expose] public section

namespace VaughtConjecture.Knight.LowOnly

open Transform Value ExtOrd AmalgamationPlan CappedDonor

variable {n : ℕ} {P C : SemScheme n}

/-- The complete common root, with exact original source rows. -/
structure CommonRoot (P C : SemScheme n) where
  A : Finset _
  B : Finset _
  A_mem : A ∈ P.scheme.plan
  B_mem : B ∈ C.scheme.plan
  card : A.card = B.card
  face : P.scheme.below (A, A.card) ≃ C.scheme.below (B, B.card)
  grade : ∀ a, P.scheme.grade a.1 = C.scheme.grade (face a).1
  scope : ∀ a b, P.scheme.scope a.1 ⊆ P.scheme.scope b.1 ↔
    C.scheme.scope (face a).1 ⊆ C.scheme.scope (face b).1
  row : ∀ (a d hd),
    P.rows.E a.1 d = C.rows.E (face a).1 ⟨(face ⟨d.1, d.2.trans a.2⟩).1, hd⟩

namespace CommonRoot

variable (R : CommonRoot P C)

def fullP {j} (a : P.scheme.below (faceIndex R.A j)) :
    P.scheme.below (R.A, R.A.card) :=
  ⟨a.1, a.2.1, a.2.2.trans (min_le_left ..)⟩

def fullC {j} (a : C.scheme.below (faceIndex R.B j)) :
    C.scheme.below (R.B, R.B.card) :=
  ⟨a.1, a.2.1, a.2.2.trans (min_le_left ..)⟩

def faceAt (j) : P.scheme.below (faceIndex R.A j) ≃
    C.scheme.below (faceIndex R.B j) where
  toFun a := ⟨(R.face _).1, (R.face _).2.1,
    le_min (R.face _).2.2
      ((R.grade (R.fullP a)).symm.trans_le (a.2.2.trans (min_le_right ..)))⟩
  invFun a := ⟨(R.face.symm _).1, (R.face.symm _).2.1,
    le_min (R.face.symm (R.fullC a)).2.2 (by
      have hg := R.grade (R.face.symm (R.fullC a))
      rw [Equiv.apply_symm_apply] at hg
      exact hg.trans_le (a.2.2.trans (min_le_right ..)))⟩
  left_inv a := by
    apply Subtype.ext
    change (R.face.symm (R.face _)).1 = a.1
    aesop
  right_inv a := by
    apply Subtype.ext
    change (R.face (R.face.symm _)).1 = a.1
    aesop

theorem at_grade {j} (a) :
    P.scheme.grade a.1 = C.scheme.grade (R.faceAt j a).1 := R.grade (R.fullP a)

/-- Lawfulness transport is proved from every actual row identity. -/
theorem respects_iff {j} (v) :
    RespectsSemanticsBelow C.rows _ v ↔
      RespectsSemanticsBelow P.rows _ fun a => v (R.faceAt j a) := by
  have h := respects_iff_of_equiv _
    R.at_grade (fun a b => R.scope (R.fullP a) (R.fullP b))
    (fun a => R.row (R.fullP a)) fun a => v (R.faceAt j a)
  simp_all [Function.comp_def]

def Shared (u : Cell P.scheme → ExtOrd) (v : Cell C.scheme → ExtOrd) : Prop :=
  ∀ a, u a.1 = v (R.face a).1

theorem shared_at {u v}
    (h : R.Shared u v) {j} (a) :
    u a.1 = v (R.faceAt j a).1 := h (R.fullP a)

/-- Installing the present vector keeps the entire common root, including its future part. -/
theorem shared_complete {j u v}
    (h : R.Shared u v) (u' v')
    (hface : ∀ a : P.scheme.below _,
      u' (a.mono (faceIndex_le R.A j)) =
        v' (CellScheme.below.mono (faceIndex_le R.B j) (R.faceAt j a))) :
    R.Shared (completeAt u u') (completeAt v v') := by
  intro a
  by_cases hj : P.scheme.grade a.1 ≤ j
  · let a' : P.scheme.below (faceIndex R.A j) := ⟨a.1, a.2.1, le_min a.2.2 hj⟩
    exact (completeAt_present u u' _).trans
      ((hface a').trans
        (completeAt_present v v' _).symm)
  rw [completeAt_future u u' a.1 (not_le.mp hj),
    completeAt_future v v' _ (by grind [R.grade])]
  aesop

/-- Prescribe the private root in the original donor, preserving all donor caps.
Empty roots and nominal grade zero need no bountifulness call. -/
theorem installP {j u}
    (hu : RespectsSemanticsBelow P.rows _ u)
    {v}
    (hv : RespectsSemanticsBelow C.rows _ v)
    {γ} (hγ : SelfVis (effC n j).2 γ)
    (hag : ∀ a : P.scheme.below _,
      min (u (a.mono (faceIndex_le R.A j))) γ =
        min (v (CellScheme.below.mono (faceIndex_le R.B j) (R.faceAt j a))) γ) :
    ∃ u', RespectsSemanticsBelow P.rows _ u' ∧
      (∀ d, min (u' d) γ = min (u d) γ) ∧
      ∀ a : P.scheme.below _,
        u' (a.mono (faceIndex_le R.A j)) =
          v (CellScheme.below.mono (faceIndex_le R.B j) (R.faceAt j a)) := by
  by_cases hk : 0 < min R.A.card j
  · exact P.bountiful.extend (faceIndex_mem R.A_mem hk)
      (effC_mem (by omega)
        ((hk.trans_le (min_le_left ..)).trans_le (by simpa using Finset.card_le_univ R.A)))
      _ ((R.respects_iff _).mp (hv.mono _))
      hu hγ hag
  exact ⟨u, hu, by simp, fun a => (faceIndex_absent hk a).elim⟩

/-- The reverse original-face installation uses the inverse actual root map. -/
theorem installC {j v}
    (hv : RespectsSemanticsBelow C.rows _ v)
    {u}
    (hu : RespectsSemanticsBelow P.rows _ u)
    {γ} (hγ : SelfVis (effC n j).2 γ)
    (hag : ∀ a : P.scheme.below _,
      min (v (CellScheme.below.mono (faceIndex_le R.B j) (R.faceAt j a))) γ =
        min (u (a.mono (faceIndex_le R.A j))) γ) :
    ∃ v', RespectsSemanticsBelow C.rows _ v' ∧
      (∀ d, min (v' d) γ = min (v d) γ) ∧
      ∀ a : P.scheme.below _,
        v' (CellScheme.below.mono (faceIndex_le R.B j) (R.faceAt j a)) =
          u (a.mono (faceIndex_le R.A j)) := by
  by_cases hk : 0 < min R.B.card j
  · obtain := C.bountiful.extend (faceIndex_mem R.B_mem hk)
      (effC_mem (by omega)
        ((hk.trans_le (min_le_left ..)).trans_le (by simpa using Finset.card_le_univ R.B)))
      (faceIndex_le R.B j) (show RespectsSemanticsBelow C.rows _
        fun a => u (CellScheme.below.mono (faceIndex_le R.A j) ((R.faceAt j).symm a)) by
      apply (R.respects_iff _).mpr
      simpa using hu.mono _) hv hγ (by grind)
    grind
  exact ⟨v, hv, by simp, fun a => (faceIndex_absent hk (R.faceAt j a)).elim⟩

end CommonRoot
end VaughtConjecture.Knight.LowOnly
