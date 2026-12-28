/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.GrowthHigherMixedCharts
public import VaughtConjecture.Knight.GrowthMixedGradeOne

/-! # Complete-field admission from arbitrary higher mixed sections

The lawful grade-one restriction provides finite bottom reflection for each
higher owner's actual chart. Each positive grade maximum therefore produces
an admitted capped complete vector; a zero maximum uses the independent zero
state. Neither admission nor a whole-section extension is an input.
-/

@[expose] public section

namespace VaughtConjecture.Knight.GrowthHigherMixed
open AmalgamationPlan Transform Value ExtOrd Padded
open SupportLadderRows LadderScalarRendering Padded
noncomputable section
variable {ι : Type*} [DecidableEq ι] {A B C : Finset ι}
  {R : Finset (Finset ι)} {m n J : ℕ}
  {I : WholeDonorBoundary.Input A B C R m n J} (F : Source I) (hA : 0 < A.card) (hB : B ⊂ A) (hC : C ⊂ A)
  (t : ℕ) (ht : t + 2 ≤ A.card)
local notation "P" => tower F hA hB hC t ht
local notation "D" => carrier F hA hB hC t ht
local notation "Rows" => rows F hA hB hC t ht
local notation "Fld" => F.Field
local notation "Pt" => RelativeLadderLayer.Point (X := Fld) (Q := F.Anchor 1)
local notation "ranks₁" => RelativeLadderLayer.ranks (F.fields 1)
local notation "rungs" => RelativeLadderLayer.rungs (X := Fld)

variable (U : Finset ι) (hU : U ∈ R)
  (hm : U = A ∨ ScopeReplicationCarrier.Mixed B C U)
  (j : ℕ) (hj : j ≤ U.card) (hj0 : 1 ≤ j)
  {p : CellScheme.below (carrier F hA hB hC t ht) (U, j) → ExtOrd}

theorem ladder_lawful (hp : RespectsSemanticsBelow Rows _ p) :
    SupportLadderRows.Lawful ranks₁
      fun v => p (ladderAt F hA hB hC t ht U hU hm j hj hj0 v) := GrowthMixedGradeOne.ladder_lawful F hA hB hC P U
    _ hm
    (hp.mono (by grind [GradedLe]))

section Owner
variable (c : Cell (tower F hA hB hC t ht).carrier)
  (hc : (tower F hA hB hC t ht).carrier.scope c = A)
  (hg : (tower F hA hB hC t ht).carrier.grade c ≤ j)
  (O : Padded.Origin F hA hB hC t ht c)
  {τ : ExtOrd → ExtOrd} (hτ : Witness (gTop ((tower F hA hB hC t ht).carrier.grade c)) τ)
  (hread : ∀ (z : CellScheme.below (carrier F hA hB hC t ht) (U, j))
      (hz : (carrier F hA hB hC t ht).grade z.1 ≤
        (tower F hA hB hC t ht).carrier.grade c),
    τ ((tower F hA hB hC t ht).rows.E c
      (nativeArgument F hA hB hC t ht U j c hc z hz)) =
        min (p z) (p (place F hA hB hC t ht U hU hm j hj c hc hg)))

include hread in
theorem owner_ladder_read (v : Pt) :
    τ (SupportLadderRows.image ranks₁
      (Padded.anchor F hA hB hC O.birth O.height O.member)
      (LadderScalarRendering.level (values (O.member.1))
        (Padded.ceiling F O.birth)) v) =
      min (p (ladderAt F hA hB hC t ht U hU hm j hj hj0 v))
        (p (place F hA hB hC t ht U hU hm j hj c hc hg)) := by
  have he : (P).rows.E c (nativeArgument F hA hB hC t ht U j c hc
      _ ((congrArg Prod.snd (ladderAt_index F hA hB hC t ht U hU hm j hj hj0 v)).le.trans
      ((P).carrier.grade_pos c))) =
      (P).rows.E c (O.ladderArgument v) :=
    (P).rows.E_congr rfl (by simp [erase_ladderAt])
  exact (congrArg τ (he.trans (O.row_ladder v)).symm).trans (by grind)

include hj0 hτ hread in
/-- Reflection on every complete field, including hidden and future fields.
No global bottom-reflection property of the chart is asserted. -/
theorem owner_bottom_reflection (hp : RespectsSemanticsBelow Rows (U, j) p)
    (hne : p (place F hA hB hC t ht U hU hm j hj c hc hg) ≠ ⊥) (f : Fld) :
    τ (O.member.1 f) = ⊥ → O.member.1 f = ⊥ := by
  let a := Padded.anchor F hA hB hC O.birth O.height O.member
  let H := Padded.ceiling F O.birth
  have hceil := owner_ceiling F hA hB hC t ht U hU hm j hj c hc hg O hread
  have hHne : H ≠ ⊥ := by grind [hτ.bot]
  have : Nonempty (F.Anchor 1) := ⟨GrowthLeafRecognition.zeroMember F 1 le_rfl⟩
  have h0 : LadderScalarRendering.level (values (O.member.1)) H 0 = ⊥ :=
    level_zero _ _
  have hf : ∀ i, 0 < i → i ≤ rungs →
      LadderScalarRendering.level (values (O.member.1)) H i ≠ ⊥ :=
    by grind [level_pos, bot_not_values, values_bound, O.member.bound]
  have hr := owner_ladder_read F hA hB hC t ht U hU hm j hj hj0 c hc hg O hread
  have hrefl := SupportLadderRows.bottom_reflection_image (GrowthLeafRecognition.rank_le_rungs F)
    (GrowthLeafRecognition.rungs_pos F) (by grind [ladder_lawful])
    a h0 hf hne hr (by
    have he := O.row_ladder (SupportLadderRows.leaf (GrowthLeafRecognition.rungs_pos F) a)
    rw [O.row_spare] at he
    grind [SupportLadderRows.image, SupportLadderRows.index_leaf, FiniteProfileControllers.cut_refl]) (shadow a f)
  grind [SupportLadderRows.image, GrowthLeafRecognition.index_shadow_self, Padded.anchor_ranks, field_readback]

end Owner

/-- Admission of each grade-capped complete shadow vector is constructed from
the actual maximal owner's chart. There is no upward-admission step. -/
theorem exists_admitted_at (hp : RespectsSemanticsBelow Rows _ p)
    (k) (hk : 2 ≤ k) (hkj : k ≤ j) (hkt : k ≤ t + 2) :
    F.Adm k fun f => min (shadowSup F hA hB hC t ht U hU hm j hj hj0 p f)
      (gradeMax F hA hB hC t ht U j p k) := by
  by_cases hz : gradeMax F hA hB hC t ht U j p k = ⊥
  · simpa [hz] using F.zero k
  obtain ⟨c, hc, hg, hmax⟩ := exists_maximal_owner F hA hB hC t ht U hU hm j hj hp
    k (by omega) hkj hkt
  let O := Padded.origin F hA hB hC t ht c hc (hk.trans_eq hg.symm)
  obtain ⟨τ, hτ, hr⟩ := exists_owner_chart F hA hB hC t ht U hU hm j hj hp
    c hc _
  have hb := (congrArg Prod.snd O.owner_index).symm.trans hg
  have hS := F.map (by omega) (by grind) (hg ▸ hτ) (owner_bottom_reflection F hA hB hC t ht U hU hm j hj hj0 c hc
      (hg.le.trans hkj) O hτ hr hp (by grind))
  grind [owner_recognition]

/-- Lawfulness on the entire original boundary, including originals absent
from the prescribed mixed scope, follows from the constructed admissible profile. -/
theorem boundary_capped_lawful (hp : RespectsSemanticsBelow Rows _ p)
    (k) (hk : 2 ≤ k) (hkj : k ≤ j) (hkt : k ≤ t + 2) :
    RespectsSemanticsBelow I.rows (A, k) fun d =>
      min (shadowSup F hA hB hC t ht U hU hm j hj hj0 p (F.field d.1))
        (gradeMax F hA hB hC t ht U j p k) :=
  F.lawful (exists_admitted_at F hA hB hC t ht U hU hm j hj hj0 hp k hk hkj hkt)

end
end VaughtConjecture.Knight.GrowthHigherMixed
