/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.GrowthHigherMixedRecognition

/-! # One lawful original projection at every installed mixed cutoff

Grade one is uncapped. At every higher grade the original projection uses
that grade's actual maximum. All capped prefixes are lawful on the whole
ordered boundary, so decreasing heights splice them lawfully without requiring
one uncapped higher-grade state or identifying different chart anchors.
-/

@[expose] public section

namespace VaughtConjecture.Knight.GrowthHigherMixed
open AmalgamationPlan Transform Value ExtOrd Padded
open SupportLadderRows LadderScalarRendering Padded
open SharpWitnessComposition
noncomputable section
variable {ι : Type*} [DecidableEq ι] {A B C : Finset ι}
  {R : Finset (Finset ι)} {m n J : ℕ}
  {I : WholeDonorBoundary.Input A B C R m n J} (F : Source I) (hA : 0 < A.card) (hB : B ⊂ A) (hC : C ⊂ A)
  (t : ℕ) (ht : t + 2 ≤ A.card)
local notation "P" => tower F hA hB hC t ht
local notation "D" => carrier F hA hB hC t ht
local notation "Rows" => rows F hA hB hC t ht
local notation "Fld" => F.Field
local notation "ranks₁" => RelativeLadderLayer.ranks (F.fields 1)
local notation "rungs" => RelativeLadderLayer.rungs (X := Fld)

variable (U : Finset ι) (hU : U ∈ R)
  (hm : U = A ∨ ScopeReplicationCarrier.Mixed B C U)
  (j : ℕ) (hj : j ≤ U.card) (hj0 : 1 ≤ j)
  {p : CellScheme.below (carrier F hA hB hC t ht) (U, j) → ExtOrd}

theorem original_readback_one (hp : RespectsSemanticsBelow Rows _ p)
    (z d)
    (hz : erase F hA hB hC t ht z.1 = original F hA hB hC t ht d)
    (hg : (D).grade z.1 = 1) :
    p z = shadowSup F hA hB hC t ht U hU hm j hj hj0 p (F.field d) := GrowthMixedGradeOne.original_readback_one F hA hB hC P U
    _ hm
    (hp.mono (by grind [GradedLe]))
    ⟨z.1, z.2.1, hg.le⟩ d hz

theorem boundary_one (hp : RespectsSemanticsBelow Rows _ p) :
    RespectsSemanticsBelow I.rows (A, 1)
      fun d => shadowSup F hA hB hC t ht U hU hm j hj hj0 p
        (F.field d.1) := by
  have hplan : U ∈ (P).carrier.plan := by grind [Padded.build_plan]
  let q : (D).below (U, 1) → ExtOrd := fun d => p (CellScheme.below.mono
    (by grind [GradedLe]) d)
  have hq : RespectsSemanticsBelow Rows _ q :=
    hp.mono _
  obtain ⟨a, τ, hτ, hmax, hb, hread, -⟩ :=
    GrowthMixedGradeOne.exists_spare_chart F hA hB hC P U hplan hm hq
  have hl := RelativeLadderLayer.rank_respects I.boundary I.rows _
    _ a (F.lawful a.2.2) rungs
  have he : (fun d : I.boundary.below (A, 1) =>
      shadowSup F hA hB hC t ht U hU hm j hj hj0 p (F.field d.1)) =
      fun d => τ _ :=
    funext fun d => GrowthMixedGradeOne.shadowSup_eq_spare F hA hB hC P U hplan hm hτ hread _
  rw [he]
  by_cases hz : GrowthMixedGradeOne.spareSup F hA hB hC P U hplan hm q = ⊥
  · simp_all
    simp [respectsBelow_bot]
  apply map_respects_of_bottom_reflection hl (fun d => d.2.2) (boundedMap_of_witness hτ)
  intro d
  have hr := GrowthMixedGradeOne.spare_bottom_reflection F hA hB hC P U hplan hm
    hτ hread hq hmax hz (shadow a (F.field d.1))
  grind [GrowthSpareRecognition.row_spare, GrowthLeafRecognition.index_shadow_self]

/-- Heights outside the observed range are bottom only to give a globally
antitone function; no occurrence of that range is projected. -/
def height (p : (D).below (U, j) → ExtOrd) (k : ℕ) : ExtOrd :=
  if k ≤ 1 then ⊤ else if k ≤ j then gradeMax F hA hB hC t ht U j p k else ⊥

include hU hm hj in
theorem height_antitone (hp : RespectsSemanticsBelow Rows _ p) (hjt : j ≤ t + 2) :
    Antitone (height F hA hB hC t ht U j p) := by
  intro a b hab
  grind [height, le_top, gradeMax_antitone, bot_le]

/-- One lawful vector on the entire original boundary, including hidden
owners, preserving lower values above later grade maxima. -/
theorem boundary_projection (hp : RespectsSemanticsBelow Rows _ p) (hjt : j ≤ t + 2) :
    RespectsSemanticsBelow I.rows (A, j) fun d =>
      min (shadowSup F hA hB hC t ht U hU hm j hj hj0 p (F.field d.1))
        (height F hA hB hC t ht U j p (I.boundary.grade d.1)) := by
  apply GradePrefixProjection.respectsBelow
    (ρ := fun d => shadowSup F hA hB hC t ht U hU hm j hj hj0 p _)
    (by grind [height_antitone])
  intro k hkj
  by_cases k = 0
  · grind [GrowthSpareRecognition.respectsBelow_zero]
  by_cases k = 1
  · subst k
    simp_all [height, boundary_one]
  simpa [height, ite_eq_right (by omega : ¬ k ≤ 1), ite_eq_left hkj] using
    boundary_capped_lawful F hA hB hC t ht U hU hm j hj hj0 hp k
      (by omega) hkj (hkj.trans hjt)

theorem projection_readback (hp : RespectsSemanticsBelow Rows _ p) (hjt : j ≤ t + 2)
    (z d)
    (hz : erase F hA hB hC t ht z.1 = original F hA hB hC t ht d) :
    p z = min (shadowSup F hA hB hC t ht U hU hm j hj hj0 p (F.field d))
      (height F hA hB hC t ht U j p (I.boundary.grade d)) := by
  have hg : I.boundary.grade d = (D).grade z.1 :=
    (congrArg Prod.snd (by grind [original_index])).symm.trans
      ((congrArg _ hz).symm.trans (ScopeReplicationCarrier.erase_grade _ B C z.1))
  have hpos := (D).grade_pos z.1
  have hle : (D).grade z.1 ≤ j := z.2.2
  grind [height, original_readback_one, original_readback]

end
end VaughtConjecture.Knight.GrowthHigherMixed
