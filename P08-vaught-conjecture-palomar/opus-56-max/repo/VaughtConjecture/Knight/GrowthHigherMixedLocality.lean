/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.GrowthHigherMixedExtensionValue

/-! # Every owner of the higher mixed extension is lawful

Grade-one owners reuse the constructed uncapped base section. Original owners
use the literal inherited restriction of the lawful boundary projection.
Every higher auxiliary uses its own prescribed locality witness, with the
constructed lower-ceiling bounds protecting the grade-dependent targets.
-/

@[expose] public section

namespace VaughtConjecture.Knight.GrowthHigherMixed
open AmalgamationPlan Transform Value ExtOrd Padded
open SupportLadderRows Padded
noncomputable section
variable {ι : Type*} [DecidableEq ι] {A B C : Finset ι}
  {R : Finset (Finset ι)} {m n J : ℕ}
  {I : WholeDonorBoundary.Input A B C R m n J} (F : Source I) (hA : 0 < A.card) (hB : B ⊂ A) (hC : C ⊂ A)
  (t : ℕ) (ht : t + 2 ≤ A.card)
local notation "P" => tower F hA hB hC t ht
local notation "D" => carrier F hA hB hC t ht
local notation "Rows" => rows F hA hB hC t ht

variable (U : Finset ι) (hU : U ∈ R)
  (hm : U = A ∨ ScopeReplicationCarrier.Mixed B C U)
  (j : ℕ) (hj : j ≤ U.card) (hj0 : 1 ≤ j)
  {p : CellScheme.below (carrier F hA hB hC t ht) (U, j) → ExtOrd}

theorem native_one_lawful (hp : RespectsSemanticsBelow Rows _ p) :
    RespectsSemanticsBelow (P).rows (A, 1)
      fun d => nativeValue F hA hB hC t ht U hU hm j hj hj0 p d.1 := by
  have hplan : U ∈ (P).carrier.plan := by grind [Padded.build_plan]
  let q : (D).below (U, 1) → ExtOrd := fun d => p (CellScheme.below.mono
    (by grind [GradedLe]) d)
  have hq : RespectsSemanticsBelow Rows _ q :=
    hp.mono _
  obtain ⟨a, τ, hτ, hmax, hb, hread, -⟩ :=
    GrowthMixedGradeOne.exists_spare_chart F hA hB hC P U hplan hm hq
  have hl := GrowthMixedGradeOne.layerSection_lawful F hA hB hC P U hplan hm
    hτ hq hmax hb hread
  have he : (fun d : (P).carrier.below (A, 1) =>
      nativeValue F hA hB hC t ht U hU hm j hj hj0 p d.1) =
      fun d => GrowthMixedGradeOne.layerSection F hA hB hC P a τ d.1 := by
    funext d
    obtain ⟨b, hb⟩ := GrowthMixedGradeOne.eq_baseMap_of_grade_le_one F hA hB hC P d.1 d.2.2
    rcases RelativeLadderLayer.cell_cases I.boundary hA b with
        ⟨e, rfl⟩ | ⟨v, rfl⟩
    · have hge : I.boundary.grade e ≤ 1 :=
        (congrArg Prod.snd (original_index F hA hB hC t ht e)).symm.le.trans
          ((congrArg (P).carrier.grade hb).symm.le.trans d.2.2)
      rw [hb]
      change nativeValue F hA hB hC t ht U hU hm j hj hj0 p
        (original F hA hB hC t ht e) = _
      rw [native_original, boundaryValue, height, ite_eq_left hge, min_top_right,
        GrowthMixedGradeOne.layerSection_baseMap,
        GrowthSpareRecognition.ladderRow_spare_old]
      exact GrowthMixedGradeOne.shadowSup_eq_spare F hA hB hC P U hplan hm hτ hread _
    · rw [hb, native_full F hA hB hC t ht U hU hm j hj hj0 p _ (congrArg Prod.fst (ladder_index F hA hB hC t ht v)) ((congrArg Prod.snd (ladder_index F hA hB hC t ht v)).le.trans hj0),
        GrowthMixedGradeOne.layerSection_baseMap,
        GrowthSpareRecognition.ladderRow_spare_added F hA a v]
      exact (hread v).symm
  grind

theorem original_respects (hp : RespectsSemanticsBelow Rows _ p) (hjt : j ≤ t + 2)
    (c) (hc : I.boundary.grade c ≤ j) :
    RespectsSemanticsBelow (P).rows ((P).carrier.cell (original F hA hB hC t ht c))
      fun d => nativeValue F hA hB hC t ht U hU hm j hj hj0 p d.1 := by
  apply ((P).base_respects ..).mpr
  apply (RelativeLadderLayer.old_respects_iff I.boundary I.rows hA
    _ _ _ c _).mpr
  have hl := (boundary_projection F hA hB hC t ht U hU hm j hj hj0 hp hjt).mono
    (⟨I.boundary.isPlan.subset_of_mem (I.boundary.scope_mem_plan c), hc⟩)
  have he : (fun d : I.boundary.below (I.boundary.cell c) =>
      nativeValue F hA hB hC t ht U hU hm j hj hj0 p
        (original F hA hB hC t ht d.1)) =
      fun d => boundaryValue F hA hB hC t ht U hU hm j hj hj0 p d.1 :=
    by grind [native_original]
  change RespectsSemanticsBelow I.rows _ fun d =>
    nativeValue F hA hB hC t ht U hU hm j hj hj0 p (original F hA hB hC t ht d.1)
  aesop

theorem owner_le_height (hp : RespectsSemanticsBelow Rows _ p) (hjt : j ≤ t + 2)
    (c hc hg) (hg2 : 2 ≤ (P).carrier.grade c)
    (i) (hi : i ≤ (P).carrier.grade c) :
    p (place F hA hB hC t ht U hU hm j hj c hc hg) ≤
      height F hA hB hC t ht U j p i := by
  unfold height
  by_cases i ≤ 1
  · simp_all
  exact (le_gradeMax F hA hB hC t ht U j p _ _
    (congrArg Prod.snd (place_index F hA hB hC t ht U hU hm j hj c hc hg))).trans
      (by grind [gradeMax_antitone])

theorem higher_locality (hp : RespectsSemanticsBelow Rows _ p) (hjt : j ≤ t + 2)
    (c) (hc : (P).carrier.scope c = A)
    (hg : (P).carrier.grade c ≤ j) (hg2 : 2 ≤ (P).carrier.grade c) :
    TransformsTo (fun d : (P).carrier.below _ => (P).carrier.grade d.1)
      ((P).rows.E c) fun d => min
        (nativeValue F hA hB hC t ht U hU hm j hj hj0 p d.1)
        (nativeValue F hA hB hC t ht U hU hm j hj hj0 p c) := by
  let O := Padded.origin F hA hB hC t ht c hc hg2
  obtain ⟨τ, hτ, hr⟩ := exists_owner_chart F hA hB hC t ht U hU hm j hj hp c hc hg
  apply hτ.transformsTo
  intro d
  rw [gTop_of_le (show (P).carrier.grade d.1 ≤ (P).carrier.grade c from d.2.2), min_top_right,
    native_full F hA hB hC t ht U hU hm j hj hj0 p c hc hg]
  rcases original_or_full F hA hB hC t ht d.1 with ⟨e, he⟩ | hdf
  · have hed : GradedLe (I.boundary.cell e) ((P).carrier.cell c) :=
      by grind [original_index]
    have hs : (P).rows.E c d = O.member.1 _ :=
      ((P).rows.E_congr rfl he).trans (O.row_original e (O.owner_index ▸ hed))
    rw [hs, owner_recognition F hA hB hC t ht U hU hm j hj hj0 c hc hg O hτ hr,
      he, native_original, boundaryValue, min_assoc,
      min_eq_right (owner_le_height F hA hB hC t ht U hU hm j hj hp hjt
        c hc hg hg2 (I.boundary.grade e) hed.2)]
  · have hgd := d.2.2.trans hg
    have he : (P).rows.E c (nativeArgument F hA hB hC t ht U j c hc
        _ ((congrArg Prod.snd (place_index F hA hB hC t ht U hU hm j hj d.1 hdf hgd)).le.trans d.2.2)) = (P).rows.E c d :=
      (P).rows.E_congr rfl (by grind [erase_place])
    rw [native_full F hA hB hC t ht U hU hm j hj hj0 p d.1 hdf hgd]
    grind

end
end VaughtConjecture.Knight.GrowthHigherMixed
