/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.PaddedNative
public import VaughtConjecture.Knight.GrowthReplicatedRows
public import VaughtConjecture.Knight.ScopeReplicationCharts
public import VaughtConjecture.Knight.GrowthLeafRecognition

/-! # Higher-owner columns on the actual replicated growth carrier

The final build and observation cutoff are independent. Every inherited higher
owner has its own birth provenance, and the entire padded base has named copies
at the observed mixed scope. No lawful extension is used to obtain these rows.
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

abbrev tower := build F hA hB hC (t + 1) ht
abbrev carrier := GrowthReplicatedRows.carrier (tower F hA hB hC t ht)
abbrev rows := GrowthReplicatedRows.rows (tower F hA hB hC t ht)
abbrev erase := GrowthReplicatedRows.erase (tower F hA hB hC t ht)

local notation "P" => tower F hA hB hC t ht
local notation "D" => carrier F hA hB hC t ht
local notation "Fld" => F.Field
local notation "Pt" => RelativeLadderLayer.Point (X := Fld) (Q := F.Anchor 1)

def original (d : Cell I.boundary) : Cell (P).carrier :=
  (P).baseMap (RelativeLadderLayer.old I.boundary hA d)

theorem original_index (d) : (P).carrier.cell
    (original F hA hB hC t ht d) = I.boundary.cell d :=
  ((P).base_index _).trans (RelativeLadderLayer.old_index _ _ d)

abbrev ladder (v : Pt) : Cell (P).carrier :=
  Padded.ladder F hA hB hC t ht v

theorem ladder_index (v) : (P).carrier.cell
    (ladder F hA hB hC t ht v) = (A, 1) :=
  by grind [Padded.ladder_index]

variable (U : Finset ι) (hU : U ∈ R)
  (hm : U = A ∨ ScopeReplicationCarrier.Mixed B C U)
  (j : ℕ) (hj : j ≤ U.card)

def place (c) (hc : (P).carrier.scope c = A)
    (hg : (P).carrier.grade c ≤ j) : (D).below (U, j) :=
  ⟨ScopeReplicationCarrier.atScope _ B C U
      (by grind [Padded.build_plan]) hm c hc (hg.trans hj),
    by rw [ScopeReplicationCarrier.atScope_index]; exact ⟨le_rfl, hg⟩⟩

theorem place_index (c hc hg) : (D).cell
    (place F hA hB hC t ht U hU hm j hj c hc hg).1 = (U, (P).carrier.grade c) :=
  ScopeReplicationCarrier.atScope_index _ B C U _ hm c hc (hg.trans hj)

theorem erase_place (c hc hg) : erase F hA hB hC t ht
    (place F hA hB hC t ht U hU hm j hj c hc hg).1 = c :=
  ScopeReplicationCarrier.erase_atScope _ B C U _ hm c hc (hg.trans hj)

variable (hj0 : 1 ≤ j)

def ladderAt (v : Pt) : (D).below (U, j) :=
  place F hA hB hC t ht U hU hm j hj _
    (congrArg Prod.fst (ladder_index F hA hB hC t ht v))
    ((congrArg Prod.snd (ladder_index F hA hB hC t ht v)).le.trans hj0)

theorem ladderAt_index (v) : (D).cell
    (ladderAt F hA hB hC t ht U hU hm j hj hj0 v).1 = (U, 1) :=
  (place_index F hA hB hC t ht U hU hm j hj ..).trans
    (congrArg _ (congrArg Prod.snd (ladder_index F hA hB hC t ht v)))

theorem erase_ladderAt (v) : erase F hA hB hC t ht
    (ladderAt F hA hB hC t ht U hU hm j hj hj0 v).1 =
      ladder F hA hB hC t ht v :=
  erase_place F hA hB hC t ht U hU hm j hj ..

def shadowSup (p : (D).below (U, j) → ExtOrd) (f : Fld) : ExtOrd :=
  Finset.univ.sup fun a : F.Anchor 1 =>
    p (ladderAt F hA hB hC t ht U hU hm j hj hj0 (shadow a f))

end
end VaughtConjecture.Knight.GrowthHigherMixed
