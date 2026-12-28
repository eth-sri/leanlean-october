/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.GrowthHigherMixedRestriction

/-! # Concrete mixed extension values on a fixed final growth carrier

Originals use the lawful grade-dependent boundary projection. Every relevant
auxiliary uses its own actual prescribed copy; no auxiliary is reconstructed
from complete-field readouts. Values above the observed cutoff are irrelevant.
-/

@[expose] public section

namespace VaughtConjecture.Knight.GrowthHigherMixed
open AmalgamationPlan Transform Value ExtOrd Padded
open Padded
noncomputable section
variable {ι : Type*} [DecidableEq ι] {A B C : Finset ι}
  {R : Finset (Finset ι)} {m n J : ℕ}
  {I : WholeDonorBoundary.Input A B C R m n J} (F : Source I) (hA : 0 < A.card) (hB : B ⊂ A) (hC : C ⊂ A)
  (t : ℕ) (ht : t + 2 ≤ A.card)
local notation "P" => tower F hA hB hC t ht
local notation "D" => carrier F hA hB hC t ht
local notation "Rows" => rows F hA hB hC t ht
local notation "Pt" => RelativeLadderLayer.Point
  (X := F.Field) (Q := F.Anchor 1)

theorem original_injective : Function.Injective (original F hA hB hC t ht) :=
  ((P).base_mono.comp
    (by simp [SourceLayerCarrier.old_order])).injective

variable (U : Finset ι) (hU : U ∈ R)
  (hm : U = A ∨ ScopeReplicationCarrier.Mixed B C U)
  (j : ℕ) (hj : j ≤ U.card) (hj0 : 1 ≤ j)
  (p : CellScheme.below (carrier F hA hB hC t ht) (U, j) → ExtOrd)

def boundaryValue (d : Cell I.boundary) : ExtOrd :=
  min (shadowSup F hA hB hC t ht U hU hm j hj hj0 p (F.field d))
    (height F hA hB hC t ht U j p (I.boundary.grade d))

def nativeValue (c : Cell (P).carrier) : ExtOrd := by
  classical
  exact if ho : ∃ d, c = original F hA hB hC t ht d then
    boundaryValue F hA hB hC t ht U hU hm j hj hj0 p ho.choose
  else if ha : (P).carrier.scope c = A ∧ (P).carrier.grade c ≤ j then
    p (place F hA hB hC t ht U hU hm j hj c ha.1 ha.2)
  else ⊥

theorem native_original (d) :
    nativeValue F hA hB hC t ht U hU hm j hj hj0 p (original F hA hB hC t ht d) =
      boundaryValue F hA hB hC t ht U hU hm j hj hj0 p d := by
  classical
  unfold nativeValue
  split_ifs with ho
  all_goals grind [original_injective]

theorem native_full (c hc hg) :
    nativeValue F hA hB hC t ht U hU hm j hj hj0 p c =
      p (place F hA hB hC t ht U hU hm j hj c hc hg) := by
  classical
  unfold nativeValue
  split_ifs with ho ha
  · obtain ⟨d, rfl⟩ := ho
    exact (proper I hB hC d
      ((congrArg Prod.fst (by grind [original_index])).symm.trans hc)).elim
  all_goals grind

def value {V} (z : (D).below (V, j)) : ExtOrd :=
  nativeValue F hA hB hC t ht U hU hm j hj hj0 p (erase F hA hB hC t ht z.1)

theorem literal (hp : RespectsSemanticsBelow Rows _ p) (hjt : j ≤ t + 2)
    {V} (hUV : U ⊆ V) (z) :
    value F hA hB hC t ht U hU hm j hj hj0 p
      (CellScheme.below.mono (show GradedLe (U, j) _ from ⟨hUV, le_rfl⟩) z) = p z := by
  change nativeValue F hA hB hC t ht U hU hm j hj hj0 p
    (erase F hA hB hC t ht z.1) = p z
  rcases original_or_full F hA hB hC t ht (erase F hA hB hC t ht z.1) with
      ⟨d, hd⟩ | hz
  · rw [hd, native_original]
    exact (projection_readback F hA hB hC t ht U hU hm j hj hj0 hp hjt z d hd).symm
  rw [native_full F hA hB hC t ht U hU hm j hj hj0 p _ hz
    ((ScopeReplicationCarrier.erase_grade _ B C z.1).le.trans z.2.2)]
  exact (GrowthReplicatedRows.copy_eq P hp z _
    (z.2.1.trans (congrArg Prod.fst
      (place_index F hA hB hC t ht U hU hm j hj ..)).symm.le)
    (by simp [erase_place])).symm

end
end VaughtConjecture.Knight.GrowthHigherMixed
