/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.GrowthHigherMixedProjection

/-! # Restriction injectivity at every fixed-carrier mixed cutoff

Equality of actual auxiliary copies determines all shadow maxima. Each grade
maximum is attained at an auxiliary owner, so equality of those maxima does
not presuppose equality of the still-hidden originals. Exact grade-dependent
readback then determines every original. This is uniqueness, not extension.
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

theorem original_or_full (c) :
    (∃ d : Cell I.boundary, c = original F hA hB hC t ht d) ∨ (P).carrier.scope c = A := by
  rcases (P).cases c with ⟨b, rfl⟩ | ⟨hs, _, _⟩
  · rcases RelativeLadderLayer.cell_cases I.boundary hA b with
      ⟨d, rfl⟩ | ⟨v, rfl⟩
    · exact Or.inl (by aesop)
    exact Or.inr (congrArg Prod.fst (ladder_index F hA hB hC t ht v))
  grind

section Maxima
variable (V : Finset ι) (hV : V ∈ R)
  (hmV : V = A ∨ ScopeReplicationCarrier.Mixed B C V)
  (j : ℕ) (hjV : j ≤ V.card)
  {p q : CellScheme.below (carrier F hA hB hC t ht) (V, j) → ExtOrd}

include hV hmV hjV in
theorem gradeMax_eq_of_auxiliary (hp : RespectsSemanticsBelow Rows _ p)
    (hq : RespectsSemanticsBelow Rows _ q)
    (haux : ∀ z : (D).below _, (P).carrier.scope (erase F hA hB hC t ht z.1) = A →
      p z = q z) (k) (hk : 1 ≤ k) (hkj : k ≤ j) (hkt : k ≤ t + 2) :
    gradeMax F hA hB hC t ht V j p k = gradeMax F hA hB hC t ht V j q k := by
  have hle {r s } (hr : RespectsSemanticsBelow Rows _ r)
      (heq : ∀ z ,
        (P).carrier.scope (erase F hA hB hC t ht z.1) = A → r z = s z) :
      gradeMax F hA hB hC t ht V j r k ≤ gradeMax F hA hB hC t ht V j s k := by
    obtain ⟨c, hc, hg, hmax⟩ := exists_maximal_owner F hA hB hC t ht V hV hmV j hjV
      hr k hk hkj hkt
    rw [← hmax, heq _ (by grind [erase_place])]
    exact le_gradeMax F hA hB hC t ht V j s k _
      ((congrArg Prod.snd (place_index F hA hB hC t ht V hV hmV j hjV ..)).trans hg)
  grind

end Maxima

variable (U V : Finset ι) (hU : U ∈ R) (hV : V ∈ R)
  (hmU : U = A ∨ ScopeReplicationCarrier.Mixed B C U)
  (hmV : V = A ∨ ScopeReplicationCarrier.Mixed B C V)
  (j : ℕ) (hjU : j ≤ U.card) (hjV : j ≤ V.card) (hj0 : 1 ≤ j) (hjt : j ≤ t + 2)
  (hUV : U ⊆ V)
  {p q : CellScheme.below (carrier F hA hB hC t ht) (V, j) → ExtOrd}

include hU hV hmU hmV hjU hjV hj0 hjt in
/-- Every occurrence is determined, including unused auxiliary copies and
originals whose scopes are incomparable with the prescribed scope. -/
theorem eq_of_restriction (hp : RespectsSemanticsBelow Rows (V, j) p)
    (hq : RespectsSemanticsBelow Rows (V, j) q)
    (hag : ∀ d : (D).below (U, j),
      p (CellScheme.below.mono (show GradedLe (U, j) (V, j) from ⟨hUV, le_rfl⟩) d) =
      q (CellScheme.below.mono (show GradedLe (U, j) (V, j) from ⟨hUV, le_rfl⟩) d)) : p = q := by
  have haux (z : (D).below (V, j))
      (hz : (P).carrier.scope (erase F hA hB hC t ht z.1) = A) : p z = q z :=
    ScopeReplicationRestriction.auxiliary_eq (P).carrier B C
      (GrowthReplicatedRows.proper_covered P) (P).rows
      (by rw [Padded.build_plan]; exact hU) hmU hjU
      (by rw [Padded.build_plan]; exact hV) hmV hjV hUV hp hq hag z hz
  have hshadow (f : F.Field) :
      shadowSup F hA hB hC t ht V hV hmV j hjV hj0 p f =
        shadowSup F hA hB hC t ht V hV hmV j hjV hj0 q f := by
    apply Finset.sup_congr rfl
    intro a _
    apply haux
    rw [erase_ladderAt]
    exact congrArg Prod.fst (ladder_index F hA hB hC t ht _)
  have hheight (k : ℕ) : height F hA hB hC t ht V j p k =
      height F hA hB hC t ht V j q k := by
    unfold height
    split_ifs with hk hkj
    · rfl
    · exact gradeMax_eq_of_auxiliary F hA hB hC t ht V hV hmV j hjV hp hq haux
        k (by omega) hkj (hkj.trans hjt)
    · rfl
  funext z
  rcases original_or_full F hA hB hC t ht (erase F hA hB hC t ht z.1) with
      ⟨d, hd⟩ | hz
  · rw [projection_readback F hA hB hC t ht V hV hmV j hjV hj0 hp hjt z d hd,
      projection_readback F hA hB hC t ht V hV hmV j hjV hj0 hq hjt z d hd,
      hshadow, hheight]
  · exact haux z hz

end
end VaughtConjecture.Knight.GrowthHigherMixed
