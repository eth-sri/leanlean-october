/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.GrowthHigherMixedLocality

/-! # Constructed mixed extension at every installed cutoff

All native owners and availability obligations are checked before duplication.
Literal extension and the independently proved restriction injectivity give
all-cap same-grade mixed lifting on one fixed final carrier. No bountifulness
of the completed carrier or supplied extension is used.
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

variable (U : Finset ι) (hU : U ∈ R)
  (hm : U = A ∨ ScopeReplicationCarrier.Mixed B C U)
  (j : ℕ) (hj : j ≤ U.card) (hj0 : 1 ≤ j)
  {p : CellScheme.below (carrier F hA hB hC t ht) (U, j) → ExtOrd}

theorem native_orderly (hp : RespectsSemanticsBelow Rows _ p) (hjt : j ≤ t + 2)
    (d : (P).carrier.below (A, j)) :
    nativeValue F hA hB hC t ht U hU hm j hj hj0 p d.1 =
      extVisibilityReplace (nativeValue F hA hB hC t ht U hU hm j hj hj0 p d.1)
        ((P).carrier.grade d.1) ((P).carrier.grade d.1) := by
  rcases original_or_full F hA hB hC t ht d.1 with ⟨e, he⟩ | hd
  · have hv := (boundary_projection F hA hB hC t ht U hU hm j hj hj0 hp hjt).orderly ⟨e, by grind [original_index]⟩
    grind [native_original, boundaryValue, CellScheme.grade, original_index]
  rw [native_full F hA hB hC t ht U hU hm j hj hj0 p d.1 hd d.2.2]
  have hv := hp.orderly (place F hA hB hC t ht U hU hm j hj d.1 hd d.2.2)
  have hi := congrArg Prod.snd (place_index F hA hB hC t ht U hU hm j hj d.1 hd d.2.2)
  change (D).grade _ =
    (P).carrier.grade d.1 at hi
  grind

theorem native_le_gradeMax (p d) (hd : (P).carrier.grade d ≤ j) :
    nativeValue F hA hB hC t ht U hU hm j hj hj0 p d ≤
      gradeMax F hA hB hC t ht U j p ((P).carrier.grade d) := by
  rcases original_or_full F hA hB hC t ht d with ⟨e, rfl⟩ | hf
  · have he : (P).carrier.grade (original F hA hB hC t ht e) = I.boundary.grade e :=
      congrArg Prod.snd (by grind [original_index])
    rw [he] at hd ⊢
    rw [native_original, boundaryValue, height]
    split_ifs with he1
    · rw [min_top_right, le_antisymm he1 (I.boundary.grade_pos e)]
      apply Finset.sup_le
      intro a _
      exact le_gradeMax F hA hB hC t ht U j p 1 _
        (congrArg Prod.snd (ladderAt_index F hA hB hC t ht U hU hm j hj hj0 _))
    simp
  rw [native_full F hA hB hC t ht U hU hm j hj hj0 p d hf hd]
  have hi := congrArg Prod.snd (place_index F hA hB hC t ht U hU hm j hj d hf hd)
  simp_all [le_gradeMax]

theorem native_availability (hp : RespectsSemanticsBelow Rows _ p) (hjt : j ≤ t + 2)
    (c v : (P).carrier.below (A, j))
    (hs : (P).carrier.scope c.1 ⊆ (P).carrier.scope v.1)
    (hg : (P).carrier.grade c.1 = (P).carrier.grade v.1) :
    ∃ w : (P).carrier.below (A, j), (P).carrier.cell w.1 = (P).carrier.cell v.1 ∧
      nativeValue F hA hB hC t ht U hU hm j hj hj0 p c.1 ≤
        nativeValue F hA hB hC t ht U hU hm j hj hj0 p w.1 := by
  rcases original_or_full F hA hB hC t ht v.1 with ⟨e, he⟩ | hv
  · have hev : (P).carrier.cell v.1 = I.boundary.cell e :=
      by grind [original_index]
    have hem : GradedLe (I.boundary.cell e) (A, j) := by grind
    rcases original_or_full F hA hB hC t ht c.1 with ⟨d, hd⟩ | hc
    · have hdc : (P).carrier.cell c.1 = I.boundary.cell d :=
        by grind [original_index]
      have hdm : GradedLe (I.boundary.cell d) (A, j) := by grind
      have hb := boundary_projection F hA hB hC t ht U hU hm j hj hj0 hp hjt
      obtain ⟨w, hw, hle⟩ := hb.availability
        ⟨d, hdm⟩ ⟨e, hem⟩
        (by simp_all)
        (by simp_all)
      refine ⟨⟨original F hA hB hC t ht w.1,
        by grind [original_index]⟩,
        by grind [original_index], ?_⟩
      simpa only [hd, native_original, boundaryValue] using hle
    · exact (proper I hB hC e (le_antisymm
        (I.boundary.isPlan.subset_of_mem (I.boundary.scope_mem_plan e))
        (by simp_all))).elim
  · obtain ⟨w, hw, hwg, hmax⟩ := exists_maximal_owner F hA hB hC t ht U hU hm j hj
      hp _ ((P).carrier.grade_pos v.1) v.2.2 (v.2.2.trans hjt)
    refine ⟨⟨w, hw.le, hwg.le.trans v.2.2⟩, by simp_all, ?_⟩
    grind [native_full, native_le_gradeMax]

/-- Every locality and availability obligation of the constructed native
section is proved on its actual lower domain. -/
theorem native_lawful (hp : RespectsSemanticsBelow Rows _ p) (hjt : j ≤ t + 2) :
    RespectsSemanticsBelow (P).rows (A, j)
      fun d => nativeValue F hA hB hC t ht U hU hm j hj hj0 p d.1 where
  orderly := native_orderly F hA hB hC t ht U hU hm j hj hj0 hp hjt
  locality c := by
    by_cases hc1 : (P).carrier.grade c.1 ≤ 1
    · exact (native_one_lawful F hA hB hC t ht U hU hm j hj hj0 hp).locality
        ⟨c.1, c.2.1, hc1⟩
    rcases c with ⟨c, hcut⟩
    change ¬ (P).carrier.grade c ≤ 1 at hc1
    rcases original_or_full F hA hB hC t ht c with ⟨d, hd⟩ | hc
    · have hgd : I.boundary.grade d ≤ j :=
        (congrArg Prod.snd (by grind [original_index])).symm.le.trans
          ((congrArg (P).carrier.grade hd).symm.le.trans hcut.2)
      subst c
      exact (original_respects F hA hB hC t ht U hU hm j hj hj0 hp hjt d hgd).locality
        ⟨original F hA hB hC t ht d, GradedLe.refl _⟩
    exact higher_locality F hA hB hC t ht U hU hm j hj hj0 hp hjt c hc hcut.2 (by omega)
  availability := by grind [native_availability]

theorem lawful (hp : RespectsSemanticsBelow Rows _ p) (hjt : j ≤ t + 2) (V) :
    RespectsSemanticsBelow Rows (V, j) (value F hA hB hC t ht U hU hm j hj hj0 p) :=
  ScopeReplicationSemantics.duplicateBelow_respects _ B C
    _ _ (J := (V, j)) (K := (A, j))
    (fun d => ⟨(P).carrier.isPlan.subset_of_mem ((P).carrier.scope_mem_plan _),
      (ScopeReplicationCarrier.erase_grade _ B C d.1).le.trans d.2.2⟩)
    (native_lawful F hA hB hC t ht U hU hm j hj hj0 hp hjt)

include hU hm hj hj0 in
theorem lawfulExtension (hjt : j ≤ t + 2) (V) (hUV : U ⊆ V) :
    ExtensionInjectivity.LawfulExtension Rows
      (show GradedLe (U, j) (V, j) from ⟨hUV, le_rfl⟩) := fun p hp => ⟨value F hA hB hC t ht U hU hm j hj hj0 p,
    by grind [lawful],
    by grind [literal]⟩

include hU hm hj hj0 in
/-- At every installed cutoff on one fixed carrier, choose an extension before any cap or
ambient. Every individual auxiliary occurrence is included in the simultaneous receipts. -/
theorem allCapsExtension (hjt : j ≤ t + 2) (V) (hV : V ∈ R)
    (hmV : V = A ∨ ScopeReplicationCarrier.Mixed B C V) (hjV : j ≤ V.card) (hUV : U ⊆ V) :
    ExtensionInjectivity.AllCapsExtension Rows
      (show GradedLe (U, j) (V, j) from ⟨hUV, le_rfl⟩) := by
  apply ExtensionInjectivity.allCapsExtension_of_extension_injective
    (by grind [lawfulExtension])
  intro r s hr hs hag z
  exact congrFun (eq_of_restriction F hA hB hC t ht U V hU hV hm hmV j hj hjV hj0 hjt hUV
    hr hs hag) z

include hU hm hj hj0 in
/-- All-cap mixed lifting on one fixed final carrier, at any installed
positive cutoff. Every target occurrence retains its own cap. -/
theorem cappedLift (hjt : j ≤ t + 2) (V) (hV : V ∈ R)
    (hmV : V = A ∨ ScopeReplicationCarrier.Mixed B C V) (hjV : j ≤ V.card) (hUV : U ⊆ V) :
    CoatomBoundaryExtension.CappedLift Rows
      (show GradedLe (U, j) (V, j) from ⟨hUV, le_rfl⟩) :=
  (allCapsExtension F hA hB hC t ht U hU hm j hj hj0 hjt V hV hmV hjV hUV).cappedLift

end
end VaughtConjecture.Knight.GrowthHigherMixed
