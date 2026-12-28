/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.PaddedSource
public import VaughtConjecture.Knight.ScopedSourcePrefixLayer
public import VaughtConjecture.Knight.OrbitSupportSubstitution
public import VaughtConjecture.Knight.SourceBlockLocalityTransport
public import VaughtConjecture.Knight.OwnerwiseDecoding
public import VaughtConjecture.Knight.WitnessSplice

/-! # The padded layer contract, its first layer and its successor

A layer retains the base ladder of a source and renders every proper admissible profile. The
base ladder itself is the first layer; the successor installs one ceiling leaf for each member
of the next canonical catalogue, reading the previous rendering of that member.
-/

@[expose] public section

namespace VaughtConjecture.Knight.Padded
open Transform Value ExtOrd CappedDonor SourcePrefixRows SharpWitnessComposition
  PairedSlotComparison
noncomputable section

variable {ι : Type*} [DecidableEq ι] {A B C : Finset ι} {R : Finset (Finset ι)} {m n J : ℕ}
  {I : WholeDonorBoundary.Input A B C R m n J}

section Contract
variable (F : Source I) (hA : 0 < A.card) (hB : B ⊂ A) (hC : C ⊂ A)

abbrev base := RelativeLadderLayer.carrier I.boundary hA (X := F.Field) (Q := F.Anchor 1)
abbrev baseRows := RelativeLadderLayer.rows I.boundary I.rows hA F.field
  (F.fields 1) (proper I hB hC)

include hB hC in
theorem base_full_grade (c) (hc : (base F hA).scope c = A) :
    (base F hA).grade c = 1 := by
  rcases RelativeLadderLayer.cell_cases I.boundary hA c with ⟨d, rfl⟩ | ⟨v, rfl⟩
  · exact (proper I hB hC d
      ((congrArg Prod.fst (RelativeLadderLayer.old_index I.boundary hA d)).symm.trans hc)).elim
  exact congrArg Prod.snd (RelativeLadderLayer.added_index I.boundary hA v)

/-- A layer through grade `k` over the base ladder, rendering all proper admissible profiles. -/
structure Layer (k) where
  carrier : CellScheme A
  rows : Semantics carrier
  consistent : rows.IsConsistent
  baseMap : Cell (base F hA) → Cell carrier
  base_mono : StrictMono baseMap
  base_index : ∀ c, carrier.cell (baseMap c) = (base F hA).cell c
  base_row : ∀ c (d : (base F hA).below ((base F hA).cell c)),
    rows.E (baseMap c) ⟨baseMap d.1, by grind⟩ =
      (baseRows F hA hB hC).E c d
  base_respects : ∀ c (p : Cell carrier → ExtOrd),
    RespectsSemanticsBelow rows (carrier.cell (baseMap c)) (fun d => p d.1) ↔
      RespectsSemanticsBelow (baseRows F hA hB hC) ((base F hA).cell c) fun d => p (baseMap d.1)
  cases : ∀ d, (∃ c, d = baseMap c) ∨
    carrier.scope d = A ∧ 2 ≤ carrier.grade d ∧ carrier.grade d ≤ k
  higher_short : ∀ c, carrier.scope c = A → 2 ≤ carrier.grade c →
    ∀ d : carrier.below _, Short (carrier.grade c) (rows.E c d)
  render : ∀ {j}, k ≤ j → ∀ S, F.Adm j S → (∀ d, S d ≠ ⊤) →
    Finset ExtOrd → ExtOrd → Cell carrier → ExtOrd
  birth : ∀ {j}, k ≤ j → ∀ S, F.Adm j S → (∀ d, S d ≠ ⊤) → F.Anchor 1
  birth_ranks : ∀ {j} (hj : k ≤ j) (S hS hp) d,
    RelativeLadderLayer.ranks (F.fields 1) (birth hj S hS hp) d =
      LadderScalarRendering.fieldRank S d
  render_base : ∀ {j} (hj : k ≤ j) (S hS hp) {G H},
    (∀ z ∈ G, SelfVis k z) → SelfVis k H → (∀ d, S d ≤ H) → ∀ d,
    render hj S hS hp G H (baseMap d) = RelativeLadderLayer.renderWith I.boundary hA F.field
      (F.fields 1) (birth hj S hS hp) S H d
  lawful : ∀ {j} (hj : k ≤ j) (S hS hp) {G H},
    (∀ z ∈ G, SelfVis k z) → SelfVis k H → (∀ d, S d ≤ H) →
      RespectsSemanticsBelow rows (A, j) fun d => render hj S hS hp G H d.1
  bound : ∀ {j} (hj : k ≤ j) (S hS hp) {G H},
    SelfVis k H → (∀ d, S d ≤ H) → ∀ d, render hj S hS hp G H d ≤ H
  supported : ∀ {j} (hj : k ≤ j) (S hS hp) {G : Finset ExtOrd} {H l},
    k ≤ l → H ∈ G → ∀ d,
    OrbitPrefixSupport.Supported l G S (render hj S hS hp G H d)
  agreement : ∀ {j} (hj : k ≤ j) (S T hS hT hp ht) {G H h},
    (∀ z ∈ G, SelfVis k z) → SelfVis k H → (∀ d, S d ≤ H) → (∀ d, T d ≤ H) → h ∈ G → h ≤ H →
    Agree S T h → Agree (render hj S hS hp G H) (render hj T hT ht G H) h
  ceiling_at : ∀ {j} (hj : k ≤ j) (S hS hp) {G H},
    (∀ z ∈ G, SelfVis k z) → SelfVis k H → (∀ d, S d ≤ H) →
    ∀ i, 1 ≤ i → i ≤ k → ∃ c, carrier.cell c = (A, i) ∧ render hj S hS hp G H c = H

/-- The base ladder is the first layer. -/
def first : Layer F hA hB hC 1 where
  carrier := base F hA
  rows := baseRows F hA hB hC
  consistent := RelativeLadderLayer.consistent _ _ _ _ _ _ I.consistent fun a => F.lawful a.2.2
  baseMap := id
  base_mono := strictMono_id
  base_index _ := rfl
  base_row _ _ := rfl
  base_respects _ _ := .rfl
  cases d := .inl (by simp)
  higher_short c hc hg := by grind [base_full_grade]
  render hj S hS hp _ H := RelativeLadderLayer.renderWith I.boundary hA F.field
    _ _ S H
  birth hj S hS hp := Source.normalized le_rfl hj hS hp
  birth_ranks _ S _ hp := ReceivingCatalogueRanks.fieldRank_normalize 1 S hp
  render_base _ _ _ _ _ _ _ _ _ _ := rfl
  lawful hj S hS hp _ _ _ hH hb := RelativeLadderLayer.renderWith_respects _ _ _ _ _ _ _ _
    (ReceivingCatalogueRanks.fieldRank_normalize 1 S hp) hb (F.visible hj hS) hH (F.lawful hS)
  bound _ _ _ _ _ _ _ hb := RelativeLadderLayer.renderWith_bound _ _ _ _ _ _ hb
  supported _ S _ _ _ H _ _ hH d := by
    rcases RelativeLadderLayer.renderWith_supported I.boundary _ F.field _ _ S H d with
      h | ⟨x, h⟩ | h
    · exact .inl h
    · simp_all [OrbitPrefixSupport.supported_field]
    exact h.symm ▸ .inr (.inl hH)
  agreement _ S T _ _ hp ht _ _ _ _ _ hS hT _ hh hab :=
    RelativeLadderLayer.renderWith_agreement _ _ _ _
      (ReceivingCatalogueRanks.fieldRank_normalize 1 S hp)
      (ReceivingCatalogueRanks.fieldRank_normalize 1 T ht) hS hT hh hab
  ceiling_at hj S hS hp _ H _ _ _ i hi hi' := by
    obtain rfl : i = 1 := by omega
    refine ⟨_, RelativeLadderLayer.added_index I.boundary hA
      (SupportLadderRows.leaf (show 0 < RelativeLadderLayer.rungs from Nat.succ_pos _)
        (Source.normalized le_rfl hj hS hp)), ?_⟩
    change LadderScalarRendering.level _ H
      _ = H
    rw [RelativeLadderLayer.rankIndex_added, SupportLadderRows.index_leaf,
      FiniteProfileControllers.cut_refl]
    exact ite_eq_left (Nat.lt_succ_of_le (LadderScalarRendering.values_card_le S))

end Contract

variable {F : Source I} {hA : 0 < A.card} {hB : B ⊂ A} {hC : C ⊂ A} {k : ℕ}
  (P : Layer F hA hB hC k)

namespace Layer
include P

theorem full_grade (hk : 1 ≤ k) (d) (hd : P.carrier.scope d = A) :
    P.carrier.grade d ≤ k := by
  rcases P.cases d with ⟨c, rfl⟩ | ⟨_, _, hg⟩
  · exact (congrArg Prod.snd (P.base_index c)).le.trans ((base_full_grade F hA hB hC c
      ((congrArg Prod.fst (P.base_index c)).symm.trans hd)).le.trans hk)
  assumption

theorem separated (hk : 1 ≤ k) (d : Cell P.carrier) :
    ¬ GradedLe (A, k + 1) (P.carrier.cell d) := fun hd => by
  have := P.full_grade hk d (Finset.Subset.antisymm
    (P.carrier.isPlan.subset_of_mem (P.carrier.scope_mem_plan d)) hd.1)
  have : k + 1 ≤ P.carrier.grade d := hd.2
  omega

/-- The occurrence of a boundary cell in a layer. -/
abbrev original (d : Cell I.boundary) : Cell P.carrier :=
  P.baseMap (RelativeLadderLayer.old I.boundary hA d)

theorem original_index (d) :
    P.carrier.cell (P.original d) = I.boundary.cell d := by
  rw [P.base_index, RelativeLadderLayer.old_index]

theorem original_readback {j} (hj S) (hS : F.Adm j S) (hp) {G H}
    (hG : ∀ z ∈ G, SelfVis k z) (hH : SelfVis k H) (hb : ∀ d, S d ≤ H) (d) :
    P.render hj S hS hp G H (P.original d) = S (F.field d) := by
  rw [P.render_base hj S hS hp hG hH hb]
  exact RelativeLadderLayer.renderWith_old _ _ _ _ _ _ _ (P.birth_ranks hj S hS hp) d

end Layer
end
end VaughtConjecture.Knight.Padded
