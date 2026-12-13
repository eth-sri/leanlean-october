/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import ThreeSumApsp.Sec4.Boxes

@[expose] public section

open Finset

namespace ThreeSumApsp

variable {L : ℕ}

def Zof (Q : Finset (Fin L)) (τ : Leaf L) : Finset (Fin L) := Q.filter fun ℓ => τ ℓ = Term.P0

private lemma contributes_iff_eq_privateLeaf (η : OutStr L) (τ : Leaf L) :
    Leaf.Contributes τ η ↔ ∀ ℓ, ℓ ∉ innerSetO η → τ ℓ = privateLeaf η ℓ :=
  forall_congr' fun ℓ => by rw [Term.contributes_iff, mem_innerSetO]; exact or_iff_not_imp_left

theorem order_eq_sub_card_Zof (m : ℕ) (η : OutStr L) (τ : Leaf L) (hτ : Leaf.Contributes τ η) :
    order m τ = (m : ℤ) - ((Zof (innerSetO η) τ).card : ℤ) := by
  have : P0Levels τ = Zof (innerSetO η) τ := by
    ext ℓ; rw [Zof, mem_filter, mem_P0Levels]; exact ⟨fun h => ⟨P0Levels_subset hτ (mem_P0Levels.2 h), h⟩, (·.2)⟩
  rw [order, this]

private lemma card_Zof_le {m t : ℕ} {η : OutStr L} {τ : Leaf L} (hτ : Leaf.Contributes τ η)
    (hord : (t : ℤ) ≤ order m τ) : (Zof (innerSetO η) τ).card ≤ m - t := by
  have := order_eq_sub_card_Zof m η τ hτ; omega

theorem Vof_subset (m t : ℕ) {Q Z : Finset (Fin L)} (hZ : Z ⊆ Q) : Vof m t Q Z ⊆ Q :=
  union_subset hZ ((lowest_subset _ _).trans sdiff_subset)

theorem card_Vof {m t : ℕ} (ht : t ≤ m) {Q Z : Finset (Fin L)} (hQ : Q.card = m) (hZ : Z ⊆ Q)
    (hZc : Z.card ≤ m - t) : (Vof m t Q Z).card = m - t := by
  rw [Vof, card_union_of_disjoint (disjoint_of_subset_right (lowest_subset _ _) disjoint_sdiff),
    card_lowest, card_sdiff_of_subset hZ, hQ]; omega

private lemma Vof_sdiff_lt (m t : ℕ) (Q Z : Finset (Fin L)) :
    ∀ ℓ ∈ Vof m t Q Z \ Z, ∀ ℓ' ∈ Q \ Vof m t Q Z, ℓ < ℓ' := fun _ hℓ _ hℓ' => by
  obtain ⟨hV, hZ⟩ := mem_sdiff.1 hℓ; obtain ⟨hQ', hV'⟩ := mem_sdiff.1 hℓ'
  obtain ⟨hZ', hlow'⟩ := not_or.1 (mt mem_union.2 hV')
  exact lowest_lt ((mem_union.1 hV).resolve_left hZ) (mem_sdiff.2 ⟨mem_sdiff.2 ⟨hQ', hZ'⟩, hlow'⟩)

theorem FV_subset (Q V : Finset (Fin L)) : FV Q V ⊆ V := fun ℓ hℓ => by
  by_contra hV; exact lt_irrefl ℓ ((mem_filter.1 hℓ).2 ℓ (mem_sdiff.2 ⟨(mem_filter.1 hℓ).1, hV⟩))

private lemma sdiff_FV_subset_iff {Q V Z : Finset (Fin L)} (hV : V ⊆ Q) :
    V \ FV Q V ⊆ Z ↔ ∀ ℓ ∈ V \ Z, ∀ ℓ' ∈ Q \ V, ℓ < ℓ' :=
  ⟨fun h ℓ hℓ ℓ' hℓ' => by
    obtain ⟨hℓV, hℓZ⟩ := mem_sdiff.1 hℓ
    exact (mem_filter.1 (by_contra fun hF => hℓZ (h (mem_sdiff.2 ⟨hℓV, hF⟩)))).2 ℓ' hℓ',
   fun h ℓ hℓ => by
    obtain ⟨hℓV, hℓF⟩ := mem_sdiff.1 hℓ
    by_contra hZ; exact hℓF (mem_filter.2 ⟨hV hℓV, h ℓ (mem_sdiff.2 ⟨hℓV, hZ⟩)⟩)⟩

theorem BV_starLevels {η : OutStr L} {V : Finset (Fin L)} {π : Cube L} (hπ : π ∈ BV η V) :
    Cube.starLevels π = FV (innerSetO η) V := by
  ext ℓ; have h := (mem_filter.1 hπ).2 ℓ; rw [Cube.mem_starLevels]
  refine ⟨fun hs => ?_, h.1⟩
  by_cases hF : ℓ ∈ FV (innerSetO η) V; exact hF
  by_cases hV : ℓ ∈ V; simp [h.2.1 (mem_sdiff.2 ⟨hV, hF⟩)] at hs
  by_cases hQ : ℓ ∈ innerSetO η
  · obtain ⟨_, _, hij⟩ := h.2.2.1 (mem_sdiff.2 ⟨hQ, hV⟩); simp [hij] at hs
  · simp [h.2.2.2 hQ] at hs

theorem BV_P0Levels {η : OutStr L} {V : Finset (Fin L)} {π : Cube L} (hπ : π ∈ BV η V) :
    Cube.P0Levels π = V \ FV (innerSetO η) V := by
  ext ℓ; have h := (mem_filter.1 hπ).2 ℓ; rw [Cube.mem_P0Levels]
  refine ⟨fun hp => ?_, h.2.1⟩
  by_cases hF : ℓ ∈ FV (innerSetO η) V; simp [h.1 hF] at hp
  by_cases hV : ℓ ∈ V; exact mem_sdiff.2 ⟨hV, hF⟩
  by_cases hQ : ℓ ∈ innerSetO η
  · obtain ⟨_, _, hij⟩ := h.2.2.1 (mem_sdiff.2 ⟨hQ, hV⟩); simp [hij] at hp
  · rw [h.2.2.2 hQ] at hp
    exact absurd (mem_innerSetO.2 ((OutVar.privateTerm_eq_P0_iff _).1 (CubeSymbol.term.inj hp))) hQ

theorem BV_starLevels_union_P0Levels {η : OutStr L} {V : Finset (Fin L)} {π : Cube L} (hπ : π ∈ BV η V) :
    Cube.starLevels π ∪ Cube.P0Levels π = V := by
  rw [BV_starLevels hπ, BV_P0Levels hπ, union_sdiff_of_subset (FV_subset _ _)]

theorem card_BV (m t : ℕ) (ht : t ≤ m) (η : OutStr L) (hη : (innerSetO η).card = m)
    (V : Finset (Fin L)) (hV : V ∈ Vsets m t η) : (BV η V).card = 9 ^ t := by
  obtain ⟨hVQ, hVc⟩ := mem_powersetCard.1 hV
  let al : Fin L → Finset CubeSymbol := fun ℓ => univ.filter fun s =>
    (ℓ ∈ FV (innerSetO η) V → s = CubeSymbol.star) ∧
    (ℓ ∈ V \ FV (innerSetO η) V → s = CubeSymbol.term Term.P0) ∧
    (ℓ ∈ innerSetO η \ V → ∃ i j, s = CubeSymbol.term (Term.P i j)) ∧
    (ℓ ∉ innerSetO η → s = CubeSymbol.term (privateLeaf η ℓ))
  have hpi : BV η V = Fintype.piFinset al := by ext π; simp [BV, al, Fintype.mem_piFinset]
  have hnine : (univ.filter fun s : CubeSymbol => ∃ i j, s = CubeSymbol.term (Term.P i j)).card = 9 := by decide
  have hcard : ∀ ℓ, (al ℓ).card = if ℓ ∈ innerSetO η \ V then 9 else 1 := fun ℓ => by
    have hFV := @FV_subset L (innerSetO η) V ℓ; have hVℓ := @hVQ ℓ
    by_cases hF : ℓ ∈ FV (innerSetO η) V
    · have hQ := mem_innerSetO.1 (hVℓ (hFV hF)); simp [al, hF, hFV hF, hQ, filter_eq']
    by_cases hℓV : ℓ ∈ V
    · have hQ := mem_innerSetO.1 (hVℓ hℓV); simp [al, hF, hℓV, hQ, filter_eq']
    by_cases hℓQ : ℓ ∈ innerSetO η
    · have hQ := mem_innerSetO.1 hℓQ; simp [al, hF, hℓV, hℓQ, hQ, hnine]
    · have hQ : ¬ (η ℓ).IsInner := by simpa [mem_innerSetO] using hℓQ
      simp [al, hF, hℓV, hℓQ, hQ, filter_eq']
  rw [hpi, Fintype.card_piFinset]; simp only [hcard]
  rw [prod_ite_mem_const, one_pow, mul_one, card_sdiff_of_subset hVQ, hη, hVc, Nat.sub_sub_self ht]

theorem BV_isBox {m t : ℕ} {η : OutStr L} {V : Finset (Fin L)} (hV : V ∈ Vsets m t η) {π : Cube L}
    (hπ : π ∈ BV η V) : IsBox m t π := by
  obtain ⟨hVQ, hVc⟩ := mem_powersetCard.1 hV
  rw [IsBox, BV_starLevels hπ, BV_P0Levels hπ, add_comm, card_sdiff_add_card_eq_card (FV_subset _ _)]
  refine ⟨hVc.le, fun ℓ hℓ ℓ' hℓ' => ?_⟩
  obtain ⟨hℓ'V, hℓ'F⟩ := mem_sdiff.1 hℓ'
  by_contra hlt
  exact hℓ'F (mem_filter.2 ⟨hVQ hℓ'V, fun x hx => (not_lt.1 hlt).trans_lt ((mem_filter.1 hℓ).2 x hx)⟩)

theorem BV_pairwiseDisjoint (η : OutStr L) (s : Set (Finset (Fin L))) : s.PairwiseDisjoint (BV η) :=
  fun _ _ _ _ hne => disjoint_left.2 fun _ hπ hπ' =>
    hne ((BV_starLevels_union_P0Levels hπ).symm.trans (BV_starLevels_union_P0Levels hπ'))

private lemma starAt_mem_BV {η : OutStr L} {V : Finset (Fin L)} {τ : Leaf L}
    (hτ : Leaf.Contributes τ η) (hVZ : V \ FV (innerSetO η) V ⊆ Zof (innerSetO η) τ)
    (hZV : Zof (innerSetO η) τ ⊆ V) : Cube.starAt (FV (innerSetO η) V) τ ∈ BV η V := by
  refine mem_filter.2 ⟨mem_univ _, fun ℓ => ⟨fun hF => if_pos hF, fun hVF => ?_, fun hQV => ?_, fun hQ => ?_⟩⟩
  · rw [Cube.starAt, if_neg (mem_sdiff.1 hVF).2, (mem_filter.1 (hVZ hVF)).2]
  · obtain ⟨hQ, hV⟩ := mem_sdiff.1 hQV
    rw [Cube.starAt, if_neg fun hF => hV (FV_subset _ _ hF)]
    cases hterm : τ ℓ with
    | P i j => exact ⟨i, j, rfl⟩
    | P0 => exact absurd (hZV (mem_filter.2 ⟨hQ, hterm⟩)) hV
  · rw [Cube.starAt, if_neg fun hF : ℓ ∈ FV (innerSetO η) V => hQ (mem_filter.1 hF).1,
      (contributes_iff_eq_privateLeaf η τ).1 hτ ℓ hQ]

def boxOfLeaf (m t : ℕ) (η : OutStr L) (τ : Leaf L) : Cube L :=
  Cube.starAt (FV (innerSetO η) (Vof m t (innerSetO η) (Zof (innerSetO η) τ))) τ

theorem mem_leaves_boxOfLeaf (m t : ℕ) (η : OutStr L) (τ : Leaf L) :
    τ ∈ Cube.leaves (boxOfLeaf m t η τ) := Cube.mem_leaves_starAt _ τ

theorem boxOfLeaf_mem_BV (m t : ℕ) {η : OutStr L} {τ : Leaf L} (hτ : Leaf.Contributes τ η) :
    boxOfLeaf m t η τ ∈ BV η (Vof m t (innerSetO η) (Zof (innerSetO η) τ)) :=
  starAt_mem_BV hτ
    ((sdiff_FV_subset_iff (Vof_subset m t (filter_subset _ _))).2 (Vof_sdiff_lt m t _ _))
    subset_union_left

theorem exists_mem_BV_leaf_iff {η : OutStr L} {V : Finset (Fin L)} (hV : V ⊆ innerSetO η)
    {τ : Leaf L} (hτ : Leaf.Contributes τ η) :
    (∃ π ∈ BV η V, τ ∈ Cube.leaves π) ↔
      V \ FV (innerSetO η) V ⊆ Zof (innerSetO η) τ ∧ Zof (innerSetO η) τ ⊆ V :=
  ⟨fun ⟨π, hπ, hτπ⟩ =>
    ⟨fun ℓ hℓ => mem_filter.2 ⟨hV (mem_sdiff.1 hℓ).1, Cube.eq_of_mem_leaves hτπ (((mem_filter.1 hπ).2 ℓ).2.1 hℓ)⟩,
     fun ℓ hℓ => by
      by_contra hℓV; obtain ⟨hℓQ, hterm⟩ := mem_filter.1 hℓ
      obtain ⟨_, _, hij⟩ := ((mem_filter.1 hπ).2 ℓ).2.2.1 (mem_sdiff.2 ⟨hℓQ, hℓV⟩)
      simp [Cube.eq_of_mem_leaves hτπ hij] at hterm⟩,
   fun ⟨hVZ, hZV⟩ => ⟨_, starAt_mem_BV hτ hVZ hZV, Cube.mem_leaves_starAt _ τ⟩⟩

theorem BV_leaf_unique {η : OutStr L} {V : Finset (Fin L)} {τ : Leaf L} {π π' : Cube L}
    (hπ : π ∈ BV η V) (hτπ : τ ∈ Cube.leaves π) (hπ' : π' ∈ BV η V) (hτπ' : τ ∈ Cube.leaves π') :
    π = π' := by
  funext ℓ; have h := (mem_filter.1 hπ).2 ℓ; have h' := (mem_filter.1 hπ').2 ℓ
  by_cases hF : ℓ ∈ FV (innerSetO η) V
  · rw [h.1 hF, h'.1 hF]
  by_cases hV : ℓ ∈ V
  · rw [h.2.1 (mem_sdiff.2 ⟨hV, hF⟩), h'.2.1 (mem_sdiff.2 ⟨hV, hF⟩)]
  by_cases hQ : ℓ ∈ innerSetO η
  · obtain ⟨_, _, hij⟩ := h.2.2.1 (mem_sdiff.2 ⟨hQ, hV⟩)
    obtain ⟨_, _, hij'⟩ := h'.2.2.1 (mem_sdiff.2 ⟨hQ, hV⟩)
    rw [hij, hij', ← Cube.eq_of_mem_leaves hτπ hij, Cube.eq_of_mem_leaves hτπ' hij']
  · rw [h.2.2.2 hQ, h'.2.2.2 hQ]

theorem lemma_27 {L : ℕ} (m t : ℕ) (ht : t ≤ m) (Q Z : Finset (Fin L)) (hQ : Q.card = m)
    (hZ : Z ⊆ Q) (hZc : Z.card ≤ m - t) (V : Finset (Fin L)) :
    (V ⊆ Q ∧ V.card = m - t ∧ V \ FV Q V ⊆ Z ∧ Z ⊆ V) ↔ V = Vof m t Q Z :=
  ⟨fun ⟨hVQ, hVc, hVZ, hZV⟩ => by
    have hlow := eq_lowest_of_lt (sdiff_subset_sdiff hVQ (le_refl Z))
      ((sdiff_sdiff_sdiff_cancel_right hZV).symm ▸ (sdiff_FV_subset_iff hVQ).1 hVZ)
    rw [card_sdiff_of_subset hZV, hVc] at hlow
    rw [Vof, ← hlow, union_sdiff_of_subset hZV],
   fun h => h ▸ let hVQ := Vof_subset m t hZ
     ⟨hVQ, card_Vof ht hQ hZ hZc, (sdiff_FV_subset_iff hVQ).2 (Vof_sdiff_lt m t Q Z), subset_union_left⟩⟩

theorem lemma_28_leaves {L : ℕ} (m t : ℕ) (ht : t ≤ m) (η : OutStr L) (hη : (innerSetO η).card = m)
    (τ : Leaf L) :
    (Leaf.Contributes τ η ∧ (t : ℤ) ≤ order m τ) ↔
      ∃ π ∈ (Vsets m t η).biUnion (BV η), τ ∈ Cube.leaves π :=
  ⟨fun ⟨hτ, hord⟩ =>
    ⟨boxOfLeaf m t η τ, mem_biUnion.2 ⟨_, mem_powersetCard.2 ⟨Vof_subset m t (filter_subset _ _),
        card_Vof ht hη (filter_subset _ _) (card_Zof_le hτ hord)⟩, boxOfLeaf_mem_BV m t hτ⟩,
      mem_leaves_boxOfLeaf m t η τ⟩,
   fun ⟨π, hπ, hτπ⟩ => by
    obtain ⟨V, hV, hπV⟩ := mem_biUnion.1 hπ
    exact ⟨(contributes_iff_eq_privateLeaf η τ).2 fun ℓ hℓ =>
        Cube.eq_of_mem_leaves hτπ (((mem_filter.1 hπV).2 ℓ).2.2.2 hℓ),
      le_order_of_mem_leaves ht (BV_isBox hV hπV) hτπ⟩⟩

theorem lemma_28_unique {L : ℕ} (m t : ℕ) (ht : t ≤ m) (η : OutStr L) (hη : (innerSetO η).card = m)
    (τ : Leaf L) (hτ : Leaf.Contributes τ η) (hord : (t : ℤ) ≤ order m τ) :
    ∃! π : Cube L, π ∈ (Vsets m t η).biUnion (BV η) ∧ τ ∈ Cube.leaves π := by
  have hVof : ∀ {V π}, V ∈ Vsets m t η → π ∈ BV η V → τ ∈ Cube.leaves π →
      V = Vof m t (innerSetO η) (Zof (innerSetO η) τ) := fun {V π} hV hπ hτπ => by
    obtain ⟨hVQ, hVc⟩ := mem_powersetCard.1 hV
    obtain ⟨hVZ, hZV⟩ := (exists_mem_BV_leaf_iff hVQ hτ).1 ⟨π, hπ, hτπ⟩
    exact (lemma_27 m t ht _ _ hη (filter_subset _ _) (card_Zof_le hτ hord) V).1 ⟨hVQ, hVc, hVZ, hZV⟩
  obtain ⟨π, hπ, hτπ⟩ := (lemma_28_leaves m t ht η hη τ).1 ⟨hτ, hord⟩
  refine ⟨π, ⟨hπ, hτπ⟩, fun π' ⟨hπ', hτπ'⟩ => ?_⟩
  obtain ⟨V, hV, hπV⟩ := mem_biUnion.1 hπ; obtain ⟨V', hV', hπV'⟩ := mem_biUnion.1 hπ'
  obtain rfl : V' = V := (hVof hV' hπV' hτπ').trans (hVof hV hπV hτπ).symm
  exact BV_leaf_unique hπV' hτπ' hπV hτπ

theorem Lemma28.sum_contributing {G : Type*} [AddCommMonoid G] (m t : ℕ) (ht : t ≤ m)
    (η : OutStr L) (hη : (innerSetO η).card = m) (g : Leaf L → G) :
    ∑ τ : Leaf L with Leaf.Contributes τ η, g τ =
      ∑ τ ∈ lowLeaves m t η, g τ + ∑ V ∈ Vsets m t η, ∑ π ∈ BV η V, ∑ τ ∈ Cube.leaves π, g τ := by
  have hdisj : (((Vsets m t η).biUnion (BV η) : Finset (Cube L)) : Set (Cube L)).PairwiseDisjoint Cube.leaves :=
    fun π hπ π' hπ' hne => disjoint_left.2 fun τ hτ hτ' => by
      obtain ⟨hc, hord⟩ := (lemma_28_leaves m t ht η hη τ).2 ⟨π, hπ, hτ⟩
      exact hne ((lemma_28_unique m t ht η hη τ hc hord).unique ⟨hπ, hτ⟩ ⟨hπ', hτ'⟩)
  have hhigh : ((Vsets m t η).biUnion (BV η)).biUnion Cube.leaves =
      univ.filter fun τ : Leaf L => Leaf.Contributes τ η ∧ ¬ order m τ < (t : ℤ) := by
    ext τ; rw [mem_biUnion, mem_filter, not_lt, ← lemma_28_leaves m t ht η hη τ]; simp
  rw [← sum_biUnion (BV_pairwiseDisjoint η _), ← sum_biUnion hdisj, hhigh, lowLeaves,
    ← filter_filter, ← filter_filter, sum_filter_add_sum_filter_not]

theorem Lemma28.Mult_eq_querySum (m t : ℕ) (ht : t ≤ m) (a : LeftStr L → ℤ) (b : RightStr L → ℤ)
    (η : OutStr L) (hη : (innerSetO η).card = m) : Mult a b η = querySum m t a b η :=
  Lemma28.sum_contributing m t ht η hη fun τ => Phi τ a * Psi τ b

theorem Lemma28.card_leaves (m t : ℕ) (ht : t ≤ m) (η : OutStr L) (hη : (innerSetO η).card = m) :
    (lowLeaves m t η).card + ∑ π ∈ (Vsets m t η).biUnion (BV η), (Cube.leaves π).card = 10 ^ m := by
  have hsplit := Lemma28.sum_contributing m t ht η hη fun _ => 1
  rw [← card_eq_sum_ones, card_filter_contributes η hη] at hsplit
  rw [hsplit, sum_biUnion (BV_pairwiseDisjoint η _)]; simp

theorem lemma_28_counts {L : ℕ} (m t : ℕ) (ht : t ≤ m) (η : OutStr L)
    (hη : (innerSetO η).card = m) :
    (lowLeaves m t η).card = ∑ d ∈ range t, alpha m d ∧
      ∑ V ∈ Vsets m t η, (BV η V).card = alpha m t ∧
      ((Vsets m t η).biUnion (BV η)).card = alpha m t := by
  have hsum : ∑ V ∈ Vsets m t η, (BV η V).card = alpha m t := by
    rw [sum_congr rfl fun V hV => card_BV m t ht η hη V hV, sum_const, Vsets,
      card_powersetCard, hη, Nat.choose_symm ht, smul_eq_mul, alpha]
  have hlow : lowLeaves m t η = (range t).biUnion fun d =>
      univ.filter fun τ : Leaf L => Leaf.Contributes τ η ∧ order m τ = d := by
    ext τ; simp only [lowLeaves, mem_filter, mem_univ, true_and, mem_biUnion, mem_range]
    exact ⟨fun ⟨hτ, hlt⟩ => ⟨(order m τ).toNat, by have := order_nonneg hη hτ; omega, hτ,
        (Int.toNat_of_nonneg (order_nonneg hη hτ)).symm⟩, fun ⟨_, _, hτ, _⟩ => ⟨hτ, by omega⟩⟩
  refine ⟨?_, hsum, by rw [card_biUnion (BV_pairwiseDisjoint η _), hsum]⟩
  rw [hlow, card_biUnion fun _ _ _ _ hne => disjoint_left.2 fun _ hd hd' =>
    hne (by exact_mod_cast (mem_filter.1 hd).2.2.symm.trans (mem_filter.1 hd').2.2)]
  exact sum_congr rfl fun d _ => sec2_card_contributing_of_order η hη d

end ThreeSumApsp
