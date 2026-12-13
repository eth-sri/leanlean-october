/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import ThreeSumApsp.Sec2.Lemma9
public import ThreeSumApsp.Sec2.Orders
public import ThreeSumApsp.Util.Choose

@[expose] public section

open Finset

namespace ThreeSumApsp

variable {L : ℕ}

@[simp] theorem Cube.mem_leaves {π : Cube L} {τ : Leaf L} :
    τ ∈ Cube.leaves π ↔ ∀ ℓ, π ℓ = CubeSymbol.star ∨ π ℓ = CubeSymbol.term (τ ℓ) := by
  simp only [Cube.leaves, mem_filter, mem_univ, true_and]; rfl

theorem Cube.eq_of_mem_leaves {π : Cube L} {τ : Leaf L} (hτ : τ ∈ Cube.leaves π) {ℓ : Fin L}
    {lam : Term} (h : π ℓ = CubeSymbol.term lam) : τ ℓ = lam := by
  simpa [h, eq_comm] using Cube.mem_leaves.1 hτ ℓ

@[simp] theorem Cube.mem_starLevels {π : Cube L} {ℓ : Fin L} :
    ℓ ∈ Cube.starLevels π ↔ π ℓ = CubeSymbol.star := by simp [Cube.starLevels]

@[simp] theorem Cube.mem_P0Levels {π : Cube L} {ℓ : Fin L} :
    ℓ ∈ Cube.P0Levels π ↔ π ℓ = CubeSymbol.term Term.P0 := by simp [Cube.P0Levels]

theorem Cube.disjoint_starLevels_P0Levels (π : Cube L) :
    Disjoint (Cube.starLevels π) (Cube.P0Levels π) :=
  disjoint_left.2 fun _ hstar hP0 => by rw [Cube.mem_starLevels] at hstar; rw [Cube.mem_P0Levels, hstar] at hP0; cases hP0

theorem Cube.card_leaves (π : Cube L) : (Cube.leaves π).card = 10 ^ (Cube.starLevels π).card := by
  let st : CubeSymbol → Finset Term | .term lam => {lam} | .star => univ
  have hpi : Cube.leaves π = Fintype.piFinset fun ℓ => st (π ℓ) := by
    ext τ; rw [Cube.mem_leaves, Fintype.mem_piFinset]
    exact forall_congr' fun ℓ => by cases h : π ℓ <;> simp [st, eq_comm]
  have hcard : ∀ ℓ, (st (π ℓ)).card = if ℓ ∈ Cube.starLevels π then 10 else 1 := fun ℓ => by
    cases h : π ℓ <;> simp [st, h, card_term]
  rw [hpi, Fintype.card_piFinset]; simp only [hcard]; rw [prod_ite_mem_const, one_pow, mul_one]

def Cube.ofLeaf (τ : Leaf L) : Cube L := fun ℓ => CubeSymbol.term (τ ℓ)
@[simp] theorem Cube.leaves_ofLeaf (τ : Leaf L) : Cube.leaves (Cube.ofLeaf τ) = {τ} := by
  ext; simp [Cube.ofLeaf, funext_iff, eq_comm]
@[simp] theorem Cube.starLevels_ofLeaf (τ : Leaf L) : Cube.starLevels (Cube.ofLeaf τ) = ∅ := by
  ext; simp [Cube.ofLeaf]
@[simp] theorem Cube.P0Levels_ofLeaf (τ : Leaf L) : Cube.P0Levels (Cube.ofLeaf τ) = ThreeSumApsp.P0Levels τ := by
  ext; simp [Cube.ofLeaf]

theorem Cube.mem_leaves_replace {π : Cube L} {ℓ : Fin L} (hℓ : π ℓ = CubeSymbol.star)
    (lam : Term) (τ : Leaf L) :
    τ ∈ Cube.leaves (Cube.replace π ℓ lam) ↔ τ ∈ Cube.leaves π ∧ τ ℓ = lam := by
  rw [Cube.mem_leaves, Cube.mem_leaves, Cube.replace,
    Function.forall_update_iff π fun k s => s = CubeSymbol.star ∨ s = CubeSymbol.term (τ k)]
  exact ⟨fun ⟨hlam, h⟩ => ⟨fun k => if hk : k = ℓ then Or.inl (hk ▸ hℓ) else h k hk, by simpa [eq_comm] using hlam⟩,
    fun ⟨h, hl⟩ => ⟨hl ▸ Or.inr rfl, fun k _ => h k⟩⟩

theorem Cube.starLevels_replace (π : Cube L) (ℓ : Fin L) (lam : Term) :
    Cube.starLevels (Cube.replace π ℓ lam) = (Cube.starLevels π).erase ℓ := by
  ext k; by_cases hk : k = ℓ <;> simp [Cube.replace, hk]

theorem Cube.P0Levels_replace_subset (π : Cube L) (ℓ : Fin L) (lam : Term) :
    Cube.P0Levels (Cube.replace π ℓ lam) ⊆ insert ℓ (Cube.P0Levels π) := fun k hk =>
  if hkl : k = ℓ then mem_insert.2 (Or.inl hkl) else by simpa [Cube.replace, hkl] using hk

def Cube.starAt (F : Finset (Fin L)) (τ : Leaf L) : Cube L :=
  fun ℓ => if ℓ ∈ F then CubeSymbol.star else CubeSymbol.term (τ ℓ)

theorem Cube.mem_leaves_starAt (F : Finset (Fin L)) (τ : Leaf L) : τ ∈ Cube.leaves (Cube.starAt F τ) :=
  Cube.mem_leaves.2 fun ℓ => (em (ℓ ∈ F)).imp (if_pos ·) (if_neg ·)

@[simp] theorem Cube.starLevels_starAt (F : Finset (Fin L)) (τ : Leaf L) :
    Cube.starLevels (Cube.starAt F τ) = F := by ext ℓ; by_cases h : ℓ ∈ F <;> simp [Cube.starAt, h]

@[simp] theorem Cube.P0Levels_starAt (F : Finset (Fin L)) (τ : Leaf L) :
    Cube.P0Levels (Cube.starAt F τ) = ThreeSumApsp.P0Levels τ \ F := by
  ext ℓ; by_cases h : ℓ ∈ F <;> simp [Cube.starAt, h]

theorem Cube.starsToP0_starAt {F : Finset (Fin L)} {τ : Leaf L} (h : F ⊆ ThreeSumApsp.P0Levels τ) :
    Cube.starsToP0 (Cube.starAt F τ) = τ := funext fun ℓ => by
  unfold Cube.starsToP0 Cube.starAt; split_ifs with hℓ; exact (ThreeSumApsp.mem_P0Levels.1 (h hℓ)).symm; rfl

theorem Cube.starAt_starLevels_starsToP0 (π : Cube L) :
    Cube.starAt (Cube.starLevels π) (Cube.starsToP0 π) = π := funext fun ℓ => by
  unfold Cube.starAt Cube.starsToP0; cases h : π ℓ <;> simp [h]

theorem Cube.eq_ofLeaf_of_starLevels_eq_empty (π : Cube L) (hπ : Cube.starLevels π = ∅) :
    π = Cube.ofLeaf (Cube.starsToP0 π) := by
  conv_lhs => rw [← Cube.starAt_starLevels_starsToP0 π, hπ]
  funext ℓ; simp [Cube.starAt, Cube.ofLeaf]

theorem P0Levels_starsToP0 (π : Cube L) : P0Levels (Cube.starsToP0 π) = Cube.starLevels π ∪ Cube.P0Levels π := by
  ext ℓ; rw [mem_P0Levels, mem_union, Cube.mem_starLevels, Cube.mem_P0Levels]
  unfold Cube.starsToP0; cases h : π ℓ <;> simp

theorem card_P0Levels_starsToP0 (π : Cube L) :
    (P0Levels (Cube.starsToP0 π)).card = (Cube.starLevels π).card + (Cube.P0Levels π).card := by
  rw [P0Levels_starsToP0, card_union_of_disjoint (Cube.disjoint_starLevels_P0Levels π)]

theorem le_order_iff {m t : ℕ} (ht : t ≤ m) (τ : Leaf L) :
    (t : ℤ) ≤ order m τ ↔ (P0Levels τ).card ≤ m - t := by unfold order; omega

theorem P0Levels_subset_of_mem_leaves {π : Cube L} {τ : Leaf L} (hτ : τ ∈ Cube.leaves π) :
    P0Levels τ ⊆ Cube.P0Levels π ∪ Cube.starLevels π := fun ℓ hℓ => by
  rw [mem_P0Levels] at hℓ; rw [mem_union, Cube.mem_P0Levels, Cube.mem_starLevels, ← hℓ]
  exact (Cube.mem_leaves.1 hτ ℓ).symm

theorem le_order_of_mem_leaves {m t : ℕ} (ht : t ≤ m) {π : Cube L} (hπ : IsBox m t π)
    {τ : Leaf L} (hτ : τ ∈ Cube.leaves π) : (t : ℤ) ≤ order m τ := by
  rw [le_order_iff ht]
  exact (card_le_card (P0Levels_subset_of_mem_leaves hτ)).trans
    ((card_union_le _ _).trans ((add_comm _ _).trans_le hπ.1))

theorem lowest_subset (k : ℕ) (S : Finset (Fin L)) : lowest k S ⊆ S := filter_subset _ _

private lemma card_below_strictMonoOn (S : Finset (Fin L)) :
    StrictMonoOn (fun ℓ => (S.filter fun x => x < ℓ).card) S := fun ℓ hℓ _ _ hlt =>
  card_lt_card ⟨fun _ hx => mem_filter.2 ⟨(mem_filter.1 hx).1, (mem_filter.1 hx).2.trans hlt⟩,
    fun hsub => lt_irrefl ℓ (mem_filter.1 (hsub (mem_filter.2 ⟨hℓ, hlt⟩))).2⟩

theorem lowest_lt {k : ℕ} {S : Finset (Fin L)} {ℓ ℓ' : Fin L} (hℓ : ℓ ∈ lowest k S)
    (hℓ' : ℓ' ∈ S \ lowest k S) : ℓ < ℓ' := by
  obtain ⟨hS, hbelow⟩ := mem_filter.1 hℓ; obtain ⟨hS', hnot⟩ := mem_sdiff.1 hℓ'
  by_contra hlt
  exact hnot (mem_filter.2 ⟨hS', ((card_below_strictMonoOn S).monotoneOn hS' hS (not_lt.1 hlt)).trans_lt hbelow⟩)

theorem eq_lowest_of_lt {S T : Finset (Fin L)} (hT : T ⊆ S) (h : ∀ ℓ ∈ T, ∀ ℓ' ∈ S \ T, ℓ < ℓ') :
    T = lowest T.card S := by
  ext ℓ; rw [lowest, mem_filter]
  exact ⟨fun hℓ => ⟨hT hℓ, card_lt_card
      ⟨fun x hx => by by_contra hxT; exact lt_asymm (mem_filter.1 hx).2 (h ℓ hℓ x (mem_sdiff.2 ⟨(mem_filter.1 hx).1, hxT⟩)),
       fun hsub => lt_irrefl ℓ (mem_filter.1 (hsub hℓ)).2⟩⟩,
    fun ⟨hℓS, hcard⟩ => by
      by_contra hℓT
      exact absurd (card_le_card fun x hx => mem_filter.2 ⟨hT hx, h x hx ℓ (mem_sdiff.2 ⟨hℓS, hℓT⟩)⟩) (not_le.2 hcard)⟩

theorem card_lowest (k : ℕ) (S : Finset (Fin L)) : (lowest k S).card = min k S.card := by
  have himg : (S.image fun ℓ => (S.filter fun x => x < ℓ).card) = range S.card :=
    eq_of_subset_of_card_le (fun _ hn => by
      obtain ⟨ℓ, hℓ, rfl⟩ := mem_image.1 hn
      exact mem_range.2 (card_lt_card ⟨filter_subset _ _, fun hsub => lt_irrefl ℓ (mem_filter.1 (hsub hℓ)).2⟩))
      (by rw [card_image_of_injOn (card_below_strictMonoOn S).injOn, card_range])
  have hinj := (card_below_strictMonoOn S).injOn.mono (coe_subset.2 (lowest_subset k S))
  have hrange : ((range S.card).filter fun n => n < k) = range (min k S.card) := by
    ext n; simp only [mem_filter, mem_range, lt_min_iff, and_comm]
  rw [← card_image_of_injOn hinj, ← card_range (min k S.card), ← hrange, ← himg, filter_image]; rfl

def starLowest (e : ℕ) (τ : Leaf L) : Cube L := Cube.starAt (lowest e (P0Levels τ)) τ
theorem starLevels_starLowest (e : ℕ) (τ : Leaf L) : Cube.starLevels (starLowest e τ) = lowest e (P0Levels τ) :=
  Cube.starLevels_starAt _ τ
theorem P0Levels_starLowest (e : ℕ) (τ : Leaf L) : Cube.P0Levels (starLowest e τ) = P0Levels τ \ lowest e (P0Levels τ) :=
  Cube.P0Levels_starAt _ τ
theorem starsToP0_starLowest (e : ℕ) (τ : Leaf L) : Cube.starsToP0 (starLowest e τ) = τ :=
  Cube.starsToP0_starAt (lowest_subset _ _)

theorem eq_starLowest_starsToP0 (π : Cube L) (h : ∀ ℓ ∈ Cube.starLevels π, ∀ ℓ' ∈ Cube.P0Levels π, ℓ < ℓ') :
    π = starLowest (Cube.starLevels π).card (Cube.starsToP0 π) := by
  have hlow : Cube.starLevels π = lowest (Cube.starLevels π).card (P0Levels (Cube.starsToP0 π)) :=
    eq_lowest_of_lt (P0Levels_starsToP0 π ▸ subset_union_left) fun ℓ hℓ ℓ' hℓ' =>
      h ℓ hℓ ℓ' (by rw [P0Levels_starsToP0, mem_sdiff, mem_union] at hℓ'; tauto)
  rw [starLowest, ← hlow, Cube.starAt_starLevels_starsToP0]

theorem isBox_starLowest (m t e : ℕ) (τ : Leaf L) (hτ : (P0Levels τ).card ≤ m - t) :
    IsBox m t (starLowest e τ) := by
  rw [IsBox, ← card_P0Levels_starsToP0, starsToP0_starLowest, starLevels_starLowest, P0Levels_starLowest]
  exact ⟨hτ, fun _ hℓ _ hℓ' => lowest_lt hℓ hℓ'⟩

end ThreeSumApsp
