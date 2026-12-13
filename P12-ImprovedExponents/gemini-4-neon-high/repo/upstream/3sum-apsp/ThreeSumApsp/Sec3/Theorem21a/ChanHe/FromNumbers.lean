/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import ThreeSumApsp.Sec3.Theorem21a.ChanHe.Recursion
public import ThreeSumApsp.Util.List
public import Mathlib.Data.Nat.Bitwise

@[expose] public section

namespace ThreeSumApsp.ChanHe

open Finset

private theorem exists_testBit_lab_ne {U : ℕ} {x y : ℤ} (hx : |x| ≤ (U : ℤ)) (hy : |y| ≤ (U : ℤ))
    (hne : x ≠ y) : ∃ β < Lam U, (lab U x).testBit β ≠ (lab U y).testBit β := by
  have hcast : ∀ {z : ℤ}, |z| ≤ (U : ℤ) → ((lab U z : ℕ) : ℤ) = z + U := fun {z} hz =>
    Int.toNat_of_nonneg (by have := (abs_le.mp hz).1; omega)
  have hlt : ∀ {z : ℤ}, |z| ≤ (U : ℤ) → lab U z < 2 ^ Lam U := fun {z} hz => by
    have := hcast hz; have := (abs_le.mp hz).2
    exact (by omega : lab U z ≤ 2 * U).trans_lt (Nat.lt_pow_succ_log_self (by norm_num) _)
  obtain ⟨β, hβ⟩ := Nat.exists_testBit_ne_of_ne (show lab U x ≠ lab U y from
    fun h => hne (by have := hcast hx; have := hcast hy; omega))
  refine ⟨β, lt_of_not_ge fun hΛ => hβ ?_, hβ⟩
  have hpow := Nat.pow_le_pow_right (n := 2) (by norm_num) hΛ
  rw [Nat.testBit_eq_false_of_lt ((hlt hx).trans_le hpow), Nat.testBit_eq_false_of_lt ((hlt hy).trans_le hpow)]

theorem distinct_iff_split {U : ℕ} {S : Finset ℤ} (h : Bdd U S) :
    (∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ a + b + c = 0) ↔
      ∃ β < Lam U, ∃ β' < Lam U, ∃ v : Bool,
        HasSol (splitA U β v S) (splitB U β β' v false S) (splitB U β β' v true S) := by
  have hsep : ∀ {x y z : ℤ}, x ∈ S → y ∈ S → z ∈ S → ∀ {β}, β < Lam U →
      (lab U y).testBit β = !(lab U x).testBit β → (lab U z).testBit β = !(lab U x).testBit β →
      y ≠ z → x + y + z = 0 → ∃ β < Lam U, ∃ β' < Lam U, ∃ v : Bool,
        HasSol (splitA U β v S) (splitB U β β' v false S) (splitB U β β' v true S) := by
    intro x y z hx hy hz β hβ hxy hxz hyz hs
    obtain ⟨β', hβ', hne⟩ := exists_testBit_lab_ne (h y hy) (h z hz) hyz
    refine ⟨β, hβ, β', hβ', (lab U x).testBit β, x, mem_filter.mpr ⟨hx, rfl⟩, ?_⟩
    cases hyβ' : (lab U y).testBit β'
    · exact ⟨y, mem_filter.mpr ⟨hy, hxy, hyβ'⟩, z, mem_filter.mpr ⟨hz, hxz, by simpa [hyβ'] using hne.symm⟩, hs⟩
    · exact ⟨z, mem_filter.mpr ⟨hz, hxz, by simpa [hyβ'] using hne.symm⟩, y, mem_filter.mpr ⟨hy, hxy, hyβ'⟩, by omega⟩
  constructor
  · rintro ⟨a, ha, b, hb, c, hc, hab, hbc, hac, hs⟩
    obtain ⟨β, hβ, hbit⟩ := exists_testBit_lab_ne (h a ha) (h b hb) hab
    by_cases hcb : (lab U c).testBit β = (lab U b).testBit β
    · exact hsep ha hb hc hβ (Bool.eq_not_of_ne hbit.symm) (hcb.trans (Bool.eq_not_of_ne hbit.symm)) hbc hs
    · exact hsep hb ha hc hβ (Bool.eq_not_of_ne hbit) (Bool.eq_not_of_ne hcb) hac (by omega)
  · rintro ⟨β, -, β', -, v, a, ha, b, hb, c, hc, hs⟩
    obtain ⟨haS, haβ⟩ := mem_filter.mp ha
    obtain ⟨hbS, hbβ, hbβ'⟩ := mem_filter.mp hb
    obtain ⟨hcS, hcβ, hcβ'⟩ := mem_filter.mp hc
    exact ⟨a, haS, b, hbS, c, hcS, by rintro rfl; simp [haβ] at hbβ,
      by rintro rfl; simp [hbβ'] at hcβ', by rintro rfl; simp [haβ] at hcβ, hs⟩

def Degenerate {n : ℕ} (x : Fin n → ℤ) : Prop :=
  (∃ a : ℤ, a ≠ 0 ∧ 2 ≤ #{i : Fin n | x i = a} ∧ ∃ k, x k = -2 * a) ∨ 3 ≤ #{i : Fin n | x i = 0}

theorem threeSum_iff_distinct_or_degenerate {n : ℕ} (x : Fin n → ℤ) :
    ThreeSum x ↔
      (∃ a ∈ univ.image x, ∃ b ∈ univ.image x, ∃ c ∈ univ.image x,
        a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ a + b + c = 0) ∨ Degenerate x := by
  have hdeg : ∀ {i j k : Fin n}, i ≠ j → i ≠ k → j ≠ k → x i = x j → x i + x j + x k = 0 → Degenerate x := by
    intro i j k hij hik hjk he hs
    by_cases h0 : x i = 0
    · exact .inr (two_lt_card.mpr ⟨i, by simpa using h0, j, by simpa using he ▸ h0,
        k, by simp only [mem_filter, mem_univ, true_and]; omega, hij, hik, hjk⟩)
    · exact .inl ⟨x i, h0, one_lt_card.mpr ⟨i, by simp, j, by simp [he], hij⟩, k, by omega⟩
  constructor
  · rintro ⟨i, j, k, hij, hjk, hik, hs⟩
    by_cases hxij : x i = x j
    · exact .inr (hdeg hij hik hjk hxij hs)
    by_cases hxjk : x j = x k
    · exact .inr (hdeg hjk hij.symm hik.symm hxjk (by omega))
    by_cases hxik : x i = x k
    · exact .inr (hdeg hik hij hjk.symm hxik (by omega))
    · exact .inl ⟨x i, by simp, x j, by simp, x k, by simp, hxij, hxjk, hxik, hs⟩
  · rintro (⟨a, ha, b, hb, c, hc, hab, hbc, hac, hs⟩ | ⟨a, ha0, h2, k, hk⟩ | h3)
    · obtain ⟨i, -, rfl⟩ := mem_image.mp ha; obtain ⟨j, -, rfl⟩ := mem_image.mp hb
      obtain ⟨k, -, rfl⟩ := mem_image.mp hc
      exact ⟨i, j, k, fun e => hab (e ▸ rfl), fun e => hbc (e ▸ rfl), fun e => hac (e ▸ rfl), hs⟩
    · obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp h2
      simp only [mem_filter, mem_univ, true_and] at hi hj
      exact ⟨i, j, k, hij, by rintro rfl; omega, by rintro rfl; omega, by omega⟩
    · obtain ⟨i, hi, j, hj, k, hk, hij, hik, hjk⟩ := two_lt_card.mp h3
      simp only [mem_filter, mem_univ, true_and] at hi hj hk
      exact ⟨i, j, k, hij, hjk, hik, by omega⟩

theorem degenerate_iff {n : ℕ} (x : Fin n → ℤ) :
    Degenerate x ↔ HasSol (twiceSet x) {0} (univ.image x) ∨ HasSol (zeroSet x) {0} {0} := by
  refine or_congr ⟨?_, ?_⟩ ⟨fun h3 => ?_, ?_⟩
  · rintro ⟨a, ha0, h2, k, hk⟩
    obtain ⟨i, hi, -⟩ := one_lt_card.mp h2
    exact ⟨2 * a, mem_image.mpr ⟨a, mem_filter.mpr ⟨mem_image.mpr ⟨i, mem_univ i, (mem_filter.mp hi).2⟩, ha0, h2⟩, rfl⟩,
      0, mem_singleton_self 0, x k, mem_image_of_mem x (mem_univ k), by omega⟩
  · rintro ⟨_, ha', b, hb, _, hc, hs⟩
    obtain ⟨a, ha, rfl⟩ := mem_image.mp ha'; obtain ⟨-, ha0, h2⟩ := mem_filter.mp ha
    obtain ⟨k, -, rfl⟩ := mem_image.mp hc; rw [mem_singleton.mp hb] at hs
    exact ⟨a, ha0, h2, k, by omega⟩
  · rw [zeroSet, if_pos h3]; exact ⟨0, mem_singleton_self 0, 0, mem_singleton_self 0, 0, mem_singleton_self 0, rfl⟩
  · rintro ⟨a, ha, -⟩; by_contra h3; rw [zeroSet, if_neg h3] at ha; exact notMem_empty a ha

theorem oneArray_correct {N W : ℕ} {X Y Z : ℕ → ℤ} (hX : ∀ i < N, |X i| ≤ (W : ℤ))
    (hY : ∀ i < N, |Y i| ≤ (W : ℤ)) (hZ : ∀ i < N, |Z i| ≤ (W : ℤ)) :
    ConvSol N X Y Z ↔ ConvOne (4 * N) (oneArray W X Y Z) := by
  constructor
  · rintro ⟨i, j, _, h⟩
    refine ⟨4 * i + 1, 4 * j + 2, by omega, ?_⟩
    simp only [oneArray, show (4 * i + 1) % 4 = 1 by omega, show (4 * j + 2) % 4 = 2 by omega,
      show (4 * i + 1 + (4 * j + 2)) % 4 = 3 by omega, ↓reduceIte, Nat.reduceEqDiff,
      show (4 * i + 1) / 4 = i by omega, show (4 * j + 2) / 4 = j by omega,
      show (4 * i + 1 + (4 * j + 2)) / 4 = i + j by omega]
    omega
  · rintro ⟨u, v, huv, h⟩
    have hW : ∀ i < N, (-(W : ℤ) ≤ X i ∧ X i ≤ W) ∧ (-(W : ℤ) ≤ Y i ∧ Y i ≤ W) ∧
        (-(W : ℤ) ≤ Z i ∧ Z i ≤ W) := fun i hi => ⟨abs_le.mp (hX i hi), abs_le.mp (hY i hi), abs_le.mp (hZ i hi)⟩
    have := hW (u / 4) (by omega); have := hW (v / 4) (by omega); have := hW ((u + v) / 4) (by omega)
    dsimp only [oneArray] at h
    by_cases h12 : u % 4 = 1 ∧ v % 4 = 2
    · refine ⟨u / 4, v / 4, by omega, ?_⟩
      rw [show u / 4 + v / 4 = (u + v) / 4 by omega]
      simp only [h12.1, h12.2, show (u + v) % 4 = 3 by omega, ↓reduceIte, Nat.reduceEqDiff] at h; omega
    by_cases h21 : u % 4 = 2 ∧ v % 4 = 1
    · refine ⟨v / 4, u / 4, by omega, ?_⟩
      rw [show v / 4 + u / 4 = (u + v) / 4 by omega]
      simp only [h21.1, h21.2, show (u + v) % 4 = 3 by omega, ↓reduceIte, Nat.reduceEqDiff] at h; omega
    · split_ifs at h <;> omega

theorem abs_oneArray_le {N W : ℕ} {X Y Z : ℕ → ℤ} (hX : ∀ i < N, |X i| ≤ (W : ℤ))
    (hY : ∀ i < N, |Y i| ≤ (W : ℤ)) (hZ : ∀ i < N, |Z i| ≤ (W : ℤ)) {u : ℕ} (hu : u < 4 * N) :
    |oneArray W X Y Z u| ≤ 30 * (W : ℤ) + 10 := by
  have := abs_le.mp (hX (u / 4) (by omega)); have := abs_le.mp (hY (u / 4) (by omega))
  have := abs_le.mp (hZ (u / 4) (by omega))
  rw [oneArray, abs_le]; split_ifs <;> constructor <;> omega

theorem Node.conv_iff_convOne {U : ℕ} {ν : Node} (b₁ : Bdd U ν.S₁) (b₂ : Bdd U ν.S₂) (b₃ : Bdd U ν.S₃) (N : ℕ) :
    ν.Conv U N ↔ ConvOne (4 * N) (ν.oneArray U) :=
  oneArray_correct (fun _ _ => by push_cast; exact abs_arrXY_le ν.M b₁ _)
    (fun _ _ => by push_cast; exact abs_arrXY_le ν.M b₂ _)
    (fun _ _ => by push_cast; exact abs_arrZ_le ν.M b₃ _)

theorem Node.abs_oneArray_le {U : ℕ} {ν : Node} (b₁ : Bdd U ν.S₁) (b₂ : Bdd U ν.S₂) (b₃ : Bdd U ν.S₃) (u : ℕ) :
    |ν.oneArray U u| ≤ 60 * (U : ℤ) + 40 :=
  (ChanHe.abs_oneArray_le (N := u + 1) (fun _ _ => by push_cast; exact abs_arrXY_le ν.M b₁ _)
    (fun _ _ => by push_cast; exact abs_arrXY_le ν.M b₂ _)
    (fun _ _ => by push_cast; exact abs_arrZ_le ν.M b₃ _) (by omega)).trans_eq (by push_cast; ring)

theorem reduction_correct_oneArray {n U : ℕ} (hn : 1 ≤ n) {T₁ T₂ T₃ : Finset ℤ}
    (h : Admissible n U T₁ T₂ T₃) :
    HasSol T₁ T₂ T₃ ↔ ∃ ν ∈ reduction n U T₁ T₂ T₃, ConvOne (8 * mPar n U ^ 2) (ν.oneArray U) := by
  rw [reduction_correct hn le_rfl h, show 8 * mPar n U ^ 2 = 4 * (2 * mPar n U ^ 2) by ring]
  exact exists_congr fun ν => and_congr_right fun hν =>
    let hν' := h.of_mem hν; Node.conv_iff_convOne hν'.bdd₁ hν'.bdd₂ hν'.bdd₃ _

theorem bdd_twiceSet {n U : ℕ} {x : Fin n → ℤ} (hx : ∀ i, |x i| ≤ (U : ℤ)) : Bdd (2 * U) (twiceSet x) := by
  intro a' ha'
  obtain ⟨a, ha, rfl⟩ := mem_image.mp ha'; obtain ⟨i, -, rfl⟩ := mem_image.mp (mem_filter.mp ha).1
  rw [abs_mul, abs_two, Nat.cast_mul, Nat.cast_two]
  exact mul_le_mul_of_nonneg_left (hx i) (by norm_num)

theorem bdd_zero (U : ℕ) : Bdd U {0} := fun a ha => by rw [mem_singleton.mp ha, abs_zero]; exact Nat.cast_nonneg U

theorem bdd_zeroSet {n : ℕ} (U : ℕ) (x : Fin n → ℤ) : Bdd U (zeroSet x) := by
  unfold zeroSet; split_ifs; exact bdd_zero U; exact fun _ ha => absurd ha (notMem_empty _)

theorem card_image_univ_le {n : ℕ} (x : Fin n → ℤ) : #(univ.image x) ≤ n :=
  card_image_le.trans_eq (card_fin n)

inductive IsInput {n : ℕ} (U : ℕ) (x : Fin n → ℤ) : Finset ℤ → Finset ℤ → Finset ℤ → Prop
  | split {β β' : ℕ} (hβ : β < Lam (2 * U)) (hβ' : β' < Lam (2 * U)) (v : Bool) :
    IsInput U x (splitA (2 * U) β v (univ.image x)) (splitB (2 * U) β β' v false (univ.image x))
      (splitB (2 * U) β β' v true (univ.image x))
  | twice : IsInput U x (twiceSet x) {0} (univ.image x)
  | zero : IsInput U x (zeroSet x) {0} {0}

private theorem exists_isInput_iff {n U : ℕ} {x : Fin n → ℤ} (P : Finset ℤ → Finset ℤ → Finset ℤ → Prop) :
    (∃ T₁ T₂ T₃, IsInput U x T₁ T₂ T₃ ∧ P T₁ T₂ T₃) ↔
      (∃ β < Lam (2 * U), ∃ β' < Lam (2 * U), ∃ v : Bool,
        P (splitA (2 * U) β v (univ.image x)) (splitB (2 * U) β β' v false (univ.image x))
          (splitB (2 * U) β β' v true (univ.image x))) ∨
      P (twiceSet x) {0} (univ.image x) ∨ P (zeroSet x) {0} {0} :=
  ⟨by rintro ⟨_, _, _, ⟨hβ, hβ', v⟩ | _ | _, h⟩; exact .inl ⟨_, hβ, _, hβ', v, h⟩; exact .inr (.inl h); exact .inr (.inr h),
   by rintro (⟨β, hβ, β', hβ', v, h⟩ | h | h); exact ⟨_, _, _, .split hβ hβ' v, h⟩; exact ⟨_, _, _, .twice, h⟩; exact ⟨_, _, _, .zero, h⟩⟩

theorem threeSum_iff_exists_input {n U : ℕ} {x : Fin n → ℤ} (hx : ∀ i, |x i| ≤ (U : ℤ)) :
    ThreeSum x ↔ ∃ T₁ T₂ T₃, IsInput U x T₁ T₂ T₃ ∧ HasSol T₁ T₂ T₃ := by
  have hb : Bdd (2 * U) (univ.image x) := fun _ ha => by obtain ⟨i, -, rfl⟩ := mem_image.mp ha; exact (hx i).trans (by omega)
  rw [threeSum_iff_distinct_or_degenerate, distinct_iff_split hb, degenerate_iff, exists_isInput_iff]

theorem mem_allNodes_iff {n U : ℕ} {x : Fin n → ℤ} {ν : Node} :
    ν ∈ allNodes n U x ↔ ∃ T₁ T₂ T₃, IsInput U x T₁ T₂ T₃ ∧ ν ∈ reduction n (2 * U) T₁ T₂ T₃ := by
  rw [exists_isInput_iff fun T₁ T₂ T₃ => ν ∈ reduction n (2 * U) T₁ T₂ T₃]; simp [allNodes]

theorem IsInput.admissible {n U : ℕ} {x : Fin n → ℤ} (hn : 1 ≤ n) (hx : ∀ i, |x i| ≤ (U : ℤ))
    {T₁ T₂ T₃ : Finset ℤ} (h : IsInput U x T₁ T₂ T₃) : Admissible n (2 * U) T₁ T₂ T₃ := by
  have hb : Bdd (2 * U) (univ.image x) := fun _ ha => by obtain ⟨i, -, rfl⟩ := mem_image.mp ha; exact (hx i).trans (by omega)
  have hc := card_image_univ_le x
  cases h with
  | split hβ hβ' v =>
    exact ⟨(card_filter_le _ _).trans hc, (card_filter_le _ _).trans hc,
      (card_filter_le _ _).trans hc, hb.mono (filter_subset _ _), hb.mono (filter_subset _ _), hb.mono (filter_subset _ _)⟩
  | twice => exact ⟨card_image_le.trans ((card_filter_le _ _).trans hc), hn, hc, bdd_twiceSet hx, bdd_zero _, hb⟩
  | zero => exact ⟨(by unfold zeroSet; split_ifs <;> simp : #(zeroSet x) ≤ 1).trans hn, hn, hn, bdd_zeroSet _ x, bdd_zero _, bdd_zero _⟩

theorem instances_correct (n U : ℕ) (hn : 1 ≤ n) (x : Fin n → ℤ) (hx : ∀ i, |x i| ≤ (U : ℤ)) :
    ThreeSum x ↔ ∃ y ∈ instances n U x, ConvOne (8 * mPar n (2 * U) ^ 2) y := by
  rw [threeSum_iff_exists_input hx]
  calc (∃ T₁ T₂ T₃, IsInput U x T₁ T₂ T₃ ∧ HasSol T₁ T₂ T₃)
      ↔ ∃ T₁ T₂ T₃, IsInput U x T₁ T₂ T₃ ∧ ∃ ν ∈ reduction n (2 * U) T₁ T₂ T₃,
          ConvOne (8 * mPar n (2 * U) ^ 2) (ν.oneArray (2 * U)) :=
        exists₃_congr fun _ _ _ => and_congr_right fun hT => reduction_correct_oneArray hn (hT.admissible hn hx)
    _ ↔ ∃ ν ∈ allNodes n U x, ConvOne (8 * mPar n (2 * U) ^ 2) (ν.oneArray (2 * U)) :=
        ⟨fun ⟨T₁, T₂, T₃, hT, ν, hν, h⟩ => ⟨ν, mem_allNodes_iff.mpr ⟨T₁, T₂, T₃, hT, hν⟩, h⟩,
         fun ⟨ν, hν, h⟩ => let ⟨T₁, T₂, T₃, hT, hν'⟩ := mem_allNodes_iff.mp hν; ⟨T₁, T₂, T₃, hT, ν, hν', h⟩⟩
    _ ↔ ∃ y ∈ instances n U x, ConvOne (8 * mPar n (2 * U) ^ 2) y := by
        simp only [instances, List.mem_map, exists_exists_and_eq_and]

end ThreeSumApsp.ChanHe
