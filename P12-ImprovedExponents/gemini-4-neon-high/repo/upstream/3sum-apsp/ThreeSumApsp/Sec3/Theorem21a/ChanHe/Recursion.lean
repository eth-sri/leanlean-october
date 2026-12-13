/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import ThreeSumApsp.Sec3.Theorem21a.ChanHe.Collisions

@[expose] public section

namespace ThreeSumApsp.ChanHe

open Finset

def light (S : Finset ℤ) (M : ℕ) : Finset ℤ := S \ heavy S M

private theorem mem_light {S : Finset ℤ} {M : ℕ} {x : ℤ} :
    x ∈ light S M ↔ x ∈ S ∧ ∀ y ∈ S, y ≠ x → ¬ (M : ℤ) ∣ x - y := by
  simp only [light, heavy, mem_sdiff, mem_filter, not_and, not_exists]
  exact and_congr_right fun h => ⟨fun g => g h, fun g _ => g⟩

theorem light_subset (S : Finset ℤ) (M : ℕ) : light S M ⊆ S := sdiff_subset
theorem heavy_subset (S : Finset ℤ) (M : ℕ) : heavy S M ⊆ S := filter_subset _ _
theorem Bdd.mono {U : ℕ} {S T : Finset ℤ} (h : Bdd U S) (hT : T ⊆ S) : Bdd U T := fun _ hx => h _ (hT hx)

private theorem arr_of_light {S : Finset ℤ} {M : ℕ} {x : ℤ} (hx : x ∈ light S M) (pd : ℤ) {i : ℕ}
    (hi : (i : ℤ) = x % (M : ℤ)) : arr S M pd i = x := by
  obtain ⟨hxS, halone⟩ := mem_light.mp hx
  have hb : bucket S M (x % (M : ℤ)) = {x} := eq_singleton_iff_unique_mem.mpr
    ⟨mem_filter.mpr ⟨hxS, rfl⟩, fun y hy => by
      obtain ⟨hyS, hmod⟩ := mem_filter.mp hy; by_contra hne
      exact halone y hyS hne ((natCast_dvd_sub_iff_emod_eq M x y).mpr hmod.symm)⟩
  rw [arr, hi, hb, card_singleton, if_pos rfl, sum_singleton]

private theorem arr_mem_light_or_eq (S : Finset ℤ) (M : ℕ) (pd : ℤ) (i : ℕ) :
    arr S M pd i ∈ light S M ∨ arr S M pd i = pd := by
  unfold arr
  split_ifs with h
  · left; obtain ⟨x, hx⟩ := card_eq_one.mp h
    have hmem : ∀ y, y ∈ bucket S M i ↔ y = x := fun y => by rw [hx, mem_singleton]
    obtain ⟨hxS, hxi⟩ := mem_filter.mp ((hmem x).mpr rfl)
    rw [hx, sum_singleton]
    exact mem_light.mpr ⟨hxS, fun y hy hne hd => hne ((hmem y).mp (mem_filter.mpr ⟨hy, by
      rw [← hxi]; exact ((natCast_dvd_sub_iff_emod_eq M x y).mp hd).symm⟩))⟩
  · exact .inr rfl

private theorem neg_mem_light_neg (S : Finset ℤ) (M : ℕ) (c : ℤ) :
    -c ∈ light (S.image fun c => -c) M ↔ c ∈ light S M := by
  simp only [mem_light, mem_image, neg_inj, exists_eq_right, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, ne_eq, ← neg_sub', dvd_neg]

private theorem arrXY_cases {S : Finset ℤ} {U : ℕ} (M : ℕ) (h : Bdd U S) (i : ℕ) :
    (arrXY S M U i ∈ light S M ∧ |arrXY S M U i| ≤ U) ∨ arrXY S M U i = pad U :=
  (arr_mem_light_or_eq S M (pad U) i).imp_left fun hx => ⟨hx, h _ (light_subset S M hx)⟩

private theorem arrZ_cases {S : Finset ℤ} {U : ℕ} (M : ℕ) (h : Bdd U S) (k : ℕ) :
    (∃ c ∈ light S M, |c| ≤ U ∧ arrZ S M U k = -c) ∨ arrZ S M U k = -pad U := by
  unfold arrZ
  split_ifs
  · exact (arr_mem_light_or_eq (S.image fun c => -c) M (-pad U) (k % M)).imp_left fun hx => by
      rw [← neg_neg (arr _ _ _ _), neg_mem_light_neg] at hx
      exact ⟨_, hx, h _ (light_subset S M hx), (neg_neg _).symm⟩
  · exact .inr rfl

theorem abs_arrXY_le {S : Finset ℤ} {U : ℕ} (M : ℕ) (h : Bdd U S) (i : ℕ) :
    |arrXY S M U i| ≤ 2 * (U : ℤ) + 1 := by
  rcases arrXY_cases M h i with ⟨-, hb⟩ | he
  · exact hb.trans (by omega)
  · rw [he, pad, abs_of_nonneg (by positivity)]

theorem abs_arrZ_le {S : Finset ℤ} {U : ℕ} (M : ℕ) (h : Bdd U S) (k : ℕ) :
    |arrZ S M U k| ≤ 2 * (U : ℤ) + 1 := by
  rcases arrZ_cases M h k with ⟨_, -, hb, he⟩ | he
  · rw [he, abs_neg]; exact hb.trans (by omega)
  · rw [he, abs_neg, pad, abs_of_nonneg (by positivity)]

theorem node_correct {U M N : ℕ} (hM : 1 ≤ M) (hN : 2 * M ≤ N) {S₁ S₂ S₃ : Finset ℤ}
    (h₁ : Bdd U S₁) (h₂ : Bdd U S₂) (h₃ : Bdd U S₃) :
    ConvSol N (arrXY S₁ M U) (arrXY S₂ M U) (arrZ S₃ M U) ↔
      HasSol (light S₁ M) (light S₂ M) (light S₃ M) := by
  constructor
  · rintro ⟨i, j, -, heq⟩
    rcases arrXY_cases M h₁ i with ⟨ha, ha'⟩ | ha <;>
      rcases arrXY_cases M h₂ j with ⟨hb, hb'⟩ | hb <;>
      rcases arrZ_cases M h₃ (i + j) with ⟨c, hc, hc', hz⟩ | hz
    · exact ⟨_, ha, _, hb, c, hc, by rw [heq, hz]; ring⟩
    all_goals simp only [pad, abs_le] at *; omega
  · rintro ⟨a, ha, b, hb, c, hc, hsum⟩
    have hM0 : (M : ℤ) ≠ 0 := by omega
    obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg a hM0)
    obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg b hM0)
    have := Int.emod_lt_of_pos a (by omega : (0 : ℤ) < M)
    have := Int.emod_lt_of_pos b (by omega : (0 : ℤ) < M)
    have hij : (((i + j) % M : ℕ) : ℤ) = -c % (M : ℤ) := by
      push_cast; rw [← hi, ← hj, ← Int.add_emod]; congr 1; omega
    refine ⟨i, j, by omega, ?_⟩
    rw [arrXY, arr_of_light ha _ hi.symm, arrXY, arr_of_light hb _ hj.symm, arrZ, if_pos (by omega),
      arr_of_light ((neg_mem_light_neg S₃ M c).mpr hc) _ hij]; omega

def dSeq (j : ℕ) : ℕ := 2 ^ (2 ^ j - 1)

theorem height_pos (n : ℕ) : 1 ≤ height n :=
  Nat.clog_pos (b := 2) (n := Nat.log 2 n + 2) (by norm_num) (by omega)

structure Replaced (n U j : ℕ) (T : Finset ℤ) : Prop where
  bdd : Bdd U T
  card : #T * dSeq j ≤ n

namespace Replaced
variable {n U j : ℕ} {T : Finset ℤ}

theorem zero (hb : Bdd U T) (hc : #T ≤ n) : Replaced n U 0 T :=
  ⟨hb, by rwa [dSeq, pow_zero, Nat.sub_self, pow_zero, mul_one]⟩

theorem heavy (h : Replaced n U j T) (hn : 1 ≤ n) {M : ℕ}
    (hM : 2 * n * #(ChanHe.heavy T M) ≤ #T ^ 2) : Replaced n U (j + 1) (ChanHe.heavy T M) := by
  have hd : dSeq (j + 1) = 2 * dSeq j ^ 2 := by
    have := Nat.one_le_two_pow (n := j)
    rw [dSeq, dSeq, show 2 ^ (j + 1) - 1 = 1 + (2 ^ j - 1) * 2 by rw [pow_succ]; omega, pow_add, pow_mul, pow_one]
  refine ⟨h.bdd.mono (heavy_subset T M), Nat.le_of_mul_le_mul_left ?_ hn⟩
  calc n * (#(ChanHe.heavy T M) * dSeq (j + 1))
      = 2 * n * #(ChanHe.heavy T M) * dSeq j ^ 2 := by rw [hd]; ring
    _ ≤ #T ^ 2 * dSeq j ^ 2 := Nat.mul_le_mul_right _ hM
    _ = #T * dSeq j * (#T * dSeq j) := by ring
    _ ≤ n * n := Nat.mul_le_mul h.card h.card

theorem eq_empty (h : Replaced n U j T) (hj : height n ≤ j) : T = ∅ := by
  by_contra hne
  have hcard : 1 ≤ #T := card_pos.mpr (nonempty_iff_ne_empty.mpr hne)
  have hclog : Nat.log 2 n + 2 ≤ 2 ^ height n := Nat.le_pow_clog (by norm_num) _
  have hlt : n < dSeq (height n) :=
    (Nat.lt_pow_succ_log_self (by norm_num) n).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hmono : dSeq (height n) ≤ dSeq j :=
    Nat.pow_le_pow_right (by norm_num) (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by norm_num) hj) 1)
  have := Nat.mul_le_mul_right (dSeq j) hcard; have := h.card; omega

end Replaced

theorem HasSol.mono {S₁ S₂ S₃ T₁ T₂ T₃ : Finset ℤ} (h : HasSol S₁ S₂ S₃) (h₁ : S₁ ⊆ T₁)
    (h₂ : S₂ ⊆ T₂) (h₃ : S₃ ⊆ T₃) : HasSol T₁ T₂ T₃ :=
  let ⟨a, ha, b, hb, c, hc, hs⟩ := h; ⟨a, h₁ ha, b, h₂ hb, c, h₃ hc, hs⟩

theorem hasSol_split (S₁ S₂ S₃ : Finset ℤ) (M : ℕ) :
    HasSol S₁ S₂ S₃ ↔ HasSol (light S₁ M) (light S₂ M) (light S₃ M) ∨
      (HasSol (heavy S₁ M) S₂ S₃ ∨ HasSol S₁ (heavy S₂ M) S₃) ∨ HasSol S₁ S₂ (heavy S₃ M) := by
  constructor
  · rintro ⟨a, ha, b, hb, c, hc, hs⟩; by_contra hno; simp only [not_or] at hno
    obtain ⟨hl, ⟨h1, h2⟩, h3⟩ := hno
    exact hl ⟨a, mem_sdiff.mpr ⟨ha, fun h => h1 ⟨a, h, b, hb, c, hc, hs⟩⟩,
      b, mem_sdiff.mpr ⟨hb, fun h => h2 ⟨a, ha, b, h, c, hc, hs⟩⟩,
      c, mem_sdiff.mpr ⟨hc, fun h => h3 ⟨a, ha, b, hb, c, h, hs⟩⟩, hs⟩
  · rintro (h | (h | h) | h)
    · exact h.mono (light_subset _ _) (light_subset _ _) (light_subset _ _)
    · exact h.mono (heavy_subset _ _) Subset.rfl Subset.rfl
    · exact h.mono Subset.rfl (heavy_subset _ _) Subset.rfl
    · exact h.mono Subset.rfl Subset.rfl (heavy_subset _ _)

theorem length_nodes_le (Q : Finset ℕ) (Λ f : ℕ) (S₁ S₂ S₃ : Finset ℤ) :
    2 * (nodes Q Λ f S₁ S₂ S₃).length + 1 ≤ 3 ^ f := by
  induction f generalizing S₁ S₂ S₃ with
  | zero => simp [nodes]
  | succ f ih =>
    unfold nodes; split_ifs
    · exact Nat.one_le_pow _ _ (by norm_num)
    · simp only [List.length_cons, List.length_append]
      have := ih (heavy S₁ (modulus Q Λ S₁ S₂ S₃)) S₂ S₃
      have := ih S₁ (heavy S₂ (modulus Q Λ S₁ S₂ S₃)) S₃
      have := ih S₁ S₂ (heavy S₃ (modulus Q Λ S₁ S₂ S₃))
      rw [pow_succ]; omega

theorem nodes_subset (Q : Finset ℕ) (Λ f : ℕ) (S₁ S₂ S₃ : Finset ℤ) :
    ∀ ν ∈ nodes Q Λ f S₁ S₂ S₃, ν.S₁ ⊆ S₁ ∧ ν.S₂ ⊆ S₂ ∧ ν.S₃ ⊆ S₃ := by
  induction f generalizing S₁ S₂ S₃ with
  | zero => simp [nodes]
  | succ f ih =>
    intro ν hν; unfold nodes at hν; split_ifs at hν
    · simp at hν
    · simp only [List.mem_cons, List.mem_append] at hν
      rcases hν with rfl | (hν | hν) | hν
      · exact ⟨Subset.rfl, Subset.rfl, Subset.rfl⟩
      · obtain ⟨s₁, s₂, s₃⟩ := ih _ _ _ ν hν; exact ⟨s₁.trans (heavy_subset _ _), s₂, s₃⟩
      · obtain ⟨s₁, s₂, s₃⟩ := ih _ _ _ ν hν; exact ⟨s₁, s₂.trans (heavy_subset _ _), s₃⟩
      · obtain ⟨s₁, s₂, s₃⟩ := ih _ _ _ ν hν; exact ⟨s₁, s₂, s₃.trans (heavy_subset _ _)⟩

structure Candidates (n U m : ℕ) (Q : Finset ℕ) : Prop where
  prime : ∀ p ∈ Q, p.Prime
  le : ∀ p ∈ Q, p ≤ m
  card : 18 * Lam U ^ 2 * n ≤ #Q ^ 2

theorem nodes_correct {n U N m : ℕ} (hn : 1 ≤ n) {Q : Finset ℕ} (hQ : Candidates n U m Q)
    (hN : 2 * m ^ 2 ≤ N) (f : ℕ) {T₁ T₂ T₃ : Finset ℤ} {j₁ j₂ j₃ : ℕ} (r₁ : Replaced n U j₁ T₁)
    (r₂ : Replaced n U j₂ T₂) (r₃ : Replaced n U j₃ T₃)
    (hf : 3 * height n - 2 ≤ f + j₁ + j₂ + j₃) :
    HasSol T₁ T₂ T₃ ↔ ∃ ν ∈ nodes Q (Lam U) f T₁ T₂ T₃, ν.Conv U N := by
  have hemp : ∀ {A B C : Finset ℤ}, A = ∅ ∨ B = ∅ ∨ C = ∅ → ¬ HasSol A B C := by
    rintro _ _ _ h ⟨_, ha, _, hb, _, hc, -⟩; rcases h with rfl | rfl | rfl <;> simp_all
  induction f generalizing T₁ T₂ T₃ j₁ j₂ j₃ with
  | zero =>
    have := height_pos n
    have h0 : T₁ = ∅ ∨ T₂ = ∅ ∨ T₃ = ∅ := by
      rcases (by omega : height n ≤ j₁ ∨ height n ≤ j₂ ∨ height n ≤ j₃) with h | h | h
      · exact .inl (r₁.eq_empty h)
      · exact .inr (.inl (r₂.eq_empty h))
      · exact .inr (.inr (r₃.eq_empty h))
    simp [nodes, hemp h0]
  | succ f ih =>
    unfold nodes; split_ifs with he
    · simp [hemp he]
    obtain ⟨hM1, hMm⟩ := modulus_bounds (nonempty_of_le_card_sq hQ.card hn) hQ.prime hQ.le r₁.bdd r₂.bdd r₃.bdd
    have hheavy := card_heavy_modulus_le hQ.prime hQ.card hn r₁.bdd r₂.bdd r₃.bdd
    generalize modulus Q (Lam U) T₁ T₂ T₃ = M at hM1 hMm hheavy ⊢
    have hnode := node_correct (N := N) hM1 (by omega) r₁.bdd r₂.bdd r₃.bdd
    have h1 := ih (r₁.heavy hn (hheavy T₁ (by simp))) r₂ r₃ (by omega)
    have h2 := ih r₁ (r₂.heavy hn (hheavy T₂ (by simp))) r₃ (by omega)
    have h3 := ih r₁ r₂ (r₃.heavy hn (hheavy T₃ (by simp))) (by omega)
    simp only [hasSol_split T₁ T₂ T₃ M, ← hnode, h1, h2, h3, List.mem_cons, List.mem_append,
      or_and_right, exists_or, exists_eq_left]; rfl

structure Admissible (n U : ℕ) (S₁ S₂ S₃ : Finset ℤ) : Prop where
  card₁ : #S₁ ≤ n
  card₂ : #S₂ ≤ n
  card₃ : #S₃ ≤ n
  bdd₁ : Bdd U S₁
  bdd₂ : Bdd U S₂
  bdd₃ : Bdd U S₃

theorem Admissible.of_mem {n U : ℕ} {S₁ S₂ S₃ : Finset ℤ} (h : Admissible n U S₁ S₂ S₃) {ν : Node}
    (hν : ν ∈ reduction n U S₁ S₂ S₃) : Admissible n U ν.S₁ ν.S₂ ν.S₃ :=
  let ⟨s₁, s₂, s₃⟩ := nodes_subset _ _ _ _ _ _ ν hν
  ⟨(card_le_card s₁).trans h.card₁, (card_le_card s₂).trans h.card₂,
    (card_le_card s₃).trans h.card₃, h.bdd₁.mono s₁, h.bdd₂.mono s₂, h.bdd₃.mono s₃⟩

theorem reduction_correct {n U N : ℕ} (hn : 1 ≤ n) (hN : 2 * mPar n U ^ 2 ≤ N)
    {S₁ S₂ S₃ : Finset ℤ} (h : Admissible n U S₁ S₂ S₃) :
    HasSol S₁ S₂ S₃ ↔ ∃ ν ∈ reduction n U S₁ S₂ S₃, ν.Conv U N :=
  nodes_correct hn ⟨fun _ => Nat.prime_of_mem_primesLE, fun _ => Nat.le_of_mem_primesLE,
    le_card_primesLE_mPar_sq n U⟩ hN (fuel n) (.zero h.bdd₁ h.card₁)
    (.zero h.bdd₂ h.card₂) (.zero h.bdd₃ h.card₃) le_rfl

theorem three_pow_fuel_le (n : ℕ) : 3 ^ fuel n ≤ (2 * Nat.log 2 n + 2) ^ 5 := by
  have hlt : 2 ^ (height n - 1) < Nat.log 2 n + 2 :=
    Nat.pow_pred_clog_lt_self (b := 2) (x := Nat.log 2 n + 2) (by norm_num) (by omega)
  have h2 : 2 ^ height n ≤ 2 * Nat.log 2 n + 2 := by
    rw [← Nat.sub_add_cancel (height_pos n), pow_succ]; omega
  calc 3 ^ fuel n ≤ 3 ^ (3 * height n) := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
    _ = 27 ^ height n := by rw [pow_mul]; norm_num
    _ ≤ 32 ^ height n := Nat.pow_le_pow_left (by norm_num) _
    _ = (2 ^ height n) ^ 5 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    _ ≤ (2 * Nat.log 2 n + 2) ^ 5 := Nat.pow_le_pow_left h2 5

end ThreeSumApsp.ChanHe
