/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.List.Range
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

namespace ThreeSumApsp.Spec

def nineStrs : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, lo, _ => if lo = 0 then [[]] else []
  | n + 1, lo, hi =>
    (List.range 9).flatMap (fun d => (nineStrs n lo hi).map (d :: ·)) ++
      (if hi = 0 then [] else (nineStrs n (lo - 1) (hi - 1)).map (9 :: ·))

def nineFirst (n lo : ℕ) : List ℕ := List.replicate (n - lo) 0 ++ List.replicate lo 9

def nineRaise (lo hi n d : ℕ) : Option (List ℕ) :=
  if d < 8 then some ((d + 1) :: nineFirst n lo)
  else if d = 8 ∧ 0 < hi then some (9 :: nineFirst n (lo - 1))
  else none

def nineNext : ℕ → ℕ → List ℕ → Option (List ℕ)
  | _, _, [] => none
  | lo, hi, d :: l =>
    match nineNext (if d = 9 then lo - 1 else lo) (if d = 9 then hi - 1 else hi) l with
    | some l' => some (d :: l')
    | none => nineRaise lo hi l.length d

def nineStr (n lo hi i : ℕ) : List ℕ := (fun l => (nineNext lo hi l).getD l)^[i] (nineFirst n lo)

theorem mem_nineStrs {n lo hi : ℕ} (l : List ℕ) :
    l ∈ nineStrs n lo hi ↔
      l.length = n ∧ (∀ d ∈ l, d < 10) ∧ lo ≤ l.count 9 ∧ l.count 9 ≤ hi := by
  induction n generalizing lo hi l with
  | zero => cases l <;> by_cases h : lo = 0 <;> simp [nineStrs, h]
  | succ n ih =>
    rcases l with _ | ⟨d, l⟩
    · simp [nineStrs]
    · have hcons : d :: l ∈ nineStrs (n + 1) lo hi ↔
          (d < 9 ∧ l ∈ nineStrs n lo hi) ∨ (d = 9 ∧ hi ≠ 0 ∧ l ∈ nineStrs n (lo - 1) (hi - 1)) := by
        simp only [nineStrs, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map,
          List.cons.injEq]
        constructor
        · rintro (⟨a, ha, l', hl', rfl, rfl⟩ | h)
          · exact Or.inl ⟨ha, hl'⟩
          · by_cases h0 : hi = 0
            · simp [h0] at h
            · simp only [if_neg h0, List.mem_map, List.cons.injEq] at h
              obtain ⟨l', hl', rfl, rfl⟩ := h; exact Or.inr ⟨rfl, h0, hl'⟩
        · rintro (⟨hd, hl⟩ | ⟨rfl, h0, hl⟩)
          · exact Or.inl ⟨d, hd, l, hl, rfl, rfl⟩
          · exact Or.inr (by simp [h0, hl])
      rw [hcons, ih, ih, List.length_cons, List.forall_mem_cons, Nat.add_right_cancel_iff]
      by_cases hd : d = 9
      · subst hd; rw [List.count_cons_self]; grind
      · rw [List.count_cons_of_ne hd]; grind

theorem length_of_mem_nineStrs {n lo hi : ℕ} {l : List ℕ} (hl : l ∈ nineStrs n lo hi) :
    l.length = n := ((mem_nineStrs l).1 hl).1

theorem ten_notMem_of_mem_nineStrs {n lo hi : ℕ} {l : List ℕ} (hl : l ∈ nineStrs n lo hi) :
    10 ∉ l := fun h => absurd (((mem_nineStrs l).1 hl).2.1 10 h) (lt_irrefl 10)

private theorem nineStrs_eq_nil {n lo hi : ℕ} (h : n < lo ∨ hi < lo) : nineStrs n lo hi = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro l hl
  obtain ⟨hlen, -, hlo, hhi⟩ := (mem_nineStrs l).1 hl
  have := List.count_le_length (a := 9) (l := l); omega

theorem pairwise_lt_nineStrs (n lo hi : ℕ) : (nineStrs n lo hi).Pairwise (· < ·) := by
  induction n generalizing lo hi with
  | zero => rw [nineStrs]; split_ifs <;> simp
  | succ n ih =>
    rw [nineStrs, List.pairwise_append, List.pairwise_flatMap]
    refine ⟨⟨fun d _ => List.pairwise_map.2 ((ih lo hi).imp fun h => List.cons_lt_cons_iff.2 (Or.inr ⟨rfl, h⟩)),
      List.pairwise_lt_range.imp fun hab _ hx _ hy => by
        obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx; obtain ⟨_, -, rfl⟩ := List.mem_map.1 hy
        exact List.cons_lt_cons_iff.2 (Or.inl hab)⟩, ?_, fun x hx y hy => ?_⟩
    · split_ifs
      · simp
      · exact List.pairwise_map.2 ((ih _ _).imp fun h => List.cons_lt_cons_iff.2 (Or.inr ⟨rfl, h⟩))
    · obtain ⟨d, hd, hx⟩ := List.mem_flatMap.1 hx; obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx
      split_ifs at hy
      · simp at hy
      · obtain ⟨_, -, rfl⟩ := List.mem_map.1 hy
        exact List.cons_lt_cons_iff.2 (Or.inl (List.mem_range.1 hd))

theorem nineStrs_nodup (n lo hi : ℕ) : (nineStrs n lo hi).Nodup :=
  (pairwise_lt_nineStrs n lo hi).imp fun h => ne_of_lt h

theorem length_nineStrs (n lo hi : ℕ) :
    (nineStrs n lo hi).length = ∑ f ∈ Finset.Icc lo hi, n.choose f * 9 ^ (n - f) := by
  induction n generalizing lo hi with
  | zero =>
    rw [nineStrs]
    split_ifs with h
    · subst h
      rw [Finset.sum_eq_single_of_mem 0 (by simp) fun b _ hb => by
        rw [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hb), zero_mul]]; rfl
    · refine (Finset.sum_eq_zero fun f hf => ?_).symm
      have := (Finset.mem_Icc.1 hf).1; rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]
  | succ n ih =>
    have hstep : (nineStrs (n + 1) lo hi).length = 9 * (nineStrs n lo hi).length +
        if hi = 0 then 0 else (nineStrs n (lo - 1) (hi - 1)).length := by
      rw [nineStrs, List.length_append, List.length_flatMap]
      congr 1
      · simp only [List.length_map, List.map_const', List.length_range, List.sum_replicate_nat]
      · split_ifs <;> simp
    have hsucc : ∀ g, (n + 1).choose (g + 1) * 9 ^ (n + 1 - (g + 1)) =
        9 * (n.choose (g + 1) * 9 ^ (n - (g + 1))) + n.choose g * 9 ^ (n - g) := fun g => by
      rw [Nat.choose_succ_succ, Nat.add_sub_add_right, add_mul, add_comm]
      congr 1
      rcases Nat.lt_or_ge n (g + 1) with h | h
      · simp [Nat.choose_eq_zero_of_lt h]
      · rw [show n - g = n - (g + 1) + 1 by omega, pow_succ]; ring
    rw [hstep, ih]
    rcases hi with _ | h
    · rw [if_pos rfl, add_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun f hf => ?_
      obtain rfl : f = 0 := Nat.le_zero.mp (Finset.mem_Icc.1 hf).2
      simp [pow_succ, mul_comm]
    · rw [if_neg (Nat.succ_ne_zero h), ih, Nat.add_sub_cancel]
      rcases lo with _ | l
      · simp only [Nat.zero_sub, ← Nat.range_succ_eq_Icc_zero]
        rw [Finset.sum_range_succ' _ (h + 1), Finset.sum_range_succ' _ (h + 1), mul_add,
          Finset.mul_sum, add_right_comm, ← Finset.sum_add_distrib,
          show 9 * (n.choose 0 * 9 ^ (n - 0)) = (n + 1).choose 0 * 9 ^ (n + 1 - 0)
            by simp [pow_succ, mul_comm]]
        exact congrArg (· + _) (Finset.sum_congr rfl fun g _ => (hsucc g).symm)
      · simp only [← Finset.map_add_right_Icc, Finset.sum_map, Nat.add_sub_cancel, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun g _ => (hsucc g).symm

theorem head?_nineStrs {n lo hi : ℕ} (h : lo ≤ n) (h' : lo ≤ hi) :
    (nineStrs n lo hi).head? = some (nineFirst n lo) := by
  induction n generalizing lo hi with
  | zero => obtain rfl : lo = 0 := (by omega); rfl
  | succ n ih =>
    rw [nineStrs]
    rcases Nat.lt_or_ge n lo with hlo | hlo
    · obtain rfl : lo = n + 1 := by omega
      rw [nineStrs_eq_nil (Or.inl (Nat.lt_succ_self n)), if_neg (by omega),
        show (List.range 9).flatMap (fun d => ([] : List (List ℕ)).map (d :: ·)) = [] from
          List.flatMap_eq_nil_iff.2 fun _ _ => rfl,
        List.nil_append, List.head?_map, Nat.add_sub_cancel, ih le_rfl (by omega)]
      simp [nineFirst, List.replicate_succ]
    · rw [List.range_succ_eq_map, List.flatMap_cons, List.append_assoc, List.head?_append,
        List.head?_map, ih hlo h']
      simp [nineFirst, Nat.succ_sub hlo, List.replicate_succ]

private def NextTo {α : Type} (f : α → Option α) : List α → Option α → Prop
  | [], _ => True
  | x :: r, z => f x = r.head?.or z ∧ NextTo f r z

private theorem nextTo_append {α : Type} {f : α → Option α} {A B : List α} {z : Option α} :
    NextTo f (A ++ B) z ↔ NextTo f A (B.head?.or z) ∧ NextTo f B z := by
  induction A with
  | nil => simp [NextTo]
  | cons x A ih =>
    rw [List.cons_append, NextTo, NextTo, ih, List.head?_append, Option.or_assoc, and_assoc]

private theorem nextTo_map_cons (lo hi n d : ℕ) (S : List (List ℕ)) (hS : ∀ l ∈ S, l.length = n)
    (h : NextTo (nineNext (if d = 9 then lo - 1 else lo) (if d = 9 then hi - 1 else hi)) S none) :
    NextTo (nineNext lo hi) (S.map (d :: ·)) (nineRaise lo hi n d) := by
  induction S with
  | nil => trivial
  | cons x r ih =>
    refine ⟨?_, ih (fun l hl => hS l (by simp [hl])) h.2⟩
    rw [nineNext, h.1, Option.or_none]
    rcases r with _ | ⟨y, r⟩
    · simp only [List.head?_nil, List.map_nil, Option.none_or, hS x (by simp)]
    · rfl

private def nineBlocks (n lo hi a k : ℕ) : List (List ℕ) :=
  (List.range' a k).flatMap (fun d => (nineStrs n lo hi).map (d :: ·)) ++
    (if hi = 0 then [] else (nineStrs n (lo - 1) (hi - 1)).map (9 :: ·))

private theorem nextTo_nineBlocks_zero {n lo hi : ℕ} (a : ℕ)
    (h9 : NextTo (nineNext (lo - 1) (hi - 1)) (nineStrs n (lo - 1) (hi - 1)) none) :
    NextTo (nineNext lo hi) (nineBlocks n lo hi a 0) none := by
  rw [nineBlocks, List.range'_zero, List.flatMap_nil, List.nil_append]
  split_ifs
  · trivial
  · exact nextTo_map_cons lo hi n 9 _ (fun _ => length_of_mem_nineStrs) h9

private theorem nextTo_nineBlocks {n lo hi : ℕ} (hn : lo ≤ n) (hh : lo ≤ hi)
    (h : NextTo (nineNext lo hi) (nineStrs n lo hi) none)
    (h9 : NextTo (nineNext (lo - 1) (hi - 1)) (nineStrs n (lo - 1) (hi - 1)) none) (k a : ℕ)
    (hak : a + k = 9) : NextTo (nineNext lo hi) (nineBlocks n lo hi a k) none := by
  induction k generalizing a with
  | zero => exact nextTo_nineBlocks_zero a h9
  | succ k ih =>
    have hsplit : nineBlocks n lo hi a (k + 1)
        = (nineStrs n lo hi).map (a :: ·) ++ nineBlocks n lo hi (a + 1) k := by
      rw [nineBlocks, nineBlocks, List.range'_succ, List.flatMap_cons, List.append_assoc]
    have hhd : (nineBlocks n lo hi (a + 1) k).head? = nineRaise lo hi n a := by
      rw [nineBlocks, nineRaise]
      cases k with
      | zero =>
        obtain rfl : a = 8 := by omega
        rw [List.range'_zero, List.flatMap_nil, List.nil_append]
        by_cases h0 : hi = 0
        · simp [h0]
        · rw [if_neg h0, List.head?_map, head?_nineStrs (by omega) (by omega), if_neg (lt_irrefl 8),
            if_pos ⟨rfl, Nat.pos_of_ne_zero h0⟩]; rfl
      | succ k =>
        rw [List.range'_succ, List.flatMap_cons, List.append_assoc, List.head?_append,
          List.head?_map, head?_nineStrs hn hh, if_pos (show a < 8 by omega)]; rfl
    rw [hsplit, nextTo_append, Option.or_none, hhd]
    refine ⟨nextTo_map_cons lo hi n a _ (fun _ => length_of_mem_nineStrs) ?_, ih (a + 1) (by omega)⟩
    rwa [if_neg (by omega), if_neg (by omega)]

theorem nineNext_getElem (n lo hi i : ℕ) (h : i < (nineStrs n lo hi).length) :
    nineNext lo hi ((nineStrs n lo hi)[i]) = (nineStrs n lo hi)[i + 1]? := by
  have hnt : ∀ n lo hi, NextTo (nineNext lo hi) (nineStrs n lo hi) none := fun n => by
    induction n with
    | zero => intro lo hi; rw [nineStrs]; split_ifs; exact ⟨rfl, trivial⟩; trivial
    | succ n ih =>
      intro lo hi
      by_cases h : lo ≤ n ∧ lo ≤ hi
      · rw [nineStrs, List.range_eq_range']; exact nextTo_nineBlocks h.1 h.2 (ih lo hi) (ih _ _) 9 0 rfl
      · rw [nineStrs, nineStrs_eq_nil (by omega),
          show (List.range 9).flatMap (fun d => ([] : List (List ℕ)).map (d :: ·)) = [] from
            List.flatMap_eq_nil_iff.2 fun _ _ => rfl]
        exact nextTo_nineBlocks_zero 0 (ih _ _)
  have hget : ∀ {A : List (List ℕ)} {z}, NextTo (nineNext lo hi) A z → ∀ j (hj : j < A.length),
      nineNext lo hi A[j] = A[j + 1]?.or z := fun {A} => by
    induction A with
    | nil => intro _ _ _ hj; simp at hj
    | cons x A ih =>
      rintro z ⟨h1, h2⟩ (_ | j) hj
      · rw [List.getElem_cons_zero, h1, List.getElem?_cons_succ, List.head?_eq_getElem?]
      · rw [List.getElem_cons_succ, List.getElem?_cons_succ]; exact ih h2 j (by simpa using hj)
  rw [hget (hnt n lo hi) i h, Option.or_none]

theorem nineStr_succ (n lo hi i : ℕ) :
    nineStr n lo hi (i + 1) = (nineNext lo hi (nineStr n lo hi i)).getD (nineStr n lo hi i) :=
  Function.iterate_succ_apply' _ _ _

theorem getElem_nineStrs {n lo hi i : ℕ} (h : i < (nineStrs n lo hi).length) :
    (nineStrs n lo hi)[i] = nineStr n lo hi i := by
  induction i with
  | zero =>
    obtain ⟨hlen, -, hlo, hhi⟩ := (mem_nineStrs _).1 (List.getElem_mem h)
    have := List.count_le_length (a := 9) (l := (nineStrs n lo hi)[0])
    refine Option.some.inj ?_
    rw [← List.getElem?_eq_getElem h, ← List.head?_eq_getElem?, head?_nineStrs (by omega) (by omega)]; rfl
  | succ i ih =>
    rw [nineStr_succ, ← ih (Nat.lt_of_succ_lt h), nineNext_getElem, List.getElem?_eq_getElem h]; rfl

theorem nineStr_mem {n lo hi i : ℕ} (h : i < (nineStrs n lo hi).length) :
    nineStr n lo hi i ∈ nineStrs n lo hi := getElem_nineStrs h ▸ List.getElem_mem h

theorem isSome_nineNext_nineStr {n lo hi i : ℕ} (h : i < (nineStrs n lo hi).length) :
    (nineNext lo hi (nineStr n lo hi i)).isSome = decide (i + 1 < (nineStrs n lo hi).length) := by
  rw [← getElem_nineStrs h, nineNext_getElem]
  by_cases h' : i + 1 < (nineStrs n lo hi).length <;> simp [h']

theorem length_nineStrs_pos {n lo hi : ℕ} (hn : lo ≤ n) (hh : lo ≤ hi) :
    0 < (nineStrs n lo hi).length :=
  List.length_pos_iff.mpr fun hnil => by simpa [hnil] using head?_nineStrs hn hh

end ThreeSumApsp.Spec
