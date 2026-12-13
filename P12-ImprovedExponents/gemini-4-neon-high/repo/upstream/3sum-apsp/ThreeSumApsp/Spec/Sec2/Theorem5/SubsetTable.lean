/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import ThreeSumApsp.Spec.Sec2.Theorem5.Subsets
public import Mathlib.Algebra.Order.Ring.Int

@[expose] public section

namespace ThreeSumApsp.Spec.Subsets

def bit (b : Bool) : ℤ := if b then 1 else 0

theorem bit_unrank_zero {L m q : ℕ} (hm : m ≤ L) (hq : q < L) :
    bit ((Spec.unrank L m 0).getD q false) = if q < m then 1 else 0 := by
  rw [Spec.unrank_zero hm]; grind [bit]

private theorem getD_shape (pre : List Bool) (x y u v : Bool) (a b q : ℕ) :
    (pre ++ x :: y :: (List.replicate a u ++ List.replicate b v)).getD q false =
      if q < pre.length then pre.getD q false
      else if q = pre.length then x
      else if q = pre.length + 1 then y
      else if q < pre.length + 2 + a then u
      else if q < pre.length + 2 + a + b then v else false := by grind

structure Scan where
  phase : ℤ
  ones : ℤ
  pos : ℤ

def Scan.Fits (S : Scan) (L : ℕ) : Prop := 0 ≤ S.pos ∧ 0 ≤ S.ones ∧ S.pos + 2 + S.ones ≤ L

def scanStep (x q : ℤ) (S : Scan) : Scan :=
  if S.phase < 1 then (if x < 1 then { S with phase := 1 } else { S with ones := S.ones + 1 })
  else if S.phase < 2 then (if x < 1 then S else { S with phase := 2, pos := q })
  else S

def scanAt (row : ℕ → ℤ) (L : ℕ) : ℕ → Scan
  | 0 => ⟨0, 0, 0⟩
  | j + 1 => scanStep (row (L - 1 - j)) ((L : ℤ) - 1 - (j : ℤ)) (scanAt row L j)

theorem scanAt_ones_le (row : ℕ → ℤ) (L j : ℕ) :
    0 ≤ (scanAt row L j).ones ∧ (scanAt row L j).ones ≤ j := by
  induction j with
  | zero => simp [scanAt]
  | succ j ih =>
    rw [scanAt]; unfold scanStep; split_ifs <;> (try dsimp only) <;> omega

private theorem scanAt_shape {pre : List Bool} {a b L : ℕ} {row : ℕ → ℤ}
    (hL : L = pre.length + 2 + a + b)
    (hrow : ∀ q < L, row q =
      bit ((pre ++ true :: false :: (List.replicate a false ++ List.replicate b true)).getD q false)) :
    scanAt row L L = ⟨2, b, pre.length⟩ := by
  have hsub : ∀ j ≤ b + a + 1, row (L - 1 - j) = if j < b then 1 else if j < b + a + 1 then 0 else 1 :=
    fun j hj => by rw [hrow _ (by omega), getD_shape]; grind [bit]
  have h0 : ∀ j ≤ b, scanAt row L j = ⟨0, j, 0⟩ := fun j => by
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj; rw [scanAt, ih (by omega), hsub j (by omega), if_pos (by omega)]; simp [scanStep]
  have h1 : ∀ i ≤ a, scanAt row L (b + 1 + i) = ⟨1, b, 0⟩ := fun i => by
    induction i with
    | zero =>
      intro _; rw [Nat.add_zero, scanAt, h0 b le_rfl, hsub b (by omega), if_neg (by omega), if_pos (by omega)]
      simp [scanStep]
    | succ i ih =>
      intro hi; rw [← Nat.add_assoc, scanAt, ih (by omega), hsub _ (by omega), if_neg (by omega), if_pos (by omega)]
      simp [scanStep]
  have h2 : ∀ i ≤ pre.length, scanAt row L (b + 1 + a + 1 + i) = ⟨2, b, pre.length⟩ := fun i => by
    induction i with
    | zero =>
      intro _; rw [Nat.add_zero, scanAt, h1 a le_rfl, hsub _ (by omega), if_neg (by omega), if_neg (by omega),
        show (L : ℤ) - 1 - ((b + 1 + a : ℕ) : ℤ) = pre.length by omega]; simp [scanStep]
    | succ i ih => intro hi; rw [← Nat.add_assoc, scanAt, ih (by omega)]; rfl
  rw [← h2 pre.length le_rfl]; congr 1; omega

def newCell (S : Scan) (old q : ℤ) : ℤ :=
  if q < S.pos then old else if q < S.pos + 1 then 0 else if q < S.pos + 2 + S.ones then 1 else 0

theorem bit_unrank_succ {L m s : ℕ} (hs : s + 1 < L.choose m) {row : ℕ → ℤ}
    (hrow : ∀ q < L, row q = bit ((Spec.unrank L m s).getD q false)) {q : ℕ} (hq : q < L) :
    bit ((Spec.unrank L m (s + 1)).getD q false) = newCell (scanAt row L L) (row q) q := by
  obtain ⟨pre, a, b, hL, hthis, hnext⟩ := Spec.unrank_succ_shape hs
  rw [hthis] at hrow
  rw [scanAt_shape hL hrow, hrow q hq, hnext, getD_shape, getD_shape, newCell]
  dsimp only; split_ifs <;> first | rfl | (exfalso; omega)

theorem scanAt_fits {L m s : ℕ} (hs : s + 1 < L.choose m) {row : ℕ → ℤ}
    (hrow : ∀ q < L, row q = bit ((Spec.unrank L m s).getD q false)) :
    (scanAt row L L).Fits L := by
  obtain ⟨pre, a, b, hL, hthis, -⟩ := Spec.unrank_succ_shape hs
  rw [hthis] at hrow; rw [scanAt_shape hL hrow, Scan.Fits]; dsimp only; omega

end ThreeSumApsp.Spec.Subsets
