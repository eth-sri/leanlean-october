module

public import PaperStatements
public import ThreeSumApsp.Util.Basic
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List
public import Mathlib.Data.Nat.Size
public import Mathlib.Data.Nat.SuccPred
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Light

open ThreeSumApsp.WordRam

def polyBound (s k : ℕ) (params : List ℕ) : ℕ := 2 ^ s * ((params.map (· + 1)).prod) ^ k

private theorem prod_succ_le : ∀ params : List ℕ,
    (params.map (· + 1)).prod ≤ 2 ^ ((params.map Nat.log2).sum + params.length)
  | [] => by simp
  | p :: ps => by
    simp only [List.map_cons, List.prod_cons, List.sum_cons, List.length_cons]
    exact (Nat.mul_le_mul Nat.lt_log2_self (prod_succ_le ps)).trans_eq
      (by rw [← pow_add]; congr 1; omega)

theorem polyBound_le {b W s k r : ℕ} {params : List ℕ} (h : Admissible b params W)
    (hr : params.length ≤ r) (hb : s + k * r + k ≤ b) : polyBound s k params ≤ 2 ^ W := by
  set S := (params.map Nat.log2).sum
  have hexp : s + (S + params.length) * k ≤ W :=
    calc s + (S + params.length) * k ≤ s + (S + r) * k := by gcongr
      _ ≤ (s + k * r + k) * (S + 1) := Nat.le.intro (k := s * S + k * r * S + k) (by ring)
      _ ≤ b * (S + 1) := Nat.mul_le_mul_right _ hb
      _ ≤ W := h
  calc polyBound s k params ≤ 2 ^ s * (2 ^ (S + params.length)) ^ k :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (prod_succ_le params) k)
    _ = 2 ^ (s + (S + params.length) * k) := by rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hexp

theorem one_le_polyBound (s k : ℕ) (params : List ℕ) : 1 ≤ polyBound s k params :=
  have : 0 < (params.map (· + 1)).prod := List.prod_pos (by simp)
  Nat.mul_pos (by positivity) (by positivity)

theorem polyBound_mul (s s' k : ℕ) (params : List ℕ) :
    2 ^ s' * polyBound s k params = polyBound (s' + s) k params := by
  simp only [polyBound, pow_add, mul_assoc]

end Light
