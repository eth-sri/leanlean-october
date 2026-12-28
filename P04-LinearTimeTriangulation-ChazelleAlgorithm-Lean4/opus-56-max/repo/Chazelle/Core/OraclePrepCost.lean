module

public import Chazelle.Auto
public import Chazelle.Core.OraclePrepBook

/-!
# Lemma 3.6 (WP-H), preprocessing part 34: the cost bounds of the preprocessing

With `K` chords, every quantity of the preprocessing is at most `64 (K + 1)` and every cost at
most a constant times `Fb K = (K + 1) (⌈log₂ 64 (K + 1)⌉ + 1)`; with `K ≤ 60 (2 m + 7)` (Lemma 2.3)
and `m ≥ 1`, `Fb K ≤ 40 (K (⌈log₂ m⌉ + 1) + 1)` (`Fb_le`).
-/

namespace Chazelle.Core.OracleR

@[expose] public section

variable {n K κ μ E x a m : ℕ}

theorem clog_mul_le (a b : ℕ) : Nat.clog 2 (a * b) ≤ Nat.clog 2 a + Nat.clog 2 b := by
  rwd [Nat.clog_le_iff_le_pow, pow_add]
  exact Nat.mul_le_mul (auto Nat.le_pow_clog _ a) (auto Nat.le_pow_clog _ b)

/-- The unit of the costs. -/
def Fb (K : ℕ) : ℕ := (K + 1) * (Nat.clog 2 (64 * (K + 1)) + 1)

attribute [grind =] Fb

section
variable (h : n ≤ 64 * (K + 1))
include h

theorem nclog_le : n * (Nat.clog 2 n + 1) ≤ 64 * Fb K := by
  unfold Fb
  have := Nat.clog_mono_right 2 h
  calc n * (Nat.clog 2 n + 1) ≤ (64 * (K + 1)) * (Nat.clog 2 (64 * (K + 1)) + 1) :=
        auto Nat.mul_le_mul
    _ = 64 * ((K + 1) * (Nat.clog 2 (64 * (K + 1)) + 1)) := by ring

theorem sortCost_le :
    SortR.sortCost κ n ≤ (κ + 30) * (64 * Fb K + 1) := by
  unfold SortR.sortCost
  have := nclog_le h
  exact auto Nat.mul_le_mul_left

end

theorem clCost_le (h : μ + E ≤ 64 * (K + 1)) :
    clCost μ E ≤ Cluster.clusterK * (64 * Fb K + 1) := by
  unfold clCost
  have := nclog_le h
  exact auto Nat.mul_le_mul_left

theorem clog_le_Fb (h : x ≤ 64 * (K + 1)) : Nat.clog 2 x ≤ Fb K := by
  unfold Fb
  have := Nat.clog_mono_right 2 h
  grind

theorem mul_clog_le_Fb (ha : a ≤ 5 * (K + 1)) (h : x ≤ 64 * (K + 1)) :
    a * (Nat.clog 2 x + 1) ≤ 5 * Fb K := by
  unfold Fb
  have := Nat.clog_mono_right 2 h
  calc a * (Nat.clog 2 x + 1) ≤ (5 * (K + 1)) * (Nat.clog 2 (64 * (K + 1)) + 1) :=
        auto Nat.mul_le_mul
    _ = 5 * ((K + 1) * (Nat.clog 2 (64 * (K + 1)) + 1)) := by ring

theorem one_le_Fb (K : ℕ) : 1 ≤ Fb K := by
  grind

theorem K_le_Fb (K : ℕ) : K + 1 ≤ Fb K := by
  grind

/-- **The unit against the budget of the specification.** -/
theorem Fb_le (hm : 1 ≤ m) (hK : K ≤ 60 * (2 * m + 7)) :
    Fb K ≤ 40 * (K * (Nat.clog 2 m + 1) + 1) := by
  unfold Fb
  rcases Nat.eq_zero_or_pos K with rfl | hK0
  · have : Nat.clog 2 64 = 6 := by
      rwd [show 64 = 2 ^ 6 by norm_num, Nat.clog_pow]
    grind
  · have h1 : 64 * (K + 1) ≤ 131072 * m := by omega
    have h2 : Nat.clog 2 (64 * (K + 1)) ≤ 17 + Nat.clog 2 m := by
      have := Nat.clog_mono_right 2 h1
      have h3 := clog_mul_le 131072 m
      have h4 : Nat.clog 2 131072 = 17 := by
        rwd [show 131072 = 2 ^ 17 by norm_num, Nat.clog_pow]
      omega
    calc (K + 1) * (Nat.clog 2 (64 * (K + 1)) + 1) ≤ (2 * K) * (18 + Nat.clog 2 m) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ ≤ 40 * (K * (Nat.clog 2 m + 1) + 1) := by nlinarith
