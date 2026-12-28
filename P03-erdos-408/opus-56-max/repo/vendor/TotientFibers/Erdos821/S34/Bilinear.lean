module

public import OAI.NumberTheory.PrimeGaps.AdditiveSieve

public section

namespace Erdos821.S34.Proofs

/-- Rational approximation gives circular separation on every integer block
of diameter at most r/2. This is the spacing input to the additive large sieve. -/
theorem rational_frequency_separation (α β) (u d q : ℤ) (r)
    (hr : 1 ≤ r) (hu : Nat.Coprime u.natAbs r)
    (hα : α = (u : ℝ) / r + β) (hβ : |β| ≤ 1 / r ^ 2)
    (hd : d ≠ 0) (hspan : |(d : ℝ)| ≤ r / 2) :
    1 / (2 * r) ≤ |α * d - q| := by
  have hrpos : 0 < (r : ℝ) := by positivity
  have hdabs : d.natAbs < r := by
    have h : |(d : ℝ)| < (r : ℝ) := by linarith
    have hi : |d| < r := by exact_mod_cast h
    linarith
  have hnumabs : 1 ≤ |((u * d - q * r : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs (by
        intro hz
        have hdiv : (r : ℤ) ∣ u * d := ⟨q, by nlinarith⟩
        have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hd) (hu.symm.dvd_of_dvd_mul_left (by simpa only [Int.natAbs_mul, Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hdiv))
        omega)
  have hbase : 1 / (r : ℝ) ≤ |(u : ℝ) / r * d - q| := by
    have heq : (u : ℝ) / r * d - q = ((u * d - q * (r : ℤ) : ℤ) : ℝ) / r := by
      push_cast
      field_simp
    rw [heq, abs_div, abs_of_pos hrpos]
    gcongr
  have herror : |β * d| ≤ 1 / (2 * r) := by
    calc
      _ = _ := abs_mul _ _
      _ ≤ _ :=
        mul_le_mul hβ hspan (abs_nonneg _) (by positivity)
      _ = _ := by field_simp
  have heq : u / r * d - q = α * d - q - β * d := by grind
  rw [heq] at hbase
  have htri : |α * d - q - β * d| ≤ |α * d - q| + |β * d| := by
    grind
  have hhalf : 1 / r = 2 * (1 / (2 * (r : ℝ))) := by field_simp
  linarith [ne_of_gt hrpos]
