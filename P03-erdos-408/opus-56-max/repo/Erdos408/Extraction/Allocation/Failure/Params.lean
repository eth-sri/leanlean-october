module

public import Erdos408.Extraction.Allocation.Failure.Bound

/-!
# The parameters of E6 at large `x`

Bounds for the quantities of the free-factor bound in terms of `L = log x`,
`T = log L` and `s = log T`:

* `∑_{p ≤ Y} 1/p ≤ log log Y + C` (Mertens), so the omitted Bonferroni
  envelope at depth `R + 1 ≥ 6 T` is `ε ≤ e^{8 (T + C)} / 8^{R+1}`;
* the roundings: `#{u ⊆ 𝒫 : |u| ≤ R + 1} ≤ (Y + 1)^{R+1}` and
  `#{K ⊆ g : |K| ≤ 2} ≤ (|g| + 1)²`;
* `1/γ ≤ C_γ T^{21}` with `C_γ = 4 (8 |C_h| + 11) / c`, and `D_j γ L ≥ 1`.
-/

public section

namespace Erdos408

open Finset Filter

noncomputable section

/-- `#{u ⊆ S : |u| ≤ m} ≤ (Y + 1)^m` for the primes up to `Y`. -/
lemma card_filter_powerset_primesIcc_le {Y } (hY : 0 ≤ Y) (m) :
    ((primesIcc 2 Y).powerset.filter (·.card ≤ m)).card ≤ (Y + 1) ^ m := by
  have := card_filter_powerset_card_le (primesIcc 2 Y) m
  calc (((primesIcc 2 Y).powerset.filter (·.card ≤ m)).card : ℝ)
      ≤ (((primesIcc 2 Y).card + 1) ^ m : ℕ) := by exact_mod_cast this
    _ ≤ (Y + 1) ^ m := by
        push_cast
        gcongr
        exact (Nat.cast_le.2 (by
                refine (card_filter_le _ _).trans ?_
                simp)).trans (Nat.floor_le hY)

/-- `4 h + 3 ≤ (8 |C_h| + 11) T`. -/
lemma sieveDepth_le {Ch x } (hT : 1 ≤ logLog x) :
    4 * sieveDepth Ch x + 3 ≤ (8 * |Ch| + 11) * logLog x := by
  have hs : logLogLog x ≤ logLog x := by
    have := Real.log_le_sub_one_of_pos (by linarith)
    rw [logLogLog]
    linarith
  have hs0 : 0 ≤ logLogLog x := by rw [logLogLog]; exact Real.log_nonneg hT
  have hh : sieveDepth Ch x ≤ 2 * (|Ch| * logLog x + 1) := by
    rw [sieveDepth]
    push_cast
    have h1 : ⌈Ch * logLogLog x⌉₊ ≤ |Ch| * logLogLog x + 1 := by
      refine (Nat.cast_le.2 (Nat.ceil_mono (mul_le_mul_of_nonneg_right (le_abs_self _) hs0))).trans ?_
      exact (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : |Ch| * logLogLog x ≤ |Ch| * logLog x := by gcongr
    linarith
  nlinarith
