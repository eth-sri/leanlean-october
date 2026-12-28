module

public import Erdos408.Extraction.Allocation.Expansion
public import Erdos408.Extraction.Allocation.Groups

/-!
# Pointwise bounds for the weights and the endpoint

* The single-group weights: `n q^{n-1} ≤ 1/(1 - q)`, and `n 2^{1-n} ≤ 1`. So
  with reciprocal masses at least `1/2`, the success coins lie in
  `[0, 4 c₁]`, and `c_w` times a band weight lies in `[0, 1]`
  (as `c_w ≤ (1 - q)²/3`). Hence `0 ≤ P ≤ 1`.
* The slot statistic: on `n ≤ κ x`, a tuple dividing `n` uses primes of
  `n` above `x^ε`, of which there are at most `2/ε`; and
  `C_𝔟 ≤ (∑_{x^ε < p ≤ x} 1/p)^{d+1} ≤ (T + 1)^3` by Mertens. So
  `|f_𝔟 - C_𝔟| ≤ (2 T^{20}/c + 1)^3 + (T + 1)^3` with `ε = c T^{-20}`.
-/

public section

namespace Erdos408

open Finset Filter Real

noncomputable section

/-! ### Single-group weights -/

/-- `n q^{n - 1} ≤ 1/(1 - q)` for `0 < q < 1`. -/
lemma natCast_mul_zpow_le {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) (n : ℕ) :
    (n : ℝ) * q ^ ((n : ℤ) - 1) ≤ 1 / (1 - q) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, zero_mul]
    positivity
  rw [show q ^ ((n : ℤ) - 1) = q ^ (n - 1) by rw [show (n : ℤ) - 1 = (n - 1 : ℕ) by omega, zpow_natCast]]
  calc _ = ∑ _k ∈ range n, q ^ (n - 1) := by simp
    _ ≤ ∑ k ∈ range n, q ^ k := sum_le_sum fun k hk =>
        pow_le_pow_of_le_one hq.le hq₁.le (by grind)
    _ = (1 - q ^ n) / (1 - q) := by
        rw [geom_sum_eq hq₁.ne, ← neg_div_neg_eq]
        ring_nf
    _ ≤ _ :=
        div_le_div_of_nonneg_right (by linarith [pow_pos hq n]) (by linarith)

/-- `n 2^{1 - n} ≤ 1`. -/
lemma natCast_mul_half_zpow_le (n : ℕ) : (n : ℝ) * (1 / 2 : ℝ) ^ ((n : ℤ) - 1) ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rw [show (1 / 2 : ℝ) ^ ((n : ℤ) - 1) = 1 / 2 ^ (n - 1) by rw [show n - 1 = ((n - 1 : ℕ) : ℤ) by omega, zpow_natCast, one_div_pow], mul_one_div, div_le_one (by positivity)]
  have : n ≤ 2 ^ (n - 1) := by
    have := Nat.lt_two_pow_self (n := n - 1)
    omega
  exact_mod_cast this

/-- The weight of one group is `q^{ω - 1} ω / V`. -/
lemma markedWeight_singleton {ι : Type*} (i : ι) (q) (G : ι → Finset ℕ) (n) :
    markedWeight {i} q G n =
      (primeCount (G i) n : ℝ) * q ^ ((primeCount (G i) n : ℤ) - 1) / harmonicMass (G i) := by
  simp only [markedWeight, sum_singleton, card_singleton, prod_singleton, Nat.cast_one]
  ring

/-- With reciprocal mass at least `1/2`, the weight of one group with `q₀ = 1/2`
lies in `[0, 2]`. -/
lemma markedWeight_half_mem {g } (hg : 1 / 2 ≤ harmonicMass g) (n) :
    0 ≤ markedWeight {g} (1 / 2) id n ∧ markedWeight {g} (1 / 2) id n ≤ 2 := by
  rw [markedWeight_singleton]
  simp only [id]
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ (by linarith)]
  have := natCast_mul_half_zpow_le (primeCount g n)
  linarith

/-- With masses at least `1/2` and `c₁ ≤ 1/4`, the coins lie in `[0, 1]`. -/
lemma successCoin_mem {c₁ } (hc₁ : 0 ≤ c₁) (hc₁' : c₁ ≤ 1 / 4) {g }
    (hg : 1 / 2 ≤ harmonicMass g) (w) :
    0 ≤ successCoin c₁ g w ∧ successCoin c₁ g w ≤ 1 := by
  obtain ⟨h₁, h₂⟩ := markedWeight_half_mem hg w
  obtain ⟨h₃, h₄⟩ := markedWeight_half_mem hg (w + 1)
  refine ⟨by unfold successCoin; positivity, ?_⟩
  unfold successCoin
  calc c₁ * markedWeight {g} (1 / 2) id w * markedWeight {g} (1 / 2) id (w + 1)
      ≤ 1 / 4 * 2 * 2 := by gcongr
    _ = 1 := by norm_num

/-! ### The slot statistic -/

/-- Membership in the slot tuples. -/
lemma mem_slotTuples {x : ℝ} (hx : 1 ≤ x) {k : ℕ} {u v : Fin k → ℝ} {Q : Fin k → ℕ}
    (hQ : Q ∈ slotTuples x u v) : ∀ i, (Q i).Prime ∧ x ^ u i < Q i ∧ (Q i : ℝ) ≤ x ^ v i := by
  intro i
  have h := (Fintype.mem_piFinset.1 (mem_filter.1 hQ).1) i
  simp only [mem_filter, mem_Iic] at h
  exact ⟨h.2.1, h.2.2, (Nat.le_floor_iff (rpow_nonneg (by linarith) _)).1 h.1⟩

end

/-- For large `x`, the primes in `(x^ε, x]` with `ε = c T^{-20}` have
reciprocal sum at most `T`. -/
lemma eventually_sum_primesIoc_le {c } (hc : 0 < c) : ∀ᶠ x : ℝ in atTop,
    ∑ p ∈ primesIoc (x ^ (c / logLog x ^ 20)) x, (1 : ℝ) / p ≤ logLog x := by
  obtain ⟨E, hE, hM⟩ := mertens_second
  filter_upwards [eventually_logLog_rpow_le 22 one_pos, eventually_le_logLog (max (1 / c) 1),
    eventually_le_logLog (4 * |Real.log c| + 4 * (E + 1) + c + 1),
    eventually_mul_logLogLog_le 20 (show (0 : ℝ) < 1 / 2 by norm_num), eventually_gt_atTop 1]
    with x hL hT hT' hs hx
  have hT1 : 1 ≤ logLog x := (le_max_right _ _).trans hT
  have hT0 : 0 < logLog x := by linarith
  have hx0 : 0 < x := by linarith
  have hLpos : 0 < Real.log x := Real.log_pos hx
  rw [rpow_one, show (22 : ℝ) = (22 : ℕ) by norm_num, rpow_natCast] at hL
  set T := logLog x
  set ε := c / T ^ 20
  have hT20 : 0 < T ^ 20 := by positivity
  have hε : 0 < ε := div_pos hc hT20
  -- `ε L ≥ T ≥ 1`
  have hεL : T ≤ ε * Real.log x := by
    have hcT : 1 / c ≤ T := by grind
    rw [div_le_iff₀ hc] at hcT
    rw [show ε * Real.log x = c * Real.log x / T ^ 20 by ring, le_div_iff₀ hT20]
    nlinarith
  have hεx : Real.log (x ^ ε) = ε * Real.log x := Real.log_rpow hx0 ε
  have h2 : 2 ≤ x ^ ε := by
    rw [← exp_log (rpow_pos_of_pos hx0 ε), hεx]
    have := add_one_le_exp (ε * Real.log x)
    linarith
  have hm := (abs_le.1 (hM _ _ h2 (by simpa using rpow_le_rpow_of_exponent_le hx.le (show ε ≤ 1 by
      rw [div_le_one hT20]
      have := le_self_pow₀ hT1 (show 20 ≠ 0 by norm_num)
      have := abs_nonneg (Real.log c)
      linarith)))).2
  rw [hεx, show Real.log x / (ε * Real.log x) = 1 / ε by field_simp] at hm
  -- `log (1/ε) = 20 s - log c` and `E / (ε L) ≤ E / T`
  have hlog : Real.log (1 / ε) = 20 * logLogLog x - Real.log c := by
    rw [one_div, Real.log_inv, Real.log_div hc.ne' hT20.ne', Real.log_pow, logLogLog]
    push_cast
    ring
  have hEL : E / (ε * Real.log x) ≤ (E + 1) / T :=
    div_le_div₀ (by linarith) (by linarith) hT0 hεL
  have hET : (E + 1) / T ≤ T / 4 := by
    rw [div_le_iff₀ hT0]
    have := abs_nonneg (Real.log c)
    nlinarith
  have hlc : -Real.log c ≤ T / 4 := by
    have h1 := neg_abs_le (Real.log c)
    grind
  grind
