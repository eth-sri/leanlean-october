module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Erdos408.Extraction.Allocation.Failure.Main

/-!
# The budgets of E6–E8

For large `x`:

* the endpoint bound `|M₀| ((2 T^{20}/c + 1)^3 + T^3)` is at most `L^δ`;
* the number of terms of the signed expansion, at most
  `4^{2T} · 2^K 2^{K + C_N⁺ s}`, is at most `L^4`;
* the candidate-square multiples up to `κ x + 1`, at most
  `(κ x + 1) exp(-L^{0.28}) · 6 T`, number at most `x L^{-D}`.
-/

@[expose] public section

namespace Erdos408

section
open Filter Real

/-- The endpoint bound is eventually at most `L^δ`. -/
lemma eventually_endpoint_budget (a : ℝ) {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop,
      a * ((2 * logLog x ^ 20 / c + 1) ^ 3 + logLog x ^ 3) ≤ Real.log x ^ δ := by
  set β := (2 / c + 1) ^ 3 + 1
  filter_upwards [eventually_logLog_rpow_le 61 hδ, eventually_le_logLog (max 1 <| |a| * β)]
    with x hL hT
  set T := logLog x
  have hT1 := le_max_left _ _ |>.trans hT
  rw [show (61 : ℝ) = ((61 : ℕ) : ℝ) by norm_num, rpow_natCast] at hL
  have h20 : 1 ≤ T ^ 20 := one_le_pow₀ hT1
  have h1 : 2 * T ^ 20 / c + 1 ≤ (2 / c + 1) * T ^ 20 := by
    rw [add_mul, one_mul, mul_comm <| 2 / c, ← mul_div_assoc, mul_comm <| T ^ 20]
    linarith
  have h2 : (2 * T ^ 20 / c + 1) ^ 3 ≤ (2 / c + 1) ^ 3 * T ^ 60 := by
    calc (2 * T ^ 20 / c + 1) ^ 3 ≤ ((2 / c + 1) * T ^ 20) ^ 3 := by
          gcongr
      _ = (2 / c + 1) ^ 3 * T ^ 60 := by ring
  have h3 : T ^ 3 ≤ T ^ 60 := pow_le_pow_right₀ hT1 <| by norm_num
  have h4 : (2 * T ^ 20 / c + 1) ^ 3 + T ^ 3 ≤ β * T ^ 60 := by
    simp only [β]
    nlinarith
  calc _ ≤ |a| * (β * T ^ 60) :=
      le_trans (mul_le_mul_of_nonneg_right (le_abs_self a) <| by positivity) <| mul_le_mul_of_nonneg_left h4 <| abs_nonneg a
    _ ≤ T * T ^ 60 := le_of_eq_of_le (by ring) <| mul_le_mul_of_nonneg_right (le_max_right _ _ |>.trans hT) <| by positivity
    _ ≤ _ := le_of_eq_of_le (by ring) hL

/-- The number of terms of the signed expansion is eventually at most `L^4`. -/
lemma eventually_terms_budget (K : ℕ) (CN : ℝ) : ∀ᶠ x : ℝ in atTop,
    (4 : ℝ) ^ (2 * logLog x) * (2 ^ K * (2 : ℝ) ^ ((K : ℝ) + max CN 0 * logLogLog x)) ≤
      Real.log x ^ᵣ 4 := by
  have hl2 := log_two_lt_d9
  have hl20 : 0 < Real.log 2 := Real.log_pos <| by norm_num
  have hl4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  filter_upwards [eventually_le_logLog (4 * K * Real.log 2 * 2 + 1), eventually_le_log 1,
    eventually_mul_logLogLog_le (max CN 0 * Real.log 2) (show (0 : ℝ) < 1 / 2 by norm_num)]
    with x hT hL hs
  set T := logLog x
  have hL0 : 0 < Real.log x := by linarith
  have hLT : Real.log x = Real.exp T := exp_log hL0 |>.symm
  rw [hLT, ← exp_mul, rpow_def_of_pos (by norm_num : (0 : ℝ) < 4), ← rpow_natCast (2 : ℝ) K,
    rpow_def_of_pos two_pos, rpow_def_of_pos two_pos, ← exp_add, ← exp_add]
  refine exp_le_exp.2 ?_
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  rw [hl4]
  -- `2 log 4 · T + 2K log 2 + log 2 (K + C s) ≤ 4 T`
  have h1 : Real.log 2 * (2 * T) * 2 ≤ 3 * T := by
    have : 0 ≤ T := by linarith [show (0 : ℝ) ≤ 4 * K * Real.log 2 * 2 by positivity]
    nlinarith
  have h2 : 4 * K * Real.log 2 * 2 ≤ T := by linarith
  nlinarith

/-- The candidate-square multiples are eventually at most `x L^{-D}`. -/
lemma eventually_squares_budget (κ D : ℝ) : ∀ᶠ x : ℝ in atTop,
    (κ * x + 1) * Real.exp (-(Real.log x ^ᵣ (28 / 100))) * (6 * logLog x) ≤
      x * Real.log x ^ (-D) := by
  filter_upwards [eventually_exp_neg_rpow_le (show (0 : ℝ) < 28 / 100 by norm_num) (D + 1),
    eventually_logLog_rpow_le 1 (show (0 : ℝ) < 1 / 2 by norm_num),
    eventually_le_log ((6 * (|κ| + 1)) ^ 2), eventually_ge_atTop 1, eventually_le_logLog 0]
    with x he hT hL hx hT0
  have hL0 := lt_of_lt_of_le (by positivity) hL
  rw [rpow_one] at hT
  have hsq : 6 * (|κ| + 1) ≤ Real.log x ^ᵣ (1 / 2) := by
    rw [← sqrt_eq_rpow, le_sqrt (by positivity) hL0.le]
    exact hL
  have hhalf : Real.log x ^ᵣ (1 / 2) * Real.log x ^ᵣ (1 / 2) = Real.log x := by
    rw [← rpow_add hL0]
    norm_num
  have hDsplit : Real.log x ^ (-(D + 1)) * Real.log x = Real.log x ^ (-D) := by
    rw [← rpow_add_one hL0.ne']
    ring_nf
  have hκx : κ * x + 1 ≤ (|κ| + 1) * x := by
    nlinarith [le_abs_self κ]
  calc _
      ≤ (|κ| + 1) * x * Real.log x ^ (-(D + 1)) * (6 * Real.log x ^ᵣ (1 / 2)) := by
        gcongr
    _ = x * Real.log x ^ (-(D + 1)) * (6 * (|κ| + 1) * Real.log x ^ᵣ (1 / 2)) := by ring
    _ ≤ x * Real.log x ^ (-(D + 1)) * (Real.log x ^ᵣ (1 / 2) * Real.log x ^ᵣ (1 / 2)) := by
        gcongr
    _ = _ := by rw [hhalf, mul_assoc, hDsplit]

end

/-!
# The analytic inputs of E6 and E8

The two estimates that E6–E8 (`blueprint/rectangle_input.md` §4) use beyond
`TwoSidedCorrelation`, stated for the proxy coefficient `A_j(w + 1)` and the
core `G_j(w + 1)` on `w ≤ κ x`, uniformly in `2 ≤ j ≤ J_c`.

* `exists_failure_mass_le` (E6): with `c₁ = 1/4`, `c₂ = a/4` and
  `a = (1 - e⁻¹)/4500`, the proxy mass of the outcomes with fewer than `c₂ T`
  successes in either family is at most `20 κ (x/L) L^{-a/2}`; see
  `Erdos408.Extraction.Allocation.Failure.Main`. In the proof, `A_j ≤ G_j`
  since the allocation factor lies in `[0, 1]`; Chernoff bounds the failure
  probability by
  `e^{c₂ T} ∏_g (1 - θ s_g)`; the depth-two bound `ω 2^{1-ω} ≥ ω - C(ω, 2)`
  expands the `u`-side of each coin into residue conditions on at most two
  primes per group; one free core factor carries the residue law, by Bonferroni
  at depth `⌈6 T⌉` over the primes up to `Y` and partial summation;
  the `v`-side model factors exactly over the groups through the candidate part
  `v_P`, whose Euler product cancels the normalization `κ_j^j` of the proxy;
  and the `j - 1` other factors cost `exp(O(s²)) = L^{o(1)}`.
* `exists_sum_proxyCore_sq_le` (E8, the core moment bound at `r = 2`): the
  core has mean square at most `x L^{15}`; see
  `Erdos408.Extraction.Allocation.CoreMoment`.
-/

open Filter

variable (c Ch Cj κ : ℝ) (hc : 0 < c) (hκ : 1 < κ)
include hc hκ

/-- E6: few successes have small proxy mass. -/
theorem exists_failure_mass_le :
    ∃ c₁ c₂ c₃ C : ℝ, 0 < c₁ ∧ c₁ ≤ 1 / 4 ∧ 0 < c₂ ∧ 0 < c₃ ∧ ∀ᶠ x : ℝ in atTop,
      ∀ j : ℕ, 2 ≤ j → j ≤ compositeCutoff Cj x →
        ∑ w ∈ Finset.Icc 1 ⌊κ * x⌋₊ with x / κ ≤ ((w : ℕ) : ℝ),
            proxyCoeff x (presieveExponent c Ch x) j (w + 1) * failureProb c₁ c₂ x w ≤
          C * (x / Real.log x) * Real.log x ^ (-c₃) := by
  refine ⟨1 / 4, failureDecay / 4, failureDecay / 2, 20 * κ, by norm_num, le_rfl,
    by have := failureDecay_pos; positivity, by have := failureDecay_pos; positivity, ?_⟩
  filter_upwards [eventually_freeFactorSum_le hc Ch Cj κ hκ, eventually_candidateGroups,
    eventually_presieveExponent hc Ch, eventually_gt_atTop 1, eventually_le_log 1,
    eventually_le_logLog 1] with x hfree hgroups hγ hx hlog hT j hj hjJ
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have hred := sum_proxyCoeff_mul_failureProb_le (c₁ := 1 / 4) (c₂ := failureDecay / 4)
    (κ := κ) (by norm_num) (by norm_num) (Real.one_le_rpow hx.le hγ.1.le) (fun g hg => hgroups.1 g hg |>.1) j'
  refine hred.trans ?_
  have h1 := hfree j' hjJ (smallGroups x) <| by simp
  have h2 := hfree j' hjJ (bigGroups x) <| by simp
  exact final_le failureDecay_pos failureDecay_le_one (by linarith)
    (exp_logLog <| by linarith) (Nat.cast_nonneg _) (by
      push_cast
      have := Nat.floor_le <| show 0 ≤ κ * x by positivity
      nlinarith) h1 h2

/-- E8: the core has a fixed-log-power mean square. -/
theorem exists_sum_proxyCore_sq_le :
    ∃ C₅ : ℝ, ∀ᶠ x : ℝ in atTop, ∀ j : ℕ, 2 ≤ j → j ≤ compositeCutoff Cj x →
      ∑ w ∈ Finset.Icc 1 ⌊κ * x⌋₊, proxyCore x (presieveExponent c Ch x) j (w + 1) ^ 2 ≤
        x * Real.log x ^ C₅ :=
  ⟨15, eventually_sum_proxyCore_sq_le hc Ch Cj κ hκ⟩

end Erdos408
