module

public import Erdos408.TwoSided.Endpoint.Low.Model

/-!
# Inputs to the low-frequency bound

The remaining pieces of Lemma E2 (`blueprint/two_sided_correlation.md` §6.2).

* Step 1 (`LowFreq.twistedPoly_eq`): the endpoint polynomial is
  `Y⁻¹ (∑_Q B(init Q) P_{l_Q} - C_B P_1)`, with the progression sums
  `P_m = ∑_{w ≤ 2Y, m ∣ w} ψ₁(w/Y) w^{iτ} e(hw/k) H_m(w)` and `τ = σ + t`.
* Step 5 (`LowFreq.norm_combine_le`): the main terms `Θ/l_Q` cancel against `C_B Θ`, since
  `C_B = ∑_Q B(init Q)/l_Q` over the same tuples.
* `ψ₁(1) = 0` for a continuous piece supported in `[1, 2]`.
* The growth facts of O2: `3L^{0.47} ≤ (c/2) L/T²⁰`, `K L^C e^{2L^{0.47}} ≤ exp((c/2) L/T²⁰)`
  and `L ≤ x^{1 - c/T²⁰}`.
-/

@[expose] public section

namespace Erdos408.TwoSided.LowFreq

open Filter Finset

/-! ### Step 1: the progression sums -/

/-- The smooth weight `ψ₁(w/Y) w^{iτ}`. -/
noncomputable def lowWeight (ψ₁ : ℝ → ℂ) (Y τ : ℝ) (w : ℕ)  :=
  ψ₁ (w / Y) * w ^ (τ * Complex.I)

/-- The marks `H_m(n) = 𝒲(n) W_S^b(n)` with `S = unsharedSlots C`. -/
noncomputable def marks (x q q₀) {r } (a : Fin r → ℝ) {ι } [Fintype ι]
    [DecidableEq ι] (P) {J } (C)
    (b : (ι → Fin (J + 1) → ℕ) → ℂ) (n)  :=
  markedWeight Finset.univ q (fun i => band x (a i)) n *
    markedListWeight P q₀ (unsharedSlots C) b n

/-- The progression sum `P_m = ∑_{w ≤ 2Y, m ∣ w} ψ₁(w/Y) w^{iτ} e(hw/k) H(w)`. -/
noncomputable def progSum (ψ₁) (Y τ) (h : ℤ) (k) (H : ℕ → ℂ) (m)  :=
  ∑ w ∈ (Icc 1 ⌊2 * Y⌋₊).filter (m ∣ ·), lowWeight ψ₁ Y τ w * addTwist h k w * H w

/-- **Step 1.** The endpoint polynomial in terms of the progression sums. -/
theorem twistedPoly_eq (x q q₀ : ℝ) {r d : ℕ} (a : Fin r → ℝ) (u v : Fin (d + 1) → ℝ)
    (Bc : (Fin d → ℕ) → ℝ) {ι } [Fintype ι] [DecidableEq ι] (P : ι → Finset ℕ)
    {J : ℕ} (C : ι → Finset (Fin J)) (b : (ι → Fin (J + 1) → ℕ) → ℂ) {ψ₁ }
    (hψs : ∀ y, ψ₁ y ≠ 0 → 1 ≤ y) {Y : ℝ} (hY : 1 ≤ Y) (σ) (h : ℤ) (k) (t) :
    twistedPoly Y (endpointCoeff x q q₀ a u v Bc P C b ψ₁ Y σ) h k t =
      (Y : ℂ)⁻¹ * (∑ Q ∈ slotTuples x u v, (Bc (Fin.init Q) : ℂ) *
          progSum ψ₁ Y (σ + t) h k (marks x q q₀ a P C b) (∏ i, Q i) -
        (slotMean x u v Bc : ℂ) * progSum ψ₁ Y (σ + t) h k (marks x q q₀ a P C b) 1) := by
  unfold twistedPoly
  congr 1
  set Nw := ⌊2 * Y⌋₊
  set Φ : ℕ → ℂ := fun w => lowWeight ψ₁ Y (σ + t) w * addTwist h k w * marks x q q₀ a P C b w
  -- extend the sum to `[1, 2Y]`: `ψ₁(w/Y) = 0` for `w < Y`
  have hY0 : 0 < Y := by linarith
  rw [show ∑ w ∈ Icc ⌈Y⌉₊ Nw, endpointCoeff x q q₀ a u v Bc P C b ψ₁ Y σ w * Complex.exp (2 * Real.pi * Complex.I * (h * w / k : ℝ)) * w ^ (t * Complex.I) = ∑ w ∈ Icc 1 Nw, endpointCoeff x q q₀ a u v Bc P C b ψ₁ Y σ w * Complex.exp (2 * Real.pi * Complex.I * (h * w / k : ℝ)) * (w : ℂ) ^ (t * Complex.I) by
      refine sum_subset (Icc_subset_Icc_left (Nat.one_le_iff_ne_zero.2
        (Nat.ceil_pos.2 hY0).ne')) fun w hw hw' => ?_
      have hwY : w < Y := by
        have : w < ⌈Y⌉₊ := by
          grind
        exact Nat.lt_ceil.1 this
      simp [endpointCoeff, show ψ₁ (w / Y) = 0 by
          by_contra h'
          have := hψs _ h'
          rw [le_div_iff₀ hY0, one_mul] at this
          linarith], sum_congr rfl (show ∀ w ∈ Icc 1 Nw, endpointCoeff x q q₀ a u v Bc P C b ψ₁ Y σ w * Complex.exp (2 * Real.pi * Complex.I * (h * w / k : ℝ)) * w ^ (t * Complex.I) = Φ w * (slotCount x u v Bc w - slotMean x u v Bc) by
      intro w hw
      simp only [Φ, endpointCoeff, centeredCore, lowWeight, addTwist, marks]
      rw [show (σ + t : ℝ) * Complex.I = σ * Complex.I + t * Complex.I by
        push_cast; ring, Complex.cpow_add _ _ (by
            have := (mem_Icc.1 hw).1
            exact_mod_cast by omega)]
      push_cast
      ring)]
  simp only [mul_sub, sum_sub_distrib]
  congr 1
  · -- the tuple term
    simp only [show ∀ w, slotCount x u v Bc w = ∑ Q ∈ slotTuples x u v, if ∏ i, Q i ∣ w then (Bc _ : ℂ) else 0 by
        intro w
        rw [slotCount, ← sum_filter]
        push_cast
        rfl, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun Q _ => ?_
    rw [progSum, mul_sum, sum_filter]
    grind
  · rw [progSum, filter_true_of_mem fun w _ => one_dvd w, mul_sum]
    grind

/-! ### Step 5: the cancellation -/

/-- **Step 5.** If `|P_{l_Q} - Θ/l_Q| ≤ αY/l_Q + β` for every slot tuple and
`|P_1 - Θ| ≤ αY + β`, then, since `C_B = ∑_Q B(init Q)/l_Q`,
`|∑_Q B(init Q) P_{l_Q} - C_B P_1| ≤ 2αY ∑_Q 1/l_Q + β (#Q + ∑_Q 1/l_Q)`. -/
theorem norm_combine_le {d } {Ts : Finset (Fin (d + 1) → ℕ)} {Bc : (Fin d → ℕ) → ℝ}
    (hBc : ∀ Q, |Bc Q| ≤ 1) (hl : ∀ Q ∈ Ts, 0 < ∏ i, Q i) {Pm : ℕ → ℂ} {Θ }
    {α β Y }
    (hΔ : ∀ Q ∈ Ts, ‖Pm (∏ i, Q i) - Θ / ((∏ i, Q i : ℕ) : ℂ)‖ ≤
      α * Y / ∏ i, Q i + β)
    (hΔ₁ : ‖Pm 1 - Θ‖ ≤ α * Y + β) :
    ‖∑ Q ∈ Ts, Bc (Fin.init Q) * Pm (∏ i, Q i) -
        (∑ Q ∈ Ts, Bc (Fin.init Q) / ∏ i, (Q i : ℝ)) * Pm 1‖ ≤
      2 * α * Y * ∑ Q ∈ Ts, 1 / ∏ i, (Q i : ℝ) +
        β * (#Ts + ∑ Q ∈ Ts, 1 / ∏ i, (Q i : ℝ)) := by
  set Sinv := ∑ Q ∈ Ts, 1 / ∏ i, (Q i : ℝ)
  set CB := ∑ Q ∈ Ts, Bc (Fin.init Q) / ∏ i, (Q i : ℝ)
  have hcast : ∀ Q : Fin (d + 1) → ℕ, ∏ i, Q i = ∏ i, (Q i : ℝ) := by simp
  have hCB : |CB| ≤ Sinv := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun Q hQ => ?_)
    have hpos : 0 < ∏ i, (Q i : ℝ) := by rw [← hcast]; exact_mod_cast hl Q hQ
    rw [abs_div, abs_of_pos hpos]
    exact div_le_div_of_nonneg_right (hBc _) hpos.le
  -- the main terms cancel
  rw [show ∑ Q ∈ Ts, Bc (Fin.init Q) * Pm (∏ i, Q i) - CB * Pm 1 = ∑ Q ∈ Ts, Bc (Fin.init Q) * (Pm (∏ i, Q i) - Θ / ∏ i, Q i) - CB * (Pm 1 - Θ) by
      have : CB * Θ = ∑ Q ∈ Ts, Bc (Fin.init Q) * (Θ / ∏ i, Q i) := by
        simp only [CB, Complex.ofReal_sum, sum_mul]
        refine sum_congr rfl fun Q _ => ?_
        push_cast
        ring
      simp only [mul_sub, sum_sub_distrib]
      grind]
  refine (norm_sub_le _ _).trans ?_
  have h₁ : ‖∑ Q ∈ Ts, Bc (Fin.init Q) * (Pm (∏ i, Q i) - Θ / ∏ i, Q i)‖ ≤
      α * Y * Sinv + β * #Ts := by
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ Q ∈ Ts, (α * Y * (1 / ∏ i, (Q i : ℝ)) + β) := by
          refine sum_le_sum fun Q hQ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hb := hΔ Q hQ
          rw [hcast] at hb
          calc _
              ≤ 1 * (α * Y / ∏ i, (Q i : ℝ) + β) :=
                mul_le_mul (hBc _) hb (norm_nonneg _) zero_le_one
            _ = _ := by ring
      _ = α * Y * Sinv + β * #Ts := by
          rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_comm β]
  have h₂ : ‖CB * (Pm 1 - Θ)‖ ≤ Sinv * (α * Y + β) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    gcongr
  linarith

/-! ### The cutoff piece -/

/-- A continuous piece supported in `[1, 2]` vanishes at `1`, so `ψ₁(y) ≠ 0` forces
`y > 1`. -/
theorem one_lt_of_ne_zero {ψ₁ : ℝ → ℂ} (hc : Continuous ψ₁)
    (hs : ∀ y, ψ₁ y ≠ 0 → 1 ≤ y ∧ y ≤ 2) {y : ℝ} (hy : ψ₁ y ≠ 0) : 1 < y := by
  have hcl := (IsClosed.closure_subset_iff (isClosed_eq hc continuous_const)).2 (show Set.Iio (1 : ℝ) ⊆ {y | ψ₁ y = 0} by grind)
  rw [closure_Iio] at hcl
  have h1 : ψ₁ 1 = 0 := hcl (Set.mem_Iic.2 le_rfl)
  grind

/-! ### Growth facts (O2) -/

/-- `K L^a ≤ L^b` eventually, for `a < b`. -/
theorem eventually_mul_log_rpow_le (K) {a b : ℝ} (hab : a < b) :
    ∀ᶠ x : ℝ in atTop, K * Real.log x ^ a ≤ Real.log x ^ b := by
  filter_upwards [((tendsto_rpow_atTop (sub_pos.2 hab)).comp
      Real.tendsto_log_atTop).eventually_ge_atTop K,
    Real.tendsto_log_atTop.eventually_gt_atTop 0] with x hK hL
  simp only [Function.comp_apply] at hK
  have : Real.log x ^ b = Real.log x ^ (b - a) * Real.log x ^ a := by
    rw [← Real.rpow_add hL]
    ring_nf
  rw [this]
  gcongr

/-- `L^A < exp(L^g)` eventually, for `g > 0`. -/
theorem eventually_rpow_lt_exp_rpow (A : ℝ) {g : ℝ} (hg : 0 < g) :
    ∀ᶠ x : ℝ in atTop, Real.log x ^ A < Real.exp (Real.log x ^ g) := by
  filter_upwards [((tendsto_exp_div_rpow_atTop (A / g)).comp
        ((tendsto_rpow_atTop hg).comp Real.tendsto_log_atTop)).eventually_gt_atTop 1, Real.tendsto_log_atTop.eventually_ge_atTop 1]
    with x hx hL
  have hx' : 1 < Real.exp (Real.log x ^ g) / (Real.log x ^ g) ^ (A / g) := hx
  rw [← Real.rpow_mul (by linarith), mul_div_cancel₀ _ hg.ne'] at hx'
  rwa [one_lt_div (by positivity)] at hx'

variable {c : ℝ} (hc : 0 < c)
include hc

/-- `3 L^{0.47} ≤ (c/2) L / T²⁰` eventually. -/
theorem eventually_three_rpow_le :
    ∀ᶠ x : ℝ in atTop,
      3 * Real.log x ^ (0.47 : ℝ) ≤ c / 2 * Real.log x / Real.log (Real.log x) ^ 20 := by
  filter_upwards [Sieve.eventually_mul_rpow_le_log_rpow 1 20 (show 0 < 1 / 2 by norm_num),
    eventually_mul_log_rpow_le _ (show 0.47 < 1 / 2 by norm_num),
    Sieve.tendsto_logLog.eventually_ge_atTop 1, Real.tendsto_log_atTop.eventually_gt_atTop 0]
    with x hT20 h47 hT1 hL
  simp only [logLog, one_mul] at hT20 hT1
  set L := Real.log x
  set T := Real.log L
  have hhalf : L / L ^ (1 / 2 : ℝ) = L ^ (1 / 2 : ℝ) := by
    rw [div_eq_iff (by positivity), ← Real.rpow_add hL]
    norm_num
  calc _ = c / 2 * (6 / c * L ^ (0.47 : ℝ)) := by field_simp; ring
    _ ≤ c / 2 * L ^ (1 / 2 : ℝ) := by gcongr
    _ = c / 2 * L / L ^ (1 / 2 : ℝ) := by grind
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) (by
        rw [← Real.rpow_natCast]
        exact_mod_cast hT20)

/-- `K L^C e^{2 L^{0.47}} ≤ exp((c/2) L / T²⁰)` eventually: the slot margin `x^{-ε/2}`
absorbs the model mass, the moduli and the twists. -/
theorem eventually_mul_exp_le (K C : ℝ) :
    ∀ᶠ x : ℝ in atTop, K * Real.log x ^ C * Real.exp (2 * Real.log x ^ (0.47 : ℝ)) ≤
      Real.exp (c / 2 * Real.log x / Real.log (Real.log x) ^ 20) := by
  filter_upwards [eventually_three_rpow_le hc,
    Sieve.eventually_mul_rpow_le_log_rpow (Real.log (|K| + 1) + |C|) 1
      (show 0 < 0.47 by norm_num),
    Sieve.tendsto_logLog.eventually_ge_atTop 1, Real.tendsto_log_atTop.eventually_gt_atTop 0]
    with x h3 hK hT1 hL
  simp only [logLog, Real.rpow_one] at hK hT1
  set L := Real.log x
  set T := Real.log L
  have hK1 : 0 < |K| + 1 := by positivity
  calc _
      ≤ _ :=
        mul_le_mul_of_nonneg_right (by
            calc _ ≤ (|K| + 1) * L ^ C :=
                  mul_le_mul_of_nonneg_right (by grind) (by positivity)
              _ = Real.exp (Real.log (|K| + 1) + C * T) := by
                  rw [Real.exp_add, Real.exp_log hK1, Real.rpow_def_of_pos hL, mul_comm C]
              _ ≤ Real.exp (L ^ (0.47 : ℝ)) := by
                  refine Real.exp_le_exp.2 (le_trans ?_ hK)
                  have : C * T ≤ |C| * T := mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith)
                  have h0 : 0 ≤ Real.log (|K| + 1) := Real.log_nonneg (by simp)
                  nlinarith) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; ring_nf
    _ ≤ _ := Real.exp_le_exp.2 h3
