module

public import Erdos408.Extraction.TypeII.Main

/-!
# Assembly of E4–E5

The counting input of E5 at one scale, and the bound `|Comp_j - Prox_j| ≤ C (x/L) L^{-1/20}`
from the facts that hold at every large `x`.
-/

@[expose] public section

namespace Erdos408.TypeII

section
open Finset

/-- The count `∑_{m ≤ w} W(m) ≤ (A₁/c₃ + 1) w / (γ L)` at one scale. -/
theorem count_at {A₁ C₁r c₃ EM2 : ℝ} (hA₁ : 0 < A₁) (hc₃ : 0 < c₃)
    (hG : ∀ (x : ℝ) (j W : ℕ) (θ : ℝ), 1 ≤ Real.log x → 1 ≤ j → 2 ≤ proxyCutoff x →
      C₁r ≤ Real.log (proxyCutoff x) → 0 < θ →
      ∑ m ∈ Icc 1 W, dampedWeight x j m ≤
        A₁ * W / Real.log (proxyCutoff x) * ∏ p ∈ candidatePrimes x, (1 - (j : ℝ)⁻¹ / p)⁻¹ +
          (W : ℝ) ^ θ * ∏ p ∈ candidatePrimes x, (1 - (p : ℝ) ^ (-θ))⁻¹)
    (hEM2 : ∀ y z : ℝ, 2 ≤ y → y ≤ z →
      |∑ p ∈ primesIoc y z, (1 : ℝ) / p - Real.log (Real.log z / Real.log y)| ≤ EM2 / Real.log y)
    {x γ : ℝ} {j N : ℕ} (hsf : ScaleFacts x γ j N) (hL : 1 < Real.log x)
    (hL28 : 2 ≤ Real.log x ^ᵣ (28 / 100))
    (hPiY : c₃ / Real.log (proxyCutoff x) ≤ ∏ p ∈ primesIcc 2 <| proxyCutoff x, (1 - (1 : ℝ) / p))
    (hlogY : 0 < Real.log (proxyCutoff x)) (hC₁ : C₁r ≤ Real.log (proxyCutoff x))
    (hrank : 2 * Real.exp 1 * (Real.log (Real.log x ^ᵣ (45 / 100) / Real.log 2) +
        EM2 / Real.log 2 + 1 / 2) + Real.log (Real.log (proxyCutoff x) / c₃) ≤
      γ * Real.log x ^ᵣ (55 / 100)) :
    ∀ w : ℝ, 0 ≤ w → ∑ m ∈ Icc 1 N, (if (m : ℝ) ≤ w then proxyEnv x γ j m else 0) ≤
      (A₁ / c₃ + 1) / (γ * Real.log x) * w := by
  have hY2 : 2 ≤ proxyCutoff x := by
    have h1 : (1 : ℝ) ≤ Real.log x ^ᵣ (45 / 100) := Real.one_le_rpow hL.le <| by norm_num
    have := Real.add_one_le_exp (Real.log x ^ᵣ (45 / 100))
    linarith [hsf.cutoff_gt]
  set θ := 1 - Real.log x ^ᵣ (-(45 / 100)) with hθ
  have hη : Real.log x ^ᵣ (-(45 / 100)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hL <| by norm_num
  have hθ0 : 0 < θ := by linarith
  have hsmall := rankin_small hsf.one_lt hsf.log_ge hL28 hc₃ hlogY (sum_candidate_inv_le (x := x) hsf.log_ge hEM2) hrank
  intro w hw
  exact sum_proxyEnv_count_le hsf.log_ge hsf.gamma_pos hsf.one_le_j hA₁ hc₃ hθ0 hlogY hPiY
    (hG x j · θ hsf.log_ge hsf.one_le_j hY2 hC₁ hθ0) hsmall N w hw

/-- The exponent of `endBound_le_exp`. -/
noncomputable def endExp (q : ℝ) (K : ℕ) (CN c E₂ : ℝ) : ℝ :=
  K * (Real.log 2 + Real.log (2 / (1 - q))) * (|CN| + 2) + 60 +
    |Real.log <| (2 / c + 1) ^ 3 + (E₂ + 2) ^ 3|

/-- The facts used at one large scale `x`. -/
structure LargeX (q : ℝ) (K : ℕ) (CN c Ch Cj κ CΦ C₂ c₃ C₁r E₂ L₀ EM1 EM2 : ℝ) (x : ℝ) :
    Prop where
  box : BoxBound q K c Ch Cj κ C₂ x
  x4 : 4 * κ + 4 ≤ x
  L16 : 16 ≤ Real.log x
  LL0 : L₀ ≤ Real.log x
  T50 : 50 ≤ logLog x
  s1 : 1 ≤ logLogLog x
  gamma_low : logLog x ^ᵣ (-21) ≤ presieveExponent c Ch x
  gamma_le : presieveExponent c Ch x ≤ 1
  lay : 2 * (|CN| * logLogLog x + 2) * K ≤ 4 / 100 * logLog x
  small : Real.exp (2 * Real.log x ^ᵣ (19 / 100)) ≤ x ^ (c / logLog x ^ 20)
  T21 : logLog x ^ᵣ 21 ≤ Real.log x ^ᵣ (72 / 100)
  T25 : logLog x ^ᵣ 25 ≤ Real.log x ^ᵣ (1 / 2)
  Tc : 1 / c₃ ≤ logLog x ^ (4 : ℕ)
  jY : 2 * ((|Cj| + 1) * (logLogLog x + 1)) + 4 ≤ Real.log x ^ᵣ (1 / 2)
  N2 : (⌊κ * x + 1⌋₊ : ℝ) + 1 ≤ x ^ 2
  L3 : Real.log x ^ 3 ≤ κ * x
  C1 : C₁r ≤ Real.log x / logLog x ^ 25
  EM2g : EM2 ≤ logLog x ^ᵣ (-21) * Real.log x
  EM2Y : EM2 ≤ Real.log x / logLog x ^ 25
  EM1L : EM1 ≤ Real.log x ^ᵣ (45 / 100)
  rank : 2 * Real.exp 1 * (Real.log (Real.log x ^ᵣ (45 / 100) / Real.log 2) +
      EM2 / Real.log 2 + 1 / 2) + Real.log (Real.log x / logLog x ^ 25 / c₃) ≤
    logLog x ^ᵣ (-21) * Real.log x ^ᵣ (55 / 100)
  L28 : 2 ≤ Real.log x ^ᵣ (28 / 100)
  expR : Real.exp ((2 * (|Cj| + 1) + 216 * (|Cj| + 1) ^ 2) * (logLogLog x ^ 3 + 1)) ≤
    Real.log x ^ᵣ (1 / 200)
  expE : Real.exp (endExp q K CN c E₂ * (logLogLog x ^ 2 + 1)) ≤ Real.log x ^ᵣ (1 / 200)
  F3 : (|Cj| + 1) * (logLogLog x + 1) + 1 ≤ Real.log x ^ᵣ (1 / 200)
  TPhi : logLog x ^ (CΦ * 1) ≤ Real.log x ^ᵣ (1 / 200)
  T42 : logLog x ^ᵣ 42 ≤ Real.log x ^ᵣ (1 / 200)

/-- The bound `|Comp_j - Prox_j| ≤ C (x/L) L^{-1/20}` at one large scale. -/
theorem final_at {q cw : ℝ} (hq : 0 < q) (hq₁ : q < 1) (hcw : 0 ≤ cw) (hcw₁ : cw ≤ 1)
    {K : ℕ} (hK : 1 ≤ K) {CN c Ch Cj κ CΦ C₂ c₃ A₁ C₁r E₂ L₀ EM1 EM2 : ℝ} {M : ℕ → ℝ}
    (hc : 0 < c) (hκ : 1 < κ) (hC₂ : 0 ≤ C₂) (hc₃ : 0 < c₃)
    (hmert : ∀ y : ℝ, 2 ≤ y → c₃ / Real.log y ≤ ∏ p ∈ primesIcc 2 y, (1 - (1 : ℝ) / p))
    (hA₁ : 0 < A₁)
    (hG : ∀ (x : ℝ) (j W : ℕ) (θ : ℝ), 1 ≤ Real.log x → 1 ≤ j → 2 ≤ proxyCutoff x →
      C₁r ≤ Real.log (proxyCutoff x) → 0 < θ →
      ∑ m ∈ Icc 1 W, dampedWeight x j m ≤
        A₁ * W / Real.log (proxyCutoff x) * ∏ p ∈ candidatePrimes x, (1 - (j : ℝ)⁻¹ / p)⁻¹ +
          (W : ℝ) ^ θ * ∏ p ∈ candidatePrimes x, (1 - (p : ℝ) ^ (-θ))⁻¹)
    (hE₂0 : 0 ≤ E₂) (hE₂ : ∀ y : ℝ, 2 ≤ y → ∑ p ∈ primesIoc 1 y, (1 : ℝ) / p ≤ logLog y + E₂)
    (hL₀ : ∀ x a : ℝ, L₀ ≤ Real.log x → 1 / 10 ≤ a → 1 / 2 ≤ harmonicMass (band x a))
    (hEM10 : 0 ≤ EM1)
    (hEM1 : ∀ y z : ℝ, 1 ≤ y → y ≤ z →
      |∑ p ∈ primesIoc y z, Real.log p / p - Real.log (z / y)| ≤ EM1)
    (hEM2 : ∀ y z : ℝ, 2 ≤ y → y ≤ z →
      |∑ p ∈ primesIoc y z, (1 : ℝ) / p - Real.log (Real.log z / Real.log y)| ≤ EM2 / Real.log y)
    {x : ℝ} (hX : LargeX q K CN c Ch Cj κ CΦ C₂ c₃ C₁r E₂ L₀ EM1 EM2 x) :
    ∀ k ≤ 2, ∀ (u v : Fin (k + 1) → ℝ) (B : (Fin k → ℕ) → ℝ) (Φ : ℝ → ℝ) (j : ℕ),
      AdmissibleSlots c x u v → (∀ Q, 0 ≤ B Q ∧ B Q ≤ 1) → IsCutoff κ CΦ M x Φ →
      2 ≤ j → j ≤ compositeCutoff Cj x →
      |compositeSum q cw K CN x (presieveExponent c Ch x) κ j Φ u v B -
          proxySum q cw K CN x (presieveExponent c Ch x) κ j Φ u v B| ≤
        (2 * κ * M 0 + 25 * M 0 * C₂ * κ + 56 * κ ^ 2 * M 1 +
          2 * κ * M 0 * (A₁ / c₃ + 1) * (6 * (A₁ / c₃ + 1) + 4 / c₃)) *
          (x / Real.log x) * Real.log x ^ᵣ (-(1 / 20)) := by
  intro k hk u v B Φ j hadm hB hΦ hj2 hjJ
  obtain ⟨r, rfl⟩ : ∃ r, j = r + 2 := ⟨j - 2, by omega⟩
  set γ := presieveExponent c Ch x
  set N := ⌊κ * x + 1⌋₊
  set L := Real.log x
  set T := logLog x
  set s := logLogLog x
  set b := |Cj| + 1 with hbdef
  have hb0 : 0 ≤ b := by positivity
  have hL1 : 1 ≤ L := by linarith [hX.L16]
  have hL0 : 0 < L := by linarith
  have hT1 : 1 ≤ T := by linarith [hX.T50]
  have hT0 : 0 < T := by linarith
  have hs0 : 0 ≤ s := by linarith [hX.s1]
  have hx2 : 2 ≤ x := by linarith [hX.x4]
  have hx0 : 0 < x := by linarith
  -- the number of factors
  have hjs : ((r + 2 : ℕ) : ℝ) ≤ Cj * s + 1 := by
    unfold compositeCutoff at hjJ
    by_cases hCs : 0 ≤ Cj * s
    · have := Nat.ceil_lt_add_one hCs
      have : ((r + 2 : ℕ) : ℝ) ≤ ⌈Cj * s⌉₊ := by exact_mod_cast hjJ
      linarith
    · push Not at hCs
      rw [Nat.ceil_eq_zero.2 hCs.le] at hjJ
      omega
  have hRb : ((r + 2 : ℕ) : ℝ) ≤ b * (s + 1) := by
    have : Cj * s ≤ |Cj| * s := mul_le_mul_of_nonneg_right (le_abs_self _) hs0
    rw [hbdef]
    nlinarith [abs_nonneg Cj]
  -- scale facts
  have hjY : 2 * ((r + 2 : ℕ) : ℝ) + 4 ≤ L ^ᵣ (1 / 2) := by linarith [hX.jY]
  have hsf := scaleFacts_of hc₃ hmert hκ hx2 hX.L16 hX.T50 hX.gamma_low hX.T21
    hX.T25 hX.Tc (j := r + 2) (by omega) hjY
  have hsf1 := scaleFacts_of hc₃ hmert hκ hx2 hX.L16 hX.T50 hX.gamma_low hX.T21
    hX.T25 hX.Tc (j := 1) le_rfl <| by
      grind
  -- the endpoint
  have hV := fun a ha =>
    hL₀ x a hX.LL0 ha
  have hlay : 2 * ((inertPerCluster K CN x : ℝ) + 1) * K ≤ 4 / 100 * T := by
    have h1 : (inertPerCluster K CN x : ℝ) ≤ |CN| * s + 1 := inertPerCluster_le hK hs0
    have h2 : 2 * ((inertPerCluster K CN x : ℝ) + 1) * K ≤ 2 * (|CN| * s + 2) * K :=
      mul_le_mul_of_nonneg_right (by linarith) <| Nat.cast_nonneg K
    linarith [hX.lay]
  have hE := endpointData_of hq hq₁ hcw hcw₁ hK hc hx2 (by linarith [hX.L16]) hT0 hlay hV
    hX.small hE₂
    hE₂0 hk hadm hB
  have hSE0 : 0 ≤ endBound q K CN c E₂ x := by
    have := hE.norm_pos
    unfold endBound
    have : 0 < 1 - q := by linarith
    positivity
  have hF1 :=
    endBound_le_exp hq hq₁ hK hc hE₂0 hT1 hs0 |>.trans hX.expE
  have hF3 : (r + 2 : ℝ) ≤ L ^ᵣ (1 / 200) := by
    have := hX.F3
    push_cast at hRb
    nlinarith
  -- the factor sums
  have hlogY : Real.log (proxyCutoff x) = L / T ^ 25 := by unfold proxyCutoff; rw [Real.log_exp]
  have hγ2 : 2 ≤ x ^ γ := by
    have h1 : Real.exp 2 ≤ Real.exp (L ^ᵣ (28 / 100)) := Real.exp_le_exp.2 hX.L28
    have h2 : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    linarith [hsf.exp_le_rpow]
  have hEγ : EM2 ≤ Real.log (x ^ γ) := by
    rw [Real.log_rpow hx0]
    have := mul_le_mul_of_nonneg_right hX.gamma_low hL0.le
    linarith [hX.EM2g]
  have hEY : EM2 ≤ Real.log (proxyCutoff x) := by rw [hlogY]; exact hX.EM2Y
  have hRY : 2 * (b * (s + 1)) ≤ proxyCutoff x := by
    have h1 : L ^ᵣ (1 / 2) ≤ L / T ^ 25 := by
      rw [le_div_iff₀ <| by positivity]
      rw [show T ^ (25 : ℕ) = T ^ᵣ 25 by norm_cast]
      calc _ ≤ L ^ᵣ (1 / 2) * L ^ᵣ (1 / 2) := by
            gcongr; exact hX.T25
        _ = L := by rw [← Real.rpow_add hL0]; norm_num
    have h2 : L / T ^ 25 ≤ proxyCutoff x := by
      unfold proxyCutoff
      have := Real.add_one_le_exp <| L / T ^ 25
      linarith
    linarith [hX.jY]
  have hfs := factor_sums_le hb0 hEM2 hκ hx2 hL1 hT1 hs0 (by linarith [hX.N2]) hsf1 hX.gamma_low hX.gamma_le hγ2
    hEγ hEY hlogY hRY hX.expR (R := r + 1) (by
      grind) <| by omega
  obtain ⟨hF4, hF5, hPr, hP1⟩ := hfs
  -- E4
  have hE4 := final_E4 hq₁ hE hV hX.box hC₂ hΦ hκ hX.x4 hL1 hT0 hX.N2 hX.L3 hsf hjs hSE0 hF1
    hF3 hF4 hF5 hX.TPhi
  -- E5
  have hPiY := hmert (proxyCutoff x) <| by
    grind
  have hcount := count_at (N := N) hA₁ hc₃ hG hEM2 hsf (by linarith [hX.L16]) hX.L28 hPiY (by rw [hlogY]; positivity)
    (by rw [hlogY]; exact hX.C1) <| by
      rw [hlogY]
      have := mul_le_mul_of_nonneg_right hX.gamma_low <| show 0 ≤ L ^ᵣ (55 / 100) by positivity
      linarith [hX.rank]
  have hE5 := final_E5 hq₁ hE hV hΦ hκ hX.x4 hL1 hT1 hsf hX.gamma_low hX.gamma_le hc₃
    (CW := A₁ / c₃ + 1) (by positivity) hPiY hcount (sum_candidate_log_le hL1 hEM1) hX.EM1L hEM10 hSE0 hF1 hF3
    (by simpa using hPr) hP1 hX.T42
  -- combine
  rw [compositeSum_eq, proxySum_eq]
  have hM0 := abs_nonneg _ |>.trans <| by simpa using hΦ.2.2.2 0 0
  have hM1 : 0 ≤ M 1 := by
    have h := cutoff_deriv_bound_nonneg hΦ 1
    push_cast at h
    exact nonneg_of_mul_nonneg_left h <| by positivity
  have hcomb := combine_le hL1 hx0 (C₄ := 2 * κ * M 0 + 25 * M 0 * C₂ * κ + 56 * κ ^ 2 * M 1)
    (C₅ := 2 * κ * M 0 * (A₁ / c₃ + 1) * (6 * (A₁ / c₃ + 1) + 4 / c₃)) (by positivity)
    <| by positivity
  exact le_trans
    (abs_sub_le _ (∑ m ∈ Fintype.piFinset fun _ : Fin <| r + 2 => Icc 1 N,
        cutPsi Φ (endpoint q cw K CN x u v B) x (∏ i, m i) *
          ∏ i, unstrippedProxy x γ (r + 2) (m i)) _)
    <| le_trans (add_le_add hE4 hE5) hcomb

end

/-!
# The facts at large `x`

Each field of `LargeX` holds for all large `x`: they are comparisons between fixed powers of
`L`, `T` and `s`, all following from `s^k = o(T)` and `T^A = o(L^ε)`.
-/

open Real Filter

/-- `C ≤ L^a` eventually, for `a > 0`. -/
theorem eventually_le_log_rpow (a C : ℝ) (ha : 0 < a) :
    ∀ᶠ x : ℝ in atTop, C ≤ Real.log x ^ a :=
  tendsto_log_atTop.eventually <| tendsto_rpow_atTop ha |>.eventually_ge_atTop C

/-- The cluster layout: `2 (|C_N| s + 2) K ≤ 0.04 T`. -/
theorem eventually_lay (K : ℕ) (CN : ℝ) :
    ∀ᶠ x : ℝ in atTop, 2 * (|CN| * logLogLog x + 2) * K ≤ 4 / 100 * logLog x := by
  filter_upwards [eventually_sq_le_logLog (50 * K * (|CN| + 2)) 1 one_pos,
    eventually_le_logLogLog 0] with x hx hs
  have h1 : |CN| * logLogLog x + 2 ≤ (|CN| + 2) * (logLogLog x ^ 2 + 1) := by
    nlinarith [abs_nonneg CN, sq_nonneg (logLogLog x - 1)]
  nlinarith

/-- Band primes are below the slots: `exp(2 L^{0.19}) ≤ x^{c/T²⁰}`. -/
theorem eventually_small (c : ℝ) (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, Real.exp (2 * Real.log x ^ᵣ (19 / 100)) ≤ x ^ (c / logLog x ^ 20) := by
  filter_upwards [eventually_logLog_rpow_le 20 (1 / 100) (by norm_num),
    eventually_log_rpow_le_mul (20 / 100) 1 (c / 2) (by norm_num) (by positivity),
    eventually_le_log 1, eventually_le_logLog 1, eventually_gt_atTop 0]
    with x h1 h2 hL hT hx
  rw [Real.rpow_def_of_pos hx, Real.exp_le_exp]
  have hL0 : 0 < Real.log x := by linarith
  have hT20 : 0 < logLog x ^ (20 : ℕ) := by positivity
  rw [Real.rpow_one] at h2
  rw [show logLog x ^ᵣ 20 = logLog x ^ (20 : ℕ) by norm_cast] at h1
  rw [mul_div_assoc', le_div_iff₀ hT20]
  have h3 : Real.log x ^ᵣ (19 / 100) * Real.log x ^ᵣ (1 / 100) =
      Real.log x ^ᵣ (20 / 100) := by rw [← Real.rpow_add hL0]; norm_num
  have h4 := mul_le_mul_of_nonneg_left h1 <| show 0 ≤ 2 * Real.log x ^ᵣ (19 / 100) by
    positivity
  nlinarith

/-- `1/c₃ ≤ T⁴`. -/
theorem eventually_Tc (c₃ : ℝ) (hc₃ : 0 < c₃) :
    ∀ᶠ x : ℝ in atTop, 1 / c₃ ≤ logLog x ^ (4 : ℕ) := by
  filter_upwards [eventually_le_logLog ((1 / c₃) ^ᵣ (1 / 4) + 1)] with x hx
  have h1 : (1 / c₃) ^ᵣ (1 / 4) ≤ logLog x := by linarith
  exact le_of_eq_of_le (by
        rw [← Real.rpow_natCast, ← Real.rpow_mul <| by positivity]; norm_num)
    <| pow_le_pow_left₀ (by positivity) h1 _

/-- `2 b (s + 1) + 4 ≤ L^{1/2}`. -/
theorem eventually_jY (b : ℝ) (hb : 0 ≤ b) :
    ∀ᶠ x : ℝ in atTop, 2 * (b * (logLogLog x + 1)) + 4 ≤ Real.log x ^ᵣ (1 / 2) := by
  filter_upwards [eventually_sq_le_logLog (4 * b + 4) 1 one_pos,
    eventually_logLog_rpow_le 1 (1 / 2) (by norm_num), eventually_le_logLogLog 0,
    eventually_le_log 1] with x h1 h2 hs hL
  have hT : logLog x ^ᵣ 1 = logLog x := Real.rpow_one _
  rw [hT] at h2
  have h3 : 2 * (b * (logLogLog x + 1)) + 4 ≤ (4 * b + 4) * (logLogLog x ^ 2 + 1) := by
    nlinarith [sq_nonneg (logLogLog x - 1)]
  linarith

/-- `C ≤ L / T^{25}`. -/
theorem eventually_le_div (C : ℝ) :
    ∀ᶠ x : ℝ in atTop, C ≤ Real.log x / logLog x ^ 25 := by
  filter_upwards [eventually_logLog_rpow_le 25 (1 / 2) (by norm_num),
    eventually_le_log_rpow (1 / 2) C (by norm_num), eventually_le_log 1,
    eventually_le_logLog 1] with x h1 h2 hL hT
  have hL0 : 0 < Real.log x := by linarith
  rw [show logLog x ^ᵣ 25 = logLog x ^ (25 : ℕ) by norm_cast] at h1
  rw [le_div_iff₀ <| by positivity]
  have h3 : Real.log x ^ᵣ (1 / 2) * Real.log x ^ᵣ (1 / 2) = Real.log x := by
    rw [← Real.rpow_add hL0]; norm_num
  rcases le_or_gt C 0 with hC | hC
  · nlinarith [pow_pos (show (0 : ℝ) < logLog x by linarith) 25]
  · nlinarith

/-- `C ≤ T^{-21} L`. -/
theorem eventually_le_gammaL (C : ℝ) :
    ∀ᶠ x : ℝ in atTop, C ≤ logLog x ^ᵣ (-21) * Real.log x := by
  filter_upwards [eventually_logLog_rpow_le 21 (1 / 2) (by norm_num),
    eventually_le_log_rpow (1 / 2) C (by norm_num), eventually_le_log 1,
    eventually_le_logLog 1] with x h1 h2 hL hT
  have hL0 : 0 < Real.log x := by linarith
  have hT0 : 0 < logLog x := by linarith
  rw [Real.rpow_neg hT0.le, ← div_eq_inv_mul, le_div_iff₀ <| by positivity]
  have h3 : Real.log x ^ᵣ (1 / 2) * Real.log x ^ᵣ (1 / 2) = Real.log x := by
    rw [← Real.rpow_add hL0]; norm_num
  rcases le_or_gt C 0 with hC | hC
  · have : 0 < logLog x ^ᵣ 21 := by positivity
    nlinarith
  · nlinarith

section
variable (κ : ℝ) (hκ : 0 < κ)
include hκ

/-- `L³ ≤ κ x`. -/
theorem eventually_L3 :
    ∀ᶠ x : ℝ in atTop, Real.log x ^ 3 ≤ κ * x := by
  filter_upwards [eventually_mul_log_rpow_le (1 / κ) 3 1 one_pos, eventually_ge_atTop 1]
    with x hx hx1
  rw [Real.rpow_one, show Real.log x ^ᵣ 3 = Real.log x ^ (3 : ℕ) by norm_cast,
    div_mul_eq_mul_div, one_mul, div_le_iff₀ hκ] at hx
  linarith

/-- `⌊κ x + 1⌋ + 1 ≤ x²`. -/
theorem eventually_N2 :
    ∀ᶠ x : ℝ in atTop, (⌊κ * x + 1⌋₊ : ℝ) + 1 ≤ x ^ 2 := by
  filter_upwards [eventually_ge_atTop (κ + 2)] with x hx
  have h1 := Nat.floor_le <| show 0 ≤ κ * x + 1 by nlinarith
  nlinarith

end

/-- The Rankin comparison
`2e (log(L^{0.45}/log 2) + E/log 2 + 1/2) + log(L/T²⁵/c₃) ≤ T^{-21} L^{0.55}`. -/
theorem eventually_rank (E c₃ : ℝ) (hc₃ : 0 < c₃) :
    ∀ᶠ x : ℝ in atTop, 2 * Real.exp 1 * (Real.log (Real.log x ^ᵣ (45 / 100) / Real.log 2) +
        E / Real.log 2 + 1 / 2) + Real.log (Real.log x / logLog x ^ 25 / c₃) ≤
      logLog x ^ᵣ (-21) * Real.log x ^ᵣ (55 / 100) := by
  set D := 2 * Real.exp 1 * (3 + |E| / Real.log 2) + 2 + |Real.log c₃| with hD
  filter_upwards [eventually_logLog_rpow_le 22 (1 / 2) (by norm_num),
    eventually_le_log_rpow (5 / 100) D (by norm_num), eventually_le_log 2,
    eventually_le_logLog 1] with x h1 h2 hL hT
  set L := Real.log x
  set T := logLog x
  have hL0 : 0 < L := by linarith
  have hT0 : 0 < T := by linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos <| by norm_num
  have hlog2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have hll2 : -1 ≤ Real.log (Real.log 2) := by
    have h12 : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
    have h := Real.log_le_log (by norm_num) h12
    rw [one_div, Real.log_inv] at h
    linarith
  -- the left side is at most `D T`
  have hA : Real.log (L ^ᵣ (45 / 100) / Real.log 2) ≤ T + 1 := by
    rw [Real.log_div (by positivity) hl2.ne', Real.log_rpow hL0]
    have hTL : Real.log L = T := rfl
    rw [hTL]
    have : (45 / 100 : ℝ) * T ≤ T := by nlinarith
    linarith
  have hB : Real.log (L / T ^ 25 / c₃) ≤ T + |Real.log c₃| := by
    have hT25 : 1 ≤ T ^ 25 := one_le_pow₀ hT
    have hpos : 0 < L / T ^ 25 / c₃ := by positivity
    calc _ ≤ Real.log (L / c₃) := Real.log_le_log hpos <| div_le_div_of_nonneg_right (div_le_self hL0.le hT25) hc₃.le
      _ = T - Real.log c₃ := Real.log_div hL0.ne' hc₃.ne'
      _ ≤ T + |Real.log c₃| := by linarith [neg_abs_le (Real.log c₃)]
  have hE :=
    div_le_div_of_nonneg_right (le_abs_self E) hl2.le
  have hLHS : 2 * Real.exp 1 * (Real.log (L ^ᵣ (45 / 100) / Real.log 2) + E / Real.log 2 +
      1 / 2) + Real.log (L / T ^ 25 / c₃) ≤ D * T := by
    have h1' : Real.log (L ^ᵣ (45 / 100) / Real.log 2) + E / Real.log 2 + 1 / 2 ≤
        (3 + |E| / Real.log 2) * T := by
      have : 0 ≤ |E| / Real.log 2 := by positivity
      nlinarith
    have h2' := mul_le_mul_of_nonneg_left h1' <| show 0 ≤ 2 * Real.exp 1 by positivity
    have : |Real.log c₃| ≤ |Real.log c₃| * T := le_mul_of_one_le_right (abs_nonneg _) hT
    rw [hD]
    nlinarith
  -- the right side is at least `D T`
  have hRHS : D * T ≤ T ^ᵣ (-21) * L ^ᵣ (55 / 100) := by
    rw [Real.rpow_neg hT0.le, ← div_eq_inv_mul, le_div_iff₀ <| by positivity]
    have e : T * T ^ᵣ 21 = T ^ᵣ 22 := by
      rw [← Real.rpow_one_add' hT0.le <| by norm_num]; norm_num
    have e2 : L ^ᵣ (5 / 100) * L ^ᵣ (1 / 2) ≤ L ^ᵣ (55 / 100) := by
      rw [← Real.rpow_add hL0]; norm_num
    have hD0 : 0 ≤ D := by rw [hD]; positivity
    calc _ = D * T ^ᵣ 22 := by rw [mul_assoc, e]
      _ ≤ L ^ᵣ (5 / 100) * L ^ᵣ (1 / 2) := mul_le_mul h2 h1 (by positivity) <| by positivity
      _ ≤ _ := e2
  linarith

/-- `b (s + 1) + 1 ≤ L^{1/200}`. -/
theorem eventually_F3 (b : ℝ) (hb : 0 ≤ b) :
    ∀ᶠ x : ℝ in atTop, b * (logLogLog x + 1) + 1 ≤ Real.log x ^ᵣ (1 / 200) := by
  filter_upwards [eventually_exp_le_log_rpow (2 * b + 2) (1 / 200) (by norm_num),
    eventually_le_logLogLog 0] with x hx hs
  refine le_trans ?_ hx
  have h1 : b * (logLogLog x + 1) + 1 ≤ (2 * b + 2) * (logLogLog x ^ 2 + 1) := by
    nlinarith [sq_nonneg (logLogLog x - 1)]
  linarith [Real.add_one_le_exp ((2 * b + 2) * (logLogLog x ^ 2 + 1))]

/-- Every field of `LargeX` holds for large `x`. -/
theorem eventually_largeX {q : ℝ} {K : ℕ} {CN c Ch Cj κ CΦ C₂ c₃ C₁r E₂ L₀ EM1 EM2 : ℝ}
    (hc : 0 < c) (hκ : 1 < κ) (hc₃ : 0 < c₃)
    (hbox : ∀ᶠ x : ℝ in atTop, BoxBound q K c Ch Cj κ C₂ x) :
    ∀ᶠ x : ℝ in atTop, LargeX q K CN c Ch Cj κ CΦ C₂ c₃ C₁r E₂ L₀ EM1 EM2 x := by
  have hκ0 : 0 < κ := by linarith
  have hb : (0 : ℝ) ≤ |Cj| + 1 := by positivity
  filter_upwards [hbox, eventually_ge_atTop (4 * κ + 4), eventually_le_log 16,
    eventually_le_log L₀, eventually_le_logLog 50, eventually_le_logLogLog 1,
    eventually_presieveExponent_bounds c Ch hc, eventually_lay K CN, eventually_small c hc,
    eventually_logLog_rpow_le 21 (72 / 100) (by norm_num),
    eventually_logLog_rpow_le 25 (1 / 2) (by norm_num), eventually_Tc c₃ hc₃,
    eventually_jY (|Cj| + 1) hb, eventually_N2 κ hκ0, eventually_L3 κ hκ0,
    eventually_le_div C₁r, eventually_le_gammaL EM2, eventually_le_div EM2,
    eventually_le_log_rpow (45 / 100) EM1 (by norm_num), eventually_rank EM2 c₃ hc₃,
    eventually_le_log_rpow (28 / 100) 2 (by norm_num),
    eventually_exp_pow_le_log_rpow 3 (2 * (|Cj| + 1) + 216 * (|Cj| + 1) ^ 2) (1 / 200)
      (by norm_num),
    eventually_exp_le_log_rpow (endExp q K CN c E₂) (1 / 200) (by norm_num),
    eventually_F3 (|Cj| + 1) hb,
    eventually_logLog_rpow_le (CΦ * 1) (1 / 200) (by norm_num),
    eventually_logLog_rpow_le 42 (1 / 200) (by norm_num)]
    with x h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23
      h24 h25 h26
  exact ⟨h1, h2, h3, h4, h5, h6, h7.1, h7.2, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
    h18, h19, h20, h21, h22, h23, h24, h25, h26⟩

end Erdos408.TypeII
