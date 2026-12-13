module

public import Erdos408.OneSided.Major.Energy.Mean
public import Erdos408.TwoSided.Endpoint.Tuple.Exceptional

/-!
# The restricted mean value

E7 of `blueprint/two_sided_correlation.md` §6.3 (PD (6.35)). On the set where `|P_s| ≤ θ`,
bound `|P_s Q|² ≤ θ² |Q|²`, enlarge the set to `(a, b]` and apply the mean value theorem
`OneSided.integral_norm_dirichlet_sq_le` to `Q`.
-/

@[expose] public section

namespace Erdos408.TwoSided.TupleHigh

section
open MeasureTheory

/-- `t ↦ ∑_{p ∈ s} c_p p^{it}` is measurable (`0^{it}` included). -/
theorem measurable_dirichletSum (s : Finset ℕ) (c : ℕ → ℂ) :
    Measurable fun t : ℝ => ∑ p ∈ s, c p * (p : ℂ) ^ ((t : ℂ) * Complex.I) :=
  Finset.measurable_sum _ fun _ _ =>
    measurable_const.mul <| measurable_const.pow <| Complex.measurable_ofReal.mul_const _

/-- `t ↦ ∑_{n ∈ [1, N]} c_n n^{it}` is continuous. -/
theorem continuous_dirichletSum_Icc (N : ℕ) (c : ℕ → ℂ) :
    Continuous fun t : ℝ => ∑ n ∈ Finset.Icc 1 N, c n * (n : ℂ) ^ ((t : ℂ) * Complex.I) := by
  refine continuous_finsetSum _ fun n hn => continuous_const.mul ?_
  have hn0 : n ≠ 0 := by rw [Finset.mem_Icc] at hn; omega
  simp_rw [OneSided.natCast_cpow_mul_I hn0]
  fun_prop

/-- **E7 (ordinary times).** On `{t ∈ (a, b] : |P_s(t)| ≤ θ}`,
`∫ |P_s Q|² ≤ θ² (b - a + 8N(1 + log N)) ∑ |q_n|²` for `Q(t) = ∑_{n ≤ N} q_n n^{it}`. -/
theorem setIntegral_ordinary_le (s : Finset ℕ) (cs : ℕ → ℂ) (N : ℕ) (cq : ℕ → ℂ)
    {a b θ : ℝ} (hab : a ≤ b) :
    ∫ t in {t ∈ Set.Ioc a b | ‖∑ p ∈ s, cs p * (p : ℂ) ^ ((t : ℂ) * Complex.I)‖ ≤ θ},
        ‖(∑ p ∈ s, cs p * (p : ℂ) ^ ((t : ℂ) * Complex.I)) *
          ∑ n ∈ Finset.Icc 1 N, cq n * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2 ≤
      θ ^ 2 * ((b - a + 8 * N * (1 + Real.log N)) * ∑ n ∈ Finset.Icc 1 N, ‖cq n‖ ^ 2) := by
  set Ps := fun t : ℝ => ∑ p ∈ s, cs p * (p : ℂ) ^ ((t : ℂ) * Complex.I)
  set Q := fun t : ℝ => ∑ n ∈ Finset.Icc 1 N, cq n * (n : ℂ) ^ ((t : ℂ) * Complex.I)
  set O := {t ∈ Set.Ioc a b | ‖Ps t‖ ≤ θ}
  have hO : MeasurableSet O :=
    measurableSet_Ioc.inter <| measurableSet_le (measurable_dirichletSum s cs).norm
      measurable_const
  have hint : IntegrableOn (θ ^ 2 * ‖Q ·‖ ^ 2) <| Set.Ioc a b :=
    continuous_const.mul (continuous_dirichletSum_Icc N cq |>.norm.pow 2) |>.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  -- on `O`, `|P_s Q|² ≤ θ² |Q|²`
  have h₁ : ∫ t in O, ‖Ps t * Q t‖ ^ 2 ≤ ∫ t in O, θ ^ 2 * ‖Q t‖ ^ 2 := by
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun t => by positivity)
      (hint.mono_set fun t ht => ht.1) <| ae_restrict_iff' hO |>.2
        <| Filter.Eventually.of_forall fun t ht => ?_
    show ‖Ps t * Q t‖ ^ 2 ≤ θ ^ 2 * ‖Q t‖ ^ 2
    rw [norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ht.2 2) <| by positivity
  -- enlarge `O` to `(a, b]` and apply the mean value theorem
  have h₂ : ∫ t in O, θ ^ 2 * ‖Q t‖ ^ 2 ≤ ∫ t in Set.Ioc a b, θ ^ 2 * ‖Q t‖ ^ 2 :=
    setIntegral_mono_set hint (Filter.Eventually.of_forall fun t => by positivity)
      <| Filter.Eventually.of_forall fun t ht => ht.1
  have h₃ : ∫ t in Set.Ioc a b, θ ^ 2 * ‖Q t‖ ^ 2 = θ ^ 2 * ∫ t in a..b, ‖Q t‖ ^ 2 := by
    rw [integral_const_mul, intervalIntegral.integral_of_le hab]
  exact h₁.trans <| h₂.trans <| h₃.trans_le <| mul_le_mul_of_nonneg_left
    (OneSided.integral_norm_dirichlet_sq_le N cq a b) <| sq_nonneg θ

end

/-!
# The spare prime polynomial

E9 of `blueprint/two_sided_correlation.md` §6.6 (PD (6.38)). Abel summation writes
`∑_{p ∈ (lo, hi]} χ(p) p^{iu}` through the partial sums
`S(y) = ∑_{p ∈ (lo, y]} χ(p) p^{-1 + iu}`, each bounded by `PrimeTwistBound`.
-/

section
open Finset

/-- Abel summation with weight `k`: `∑_{k ∈ (m, N]} k a_k = N S(N) - ∑_{n ∈ [m, N)} S(n)`,
where `S(n) = ∑_{k ∈ (m, n]} a_k`. -/
theorem sum_Ioc_natCast_mul_eq (a : ℕ → ℂ) (m : ℕ) {N : ℕ} (hN : m ≤ N) :
    ∑ k ∈ Ioc m N, (k : ℂ) * a k =
      N * ∑ k ∈ Ioc m N, a k - ∑ n ∈ Ico m N, ∑ k ∈ Ioc m n, a k := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hmN ih =>
      rw [sum_Ioc_succ_top hmN, sum_Ioc_succ_top hmN, sum_Ico_succ_top hmN, ih]
      push_cast
      ring

/-- **Lemma E9 (spare prime polynomial from AP1).** Under `PrimeTwistBound x A' E C_m κ'`,
for `H ∈ [exp(L/T²²), x]`, an interval `(lo, hi] ⊂ [H, 2H]`, a character `χ` of modulus
`k ≤ L^{C_m}` and `L^E ≤ |u| ≤ x³`,
`|H⁻¹ ∑_{p ∈ (lo, hi]} χ(p) p^{iu}| ≤ 4κ' L^{-A'}`. -/
theorem norm_primeTwistPoly_le {x A' E Cm κ' : ℝ} (hP : PrimeTwistBound x A' E Cm κ')
    {H lo hi : ℝ} (hH₁ : Real.exp (Real.log x / Real.log (Real.log x) ^ 22) ≤ H) (hH₂ : H ≤ x)
    (hlo : H ≤ lo) (hhi : hi ≤ 2 * H) {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : (k : ℝ) ≤ Real.log x ^ Cm)
    (χ : DirichletCharacter ℂ k) {u : ℝ} (hu₁ : Real.log x ^ E ≤ |u|) (hu₂ : |u| ≤ x ^ 3) :
    ‖(H : ℂ)⁻¹ * ∑ p ∈ Finset.Ioc ⌊lo⌋₊ ⌊hi⌋₊ |>.filter Nat.Prime,
        χ p * (p : ℂ) ^ ((u : ℂ) * Complex.I)‖ ≤ 4 * κ' * Real.log x ^ (-A') := by
  have hH0 := lt_of_lt_of_le (Real.exp_pos _) hH₁
  set B := κ' * Real.log x ^ (-A') with hB
  set m := ⌊lo⌋₊
  set N := ⌊hi⌋₊
  -- the twisted prime sums `S(n)` over `(lo, n]`
  set a : ℕ → ℂ := fun n => if n.Prime then χ n * (n : ℂ) ^ ((-1 : ℂ) + (u : ℂ) * Complex.I)
    else 0 with ha
  have hS : ∀ n, ∑ k ∈ Ioc m n, a k = ∑ p ∈ Ioc m n |>.filter Nat.Prime,
      χ p * (p : ℂ) ^ ((-1 : ℂ) + (u : ℂ) * Complex.I) := fun n => by
    rw [sum_filter]
  -- `B ≥ 0`, from the empty interval
  have hB0 : 0 ≤ B := by
    have h := hP H H H hH₁ hH₂ le_rfl (by linarith) k hk₁ hk₂ χ u hu₁ hu₂
    simp only [Finset.Ioc_self, Finset.filter_empty, Finset.sum_empty, norm_zero] at h
    exact h
  -- each partial sum is at most `B`
  have hSn : ∀ n ∈ Icc m N, ‖∑ k ∈ Ioc m n, a k‖ ≤ B := by
    intro n hn
    rw [mem_Icc] at hn
    rcases hn.1.eq_or_lt with h | h
    · rw [← h, Ioc_self, sum_empty, norm_zero]
      exact hB0
    · have hhi0 := Nat.floor_pos.1 (lt_of_le_of_lt (Nat.zero_le _) <| h.trans_le hn.2) |>.trans' zero_le_one
      have h := hP H lo n hH₁ hH₂ hlo (Nat.cast_le.2 hn.2 |>.trans (Nat.floor_le hhi0) |>.trans hhi) k hk₁ hk₂ χ u hu₁ hu₂
      rw [Nat.floor_natCast] at h
      rw [hS]
      exact h
  -- the sum is `∑ k a_k` over `(m, N]`
  have hT : ∑ p ∈ Ioc m N |>.filter Nat.Prime, χ p * (p : ℂ) ^ ((u : ℂ) * Complex.I) =
      ∑ k ∈ Ioc m N, (k : ℂ) * a k := by
    rw [sum_filter]
    refine sum_congr rfl fun n _ => ?_
    simp only [ha]
    split_ifs with hn
    · have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne_zero
      rw [Complex.cpow_add _ _ hn0, Complex.cpow_neg_one]
      field_simp
    · rw [mul_zero]
  rw [hT, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hH0.le]
  rcases le_or_gt m N with hmN | hmN
  · rw [sum_Ioc_natCast_mul_eq a m hmN]
    -- `‖N S(N) - ∑ S(n)‖ ≤ N B + (N - m) B ≤ 2 N B ≤ 4 H B`
    have h₁ : ‖(N : ℂ) * ∑ k ∈ Ioc m N, a k‖ ≤ N * B := by
      rw [norm_mul, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left (hSn N <| mem_Icc.2 ⟨hmN, le_rfl⟩) <| Nat.cast_nonneg _
    have h₂ : ‖∑ n ∈ Ico m N, ∑ k ∈ Ioc m n, a k‖ ≤ N * B := by
      refine norm_sum_le _ _ |>.trans ?_
      exact le_trans
        (sum_le_sum fun n hn => hSn n <| Ico_subset_Icc_self hn)
        <| le_of_eq_of_le (by rw [sum_const, Nat.card_Ico, nsmul_eq_mul]) <| mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le N m) hB0
    have hN : (N : ℝ) ≤ 2 * H := by
      rcases Nat.eq_zero_or_pos N with h0 | hN1
      · rw [h0, Nat.cast_zero]
        linarith
      · exact Nat.floor_le (Nat.floor_pos.1 hN1 |>.trans' zero_le_one) |>.trans hhi
    calc _ ≤ H⁻¹ * (4 * H * B) :=
        le_trans (mul_le_mul_of_nonneg_left (norm_sub_le _ _ |>.trans <| add_le_add h₁ h₂) <| by positivity) <| by
          refine mul_le_mul_of_nonneg_left ?_ <| by positivity
          nlinarith
      _ = _ := by
          rw [hB]
          field_simp
  · rw [Ioc_eq_empty_of_le hmN.le, sum_empty, norm_zero, mul_zero]
    linarith

end

/-!
# Growth facts for the tuple part

The comparisons of scales used in S13–S18 of `blueprint/two_sided_correlation.md` §§6.3–6.6,
with `L = log x`, `T = log L` and the slot margin `x^ε = exp(c L / T²⁰)`:

* `eventually_mul_rpow_mul_exp_le_exp`: `D L^C exp(L^a) ≤ exp(L^b)` for `0 ≤ a < b`;
* `eventually_mul_exp_rpow_le_margin`: `D exp(L^a) ≤ x^ε` for `0 ≤ a < 1`;
* `eventually_mul_exp_div_le_margin`: `D exp(L/T²²) ≤ x^ε`.
-/

section
open Filter

/-- Eventually `D L^C exp(L^a) ≤ exp(L^b)`, for `0 ≤ a < b`. -/
theorem eventually_mul_rpow_mul_exp_le_exp {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (C D : ℝ) :
    ∀ᶠ x : ℝ in atTop,
      D * Real.log x ^ C * Real.exp (Real.log x ^ a) ≤ Real.exp (Real.log x ^ b) := by
  have hb := lt_of_le_of_lt ha hab
  filter_upwards [Real.tendsto_log_atTop.eventually
      (TypeII.eventually_mul_log_rpow_le (4 * C) 1 _ hb),
    (tendsto_rpow_atTop (sub_pos.2 hab) |>.comp Real.tendsto_log_atTop).eventually_ge_atTop 2,
    (tendsto_rpow_atTop hb |>.comp Real.tendsto_log_atTop).eventually_ge_atTop
      (4 * |Real.log D|),
    Real.tendsto_log_atTop.eventually_gt_atTop 0] with x h₁ h₂ h₃ hL
  simp only [Function.comp_apply, Real.rpow_one] at h₁ h₂ h₃
  set L := Real.log x
  rcases le_or_gt D 0 with hD | hD
  · have : D * L ^ C * Real.exp (L ^ a) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hD <| by positivity)
        <| by positivity
    linarith [Real.exp_pos (L ^ b)]
  -- `log D + C log L + L^a ≤ L^b`
  have hLa : L ^ a ≤ L ^ b / 2 := by
    have : L ^ b = L ^ a * L ^ (b - a) := by rw [← Real.rpow_add hL]; ring_nf
    have : 0 ≤ L ^ a := by positivity
    nlinarith
  have hlogD : Real.log D ≤ L ^ b / 4 := by
    have := le_abs_self <| Real.log D
    linarith
  calc _
      = Real.exp (Real.log D + C * Real.log L + L ^ a) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_log hD, Real.rpow_def_of_pos hL]
        ring_nf
    _ ≤ _ := Real.exp_le_exp.2 <| by linarith

variable {a : ℝ} (ha : 0 ≤ a) (ha₁ : a < 1) {c : ℝ} (hc : 0 < c) (D : ℝ)
include hc

include ha ha₁ in
/-- Eventually `D exp(L^a) ≤ exp(c L / T²⁰)`, for `0 ≤ a < 1` and `c > 0`. -/
theorem eventually_mul_exp_rpow_le_margin :
    ∀ᶠ x : ℝ in atTop,
      D * Real.exp (Real.log x ^ a) ≤
        Real.exp (c * Real.log x / Real.log (Real.log x) ^ 20) := by
  filter_upwards [Real.tendsto_log_atTop.eventually (TypeII.eventually_mul_log_rpow_le
      ((|Real.log D| + 1) / c) 20 _ <| sub_pos.2 ha₁),
    Real.tendsto_log_atTop.eventually_ge_atTop (Real.exp 1)] with x h₁ hL
  have hL1 := le_trans (Real.one_le_exp <| by norm_num) hL
  have hL0 : 0 < Real.log x := by linarith
  set L := Real.log x
  have hT1 : 1 ≤ Real.log L := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hL
  have hT20 : 0 < Real.log L ^ 20 := by positivity
  rcases le_or_gt D 0 with hD | hD
  · have : D * Real.exp (L ^ a) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hD <| by positivity
    linarith [Real.exp_pos (c * L / Real.log L ^ 20)]
  -- `T²⁰ (|log D| + 1) L^a ≤ c L`
  have h₂ : (|Real.log D| + 1) * Real.log L ^ 20 ≤ c * L ^ (1 - a) := by
    have h₁' : (|Real.log D| + 1) / c * Real.log L ^ (20 : ℕ) ≤ L ^ (1 - a) := by
      rw [← Real.rpow_natCast]
      exact_mod_cast h₁
    exact le_of_eq_of_le (by field_simp)
      <| mul_le_mul_of_nonneg_left h₁' hc.le
  have h₃ : Real.log D + L ^ a ≤ c * L / Real.log L ^ 20 := by
    rw [le_div_iff₀ hT20]
    have hlD : Real.log D ≤ |Real.log D| := le_abs_self _
    have : (Real.log D + L ^ a) * Real.log L ^ 20 ≤
        (|Real.log D| + 1) * L ^ a * Real.log L ^ 20 := by
      gcongr
      nlinarith [mul_nonneg (abs_nonneg <| Real.log D) (sub_nonneg.2 <| Real.one_le_rpow hL1 ha)]
    calc _ ≤ (|Real.log D| + 1) * Real.log L ^ 20 * L ^ a := le_of_le_of_eq this <| by ring
      _ ≤ c * L ^ (1 - a) * L ^ a := by gcongr
      _ = _ := by rw [mul_assoc, show L ^ (1 - a) * L ^ a = L by rw [← Real.rpow_add hL0]; ring_nf; exact Real.rpow_one L]
  exact le_of_eq_of_le (by
        rw [Real.exp_add, Real.exp_log hD])
    <| Real.exp_le_exp.2 h₃

/-- Eventually `D exp(L / T²²) ≤ exp(c L / T²⁰)`, for `c > 0`. -/
theorem eventually_mul_exp_div_le_margin :
    ∀ᶠ x : ℝ in atTop,
      D * Real.exp (Real.log x / Real.log (Real.log x) ^ 22) ≤
        Real.exp (c * Real.log x / Real.log (Real.log x) ^ 20) := by
  filter_upwards [Real.tendsto_log_atTop.eventually (TypeII.eventually_mul_log_rpow_le
      |Real.log D| 22 _ one_pos),
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop
      (Real.sqrt (2 / c) + 1),
    Real.tendsto_log_atTop.eventually_gt_atTop 0] with x h₁ hT hL0
  simp only [Function.comp_apply, Real.rpow_one] at h₁ hT
  set L := Real.log x
  set T := Real.log L
  have hT1 : 1 ≤ T := le_trans (by linarith [Real.sqrt_nonneg (2 / c)]) hT
  rcases le_or_gt D 0 with hD | hD
  · have : D * Real.exp (L / T ^ 22) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hD <| by positivity
    linarith [Real.exp_pos (c * L / T ^ 20)]
  -- `c T² ≥ 2`
  have hcT : 2 ≤ c * T ^ 2 := by
    have hs : Real.sqrt (2 / c) ≤ T := by linarith
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2
    rw [Real.sq_sqrt <| by positivity, div_le_iff₀ hc] at h
    linarith
  have h₃ : Real.log D + L / T ^ 22 ≤ c * L / T ^ 20 := by
    have e₂ : c * L / T ^ 20 = c * T ^ 2 * (L / T ^ 22) := by
      field_simp
    have hpos : 0 ≤ L / T ^ 22 := by positivity
    have hD' : Real.log D ≤ L / T ^ 22 := by
      rw [le_div_iff₀ <| by positivity]
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity) |>.trans <| by
        rw [← Real.rpow_natCast]
        exact_mod_cast h₁
    rw [e₂]
    nlinarith
  exact le_of_eq_of_le (by
        rw [Real.exp_add, Real.exp_log hD])
    <| Real.exp_le_exp.2 h₃

end

/-!
# Pointwise bounds for the tuple coefficient

The coefficient `c(u) = 𝒲(u) 𝒜_B(u) W_{S'}^b(u)` of the tuple part (PD (6.31), (6.32)) is
`≤ L^{C_U}` for `1 ≤ u ≤ x²`, with `C_U` depending on the fixed data only
(`blueprint/two_sided_correlation.md` §2 U7, U9 and §6.3 E5). The bounds `0 ≤ 𝒲 ≤ L` (U7) and
`|W_S^b(n)| ≤ L^{C_W}` (U9) are in `Setup.lean`; here

* `abs_sum_filter_prod_dvd_le`: `|𝒜_B(n)| ≤ ω(n)^d`, with `ω(n) ≤ 2 log n`.
-/

/-! ### The weighted slot count (E5) -/

section
open Finset

/-- `ω(n) ≤ 2 log n` for `n ≥ 1`: the product of the prime factors divides `n`. -/
theorem card_primeFactors_le {n : ℕ} (hn : 1 ≤ n) :
    (#n.primeFactors : ℝ) ≤ 2 * Real.log n := by
  have h₁ : 2 ^ #n.primeFactors ≤ ∏ p ∈ n.primeFactors, p :=
    pow_card_le_prod _ _ _ fun p hp => Nat.prime_of_mem_primeFactors hp |>.two_le
  have h : ((2 ^ #n.primeFactors : ℕ) : ℝ) ≤ n := by exact_mod_cast h₁.trans <| Nat.le_of_dvd hn <| Nat.prod_primeFactors_dvd n
  have hlog := Real.log_le_log (by positivity) h
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at hlog
  have h2 := Real.log_two_gt_d9
  nlinarith [Nat.cast_nonneg (α := ℝ) #n.primeFactors]

/-- `|∑_{Q ∈ ∏ F_i, ∏ Q ∣ n} B(Q)| ≤ ω(n)^d` for prime slots `F_i`, `|B| ≤ 1` and `n ≥ 1`:
every entry of such a `Q` is a prime factor of `n`. -/
theorem abs_sum_filter_prod_dvd_le {d : ℕ} (F : Fin d → Finset ℕ)
    (hF : ∀ i, ∀ p ∈ F i, p.Prime) (Bc : (Fin d → ℕ) → ℝ) (hBc : ∀ Q, |Bc Q| ≤ 1) {n : ℕ}
    (hn : 1 ≤ n) :
    |∑ Q ∈ (Fintype.piFinset F) with ∏ i, Q i ∣ n, Bc Q| ≤ (#n.primeFactors : ℝ) ^ d := by
  have hsub : (Fintype.piFinset F).filter (∏ i, · i ∣ n) ⊆
      Fintype.piFinset fun _ : Fin d => n.primeFactors := by
    intro Q hQ
    rw [mem_filter, Fintype.mem_piFinset] at hQ
    rw [Fintype.mem_piFinset]
    intro i
    exact Nat.mem_primeFactors.2 ⟨hF i _ <| hQ.1 i,
      (dvd_prod_of_mem Q (mem_univ i)).trans hQ.2, by omega⟩
  have hcard := card_le_card hsub
  rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin] at hcard
  refine (abs_sum_le_sum_abs _ _).trans <| (sum_le_sum fun Q _ => hBc Q).trans ?_
  rw [sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast hcard

end

/-!
# The mean square of one box (tuple part)

S15–S18 of `blueprint/two_sided_correlation.md` §§6.3–6.6 for one box, one pair of classes
and one character (PD (6.35)–(6.38)). The box polynomial is
`G(τ) = P_s(τ) · (P/Y) P_l(τ) R(τ)` with
`P_s = (PV)⁻¹ ∑_{p_s ∈ (P, 2P]} p_s^{iτ}`, `P_l = ∑_{p_l ∈ (lo, hi]} χ(p_l) p_l^{iτ}` and
`R = ∑_{u ∈ (R, 2R]} c_u u^{iτ}`; the scales satisfy `PNR ≤ 2Y`.

* `boxMeanValue_le`: the mean value of `Q = (P/Y) P_l R`, collapsed at scale `4NR`, over an
  interval of length `≤ 2T₀` is `≤ L^{2C_U + 5}` (the coefficients are `≤ (P/Y) L^{C_U} ω(n)`).
* `integral_boxPoly_le`: the trivial bound `∫ |G|² ≤ (2/v₋)² L^{2C_U + 5}`, since
  `|P_s| ≤ 2/v₋`.

The bound under AP1 and AP2, `eventually_integral_boxPoly_le_of_twist`, is in
`Tuple/Sparse.lean`.
-/

open Filter Finset

/-- The polynomial of one box, `G = P_s · (P/Y) P_l R`. -/
noncomputable def boxPoly (Y P V : ℝ) (sP spN uR : Finset ℕ) {k : ℕ}
    (χ : DirichletCharacter ℂ k) (c : ℕ → ℂ) (τ : ℝ) : ℂ :=
  (∑ p ∈ sP, (((P * V)⁻¹ : ℝ) : ℂ) * (p : ℂ) ^ ((τ : ℂ) * Complex.I)) *
    (((P / Y : ℝ) : ℂ) * ((∑ p ∈ spN, χ p * (p : ℂ) ^ ((τ : ℂ) * Complex.I)) *
      ∑ u ∈ uR, c u * (u : ℂ) ^ ((τ : ℂ) * Complex.I)))

/-- The box polynomial is continuous when its sets avoid `0`. -/
theorem continuous_boxPoly {Y P V : ℝ} {sP spN uR : Finset ℕ} (hsP : ∀ n ∈ sP, 0 < n)
    (hspN : ∀ n ∈ spN, 0 < n) (huR : ∀ n ∈ uR, 0 < n) {k : ℕ} (χ : DirichletCharacter ℂ k)
    (c : ℕ → ℂ) : Continuous <| boxPoly Y P V sP spN uR χ c :=
  continuous_sum_cpow (fun n hn => hsP n hn |>.ne') _ |>.mul <| continuous_const.mul
    <| continuous_sum_cpow (fun n hn => hspN n hn |>.ne') _ |>.mul
      <| continuous_sum_cpow (fun n hn => huR n hn |>.ne') _

/-- `|c_l| ≤ U V ω(l)` for the coefficient `c_l = ∑_{mn = l} u_m v_n` of a product whose first
factor is supported on primes, `l ≠ 0`: `m` is a prime factor of `l`, and it determines `n`. -/
theorem norm_mulCoeff_le_primeFactors {I₁ I₂ : Finset ℕ} (hI₁ : ∀ m ∈ I₁, m.Prime)
    {u v : ℕ → ℂ} {U V : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V) (hu : ∀ m ∈ I₁, ‖u m‖ ≤ U)
    (hv : ∀ n ∈ I₂, ‖v n‖ ≤ V) {l : ℕ} (hl : l ≠ 0) :
    ‖OneSided.mulCoeff I₁ I₂ u v l‖ ≤ U * V * #l.primeFactors := by
  have hcard : #{mn ∈ I₁ ×ˢ I₂ | mn.1 * mn.2 = l} ≤ #l.primeFactors := by
    refine card_le_card_of_injOn Prod.fst (fun mn hmn => ?_) fun mn hmn mn' hmn' h => ?_
    · rw [mem_coe, mem_filter, mem_product] at hmn
      exact Nat.mem_primeFactors.2 ⟨hI₁ _ hmn.1.1, ⟨mn.2, hmn.2.symm⟩, hl⟩
    · rw [mem_coe, mem_filter, mem_product] at hmn hmn'
      exact Prod.ext h <| Nat.eq_of_mul_eq_mul_left (hI₁ _ hmn.1.1).pos <| by rw [hmn.2, h, hmn'.2]
  unfold OneSided.mulCoeff
  refine norm_sum_le _ _ |>.trans ?_
  calc _
      ≤ ∑ mn ∈ I₁ ×ˢ I₂ with mn.1 * mn.2 = l, U * V := by
        refine sum_le_sum fun mn hmn => ?_
        rw [mem_filter, mem_product] at hmn
        rw [norm_mul]
        bound
    _ = #{mn ∈ I₁ ×ˢ I₂ | mn.1 * mn.2 = l} * (U * V) := by simp
    _ ≤ #l.primeFactors * (U * V) := by
        gcongr
    _ = _ := by ring

/-- `(P/Y) P_l R = Q` is the Dirichlet polynomial of length `N₁ N₂` with coefficients
`mulCoeff`, for `spN ⊆ [1, N₁]` and `uR ⊆ [1, N₂]`. -/
theorem mul_sum_mul_sum_eq {spN uR : Finset ℕ} {N₁ N₂ : ℕ}
    (h₁ : ∀ m ∈ spN, 1 ≤ m ∧ m ≤ N₁) (h₂ : ∀ n ∈ uR, 1 ≤ n ∧ n ≤ N₂) (z : ℂ) {k : ℕ}
    (χ : DirichletCharacter ℂ k) (c : ℕ → ℂ) (τ : ℝ) :
    z * ((∑ p ∈ spN, χ p * (p : ℂ) ^ ((τ : ℂ) * Complex.I)) *
        ∑ u ∈ uR, c u * (u : ℂ) ^ ((τ : ℂ) * Complex.I)) =
      ∑ n ∈ Icc 1 <| N₁ * N₂, OneSided.mulCoeff spN uR (z * χ ·) c n *
        (n : ℂ) ^ ((τ : ℂ) * Complex.I) := by
  rw [← OneSided.sum_mul_sum_eq h₁ h₂, ← mul_assoc]
  congr 1
  rw [mul_sum]
  simp_rw [mul_assoc]

/-- **The mean value of one box.** For `Q(τ) = ∑_{n ≤ N_q} q_n n^{iτ}` with
`|q_n| ≤ (P/Y) L^{C_U} · 2 log n`, `N_q ≤ 4NR`, `PNR ≤ 2Y`, `log N_q ≤ 2L` and
`(τ₂ - τ₁) P ≤ Y`: `(τ₂ - τ₁ + 8N_q(1 + log N_q)) ∑ |q_n|² ≤ L^{2C_U + 5}` once `L ≥ 160`. -/
theorem boxMeanValue_le {L Y P N R CU τ₁ τ₂ : ℝ} (hL : 160 ≤ L) (hY : 0 < Y) (hP : 0 < P)
    (hPNR : P * N * R ≤ 2 * Y) {Nq : ℕ} (hNq : (Nq : ℝ) ≤ 4 * N * R)
    (hlog : Real.log Nq ≤ 2 * L) (h₁₂ : τ₁ ≤ τ₂) (hτ : (τ₂ - τ₁) * P ≤ Y) {cq : ℕ → ℂ}
    (hcq : ∀ n ∈ Icc 1 Nq, ‖cq n‖ ≤ P / Y * L ^ CU * (2 * Real.log n)) :
    (τ₂ - τ₁ + 8 * Nq * (1 + Real.log Nq)) * ∑ n ∈ Icc 1 Nq, ‖cq n‖ ^ 2 ≤
      L ^ (2 * CU + 5) := by
  have hL0 : 0 < L := by linarith
  set B := P / Y * L ^ CU * (4 * L) with hB
  have hB0 : 0 ≤ B := by positivity
  -- `∑ |q_n|² ≤ N_q B²`
  have hsum : ∑ n ∈ Icc 1 Nq, ‖cq n‖ ^ 2 ≤ Nq * B ^ 2 := by
    calc ∑ n ∈ Icc 1 Nq, ‖cq n‖ ^ 2 ≤ ∑ _n ∈ Icc 1 Nq, B ^ 2 := by
          refine sum_le_sum fun n hn => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
          refine hcq n hn |>.trans <| mul_le_mul_of_nonneg_left ?_ <| by positivity
          have : Real.log n ≤ Real.log Nq :=
            Real.log_le_log (by exact_mod_cast mem_Icc.1 hn |>.1) <| by exact_mod_cast mem_Icc.1 hn |>.2
          linarith
      _ = Nq * B ^ 2 := by simp
  -- `N_q (P/Y) ≤ 8` and `N_q (P/Y)² ≤ 8 P/Y`
  have hNqP : (Nq : ℝ) * (P / Y) ≤ 8 := by
    rw [mul_div_assoc', div_le_iff₀ hY]
    nlinarith [Nat.cast_nonneg (α := ℝ) Nq]
  have hPY : 0 ≤ P / Y := by positivity
  set W := L ^ CU * (4 * L) with hW
  have hBW : B = P / Y * W := by rw [hB, hW]; ring
  have hW2 : W ^ 2 = 16 * L ^ (2 * CU + 2) := by
    rw [hW, mul_pow, show (L ^ CU) ^ 2 = L ^ (2 * CU) by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
      ring_nf, Real.rpow_add hL0, Real.rpow_two]
    ring
  -- the two terms
  have h₁ : (τ₂ - τ₁) * (Nq * B ^ 2) ≤ 8 * W ^ 2 := by
    rw [hBW]
    have : (τ₂ - τ₁) * (Nq * (P / Y * W) ^ 2) = (τ₂ - τ₁) * (P / Y) * (Nq * (P / Y)) * W ^ 2 :=
      by ring
    rw [this]
    have hτ' : (τ₂ - τ₁) * (P / Y) ≤ 1 := by
      rw [mul_div_assoc', div_le_one hY]
      exact hτ
    have : 0 ≤ (τ₂ - τ₁) * (P / Y) := mul_nonneg (by linarith) hPY
    have :=
      mul_le_mul hτ' hNqP (by positivity) zero_le_one
    nlinarith [sq_nonneg W]
  have h₂ : 8 * Nq * (1 + Real.log Nq) * (Nq * B ^ 2) ≤ 512 * (1 + 2 * L) * W ^ 2 := by
    rw [hBW]
    have : 8 * Nq * (1 + Real.log Nq) * (Nq * (P / Y * W) ^ 2) =
        8 * (1 + Real.log Nq) * (Nq * (P / Y)) ^ 2 * W ^ 2 := by ring
    rw [this]
    have hsq : (Nq * (P / Y)) ^ 2 ≤ 64 := by
      have : 0 ≤ (Nq : ℝ) * (P / Y) := by positivity
      nlinarith
    have : 8 * (1 + Real.log Nq) * (Nq * (P / Y)) ^ 2 ≤ 8 * (1 + 2 * L) * 64 :=
      mul_le_mul (by linarith) hsq (by positivity) <| by positivity
    nlinarith [sq_nonneg W]
  have hL5 : L ^ (2 * CU + 5) = L ^ (2 * CU + 2) * L ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hL0]
    norm_num
    ring_nf
  calc _ ≤ 8 * W ^ 2 + 512 * (1 + 2 * L) * W ^ 2 :=
      le_trans (mul_le_mul_of_nonneg_left hsum <| by positivity) <| by linarith
    _ = (8 + 512 * (1 + 2 * L)) * 16 * L ^ (2 * CU + 2) := by rw [hW2]; ring
    _ ≤ _ := by
        rw [hL5]
        have : (8 + 512 * (1 + 2 * L)) * 16 ≤ L ^ 3 := by
          have : (160 : ℝ) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (by norm_num) hL 2
          nlinarith
        nlinarith

/-- `|P_s| ≤ 2/v₋` for primes in `(P, 2P]`, `P ≥ 1` and `V ≥ v₋ > 0`. -/
theorem norm_smallPoly_le {P V vlo : ℝ} (hP : 1 ≤ P) (hvlo : 0 < vlo) (hV : vlo ≤ V)
    {sP : Finset ℕ} (hsP : ∀ p ∈ sP, p.Prime ∧ P < p ∧ (p : ℝ) ≤ 2 * P) (τ : ℝ) :
    ‖∑ p ∈ sP, (((P * V)⁻¹ : ℝ) : ℂ) * (p : ℂ) ^ ((τ : ℂ) * Complex.I)‖ ≤ 2 / vlo := by
  have hP0 : 0 < P := by linarith
  have hV0 : 0 < V := by linarith
  have hcard :=
    Nat.cast_le.2 (card_le_card fun p hp => by
      obtain ⟨-, h₁, h₂⟩ := hsP p hp
      rw [mem_Ioc]
      exact ⟨Nat.floor_lt hP0.le |>.2 h₁, Nat.le_floor h₂⟩) |>.trans <| card_Ioc_floor_le hP0.le
  refine norm_sum_le _ _ |>.trans ?_
  calc _
      = #sP * (P * V)⁻¹ := by
        rw [card_eq_sum_ones, Nat.cast_sum, sum_mul]
        refine sum_congr rfl fun p hp => ?_
        rw [norm_mul, norm_natCast_cpow_ofReal_mul_I (hsP p hp).1.pos, Complex.norm_real,
          Real.norm_of_nonneg <| by positivity]
        simp
    _ ≤ (P + 1) * (P * V)⁻¹ := by gcongr
    _ ≤ _ := by
        rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) hvlo]
        nlinarith

/-- The data of one box, as hypotheses: `P ∈ [e^{L^{0.27}}/2, e^{L^{0.36}}]`,
`N, R ∈ [exp(L/T²²), x]`, `(lo, hi] ⊂ [N, 2N]`, `PNR ≤ 2Y`, `V ≥ v₋`, the small primes in
`(P, 2P]`, `uR ⊂ (⌊R⌋, ⌊2R⌋]` and `|c| ≤ L^{C_U}` on `uR`. -/
structure BoxData (x Cm CU vlo Y P N R V lo hi : ℝ) (sP uR : Finset ℕ) (k : ℕ)
    (c : ℕ → ℂ) : Prop where
  hY₁ : x * Real.exp (Real.log x ^ᵣ 0.38) ≤ Y
  hY₂ : Y ≤ x * Real.exp (Real.log x ^ᵣ 0.47)
  hP₁ : Real.exp (Real.log x ^ᵣ 0.27) / 2 ≤ P
  hP₂ : P ≤ Real.exp (Real.log x ^ᵣ 0.36)
  hN₁ : Real.exp (Real.log x / Real.log (Real.log x) ^ 22) ≤ N
  hN₂ : N ≤ x
  hlo : N ≤ lo
  hhi : hi ≤ 2 * N
  hR₁ : Real.exp (Real.log x / Real.log (Real.log x) ^ 22) ≤ R
  hR₂ : R ≤ x
  hPNR : P * N * R ≤ 2 * Y
  hV : vlo ≤ V
  hk₁ : 1 ≤ k
  hk₂ : (k : ℝ) ≤ Real.log x ^ Cm
  hsP : ∀ p ∈ sP, p.Prime ∧ P < p ∧ (p : ℝ) ≤ 2 * P
  huR : uR ⊆ Ioc ⌊R⌋₊ ⌊2 * R⌋₊
  hc : ∀ u ∈ uR, ‖c u‖ ≤ Real.log x ^ CU

/-- `⌊a⌋₊ ≤ b` for `a ≤ b` and `b ≥ 0`. -/
theorem natFloor_le_of_le {a b : ℝ} (h : a ≤ b) (hb : 0 ≤ b) : (⌊a⌋₊ : ℝ) ≤ b := by
  rcases le_or_gt 0 a with ha | ha
  · exact Nat.floor_le ha |>.trans h
  · rw [Nat.floor_of_nonpos ha.le, Nat.cast_zero]
    exact hb

/-- The growth facts of one box: `L ≥ 160`, `x ≥ 2`, `4 L^{C_m + 2} e^{L^{0.36}} ≤ e^{L^{0.38}}`
(so `4 T₀ P ≤ Y`), `16 e^{L^{0.47}} ≤ x` (so `log(8Y/P) ≤ 2L`) and `L^{C_m + 3} ≤ x`. -/
def BoxScales (Cm x : ℝ) : Prop :=
  160 ≤ Real.log x ∧ 2 ≤ x ∧
    4 * Real.log x ^ (Cm + 2) * Real.exp (Real.log x ^ᵣ 0.36) ≤
      Real.exp (Real.log x ^ᵣ 0.38) ∧
    16 * Real.exp (Real.log x ^ᵣ 0.47) ≤ x ∧ Real.log x ^ (Cm + 3) ≤ x

/-- The growth facts of one box hold eventually. -/
theorem eventually_boxScales (Cm : ℝ) : ∀ᶠ x : ℝ in atTop, BoxScales Cm x := by
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 160, eventually_ge_atTop 2,
    eventually_mul_rpow_mul_exp_le_exp (by norm_num : (0 : ℝ) ≤ 0.36)
      (by norm_num : (0.36 : ℝ) < 0.38) (Cm + 2) 4,
    eventually_mul_rpow_mul_exp_le_exp (by norm_num : (0 : ℝ) ≤ 0.47)
      (by norm_num : (0.47 : ℝ) < 1) 0 16,
    eventually_log_rpow_le_self (Cm + 3), eventually_gt_atTop 0] with x hL hx h₁ h₂ h₃ hx0
  refine ⟨hL, hx, h₁, ?_, h₃⟩
  rw [Real.rpow_zero, mul_one, Real.rpow_one, Real.exp_log hx0] at h₂
  exact h₂

/-- The scales of one box: `T₀ ≥ 1`, `4 T₀ P ≤ Y`, `2 T₀ ≤ x³`, `Y ≤ x²` and
`log N_q ≤ 2L` for `N_q ≤ 4NR`. -/
theorem boxScales_of {x Cm CU vlo Y P N R V lo hi : ℝ} {sP uR : Finset ℕ} {k : ℕ} {c : ℕ → ℂ}
    (hCm : 0 ≤ Cm) (hd : BoxData x Cm CU vlo Y P N R V lo hi sP uR k c)
    (hs : BoxScales Cm x) :
    1 ≤ x * Real.log x ^ (Cm + 2) ∧ 4 * (x * Real.log x ^ (Cm + 2)) * P ≤ Y ∧
      2 * (x * Real.log x ^ (Cm + 2)) ≤ x ^ 3 ∧ Y ≤ x ^ 2 ∧
      ∀ Nq : ℕ, (Nq : ℝ) ≤ 4 * N * R → Real.log Nq ≤ 2 * Real.log x := by
  obtain ⟨hL, hx, h₁, h₂, h₃⟩ := hs
  set L := Real.log x
  have hx0 : 0 < x := by linarith
  have hLC : 1 ≤ L ^ (Cm + 2) := Real.one_le_rpow (by linarith) <| by linarith
  have hLC' : L ^ (Cm + 2) ≤ x := by
    refine le_trans (Real.rpow_le_rpow_of_exponent_le (by linarith) <| by linarith) h₃
  have he₁ : 1 ≤ Real.exp (L ^ᵣ 0.27) := Real.one_le_exp <| by positivity
  have hP0 := lt_of_lt_of_le (by positivity) hd.hP₁
  have hexp : Real.exp (L ^ᵣ 0.47) ≤ x := by
    have := Real.exp_pos (L ^ᵣ 0.47)
    linarith
  refine ⟨by nlinarith, ?_, ?_, ?_, ?_⟩
  · exact le_trans (le_of_le_of_eq (mul_le_mul_of_nonneg_left hd.hP₂ <| by positivity) <| by ring) <| le_trans (mul_le_mul_of_nonneg_left h₁ hx0.le) hd.hY₁
  · have : 2 * (x * L ^ (Cm + 2)) ≤ 2 * (x * x) := by gcongr
    have : 2 * (x * x) ≤ x ^ 3 := by nlinarith
    linarith
  · exact le_trans hd.hY₂ <| le_of_le_of_eq (mul_le_mul_of_nonneg_left hexp hx0.le) <| by ring
  · intro Nq hNq
    rcases Nat.eq_zero_or_pos Nq with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero]
      positivity
    have hNR : 4 * N * R ≤ 8 * Y / P := by
      rw [le_div_iff₀ hP0]
      nlinarith [hd.hPNR]
    have hYP : 8 * Y / P ≤ x ^ 2 := by
      rw [div_le_iff₀ hP0]
      have : x * Real.exp (L ^ᵣ 0.47) * 16 ≤ x * x := by nlinarith
      nlinarith [hd.hY₂, hd.hP₁]
    rw [show 2 * L = Real.log (x ^ 2) by rw [Real.log_pow]; push_cast; ring]
    gcongr <;> linarith

/-- The collapsed coefficients `q_n` of `Q = (P/Y) P_l R`. -/
noncomputable def boxCoeff (Y P : ℝ) (spN uR : Finset ℕ) {k : ℕ} (χ : DirichletCharacter ℂ k)
    (c : ℕ → ℂ) : ℕ → ℂ :=
  OneSided.mulCoeff spN uR (fun p => ((P / Y : ℝ) : ℂ) * χ p) c

variable {x Cm CU vlo Y P N R V lo hi : ℝ} {sP uR : Finset ℕ} {k : ℕ} {c : ℕ → ℂ}

section
variable (hCm : 0 ≤ Cm) (hd : BoxData x Cm CU vlo Y P N R V lo hi sP uR k c)
  (hs : BoxScales Cm x) (χ : DirichletCharacter ℂ k)
include hd

/-- `G = P_s Q` with `Q = ∑_{n ≤ N_q} q_n n^{iτ}`, `N_q = ⌊hi⌋ ⌊2R⌋`. -/
theorem boxPoly_eq (τ : ℝ) :
    boxPoly Y P V sP (Ioc ⌊lo⌋₊ ⌊hi⌋₊ |>.filter Nat.Prime) uR χ c τ =
      (∑ p ∈ sP, (((P * V)⁻¹ : ℝ) : ℂ) * (p : ℂ) ^ ((τ : ℂ) * Complex.I)) *
        ∑ n ∈ Icc 1 <| ⌊hi⌋₊ * ⌊2 * R⌋₊,
          boxCoeff Y P (Ioc ⌊lo⌋₊ ⌊hi⌋₊ |>.filter Nat.Prime) uR χ c n *
            (n : ℂ) ^ ((τ : ℂ) * Complex.I) := by
  rw [boxPoly, boxCoeff, mul_sum_mul_sum_eq]
  · grind
  · intro n hn
    have := hd.huR hn
    rw [mem_Ioc] at this
    omega

include hCm hs in
/-- The mean value of `Q` over an interval of length `≤ 4T₀` is `≤ L^{2C_U + 5}`. -/
theorem boxMeanValue_le' {τ₁ τ₂ : ℝ} (h₁₂ : τ₁ ≤ τ₂)
    (hlen : τ₂ - τ₁ ≤ 4 * (x * Real.log x ^ (Cm + 2))) :
    (τ₂ - τ₁ + 8 * (⌊hi⌋₊ * ⌊2 * R⌋₊ : ℕ) * (1 + Real.log (⌊hi⌋₊ * ⌊2 * R⌋₊ : ℕ))) *
        ∑ n ∈ Icc 1 <| ⌊hi⌋₊ * ⌊2 * R⌋₊,
          ‖boxCoeff Y P (Ioc ⌊lo⌋₊ ⌊hi⌋₊ |>.filter Nat.Prime) uR χ c n‖ ^ 2 ≤
      Real.log x ^ (2 * CU + 5) := by
  obtain ⟨hT₀, hT₀P, -, -, hlog⟩ := boxScales_of hCm hd hs
  have hL := hs.1
  have hx0 : 0 < x := by linarith [hs.2.1]
  have hP0 := lt_of_lt_of_le (by positivity) hd.hP₁
  have hY0 := lt_of_lt_of_le (by positivity) hd.hY₁
  have hN0 := lt_of_lt_of_le (Real.exp_pos _) hd.hN₁
  have hR0 := lt_of_lt_of_le (Real.exp_pos _) hd.hR₁
  have hNq : ((⌊hi⌋₊ * ⌊2 * R⌋₊ : ℕ) : ℝ) ≤ 4 * N * R := by
    push_cast
    exact le_of_le_of_eq (mul_le_mul (natFloor_le_of_le hd.hhi <| by positivity) (Nat.floor_le <| by positivity) (Nat.cast_nonneg _) <| by positivity) <| by ring
  refine boxMeanValue_le hL hY0 hP0 hd.hPNR hNq (hlog _ hNq) h₁₂ ?_ ?_
  · nlinarith
  · intro n hn
    have hn0 : n ≠ 0 := by rw [mem_Icc] at hn; omega
    refine norm_mulCoeff_le_primeFactors (U := P / Y) (V := Real.log x ^ CU)
      (fun m hm => mem_filter.1 hm |>.2) (by positivity) (by positivity) (fun m _ => ?_)
      hd.hc hn0 |>.trans ?_
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg <| by positivity]
      exact mul_le_of_le_one_right (by positivity) <| DirichletCharacter.norm_le_one χ _
    · exact mul_le_mul_of_nonneg_left (card_primeFactors_le <| Nat.one_le_iff_ne_zero.2 hn0)
        (by positivity : 0 ≤ P / Y * Real.log x ^ CU)

end

/-- **The trivial bound of one box.** `∫_{τ₁}^{τ₂} |G|² ≤ (2/v₋)² L^{2C_U + 5}` for
`τ₂ - τ₁ ≤ 4T₀`, since `|P_s| ≤ 2/v₋`. -/
theorem integral_boxPoly_le (hvlo : 0 < vlo) (hCm : 0 ≤ Cm)
    (hd : BoxData x Cm CU vlo Y P N R V lo hi sP uR k c) (hs : BoxScales Cm x)
    (χ : DirichletCharacter ℂ k) {τ₁ τ₂ : ℝ} (h₁₂ : τ₁ ≤ τ₂)
    (hlen : τ₂ - τ₁ ≤ 4 * (x * Real.log x ^ (Cm + 2))) :
    ∫ τ in τ₁..τ₂, ‖boxPoly Y P V sP (Ioc ⌊lo⌋₊ ⌊hi⌋₊ |>.filter Nat.Prime) uR χ c τ‖ ^ 2 ≤
      (2 / vlo) ^ 2 * Real.log x ^ (2 * CU + 5) := by
  have hP1 : 1 ≤ P := le_trans (by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have : 2 ≤ Real.exp (Real.log x ^ᵣ 0.27) := by
      have h := Real.add_one_le_exp (Real.log x ^ᵣ 0.27)
      have : 1 ≤ Real.log x ^ᵣ 0.27 :=
        Real.one_le_rpow (by linarith [hs.1]) <| by norm_num
      linarith
    linarith) hd.hP₁
  set Nq := ⌊hi⌋₊ * ⌊2 * R⌋₊
  set cq := boxCoeff Y P (Ioc ⌊lo⌋₊ ⌊hi⌋₊ |>.filter Nat.Prime) uR χ c
  have hQ :=
    continuous_dirichletSum_Icc Nq cq |>.norm.pow 2
  have hG : Continuous fun τ : ℝ =>
      ‖boxPoly Y P V sP (Ioc ⌊lo⌋₊ ⌊hi⌋₊ |>.filter Nat.Prime) uR χ c τ‖ ^ 2 :=
    continuous_boxPoly (fun p hp => hd.hsP p hp |>.1.pos)
      (fun p hp => mem_filter.1 hp |>.2.pos)
      (fun u hu => by have := hd.huR hu; rw [mem_Ioc] at this; omega) χ c |>.norm.pow 2
  calc _
      ≤ ∫ τ in τ₁..τ₂, (2 / vlo) ^ 2 *
          ‖∑ n ∈ Icc 1 Nq, cq n * (n : ℂ) ^ ((τ : ℂ) * Complex.I)‖ ^ 2 := by
        refine intervalIntegral.integral_mono_on h₁₂ (hG.intervalIntegrable _ _)
          (hQ.const_mul _ |>.intervalIntegrable _ _) fun τ _ => ?_
        rw [boxPoly_eq hd, norm_mul, mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
          (norm_smallPoly_le hP1 hvlo hd.hV hd.hsP τ) 2) <| by positivity
    _ = _ :=
        intervalIntegral.integral_const_mul _ _
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (OneSided.integral_norm_dirichlet_sq_le Nq cq τ₁ τ₂ |>.trans
          ?_) <| by positivity
        apply boxMeanValue_le' <;> assumption

end Erdos408.TwoSided.TupleHigh
