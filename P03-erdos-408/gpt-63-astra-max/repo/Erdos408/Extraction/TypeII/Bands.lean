module

public import Erdos408.Extraction.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Erdos408.Mertens
public import Mathlib.Tactic.NormNum.Prime

/-!
# Growth comparisons for the extraction parameters

With `L = log x`, `T = log L` and `s = log T`, every loss in steps E4–E5 has
the shape `exp(A (s² + 1))`, which is `L^{o(1)}` because `s² = o(e^s) = o(T)`.
This file records that comparison, the size `T^{-21} ≤ γ ≤ 1` of the presieve
exponent, and the elementary limits used with them.
-/

@[expose] public section

namespace Erdos408.TypeII

section
open Filter Real

theorem tendsto_logLog : Tendsto logLog atTop atTop :=
  tendsto_log_atTop.comp tendsto_log_atTop

theorem tendsto_logLogLog : Tendsto logLogLog atTop atTop :=
  tendsto_log_atTop.comp tendsto_logLog

/-- `exp s = T` once `T > 0`. -/
theorem exp_logLogLog {x : ℝ} (h : 0 < logLog x) : Real.exp (logLogLog x) = logLog x :=
  Real.exp_log h

/-- `L^ε = exp(ε T)`. -/
theorem log_rpow_eq_exp {x : ℝ} (h : 0 < Real.log x) (ε : ℝ) :
    Real.log x ^ ε = Real.exp (ε * logLog x) := by
  rw [rpow_def_of_pos h, logLog, mul_comm]

section
variable (A : ℝ)

/-- Eventually `A ≤ s`. -/
theorem eventually_le_logLogLog : ∀ᶠ x : ℝ in atTop, A ≤ logLogLog x :=
  tendsto_logLogLog.eventually_ge_atTop A

/-- Eventually `A ≤ T`. -/
theorem eventually_le_logLog : ∀ᶠ x : ℝ in atTop, A ≤ logLog x :=
  tendsto_logLog.eventually_ge_atTop A

/-- Eventually `A ≤ L`. -/
theorem eventually_le_log : ∀ᶠ x : ℝ in atTop, A ≤ Real.log x :=
  tendsto_log_atTop.eventually_ge_atTop A

end

section
variable (A ε : ℝ) (hε : 0 < ε)
include hε

/-- The basic comparison: eventually `A (s² + 1) ≤ ε T`. -/
theorem eventually_sq_le_logLog :
    ∀ᶠ x : ℝ in atTop, A * (logLogLog x ^ 2 + 1) ≤ ε * logLog x := by
  have hlim := tendsto_pow_mul_exp_neg_atTop_nhds_zero 2 |>.comp tendsto_logLogLog
  have hA : 0 < |A| + 1 := by positivity
  filter_upwards [(hlim.eventually <| gt_mem_nhds <| show (0 : ℝ) < ε / (2 * (|A| + 1)) by positivity), eventually_le_logLogLog 1, eventually_le_logLog 1,
    eventually_le_logLog (2 * (|A| + 1) / ε)] with x hx hs hT hT'
  simp only [Function.comp] at hx
  have hTpos : 0 < logLog x := by linarith
  rw [Real.exp_neg, exp_logLogLog hTpos, ← div_eq_mul_inv, div_lt_iff₀ hTpos] at hx
  have hs2 : 1 ≤ logLogLog x ^ 2 := by nlinarith
  have hAA : A * (logLogLog x ^ 2 + 1) ≤ (|A| + 1) * (2 * logLogLog x ^ 2) := by
    have := le_abs_self A
    nlinarith
  have h2 : (|A| + 1) * (2 * logLogLog x ^ 2) ≤ ε * logLog x := by
    have := mul_lt_mul_of_pos_left hx <| show 0 < 2 * (|A| + 1) by positivity
    have hε' : 2 * (|A| + 1) * (ε / (2 * (|A| + 1)) * logLog x) = ε * logLog x := by
      field_simp
    nlinarith
  linarith

/-- `exp(A (s² + 1)) ≤ L^ε` eventually. -/
theorem eventually_exp_le_log_rpow :
    ∀ᶠ x : ℝ in atTop, Real.exp (A * (logLogLog x ^ 2 + 1)) ≤ Real.log x ^ ε := by
  filter_upwards [eventually_sq_le_logLog A ε hε, eventually_le_log 1] with x hx hL
  rw [log_rpow_eq_exp <| by linarith]
  exact Real.exp_le_exp.2 hx

end

/-- `T^A = exp(A s) ≤ exp(|A| (s² + 1))` once `s ≥ 0`. -/
theorem logLog_rpow_le_exp {x : ℝ} (hT : 0 < logLog x) (hs : 0 ≤ logLogLog x) (A : ℝ) :
    logLog x ^ A ≤ Real.exp (|A| * (logLogLog x ^ 2 + 1)) := by
  rw [rpow_def_of_pos hT]
  apply Real.exp_le_exp.2
  rw [show Real.log (logLog x) = logLogLog x from rfl]
  exact le_trans (mul_le_mul_of_nonneg_left (le_abs_self A) hs) <| le_of_le_of_eq (mul_le_mul_of_nonneg_right (by nlinarith) <| abs_nonneg A) <| mul_comm _ _

/-- `T^A ≤ L^ε` eventually. -/
theorem eventually_logLog_rpow_le (A ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, logLog x ^ A ≤ Real.log x ^ ε := by
  filter_upwards [eventually_exp_le_log_rpow |A| ε hε, eventually_le_logLog 1,
    eventually_le_logLogLog 0] with x hx hT hs
  exact logLog_rpow_le_exp (by linarith) hs A |>.trans hx

/-- The sieve depth is at most `2 (|C_h| s + 1)`. -/
theorem sieveDepth_le {Ch x : ℝ} (hs : 0 ≤ logLogLog x) :
    (sieveDepth Ch x : ℝ) ≤ 2 * (|Ch| * logLogLog x + 1) := by
  unfold sieveDepth
  push_cast
  have h1 := Nat.ceil_lt_add_one <| show 0 ≤ |Ch| * logLogLog x by positivity
  have h3 : (⌈Ch * logLogLog x⌉₊ : ℝ) ≤ ⌈|Ch| * logLogLog x⌉₊ := by exact_mod_cast (Nat.ceil_mono <| mul_le_mul_of_nonneg_right (le_abs_self Ch) hs)
  linarith

/-- The presieve exponent satisfies `T^{-21} ≤ γ ≤ 1` eventually. -/
theorem eventually_presieveExponent_bounds (c Ch : ℝ) (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, logLog x ^ᵣ (-21) ≤ presieveExponent c Ch x ∧
      presieveExponent c Ch x ≤ 1 := by
  filter_upwards [eventually_sq_le_logLog (4 * (8 * |Ch| + 11) / c) 1 one_pos,
    eventually_le_logLog c, eventually_le_logLog 1, eventually_le_logLogLog 0]
    with x hx hTc hT hs
  have hTpos : 0 < logLog x := by linarith
  have hd := sieveDepth_le (Ch := Ch) hs
  have hd0 : (0 : ℝ) ≤ sieveDepth Ch x := Nat.cast_nonneg _
  have hT20 : 0 < logLog x ^ 20 := by positivity
  unfold presieveExponent
  set h : ℝ := (sieveDepth Ch x : ℝ)
  constructor
  · -- `4h + 3 ≤ 8|C_h| s + 11 ≤ c T / 4`
    have hh : 4 * h + 3 ≤ c * logLog x / 4 := by
      have : 4 * (8 * |Ch| + 11) / c * (logLogLog x ^ 2 + 1) ≤ logLog x := by linarith
      rw [div_mul_eq_mul_div, div_le_iff₀ hc] at this
      have habs : 0 ≤ |Ch| := abs_nonneg _
      nlinarith
    rw [Real.rpow_neg hTpos.le, show (21 : ℝ) = ((21 : ℕ) : ℝ) by norm_num, rpow_natCast,
      div_div, div_div, inv_le_comm₀ (by positivity) <| by positivity, inv_div]
    have h4 : 4 * (4 * h + 3) ≤ c * logLog x := by linarith
    exact le_of_le_of_eq (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h4 hT20.le) hc.le) <| by field_simp
  · rw [div_div, div_div, div_le_one <| by positivity]
    have hT20' : logLog x ≤ logLog x ^ 20 := le_self_pow₀ hT <| by norm_num
    nlinarith

/-- `C L^r ≤ x^s` eventually, for `s > 0`. -/
theorem eventually_mul_log_rpow_le (C r s : ℝ) (hs : 0 < s) :
    ∀ᶠ x : ℝ in atTop, C * Real.log x ^ r ≤ x ^ s := by
  filter_upwards [(isLittleO_log_rpow_rpow_atTop r hs |>.bound <| show (0 : ℝ) < 1 / (|C| + 1) by
    positivity), eventually_ge_atTop 1, eventually_le_log 1] with x hx hx1 hL
  rw [Real.norm_of_nonneg <| by positivity, Real.norm_of_nonneg <| by positivity] at hx
  have hC : C ≤ |C| + 1 := by linarith [le_abs_self C]
  calc _ ≤ (|C| + 1) * (1 / (|C| + 1) * x ^ s) :=
      le_trans (mul_le_mul_of_nonneg_right hC <| by positivity) <| by gcongr
    _ = _ := by field_simp

/-- `L^a ≤ ε L^b` eventually, for `a < b` and `ε > 0`. -/
theorem eventually_log_rpow_le_mul (a b ε : ℝ) (hab : a < b) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, Real.log x ^ a ≤ ε * Real.log x ^ b := by
  have hlim : Tendsto (· ^ (b - a)) atTop atTop := tendsto_rpow_atTop <| by linarith
  filter_upwards [tendsto_log_atTop.eventually (hlim.eventually_ge_atTop <| 1 / ε),
    eventually_le_log 1] with x hx hL
  have hL0 : 0 < Real.log x := by linarith
  have : Real.log x ^ b = Real.log x ^ (b - a) * Real.log x ^ a := by
    rw [← Real.rpow_add hL0]; ring_nf
  rw [this]
  have hpos : 0 < Real.log x ^ a := by positivity
  have : 1 ≤ ε * Real.log x ^ (b - a) := by
    rw [div_le_iff₀ hε] at hx; linarith
  nlinarith

variable (k : ℕ) (A ε : ℝ) (hε : 0 < ε)
include hε

/-- The comparison with any fixed power of `s`: eventually `A (s^k + 1) ≤ ε T`. -/
theorem eventually_pow_le_logLog :
    ∀ᶠ x : ℝ in atTop, A * (logLogLog x ^ k + 1) ≤ ε * logLog x := by
  have hlim := tendsto_pow_mul_exp_neg_atTop_nhds_zero k |>.comp tendsto_logLogLog
  have hA : 0 < |A| + 1 := by positivity
  filter_upwards [(hlim.eventually <| gt_mem_nhds <| show (0 : ℝ) < ε / (2 * (|A| + 1)) by positivity), eventually_le_logLogLog 1, eventually_le_logLog 1,
    eventually_le_logLog (2 * (|A| + 1) / ε)] with x hx hs hT hT'
  simp only [Function.comp] at hx
  have hTpos : 0 < logLog x := by linarith
  rw [Real.exp_neg, exp_logLogLog hTpos, ← div_eq_mul_inv, div_lt_iff₀ hTpos] at hx
  have hsk : 1 ≤ logLogLog x ^ k := one_le_pow₀ hs
  have hAA : A * (logLogLog x ^ k + 1) ≤ (|A| + 1) * (2 * logLogLog x ^ k) := by
    have := le_abs_self A
    nlinarith
  have h2 : (|A| + 1) * (2 * logLogLog x ^ k) ≤ ε * logLog x := by
    have := mul_lt_mul_of_pos_left hx <| show 0 < 2 * (|A| + 1) by positivity
    have hε' : 2 * (|A| + 1) * (ε / (2 * (|A| + 1)) * logLog x) = ε * logLog x := by
      field_simp
    nlinarith
  linarith

/-- `exp(A (s^k + 1)) ≤ L^ε` eventually. -/
theorem eventually_exp_pow_le_log_rpow :
    ∀ᶠ x : ℝ in atTop, Real.exp (A * (logLogLog x ^ k + 1)) ≤ Real.log x ^ ε := by
  filter_upwards [eventually_pow_le_logLog k A ε hε, eventually_le_log 1] with x hx hL
  rw [log_rpow_eq_exp <| by linarith]
  exact Real.exp_le_exp.2 hx

end

/-!
# Bands and slots

Facts about the inert bands and the slot statistic used in E4.

* `bandWeight = q^{ω - 1} ω / V ≤ 1 / ((1 - q) V)`, by Bernoulli's inequality, and the
  harmonic mass of a band is `V ≥ 1/2` once `L^{0.1}` is large (Mertens).
* `markedWeight` over `K` bands is the product of the single-band weights.
* Bands whose exponents differ by `1/T` are disjoint, since `L^{1/T} = e > 2`.
* The slot statistic and the band weights of other bands are invariant under multiplying by
  a small prime.
* `0 ≤ f_𝔟(h) ≤ (2T²⁰/c)^{k+1}` for `1 ≤ h ≤ x²`, and `0 ≤ C_𝔟 ≤ (T + E)^{k+1}`.
-/

/-! ### Band weights -/

open Finset

theorem bandWeight_eq (q x a : ℝ) (n : ℕ) :
    bandWeight q x a n = q ^ ((primeCount (band x a) n : ℤ) - 1) *
      ((primeCount (band x a) n : ℝ) / harmonicMass (band x a)) := by
  simp [bandWeight, markedWeight]

section
variable {q : ℝ} (hq : 0 < q)
include hq

/-- `ω q^{ω - 1} ≤ 1 / (1 - q)` for `0 < q < 1`. -/
theorem zpow_mul_le (hq₁ : q < 1) (ω : ℕ) :
    q ^ ((ω : ℤ) - 1) * ω ≤ 1 / (1 - q) := by
  rcases Nat.eq_zero_or_pos ω with rfl | hω
  · simp only [Nat.cast_zero, mul_zero]; positivity
  obtain ⟨n, rfl⟩ : ∃ n, ω = n + 1 := ⟨ω - 1, by omega⟩
  rw [show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by push_cast; ring, zpow_natCast]
  -- Bernoulli: `(1/q)^n ≥ 1 + n (1/q - 1) ≥ (n + 1)(1 - q)`
  have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / q - 1 by
    have : 0 < 1 / q := by positivity
    linarith) n
  rw [add_sub_cancel, one_div_pow] at hb
  have hqn : 0 < q ^ n := by positivity
  have h1 : ((n + 1 : ℕ) : ℝ) * (1 - q) ≤ 1 + n * (1 / q - 1) := by
    have h1q : 1 - q ≤ 1 / q - 1 := by
      rw [le_sub_iff_add_le, le_div_iff₀ hq]
      nlinarith
    push_cast
    nlinarith
  have h2 := h1.trans hb
  rw [le_div_iff₀ hqn] at h2
  rw [le_div_iff₀ <| by linarith]
  nlinarith

theorem bandWeight_nonneg (x a : ℝ) (n : ℕ) : 0 ≤ bandWeight q x a n := by
  rw [bandWeight_eq]
  have : 0 ≤ harmonicMass (band x a) := sum_nonneg fun p _ => by positivity
  positivity

/-- `bandWeight ≤ 1 / ((1 - q) V)`. -/
theorem bandWeight_le (hq₁ : q < 1) (x a : ℝ) (n : ℕ)
    (hV : 0 < harmonicMass (band x a)) :
    bandWeight q x a n ≤ 1 / ((1 - q) * harmonicMass (band x a)) := by
  rw [bandWeight_eq]
  exact le_of_eq_of_le (by ring) <| le_of_le_of_eq (div_le_div_of_nonneg_right (zpow_mul_le hq hq₁ _) hV.le) <| by rw [div_div]

end

/-- `∏ q^{e_i} = q^{∑ e_i}` for `q ≠ 0`. -/
theorem prod_zpow_eq {ι : Type*} (s : Finset ι) {q : ℝ} (hq : q ≠ 0) (e : ι → ℤ) :
    ∏ i ∈ s, q ^ e i = q ^ (∑ i ∈ s, e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [prod_insert hi, sum_insert hi, ih, zpow_add₀ hq]

/-- The marked weight of `K` bands is the product of the single-band weights. -/
theorem markedWeight_eq_prod {q : ℝ} (hq : q ≠ 0) (x : ℝ) {K : ℕ} (a : Fin K → ℝ) (n : ℕ) :
    markedWeight Finset.univ q (fun c => band x <| a c) n = ∏ c, bandWeight q x (a c) n := by
  simp only [bandWeight_eq, markedWeight, prod_mul_distrib]
  congr 1
  rw [prod_zpow_eq _ hq]
  congr 1
  push_cast
  simp

/-! ### Harmonic mass and disjointness of bands -/

/-- A band has harmonic mass at least `1/2` once `L^{1/10}` is large. -/
theorem harmonicMass_band_ge : ∃ L₀ : ℝ, ∀ x a : ℝ, L₀ ≤ Real.log x → 1 / 10 ≤ a →
    1 / 2 ≤ harmonicMass (band x a) := by
  obtain ⟨E, hE0, hE⟩ := mertens_second
  refine ⟨(6 * E + 3) ^ᵣ 10, fun x a hL ha => ?_⟩
  have hL1 : 1 ≤ Real.log x := by
    have : (1 : ℝ) ≤ (6 * E + 3) ^ᵣ 10 := Real.one_le_rpow (by linarith) <| by norm_num
    linarith
  have hLa : 6 * E + 3 ≤ Real.log x ^ a := le_of_eq_of_le
      (by
          rw [← Real.rpow_mul <| by linarith]; norm_num)
      <| le_trans (Real.rpow_le_rpow (by positivity) hL <| by norm_num) <| Real.rpow_le_rpow_of_exponent_le hL1 ha
  set y := Real.exp <| Real.log x ^ a with hy
  have hy2 : 2 ≤ y := by
    have := Real.add_one_le_exp <| Real.log x ^ a
    linarith
  have hsub : primesIoc y (Real.exp <| 2 * Real.log x ^ a) ⊆ band x a := by
    intro p hp
    obtain ⟨hpp, hlo, hhi⟩ := mem_primesIoc.1 hp
    unfold band
    rw [mem_filter, mem_Icc]
    exact ⟨⟨Nat.ceil_le.2 hlo.le, Nat.le_floor hhi⟩, hpp⟩
  have hmass := hE y (Real.exp <| 2 * Real.log x ^ a) hy2 <| Real.exp_le_exp.2 <| by linarith
  rw [hy, Real.log_exp, Real.log_exp, mul_div_assoc, div_self <| by linarith, mul_one] at hmass
  have hlog2 : (2 : ℝ) / 3 < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hEdiv : E / Real.log x ^ a ≤ 1 / 6 := by
    rw [div_le_iff₀ <| by linarith]; linarith
  have h1 : Real.log 2 - E / Real.log x ^ a ≤
      ∑ p ∈ primesIoc y <| Real.exp <| 2 * Real.log x ^ a, (1 : ℝ) / p := by
    rw [abs_le] at hmass; linarith [hmass.1]
  have h2 : ∑ p ∈ primesIoc y <| Real.exp <| 2 * Real.log x ^ a, (1 : ℝ) / p ≤
      harmonicMass (band x a) :=
    sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => by positivity
  linarith

/-- Bands whose exponents differ by at least `1/T` are disjoint. -/
theorem band_disjoint {x a a' : ℝ} (hL : 1 < Real.log x) (h : a + 1 / logLog x ≤ a') :
    Disjoint (band x a) <| band x a' := by
  have hL0 : 0 < Real.log x := by linarith
  have hT := Real.log_pos hL
  have hgrow : 2 * Real.log x ^ a < Real.log x ^ a' := by
    have hLT : Real.log x ^ (1 / logLog x) = Real.exp 1 := by
      rw [Real.rpow_def_of_pos hL0]
      congr 1
      unfold logLog at hT ⊢
      field_simp
    calc _ < Real.exp 1 * Real.log x ^ a := by
          have := Real.exp_one_gt_d9
          have : 0 < Real.log x ^ a := by positivity
          nlinarith
      _ ≤ Real.log x ^ a' := le_of_eq_of_le (by
          rw [Real.rpow_add hL0, hLT, mul_comm]) <| Real.rpow_le_rpow_of_exponent_le hL.le h
  refine disjoint_left.2 fun p hp hp' => ?_
  unfold band at hp hp'
  rw [mem_filter, mem_Icc] at hp hp'
  have h1 :=
    Nat.le_floor_iff (by positivity) |>.1 hp.1.2
  have h2 := Nat.ceil_le.1 hp'.1.1
  have := Real.exp_lt_exp.2 hgrow
  linarith

/-! ### Invariance under a small prime -/

/-- Multiplying by a prime outside `S` does not change the number of primes of `S` dividing. -/
theorem primeCount_prime_mul {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) {p : ℕ} (hp : p.Prime)
    (hpS : p ∉ S) (h : ℕ) : primeCount S (p * h) = primeCount S h := by
  unfold primeCount
  congr 1
  refine filter_congr fun q hq => ⟨fun hdvd => ?_, fun hdvd => dvd_mul_of_dvd_right hdvd p⟩
  rcases Nat.Prime.dvd_mul (hS q hq) |>.1 hdvd with h' | h'
  · exact absurd ((Nat.prime_dvd_prime_iff_eq (hS q hq) hp).1 h' ▸ hq) hpS
  · exact h'

theorem band_prime {x a : ℝ} {p : ℕ} (hp : p ∈ band x a) : p.Prime := by
  exact mem_filter.1 hp |>.2

/-- A band weight is invariant under the primes of a disjoint band. -/
theorem bandWeight_prime_mul {q x a a' : ℝ} (hdisj : Disjoint (band x a) <| band x a') {p : ℕ}
    (hp : p ∈ band x a') (h : ℕ) : bandWeight q x a (p * h) = bandWeight q x a h := by
  rw [bandWeight_eq, bandWeight_eq,
    primeCount_prime_mul (fun q hq => band_prime hq) (band_prime hp)
      <| disjoint_right.1 hdisj hp]

/-- The slot statistic is invariant under primes below every slot. -/
theorem slotCount_prime_mul {x : ℝ} {k : ℕ} (u v : Fin (k + 1) → ℝ) (B : (Fin k → ℕ) → ℝ)
    {p : ℕ} (hp : p.Prime) (hpu : ∀ i, (p : ℝ) ≤ x ^ u i) (h : ℕ) :
    slotCount x u v B (p * h) = slotCount x u v B h := by
  unfold slotCount
  congr 1
  refine filter_congr fun Q hQ => ?_
  have hQ' := fun i => by
    exact mem_filter.1 (Fintype.mem_piFinset.1 (mem_filter.1 hQ).1 i) |>.2
  have hcop : Nat.Coprime (∏ i, Q i) p := by
    refine Nat.Coprime.symm <| Nat.coprime_prod_right_iff.2 fun i _ => ?_
    refine Nat.coprime_primes hp (hQ' i).1 |>.2 fun hpq => ?_
    have := hQ' i |>.2
    rw [← hpq] at this
    linarith [hpu i]
  exact hcop.dvd_mul_left

/-! ### Size of the slot statistic -/

section
variable {x : ℝ} {k : ℕ} (u v : Fin (k + 1) → ℝ) {B : (Fin k → ℕ) → ℝ} (hB : ∀ Q, 0 ≤ B Q)
include hB

theorem slotCount_nonneg (h : ℕ) : 0 ≤ slotCount x u v B h :=
  sum_nonneg fun _ _ => hB _

theorem slotMean_nonneg : 0 ≤ slotMean x u v B :=
  sum_nonneg fun _ _ => div_nonneg (hB _) <| prod_nonneg fun _ _ => Nat.cast_nonneg _

end

/-- A slot tuple divides `h ≤ x²` only through the `≤ 2T²⁰/c` prime factors of `h` above
`x^{c/T²⁰}`, so `f_𝔟(h) ≤ (2T²⁰/c)^{k+1}`. -/
theorem slotCount_le {c x : ℝ} (hx : 1 < x) (hc : 0 < c) (hT : 0 < logLog x) {k : ℕ}
    (u v : Fin (k + 1) → ℝ) {B : (Fin k → ℕ) → ℝ} (hB : ∀ Q, 0 ≤ B Q ∧ B Q ≤ 1)
    (hu : ∀ i, c / logLog x ^ 20 ≤ u i) {h : ℕ} (h1 : 1 ≤ h) (hh : (h : ℝ) ≤ x ^ 2) :
    slotCount x u v B h ≤ (2 * logLog x ^ 20 / c) ^ (k + 1) := by
  set e := c / logLog x ^ 20 with he
  set D := h.primeFactors.filter fun q : ℕ => x ^ e < q with hD
  -- the slot tuples dividing `h` have all coordinates in `D`
  have hsub : (slotTuples x u v).filter (∏ i, · i ∣ h) ⊆
      Fintype.piFinset fun _ : Fin <| k + 1 => D := by
    intro Q hQ
    obtain ⟨hQs, hdvd⟩ := mem_filter.1 hQ
    refine Fintype.mem_piFinset.2 fun i => ?_
    have hQi := mem_filter.1 (Fintype.mem_piFinset.1 (mem_filter.1 hQs).1 i) |>.2
    rw [hD, mem_filter, Nat.mem_primeFactors]
    refine ⟨⟨hQi.1, Finset.dvd_prod_of_mem _ (mem_univ i) |>.trans hdvd, by omega⟩, ?_⟩
    exact lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le hx.le <| hu i) hQi.2
  have hcount : slotCount x u v B h ≤ (slotTuples x u v |>.filter (∏ i, · i ∣ h)).card := by
    unfold slotCount
    rw [card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    exact sum_le_sum fun Q _ => hB _ |>.2
  have hcard : (D.card : ℝ) ≤ 2 * logLog x ^ 20 / c := by
    -- `(x^e)^{|D|} ≤ ∏_D q ≤ h ≤ x²`
    have hprod_le : ∏ q ∈ D, (q : ℝ) ≤ h := by
      have hdvd : ∏ q ∈ D, q ∣ h :=
        Finset.prod_dvd_prod_of_subset _ _ _ (filter_subset _ _) |>.trans
          <| Nat.prod_primeFactors_dvd h
      have := Nat.le_of_dvd (by omega) hdvd
      rw [← Nat.cast_prod]
      exact_mod_cast this
    have hlow : (x ^ e) ^ D.card ≤ ∏ q ∈ D, (q : ℝ) := by
      rw [← prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => by positivity) fun q hq =>
        mem_filter.1 hq |>.2.le
    have hle : (x ^ e) ^ D.card ≤ x ^ 2 := hlow.trans hprod_le |>.trans hh
    rw [← Real.rpow_natCast, ← Real.rpow_mul <| by linarith, ← Real.rpow_natCast x 2] at hle
    have := Real.rpow_le_rpow_left_iff hx |>.1 hle
    rw [he] at this
    rw [le_div_iff₀ hc]
    have hT20 : 0 < logLog x ^ 20 := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ hT20] at this
    push_cast at this
    linarith
  calc slotCount x u v B h ≤ (Fintype.piFinset fun _ : Fin <| k + 1 => D).card := le_trans hcount <| by exact_mod_cast card_le_card hsub
    _ = _ := by
        simp
    _ ≤ _ := pow_le_pow_left₀ (Nat.cast_nonneg _) hcard _

/-- The sum `∑_{p ≤ x} 1/p ≤ log log x + E₂`. -/
theorem sum_inv_primes_le : ∃ E₂ : ℝ, 0 ≤ E₂ ∧ ∀ x : ℝ, 2 ≤ x →
    ∑ p ∈ primesIoc 1 x, (1 : ℝ) / p ≤ logLog x + E₂ := by
  obtain ⟨E, hE0, hE⟩ := mertens_second
  refine ⟨1 / 2 + |Real.log <| Real.log 2| + E / Real.log 2, by positivity, fun x hx => ?_⟩
  rw [← sum_primesIoc_add _ (show (1 : ℝ) ≤ 2 by norm_num) hx]
  have h12 : primesIoc 1 2 = {2} := by
    ext p
    rw [mem_primesIoc, mem_singleton]
    constructor
    · rintro ⟨hp, h1, h2⟩
      have := hp.two_le
      have : p ≤ 2 := by exact_mod_cast h2
      omega
    · rintro rfl; norm_num
  rw [h12, sum_singleton, show (1 : ℝ) / ((2 : ℕ) : ℝ) = 1 / 2 by norm_num]
  have hm := hE 2 x le_rfl hx
  rw [abs_le] at hm
  rw [Real.log_div (Real.log_pos <| by linarith).ne' (Real.log_pos <| by norm_num).ne'] at hm
  have := le_abs_self <| -Real.log (Real.log 2)
  rw [abs_neg] at this
  unfold logLog
  linarith [hm.2]

/-- `C_𝔟 ≤ (∑_{p ≤ x} 1/p)^{k+1}` for admissible slots and `0 ≤ 𝔟 ≤ 1`. -/
theorem slotMean_le {x : ℝ} (hx : 1 < x) {k : ℕ} (u v : Fin (k + 1) → ℝ)
    {B : (Fin k → ℕ) → ℝ} (hB : ∀ Q, 0 ≤ B Q ∧ B Q ≤ 1) (hu : ∀ i, 0 < u i)
    (hv : ∑ i, v i ≤ 1) :
    slotMean x u v B ≤ (∑ p ∈ primesIoc 1 x, (1 : ℝ) / p) ^ (k + 1) := by
  set S : Fin (k + 1) → Finset ℕ := fun i =>
    (Finset.Iic ⌊x ^ v i⌋₊).filter fun q : ℕ => q.Prime ∧ x ^ u i < q with hS
  have h1 : slotMean x u v B ≤ ∏ i, ∑ q ∈ S i, (1 : ℝ) / q := by
    rw [prod_univ_sum]
    unfold slotMean slotTuples
    refine (sum_le_sum fun Q _ => ?_).trans <| sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun Q _ _ => prod_nonneg fun _ _ => by positivity
    rw [prod_div_distrib, prod_const_one]
    exact div_le_div_of_nonneg_right (hB _).2 <| prod_nonneg fun _ _ => Nat.cast_nonneg _
  refine h1.trans ?_
  by_cases hne : ∀ i, (S i).Nonempty
  · -- every slot is nonempty, so `0 < u i < v i` and `v i ≤ 1`
    have hvpos : ∀ i, 0 ≤ v i := by
      intro i
      obtain ⟨q, hq⟩ := hne i
      obtain ⟨hqI, -, hqu⟩ := mem_filter.1 hq
      have := lt_of_lt_of_le hqu <| (Nat.le_floor_iff (by positivity)).1 <| mem_Iic.1 hqI
      have := (Real.rpow_lt_rpow_left_iff hx).1 this
      linarith [hu i]
    have hv1 := fun i =>
      (single_le_sum (fun j _ => hvpos j) (mem_univ i)).trans hv
    rw [show (∑ p ∈ primesIoc 1 x, (1 : ℝ) / p) ^ (k + 1) =
        ∏ _i : Fin (k + 1), ∑ p ∈ primesIoc 1 x, (1 : ℝ) / p by
      simp]
    refine Finset.prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => by positivity) fun i _ => ?_
    refine sum_le_sum_of_subset_of_nonneg (fun q hq => ?_) fun _ _ _ => by positivity
    obtain ⟨hqI, hqp, -⟩ := mem_filter.1 hq
    have hqv := (Nat.le_floor_iff (by positivity)).1 <| mem_Iic.1 hqI
    have hxv : x ^ v i ≤ x := le_of_le_of_eq (Real.rpow_le_rpow_of_exponent_le hx.le <| hv1 i) <| Real.rpow_one x
    exact mem_primesIoc_one.2 ⟨hqp, hqv.trans hxv⟩
  · push Not at hne
    obtain ⟨i, hi⟩ := hne
    rw [prod_eq_zero (mem_univ i) <| by rw [hi, sum_empty]]
    positivity

end Erdos408.TypeII
