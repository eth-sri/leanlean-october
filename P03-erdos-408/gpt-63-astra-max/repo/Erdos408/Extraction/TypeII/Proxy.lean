module

public import Mathlib.NumberTheory.EulerProduct.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Erdos408.Mertens
public import Erdos408.Extraction.Defs

/-!
# Euler products for completely multiplicative weights

For a weight `loc` on the primes, `cmul loc` is the completely multiplicative
function `n ↦ ∏_{p^e ∥ n} loc(p)^e`. If `0 ≤ loc p < 1` at every prime, its
sum over `[1, N]` is at most `∏_{p ≤ N} (1 - loc p)⁻¹`, by the Euler product
over the `N`-factored numbers. The product is at most `exp(2 ∑ loc p)` when
every `loc p ≤ 1/2`.
-/

@[expose] public section

namespace Erdos408.TypeII

section
open Finset

/-- The completely multiplicative function `n ↦ ∏_{p^e ∥ n} loc(p)^e`, with
value `0` at `0`. -/
noncomputable def cmul (loc : ℕ → ℝ) : ℕ →* ℝ where
  toFun n := if n = 0 then 0 else n.factorization.prod fun p e => loc p ^ e
  map_one' := by simp
  map_mul' m n := by
    by_cases hm : m = 0
    · simp [hm]
    by_cases hn : n = 0
    · simp [hn]
    simp only [mul_eq_zero, hm, hn, or_self, ite_false, Nat.factorization_mul hm hn]
    exact Finsupp.prod_add_index' (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _

theorem cmul_apply {loc : ℕ → ℝ} {n : ℕ} (hn : n ≠ 0) :
    cmul loc n = n.factorization.prod fun p e => loc p ^ e := by
  simp [cmul, hn]

section
variable (loc : ℕ → ℝ) {p : ℕ} (hp : p.Prime)
include hp

theorem cmul_prime_pow (e : ℕ) :
    cmul loc (p ^ e) = loc p ^ e := by
  rw [cmul_apply <| pow_ne_zero _ hp.ne_zero, hp.factorization_pow]
  simp

theorem cmul_prime : cmul loc p = loc p := by
  simpa using cmul_prime_pow loc hp 1

end

/-- `cmul loc` is nonnegative when `loc` is nonnegative at the primes. -/
theorem cmul_nonneg {loc : ℕ → ℝ} (h0 : ∀ p, p.Prime → 0 ≤ loc p) (n : ℕ) :
    0 ≤ cmul loc n := by
  by_cases hn : n = 0
  · simp [cmul, hn]
  rw [cmul_apply hn]
  exact Finset.prod_nonneg fun p hp =>
    pow_nonneg (h0 p <| Nat.prime_of_mem_primeFactors <| Nat.support_factorization n ▸ hp) _

/-- `cmul` of a pointwise product of prime weights is the product. -/
theorem cmul_mul_loc (loc loc' : ℕ → ℝ) (n : ℕ) :
    cmul (fun p => loc p * loc' p) n = cmul loc n * cmul loc' n := by
  by_cases hn : n = 0
  · simp [cmul, hn]
  rw [cmul_apply hn, cmul_apply hn, cmul_apply hn, ← Finsupp.prod_mul]
  ring

/-- `n = ∏_{p^e ∥ n} p^e` in `ℝ`. -/
theorem natCast_eq_factorization_prod {n : ℕ} (hn : n ≠ 0) :
    (n : ℝ) = n.factorization.prod fun p e => (p : ℝ) ^ e := by
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn]
  simp

/-- `n^θ` is completely multiplicative: `cmul (p ↦ p^θ) n = n^θ`. -/
theorem cmul_rpow (θ : ℝ) {n : ℕ} (hn : n ≠ 0) :
    cmul (fun p => (p : ℝ) ^ θ) n = (n : ℝ) ^ θ := by
  rw [cmul_apply hn, natCast_eq_factorization_prod hn, Finsupp.prod, Finsupp.prod,
    ← Real.finsetProd_rpow _ _ fun p _ => by positivity]
  exact prod_congr rfl fun p _ => (Real.rpow_pow_comm (Nat.cast_nonneg p) θ _)

/-- `1/n` is completely multiplicative. -/
theorem cmul_inv {n : ℕ} (hn : n ≠ 0) : cmul (fun p => (p : ℝ)⁻¹) n = (n : ℝ)⁻¹ := by
  have h := cmul_rpow (-1) hn
  simp only [Real.rpow_neg_one] at h
  exact h

/-- `f(n) / n` for a completely multiplicative `f`. -/
theorem cmul_div {loc : ℕ → ℝ} {n : ℕ} (hn : n ≠ 0) :
    cmul loc n / n = cmul (fun p => loc p / p) n := by
  rw [div_eq_mul_inv, ← cmul_inv hn, ← cmul_mul_loc]
  rfl

/-- `cmul loc n` only depends on `loc` at the prime factors of `n`. -/
theorem cmul_congr {loc loc' : ℕ → ℝ} {n : ℕ} (h : ∀ p ∈ n.primeFactors, loc p = loc' p) :
    cmul loc n = cmul loc' n := by
  by_cases hn : n = 0
  · simp [cmul, hn]
  rw [cmul_apply hn, cmul_apply hn]
  exact Finsupp.prod_congr fun p hp => by
    rw [h p <| Nat.support_factorization n ▸ hp]

section
variable {loc : ℕ → ℝ}

/-- `cmul loc n = 0` when `loc` vanishes at a prime factor of `n`. -/
theorem cmul_eq_zero {n p : ℕ} (hp : p ∈ n.primeFactors) (h : loc p = 0) :
    cmul loc n = 0 := by
  have hn := Nat.mem_primeFactors.1 hp |>.2.2
  rw [cmul_apply hn, Finsupp.prod]
  refine Finset.prod_eq_zero (Nat.support_factorization n ▸ hp) ?_
  rw [h, zero_pow]
  exact Nat.prime_of_mem_primeFactors hp |>.factorization_pos_of_dvd hn
    (Nat.dvd_of_mem_primeFactors hp) |>.ne'

/-- The Euler-product bound `∑_{m ≤ N} cmul loc m ≤ ∏_{p ≤ N} (1 - loc p)⁻¹`. -/
theorem sum_cmul_le_prod (h0 : ∀ p, p.Prime → 0 ≤ loc p)
    (h1 : ∀ p, p.Prime → loc p < 1) (N : ℕ) :
    ∑ m ∈ Icc 1 N, cmul loc m ≤ ∏ p ∈ range (N + 1) |>.filter Nat.Prime, (1 - loc p)⁻¹ := by
  have hsum := EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    (fun {p} hp => by
      rw [cmul_prime loc hp, Real.norm_of_nonneg <| h0 p hp]
      exact h1 p hp) (range <| N + 1) |>.2
  have hprod : ∏ p ∈ range (N + 1) |>.filter Nat.Prime, (1 - cmul loc p)⁻¹ =
      ∏ p ∈ range (N + 1) |>.filter Nat.Prime, (1 - loc p)⁻¹ :=
    prod_congr rfl fun p hp => by rw [cmul_prime loc (mem_filter.1 hp).2]
  rw [hprod] at hsum
  have hmem : ∀ m ∈ Icc 1 N, m ∈ Nat.factoredNumbers (range <| N + 1) := by
    intro m hm
    obtain ⟨h1m, hmN⟩ := mem_Icc.1 hm
    refine ⟨by omega, fun p hp => mem_range.2 ?_⟩
    have := Nat.le_of_mem_primeFactorsList hp
    omega
  let s : Finset <| Nat.factoredNumbers <| range <| N + 1 :=
    Icc 1 N |>.attach.map ⟨fun m => ⟨m.1, hmem m.1 m.2⟩, fun a b h => by
      exact Subtype.ext (congrArg Subtype.val h :)⟩
  rw [show ∑ m ∈ Icc 1 N, cmul loc m = ∑ m ∈ s, cmul loc m by
    rw [sum_map, ← sum_attach]
    rfl]
  exact sum_le_hasSum s (fun m _ => cmul_nonneg h0 m) hsum

end

/-- `∏ (1 - y_p)⁻¹ ≤ exp(2 ∑ y_p)` when `0 ≤ y_p ≤ 1/2`. -/
theorem prod_inv_one_sub_le_exp {ι : Type*} (S : Finset ι) (y : ι → ℝ)
    (h0 : ∀ i ∈ S, 0 ≤ y i) (h1 : ∀ i ∈ S, y i ≤ 1 / 2) :
    ∏ i ∈ S, (1 - y i)⁻¹ ≤ Real.exp (2 * ∑ i ∈ S, y i) := by
  rw [mul_sum, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun i hi => inv_nonneg.2 <| by linarith [h1 i hi]) fun i hi => ?_
  have hy0 := h0 i hi
  have hy1 := h1 i hi
  have hpos : 0 < 1 - y i := by linarith
  calc _ ≤ 1 + 2 * y i := by
        rw [inv_le_iff_one_le_mul₀ hpos]
        nlinarith
    _ ≤ _ := by linarith [Real.add_one_le_exp (2 * y i)]

end

/-!
# Prime sums for the proxy estimates

Mertens' third theorem in the form `∏_{p ≤ y} (1 - 1/p) ≥ c₃ / log y`, and the
identification of the prime sets `primesIcc 2 y`, `primesIoc 1 y` and
`{p ≤ N prime}` used by the Euler-product bounds.
-/

section
open Finset Real

theorem mem_primesIcc {a b : ℝ} {p : ℕ} :
    p ∈ primesIcc a b ↔ p.Prime ∧ ⌈a⌉₊ ≤ p ∧ p ≤ ⌊b⌋₊ := by
  simp only [primesIcc, mem_filter, mem_Icc]
  tauto

/-- The primes up to `y ≥ 0` are `primesIcc 2 y`. -/
theorem primesIcc_two_eq (y : ℝ) : primesIcc 2 y = (Ioc 0 ⌊y⌋₊).filter Nat.Prime := by
  ext p
  rw [mem_primesIcc, mem_filter, mem_Ioc]
  rw [show ⌈(2 : ℝ)⌉₊ = 2 by norm_num]
  constructor
  · grind
  · rintro ⟨⟨-, h⟩, hp⟩
    exact ⟨hp, hp.two_le, h⟩

/-- Mertens' third theorem, lower bound: `∏_{p ≤ y} (1 - 1/p) ≥ c₃ / log y`. -/
theorem mertens_third_lower : ∃ c₃ : ℝ, 0 < c₃ ∧ ∀ y : ℝ, 2 ≤ y →
    c₃ / Real.log y ≤ ∏ p ∈ primesIcc 2 y, (1 - (1 : ℝ) / p) := by
  obtain ⟨C, hC⟩ := Mertens.E₃.abs_le
  refine ⟨Real.exp (-eulerMascheroniConstant) * Real.exp (-(|C| / Real.log 2)), by positivity,
    fun y hy => ?_⟩
  have hly := Real.log_le_log (by norm_num) hy
  have hl2 : 0 < Real.log 2 := Real.log_pos <| by norm_num
  have hlpos := lt_of_lt_of_le hl2 hly
  rw [primesIcc_two_eq, Mertens.prod_one_minus_div_prime_eq <| by linarith]
  have hE := hC y hy
  have hE' : -(|C| / Real.log 2) ≤ Mertens.E₃ y := by
    have h1 : C / Real.log y ≤ |C| / Real.log 2 := le_trans (by gcongr; exact le_abs_self C) <| div_le_div_of_nonneg_left (abs_nonneg C) hl2 hly
    have := neg_abs_le <| Mertens.E₃ y
    rw [abs_le] at hE
    linarith
  gcongr

end

/-!
# The damped weight is completely multiplicative

`n = n̄ · n_P`, where `n̄` strips the candidate primes and `n_P` is the
candidate part, and `log n = log n̄ + ∑_{p ∈ P} v_p(n) log p`. The damped weight
`g_j(n) = [n̄ Y-rough] j^{-Ω_P(n)}` is the completely multiplicative function
with prime values `1/j` on candidate primes, `0` on the other primes `≤ Y`,
and `1` above `Y`.
-/

/-! ### Stripping a set of primes -/

open Finset

section Strip
variable (P : Finset ℕ)

section
variable (n : ℕ)

/-- The part of `n` made of the primes of `P`. -/
noncomputable def partPrimes : ℕ :=
  ∏ p ∈ n.primeFactors with p ∈ P, p ^ n.factorization p

theorem stripPrimes_eq_prod :
    stripPrimes P n = (n.factorization.filter (· ∉ P)).prod (· ^ ·) := by
  rw [Finsupp.prod_filter_index, Finsupp.support_filter, Nat.support_factorization]
  rfl

theorem factorization_stripPrimes :
    (stripPrimes P n).factorization = n.factorization.filter (· ∉ P) := by
  rw [stripPrimes_eq_prod]
  refine Nat.prod_pow_factorization_eq_self fun p hp => ?_
  rw [Finsupp.support_filter, mem_filter, Nat.support_factorization] at hp
  exact Nat.prime_of_mem_primeFactors hp.1

theorem primeFactors_stripPrimes :
    (stripPrimes P n).primeFactors = n.primeFactors.filter (· ∉ P) := by
  rw [← Nat.support_factorization, factorization_stripPrimes, Finsupp.support_filter,
    Nat.support_factorization]

theorem stripPrimes_ne_zero : stripPrimes P n ≠ 0 := by
  exact prod_ne_zero_iff.2 fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (mem_filter.1 hp).1).ne_zero

theorem partPrimes_ne_zero : partPrimes P n ≠ 0 := by
  exact prod_ne_zero_iff.2 fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (mem_filter.1 hp).1).ne_zero

end

/-- `n = n̄ · n_P`. -/
theorem stripPrimes_mul_partPrimes {n : ℕ} (hn : n ≠ 0) :
    stripPrimes P n * partPrimes P n = n := by
  have h := Finsupp.prod_filter_mul_prod_filter_not (f := n.factorization) (p := (· ∉ P))
    (g := (· ^ ·))
  rw [Nat.prod_factorization_pow_eq_self hn, ← stripPrimes_eq_prod, show (n.factorization.filter fun a => ¬a ∉ P).prod (· ^ ·) = partPrimes P n by
    rw [Finsupp.prod_filter_index, Finsupp.support_filter, Nat.support_factorization]
    unfold partPrimes
    simp only [not_not]] at h
  exact h

theorem stripPrimes_dvd (n : ℕ) : stripPrimes P n ∣ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact dvd_zero _
  exact Dvd.intro _ <| stripPrimes_mul_partPrimes P hn

theorem stripPrimes_le {n : ℕ} (hn : n ≠ 0) : stripPrimes P n ≤ n :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hn) <| stripPrimes_dvd P n

section
variable (n : ℕ)

theorem partPrimes_eq_prod :
    partPrimes P n = (n.factorization.filter (· ∈ P)).prod (· ^ ·) := by
  rw [Finsupp.prod_filter_index, Finsupp.support_filter, Nat.support_factorization]
  rfl

theorem factorization_partPrimes :
    (partPrimes P n).factorization = n.factorization.filter (· ∈ P) := by
  rw [partPrimes_eq_prod]
  refine Nat.prod_pow_factorization_eq_self fun p hp => ?_
  rw [Finsupp.support_filter, mem_filter, Nat.support_factorization] at hp
  exact Nat.prime_of_mem_primeFactors hp.1

theorem primeFactors_partPrimes :
    (partPrimes P n).primeFactors = n.primeFactors.filter (· ∈ P) := by
  rw [← Nat.support_factorization, factorization_partPrimes, Finsupp.support_filter,
    Nat.support_factorization]

end

variable {n : ℕ} (hn : n ≠ 0)
include hn

theorem partPrimes_le : partPrimes P n ≤ n :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hn) <| Dvd.intro_left _ <| stripPrimes_mul_partPrimes P hn

/-- `log n = log n̄ + ∑_{p ∈ P} v_p(n) log p`. -/
theorem log_eq_log_stripPrimes_add :
    Real.log n = Real.log (stripPrimes P n) +
      ∑ p ∈ n.primeFactors with p ∈ P, (n.factorization p : ℝ) * Real.log p := by
  conv_lhs => rw [← stripPrimes_mul_partPrimes P hn]
  rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast stripPrimes_ne_zero P n)
    <| by exact_mod_cast partPrimes_ne_zero P n]
  congr 1
  unfold partPrimes
  rw [Nat.cast_prod, Real.log_prod fun p hp => by
    have := Nat.prime_of_mem_primeFactors (mem_filter.1 hp).1 |>.ne_zero
    positivity]
  simp

end Strip

/-! ### The damped weight -/

section
variable (x : ℝ)

/-- The prime values of the damped weight: `1/j` on candidate primes, `0` on the other
primes up to `Y`, and `1` above `Y`. -/
noncomputable def proxyLoc (j : ℕ) (p : ℕ) : ℝ :=
  if p ∈ candidatePrimes x then (j : ℝ)⁻¹ else if (p : ℝ) ≤ proxyCutoff x then 0 else 1

/-- `g_j = cmul (proxyLoc x j)` on positive integers. -/
theorem dampedWeight_eq_cmul (j : ℕ) {n : ℕ} (hn : n ≠ 0) :
    dampedWeight x j n = cmul (proxyLoc x j) n := by
  rw [cmul_apply hn, Finsupp.prod, Nat.support_factorization,
    ← prod_filter_mul_prod_filter_not n.primeFactors (· ∈ candidatePrimes x)]
  rw [show ∏ p ∈ n.primeFactors with p ∈ candidatePrimes x,
      proxyLoc x j p ^ n.factorization p = ((j : ℝ)⁻¹) ^ candidateOmega x n by
    rw [candidateOmega, ← prod_pow_eq_pow_sum]
    exact prod_congr rfl fun p hp => by simp [proxyLoc, mem_filter.1 hp |>.2], dampedWeight, candidateStrip, primeFactors_stripPrimes]
  split_ifs with h
  · rw [prod_eq_one fun p hp => ?_, mul_one]
    obtain ⟨hpn, hpP⟩ := mem_filter.1 hp
    simp [proxyLoc, hpP, not_le.2 <| h p <| mem_filter.2 ⟨hpn, hpP⟩]
  · push Not at h
    obtain ⟨p, hp, hpY⟩ := h
    rw [prod_eq_zero hp, mul_zero]
    obtain ⟨hpn, hpP⟩ := mem_filter.1 hp
    simp [proxyLoc, hpP, hpY, (Nat.prime_of_mem_primeFactors hpn).factorization_pos_of_dvd hn
        (Nat.dvd_of_mem_primeFactors hpn) |>.ne']

theorem dampedWeight_nonneg (j n : ℕ) : 0 ≤ dampedWeight x j n := by
  unfold dampedWeight
  split_ifs
  · positivity
  · exact le_rfl

theorem dampedWeight_le_one {j : ℕ} (hj : 1 ≤ j) (n : ℕ) : dampedWeight x j n ≤ 1 := by
  unfold dampedWeight
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  split_ifs
  · bound
  · exact zero_le_one

end

/-! ### Candidate primes -/

/-- Candidate primes are primes in `[exp(L^{0.28}), exp(L^{0.45})]`. -/
theorem mem_candidatePrimes {x : ℝ} (hL : 1 ≤ Real.log x) {p : ℕ} (hp : p ∈ candidatePrimes x) :
    p.Prime ∧ Real.exp (Real.log x ^ᵣ (28 / 100)) ≤ p ∧
      (p : ℝ) ≤ Real.exp (Real.log x ^ᵣ (45 / 100)) := by
  unfold candidatePrimes at hp
  obtain ⟨G, hG, hpG⟩ := mem_biUnion.1 hp
  -- a group `[e^y, e^{2y})` with `L^a ≤ y` and `2y ≤ L^b`
  have key : ∀ a b : ℝ, 28 / 100 ≤ a → b ≤ 45 / 100 → G ∈ doublingGroups x a b →
      p.Prime ∧ Real.exp (Real.log x ^ᵣ (28 / 100)) ≤ p ∧
        (p : ℝ) ≤ Real.exp (Real.log x ^ᵣ (45 / 100)) := by
    intro a b ha hb hGab
    unfold doublingGroups at hGab
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hGab
    have hi2 := mem_filter.1 hi |>.2
    unfold dyadicGroup at hpG
    obtain ⟨hpp, hlo, hhi⟩ := mem_primesIcc.1 hpG
    have hLa : Real.log x ^ᵣ (28 / 100) ≤ Real.log x ^ a :=
      Real.rpow_le_rpow_of_exponent_le hL ha
    have hLb : Real.log x ^ b ≤ Real.log x ^ᵣ (45 / 100) :=
      Real.rpow_le_rpow_of_exponent_le hL hb
    have h2i : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ <| by norm_num
    have hLa0 : 0 ≤ Real.log x ^ a := by positivity
    refine ⟨hpp, ?_, ?_⟩
    · calc _ ≤ Real.exp (2 ^ i * Real.log x ^ a) := by
            gcongr; nlinarith
        _ ≤ ⌈Real.exp (2 ^ i * Real.log x ^ a)⌉₊ := Nat.le_ceil _
        _ ≤ p := by exact_mod_cast hlo
    · rw [Nat.floor_natCast] at hhi
      have hlt : p < ⌈Real.exp (2 * (2 ^ i * Real.log x ^ a))⌉₊ := by
        have := Nat.ceil_pos.2 <| Real.exp_pos <| 2 * (2 ^ i * Real.log x ^ a)
        omega
      calc (p : ℝ) ≤ Real.exp (2 * (2 ^ i * Real.log x ^ a)) := Nat.lt_ceil.1 hlt |>.le
        _ ≤ Real.exp (Real.log x ^ᵣ (45 / 100)) := by
          gcongr
          calc _ = 2 ^ (i + 1) * Real.log x ^ a := by ring
            _ ≤ Real.log x ^ b := hi2
            _ ≤ _ := hLb
  rcases mem_union.1 hG with h | h
  · exact key _ _ le_rfl (by norm_num) h
  · exact key _ _ (by norm_num) le_rfl h

/-! ### Pointwise bounds for the proxies -/

section
variable {x : ℝ} (hL : 1 ≤ Real.log x) {j : ℕ} (hj : 1 ≤ j)
include hL hj

/-- The density `D_j` is at least `∏_{p ≤ Y} (1 - 1/p) > 0`. -/
theorem prod_le_dampedDensity :
    0 < ∏ p ∈ primesIcc 2 <| proxyCutoff x, (1 - (1 : ℝ) / p) ∧
      ∏ p ∈ primesIcc 2 <| proxyCutoff x, (1 - (1 : ℝ) / p) ≤ dampedDensity x j := by
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hpos : 0 < ∏ p ∈ primesIcc 2 <| proxyCutoff x, (1 - (1 : ℝ) / p) :=
    prod_pos fun p hp => by
      have : (2 : ℝ) ≤ p := by exact_mod_cast mem_primesIcc.1 hp |>.1.two_le
      rw [sub_pos, div_lt_one <| by linarith]
      linarith
  refine ⟨hpos, ?_⟩
  unfold dampedDensity
  refine le_mul_of_one_le_right hpos.le <| one_le_prod₀ fun p hp => ?_
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast mem_candidatePrimes hL hp |>.1.two_le
  have ht : (j : ℝ)⁻¹ / p ≤ 1 / 2 := by
    rw [div_le_iff₀ <| by linarith]
    have := inv_le_one_of_one_le₀ hj'
    linarith
  have ht0 : 0 ≤ (j : ℝ)⁻¹ / p := by positivity
  rw [one_le_inv₀ <| by linarith]
  linarith

theorem dampedDensity_pos :
    0 < dampedDensity x j :=
  lt_of_lt_of_le (prod_le_dampedDensity hL hj).1 (prod_le_dampedDensity hL hj).2

end

variable {x γ : ℝ} (hx : 1 < x) (hL : 1 ≤ Real.log x) (hγ : 0 < γ) {j : ℕ} (hj : 1 ≤ j) (n : ℕ)
include hx hL hγ hj

/-- `a_j^0(n) ≤ [x^γ < n] g_j(n) / (D_j γ L)`. -/
theorem unstrippedProxy_le :
    0 ≤ unstrippedProxy x γ j n ∧ unstrippedProxy x γ j n ≤
      (if x ^ γ < n then dampedWeight x j n else 0) /
        (dampedDensity x j * (γ * Real.log x)) := by
  have hD := dampedDensity_pos hL hj
  have hg := dampedWeight_nonneg x j n
  unfold unstrippedProxy
  split_ifs with h
  · have hn : γ * Real.log x < Real.log n := by
      rw [← Real.log_rpow <| by linarith]
      exact Real.log_lt_log (by positivity) h
    have hγL : 0 < γ * Real.log x := by positivity
    refine ⟨div_nonneg hg <| mul_nonneg hD.le (hγL.trans hn).le, ?_⟩
    gcongr
  · simp

/-- `a_j(n) ≤ [x^γ < n] g_j(n) / (D_j γ L)`, since `n̄ ≤ n`. -/
theorem strippedProxy_le :
    0 ≤ strippedProxy x γ j n ∧ strippedProxy x γ j n ≤
      (if x ^ γ < n then dampedWeight x j n else 0) /
        (dampedDensity x j * (γ * Real.log x)) := by
  have hD := dampedDensity_pos hL hj
  have hg := dampedWeight_nonneg x j n
  have hxγ := Real.one_le_rpow hx.le hγ.le
  unfold strippedProxy
  split_ifs with h h'
  · have hn : γ * Real.log x < Real.log (candidateStrip x n) := by
      rw [← Real.log_rpow <| by linarith]
      exact Real.log_lt_log (by positivity) h
    have hγL : 0 < γ * Real.log x := by positivity
    refine ⟨div_nonneg hg <| mul_nonneg hD.le (hγL.trans hn).le, ?_⟩
    gcongr
  · exfalso
    apply h'
    rcases eq_or_ne n 0 with rfl | hn
    · simp [candidateStrip, stripPrimes] at h
      linarith
    exact lt_of_lt_of_le h <| by exact_mod_cast stripPrimes_le _ hn
  · exact ⟨le_rfl, div_nonneg hg <| mul_nonneg hD.le <| by positivity⟩
  · simp

end Erdos408.TypeII
