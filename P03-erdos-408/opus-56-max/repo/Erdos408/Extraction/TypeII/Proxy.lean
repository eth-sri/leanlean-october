module

public import Erdos408.Extraction.TypeII.Euler
public import Erdos408.Extraction.TypeII.PrimeSums

/-!
# The damped weight is completely multiplicative

`n = n̄ · n_P`, where `n̄` strips the candidate primes and `n_P` is the
candidate part, and `log n = log n̄ + ∑_{p ∈ P} v_p(n) log p`. The damped weight
`g_j(n) = [n̄ Y-rough] j^{-Ω_P(n)}` is the completely multiplicative function
with prime values `1/j` on candidate primes, `0` on the other primes `≤ Y`,
and `1` above `Y`.
-/

@[expose] public section

namespace Erdos408.TypeII

open Finset

section

variable (P : Finset ℕ)

section
variable (n : ℕ)

/-! ### Stripping a set of primes -/

/-- The part of `n` made of the primes of `P`. -/
noncomputable def partPrimes  :=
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
  unfold stripPrimes
  exact prod_ne_zero_iff.2 fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (mem_filter.1 hp).1).ne_zero

theorem partPrimes_ne_zero : partPrimes P n ≠ 0 := by
  unfold partPrimes
  exact prod_ne_zero_iff.2 fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (mem_filter.1 hp).1).ne_zero

end

section
variable {n : ℕ} (hn : n ≠ 0)
include hn

/-- `n = n̄ · n_P`. -/
theorem stripPrimes_mul_partPrimes :
    stripPrimes P n * partPrimes P n = n := by
  have h := Finsupp.prod_filter_mul_prod_filter_not (f := n.factorization) (p := (· ∉ P))
    (g := (· ^ ·))
  rwa [Nat.prod_factorization_pow_eq_self hn, ← stripPrimes_eq_prod, show (n.factorization.filter fun a => ¬a ∉ P).prod (· ^ ·) = partPrimes P n by
      rw [Finsupp.prod_filter_index, Finsupp.support_filter, Nat.support_factorization]
      unfold partPrimes
      simp] at h

theorem stripPrimes_le : stripPrimes P n ≤ n :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (by
      rcases eq_or_ne n 0 with rfl | hn
      · exact dvd_zero _
      exact Dvd.intro _ (stripPrimes_mul_partPrimes P hn))

end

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

/-- `log n = log n̄ + ∑_{p ∈ P} v_p(n) log p`. -/
theorem log_eq_log_stripPrimes_add {n : ℕ} (hn : n ≠ 0) :
    Real.log n = Real.log (stripPrimes P n) +
      ∑ p ∈ n.primeFactors with p ∈ P, (n.factorization p : ℝ) * Real.log p := by
  conv_lhs => rw [← stripPrimes_mul_partPrimes P hn]
  rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast stripPrimes_ne_zero P n)
    (by exact_mod_cast partPrimes_ne_zero P n)]
  congr 1
  unfold partPrimes
  rw [Nat.cast_prod, Real.log_prod (fun p hp => by
    have := (Nat.prime_of_mem_primeFactors (mem_filter.1 hp).1).ne_zero
    positivity)]
  simp

end

section
variable (x : ℝ)

/-! ### The damped weight -/

/-- The prime values of the damped weight: `1/j` on candidate primes, `0` on the other
primes up to `Y`, and `1` above `Y`. -/
noncomputable def proxyLoc (j p : ℕ)  :=
  if p ∈ candidatePrimes x then (j : ℝ)⁻¹ else if p ≤ proxyCutoff x then 0 else 1

/-- `g_j = cmul (proxyLoc x j)` on positive integers. -/
theorem dampedWeight_eq_cmul (j) {n } (hn : n ≠ 0) :
    dampedWeight x j n = cmul (proxyLoc x j) n := by
  rw [cmul_apply hn, Finsupp.prod, Nat.support_factorization,
    ← prod_filter_mul_prod_filter_not n.primeFactors (· ∈ candidatePrimes x)]
  rw [show ∏ p ∈ n.primeFactors with p ∈ candidatePrimes x, proxyLoc x j p ^ n.factorization p = (j : ℝ)⁻¹ ^ candidateOmega x n by
      rw [candidateOmega, ← prod_pow_eq_pow_sum]
      exact prod_congr rfl fun p hp => by simp [proxyLoc, (mem_filter.1 hp).2], dampedWeight, candidateStrip, primeFactors_stripPrimes]
  split_ifs with h
  · rw [prod_eq_one fun p hp => ?_, mul_one]
    obtain ⟨hpn, hpP⟩ := mem_filter.1 hp
    have := h p (mem_filter.2 ⟨hpn, hpP⟩)
    simp [proxyLoc, hpP, not_le.2 this]
  · push Not at h
    obtain ⟨p, hp, hpY⟩ := h
    rw [prod_eq_zero hp, mul_zero]
    obtain ⟨hpn, hpP⟩ := mem_filter.1 hp
    simp [proxyLoc, hpP, hpY, (Nat.prime_of_mem_primeFactors hpn).factorization_pos_of_dvd hn
          (Nat.dvd_of_mem_primeFactors hpn) |>.ne']

theorem dampedWeight_nonneg (j n) : 0 ≤ dampedWeight x j n := by
  unfold dampedWeight
  positivity

theorem dampedWeight_le_one {j } (hj : 1 ≤ j) (n) : dampedWeight x j n ≤ 1 := by
  unfold dampedWeight
  split_ifs
  · exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by exact_mod_cast hj))
  · exact zero_le_one

end

variable {x : ℝ}

section
variable (hL : 1 ≤ Real.log x)
include hL

/-! ### Candidate primes -/

/-- Candidate primes are primes in `[exp(L^{0.28}), exp(L^{0.45})]`. -/
theorem mem_candidatePrimes {p } (hp : p ∈ candidatePrimes x) :
    p.Prime ∧ Real.exp (Real.log x ^ (28 / 100 : ℝ)) ≤ p ∧
      p ≤ Real.exp (Real.log x ^ (45 / 100 : ℝ)) := by
  obtain ⟨G, hG, hpG⟩ := mem_biUnion.1 hp
  -- a group `[e^y, e^{2y})` with `L^a ≤ y` and `2y ≤ L^b`
  have key : ∀ a b : ℝ, 28 / 100 ≤ a → b ≤ 45 / 100 → G ∈ doublingGroups x a b →
      p.Prime ∧ Real.exp (Real.log x ^ (28 / 100 : ℝ)) ≤ p ∧
        (p : ℝ) ≤ Real.exp (Real.log x ^ (45 / 100 : ℝ)) := by
    intro a b ha hb hGab
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hGab
    have hi2 := (mem_filter.1 hi).2
    obtain ⟨hpp, hlo, hhi⟩ := mem_primesIcc.1 hpG
    have hLa : Real.log x ^ (28 / 100 : ℝ) ≤ Real.log x ^ a :=
      Real.rpow_le_rpow_of_exponent_le hL ha
    have hLb : Real.log x ^ b ≤ Real.log x ^ (45 / 100 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hL hb
    have h2i : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
    have hLa0 : 0 ≤ Real.log x ^ a := by positivity
    refine ⟨hpp, ?_, ?_⟩
    · calc Real.exp (Real.log x ^ (28 / 100 : ℝ)) ≤ Real.exp (2 ^ i * Real.log x ^ a) := by
            gcongr; nlinarith
        _ ≤ ⌈Real.exp (2 ^ i * Real.log x ^ a)⌉₊ := Nat.le_ceil _
        _ ≤ p := by exact_mod_cast hlo
    · rw [Nat.floor_natCast] at hhi
      calc (p : ℝ) ≤ Real.exp (2 * (2 ^ i * Real.log x ^ a)) := (Nat.lt_ceil.1 (by
              have := Nat.ceil_pos.2 (Real.exp_pos (2 * (2 ^ i * Real.log x ^ a)))
              omega)).le
        _ ≤ Real.exp (Real.log x ^ (45 / 100 : ℝ)) := by
          gcongr
          calc _ = _ := by ring
            _ ≤ Real.log x ^ b := hi2
            _ ≤ _ := hLb
  rcases mem_union.1 hG with h | h
  · exact key _ _ le_rfl (by norm_num) h
  · exact key _ _ (by norm_num) le_rfl h

section
variable {j : ℕ} (hj : 1 ≤ j)
include hj

/-! ### Pointwise bounds for the proxies -/

/-- The density `D_j` is at least `∏_{p ≤ Y} (1 - 1/p) > 0`. -/
theorem prod_le_dampedDensity :
    0 < ∏ p ∈ primesIcc 2 (proxyCutoff x), (1 - (1 : ℝ) / p) ∧
      ∏ p ∈ primesIcc 2 (proxyCutoff x), (1 - (1 : ℝ) / p) ≤ dampedDensity x j := by
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hpos : 0 < ∏ p ∈ primesIcc 2 (proxyCutoff x), (1 - (1 : ℝ) / p) :=
    prod_pos fun p hp => by
      have : (2 : ℝ) ≤ p := by exact_mod_cast (mem_primesIcc.1 hp).1.two_le
      rw [sub_pos, div_lt_one (by linarith)]
      linarith
  refine ⟨hpos, ?_⟩
  unfold dampedDensity
  refine le_mul_of_one_le_right hpos.le (one_le_prod₀ fun p hp => ?_)
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_candidatePrimes hL hp).1.two_le
  have ht : (j : ℝ)⁻¹ / p ≤ 1 / 2 := by
    rw [div_le_iff₀ (by linarith)]
    have := inv_le_one_of_one_le₀ hj'
    linarith
  have ht0 : 0 ≤ (j : ℝ)⁻¹ / p := by positivity
  rw [one_le_inv₀ (by linarith)]
  linarith

theorem dampedDensity_pos :
    0 < dampedDensity x j :=
  lt_of_lt_of_le (prod_le_dampedDensity hL hj).1 (prod_le_dampedDensity hL hj).2

end

end

variable {γ : ℝ} (hx : 1 < x) (hL : 1 ≤ Real.log x) (hγ : 0 < γ) {j : ℕ} (hj : 1 ≤ j) (n : ℕ)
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
      rw [← Real.log_rpow (by linarith)]
      gcongr
    refine ⟨div_nonneg hg (mul_nonneg hD.le ((show 0 < γ * Real.log x by positivity).trans hn).le), ?_⟩
    gcongr
  · simp

/-- `a_j(n) ≤ [x^γ < n] g_j(n) / (D_j γ L)`, since `n̄ ≤ n`. -/
theorem strippedProxy_le :
    0 ≤ strippedProxy x γ j n ∧ strippedProxy x γ j n ≤
      (if x ^ γ < n then dampedWeight x j n else 0) /
        (dampedDensity x j * (γ * Real.log x)) := by
  have hD := dampedDensity_pos hL hj
  have hg := dampedWeight_nonneg x j n
  have hxγ : 1 ≤ x ^ γ := Real.one_le_rpow hx.le hγ.le
  unfold strippedProxy
  split_ifs with h h'
  · have hn : γ * Real.log x < Real.log (candidateStrip x n) := by
      rw [← Real.log_rpow (by linarith)]
      gcongr
    refine ⟨div_nonneg hg (mul_nonneg hD.le ((show 0 < γ * Real.log x by positivity).trans hn).le), ?_⟩
    gcongr
  · exfalso
    apply h'
    rcases eq_or_ne n 0 with rfl | hn
    · simp [candidateStrip, stripPrimes] at h
      linarith
    exact lt_of_lt_of_le h (by exact_mod_cast stripPrimes_le _ hn)
  · exact ⟨le_rfl, div_nonneg hg (mul_nonneg hD.le (by positivity))⟩
  · simp
