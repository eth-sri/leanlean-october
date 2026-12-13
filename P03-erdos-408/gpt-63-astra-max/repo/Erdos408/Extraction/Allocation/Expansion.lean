module

public import Erdos408.Extraction.Defs
public import Mathlib.Algebra.Order.Antidiag.Nat

/-!
# The allocation identity

Write `n_P` for the part of `n` made of the primes of a set `P`, so that
`n = n̄ · n_P` with `n̄ = stripPrimes P n`. A `d`-fold factorization of `n`
is the same as a pair of `d`-fold factorizations of `n̄` and of `n_P`
(`sum_finMulAntidiag_eq_mul`). For the stripped proxy, whose coefficient
splits as a function of `m̄` times `j^{-Ω_P(m)}`, this gives the exact
allocation identity behind the allocation step of *The normal order of the
number of iterations of Euler's function* (Plasma AI, 2026), §6.3:

  `∑_{m₁ ⋯ m_j = v} ∏ a_j(m_i) = G_j(v) · d_j(v_P) j^{-Ω_P(v)}`,

where `G_j(v) = ∑_{e₁ ⋯ e_j = v̄} ∏ b(e_i)` is the core. The allocation
factor `d_j(v_P) j^{-Ω_P(v)}` lies in `[0, 1]` and is exactly `1` off the
candidate-square multiples, since then `d_j(v_P) = j^{ω(v_P)} = j^{Ω_P(v)}`.
-/

/-! ### Splitting off the primes of a set -/

@[expose] public noncomputable section

namespace Erdos408

section
open Finset

/-- `n_P`: the part of `n` made of the primes of `P`, with multiplicity. -/
def keepPrimes (P : Finset ℕ) (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors with p ∈ P, p ^ n.factorization p

section
variable (q : ℕ → Prop) [DecidablePred q] (n : ℕ)

/-- A product of prime powers over a filter of the prime factors is the
`Finsupp` product of the filtered factorization. -/
private lemma prod_filter_eq_prod :
    ∏ p ∈ n.primeFactors with q p, p ^ n.factorization p =
      (n.factorization.filter q).prod fun p k => p ^ k := by
  rw [Finsupp.prod, Finsupp.support_filter, Nat.support_factorization]
  refine prod_congr rfl fun p hp => ?_
  rw [Finsupp.filter_apply_pos _ _ (mem_filter.1 hp).2]

/-- The factorization of a filtered product of prime powers is the filtered
factorization. -/
private lemma factorization_prod_filter :
    (∏ p ∈ n.primeFactors with q p, p ^ n.factorization p).factorization =
      n.factorization.filter q := by
  rw [prod_filter_eq_prod]
  refine Nat.prod_pow_factorization_eq_self fun p hp => ?_
  exact Nat.prime_of_mem_primeFactors (mem_filter.1 hp).1

end

section
variable (P : Finset ℕ)

section
variable (n : ℕ)

/-- The factorization of `n̄` is that of `n` off `P`. -/
lemma factorization_stripPrimes :
    (stripPrimes P n).factorization = n.factorization.filter (· ∉ P) :=
  factorization_prod_filter _ n

/-- The factorization of `n_P` is that of `n` on `P`. -/
lemma factorization_keepPrimes :
    (keepPrimes P n).factorization = n.factorization.filter (· ∈ P) :=
  factorization_prod_filter _ n

/-- `n̄` is never zero. -/
lemma stripPrimes_ne_zero : stripPrimes P n ≠ 0 :=
  prod_ne_zero_iff.2 fun _ hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (mem_filter.1 hp).1).ne_zero

/-- `n_P` is never zero. -/
lemma keepPrimes_ne_zero : keepPrimes P n ≠ 0 :=
  prod_ne_zero_iff.2 fun _ hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (mem_filter.1 hp).1).ne_zero

end

/-- `n = n̄ · n_P` for `n ≠ 0`. -/
lemma stripPrimes_mul_keepPrimes {n : ℕ} (hn : n ≠ 0) :
    stripPrimes P n * keepPrimes P n = n := by
  refine Nat.eq_of_factorization_eq
    (mul_ne_zero (stripPrimes_ne_zero P n) <| keepPrimes_ne_zero P n) hn fun p => ?_
  rw [Nat.factorization_mul (stripPrimes_ne_zero P n) <| keepPrimes_ne_zero P n,
    factorization_stripPrimes, factorization_keepPrimes, Finsupp.add_apply,
    Finsupp.filter_apply, Finsupp.filter_apply]
  by_cases h : p ∈ P <;> simp [h]

end

/-- A number whose factorization is supported off `P` (or on `P`) is
recovered from its factorization filtered accordingly. -/
private lemma eq_of_factorization_filter {q : ℕ → Prop} [DecidablePred q] {a b : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hqa : ∀ p ∈ a.primeFactors, q p)
    (hqb : ∀ p ∈ b.primeFactors, ¬ q p) :
    (a * b).factorization.filter q = a.factorization := by
  rw [Nat.factorization_mul ha hb, Finsupp.filter_add]
  ext p
  rw [Finsupp.add_apply, Finsupp.filter_apply, Finsupp.filter_apply]
  by_cases h : q p
  · simp [h, show b.factorization p = 0 by
        by_contra hne
        exact hqb p (Nat.support_factorization b ▸ Finsupp.mem_support_iff.2 hne) h]
  · simp [h, show a.factorization p = 0 by
        by_contra hne
        exact h <| hqa p <| Nat.support_factorization a ▸ Finsupp.mem_support_iff.2 hne]

section
variable {P : Finset ℕ}

/-- If `e` has no prime of `P` and `c` only primes of `P`, then the strip of
`e c` is `e` and its `P`-part is `c`. -/
lemma stripPrimes_keepPrimes_mul {e c : ℕ} (he : e ≠ 0) (hc : c ≠ 0)
    (heP : ∀ p ∈ e.primeFactors, p ∉ P) (hcP : ∀ p ∈ c.primeFactors, p ∈ P) :
    stripPrimes P (e * c) = e ∧ keepPrimes P (e * c) = c := by
  constructor
  · refine Nat.eq_of_factorization_eq (stripPrimes_ne_zero P _) he fun p => ?_
    rw [factorization_stripPrimes, eq_of_factorization_filter he hc heP
      fun p hp h => h <| hcP p hp]
  · refine Nat.eq_of_factorization_eq (keepPrimes_ne_zero P _) hc fun p => ?_
    rw [factorization_keepPrimes, mul_comm, eq_of_factorization_filter hc he hcP
      heP]

/-- The prime factors of `n̄` avoid `P`. -/
lemma not_mem_of_mem_primeFactors_stripPrimes {n p : ℕ}
    (hp : p ∈ (stripPrimes P n).primeFactors) : p ∉ P := by
  rw [← Nat.support_factorization, factorization_stripPrimes, Finsupp.support_filter] at hp
  exact mem_filter.1 hp |>.2

/-- The prime factors of `n_P` lie in `P`. -/
lemma mem_of_mem_primeFactors_keepPrimes {n p : ℕ}
    (hp : p ∈ (keepPrimes P n).primeFactors) : p ∈ P := by
  rw [← Nat.support_factorization, factorization_keepPrimes, Finsupp.support_filter] at hp
  exact mem_filter.1 hp |>.2

/-- The prime factors of a divisor of `n̄` avoid `P`. -/
lemma not_mem_of_dvd_stripPrimes {n e p : ℕ} (he : e ∣ stripPrimes P n)
    (hp : p ∈ e.primeFactors) : p ∉ P :=
  not_mem_of_mem_primeFactors_stripPrimes
    <| Nat.primeFactors_mono he (stripPrimes_ne_zero P n) hp

/-- The prime factors of a divisor of `n_P` lie in `P`. -/
lemma mem_of_dvd_keepPrimes {n c p : ℕ} (hc : c ∣ keepPrimes P n)
    (hp : p ∈ c.primeFactors) : p ∈ P :=
  mem_of_mem_primeFactors_keepPrimes <| Nat.primeFactors_mono hc (keepPrimes_ne_zero P n) hp

variable {d : ℕ} {m : Fin d → ℕ} (hm : ∀ i, m i ≠ 0)
include hm

/-- The strip of a product of nonzero factors is the product of the strips. -/
lemma stripPrimes_prod :
    ∏ i, stripPrimes P (m i) = stripPrimes P (∏ i, m i) := by
  refine Nat.eq_of_factorization_eq (prod_ne_zero_iff.2 fun i _ => stripPrimes_ne_zero P _)
    (stripPrimes_ne_zero P _) fun p => ?_
  rw [Nat.factorization_prod fun i _ => stripPrimes_ne_zero P _, factorization_stripPrimes,
    Nat.factorization_prod fun i _ => hm i, Finsupp.filter_sum]
  simp only [factorization_stripPrimes]

/-- The `P`-part of a product of nonzero factors is the product of the
`P`-parts. -/
lemma keepPrimes_prod :
    ∏ i, keepPrimes P (m i) = keepPrimes P (∏ i, m i) := by
  refine Nat.eq_of_factorization_eq (prod_ne_zero_iff.2 fun i _ => keepPrimes_ne_zero P _)
    (keepPrimes_ne_zero P _) fun p => ?_
  rw [Nat.factorization_prod fun i _ => keepPrimes_ne_zero P _, factorization_keepPrimes,
    Nat.factorization_prod fun i _ => hm i, Finsupp.filter_sum]
  simp only [factorization_keepPrimes]

end

/-- Stripping a subset first does not change the strip. -/
lemma stripPrimes_stripPrimes {P Q : Finset ℕ} (hQP : Q ⊆ P) (n : ℕ) :
    stripPrimes P (stripPrimes Q n) = stripPrimes P n := by
  refine Nat.eq_of_factorization_eq (stripPrimes_ne_zero P _) (stripPrimes_ne_zero P _)
    fun p => ?_
  rw [factorization_stripPrimes, factorization_stripPrimes, factorization_stripPrimes,
    Finsupp.filter_apply, Finsupp.filter_apply, Finsupp.filter_apply]
  by_cases h : p ∈ P
  · simp [h]
  grind

/-! ### Splitting factorizations -/

/-- A `d`-fold factorization of `n` is a pair of `d`-fold factorizations of
`n̄` and of `n_P`. -/
theorem sum_finMulAntidiag_eq_mul (P : Finset ℕ) (d : ℕ) {n : ℕ} (hn : n ≠ 0)
    (φ ψ : ℕ → ℝ) :
    ∑ m ∈ Nat.finMulAntidiag d n, ∏ i, φ (stripPrimes P <| m i) * ψ (keepPrimes P <| m i) =
      (∑ e ∈ Nat.finMulAntidiag d <| stripPrimes P n, ∏ i, φ (e i)) *
        ∑ c ∈ Nat.finMulAntidiag d <| keepPrimes P n, ∏ i, ψ (c i) := by
  rw [sum_mul_sum, ← sum_product']
  simp_rw [← prod_mul_distrib]
  refine sum_nbij' (fun m => (fun i => stripPrimes P <| m i, fun i => keepPrimes P <| m i))
    (fun ec i => ec.1 i * ec.2 i) ?_ ?_ ?_ ?_ fun _ _ => rfl
  · intro m hm
    have hm' := Nat.ne_zero_of_mem_finMulAntidiag hm
    have hprod := Nat.prod_eq_of_mem_finMulAntidiag hm
    simp only [mem_product, Nat.mem_finMulAntidiag]
    exact ⟨⟨by rw [stripPrimes_prod hm', hprod], stripPrimes_ne_zero P n⟩,
      by rw [keepPrimes_prod hm', hprod], keepPrimes_ne_zero P n⟩
  · rintro ⟨e, c⟩ hec
    simp only [mem_product, Nat.mem_finMulAntidiag] at hec ⊢
    refine ⟨?_, hn⟩
    rw [prod_mul_distrib, hec.1.1, hec.2.1, stripPrimes_mul_keepPrimes P hn]
  · intro m hm
    funext i
    exact stripPrimes_mul_keepPrimes P <| Nat.ne_zero_of_mem_finMulAntidiag hm i
  · rintro ⟨e, c⟩ hec
    simp only [mem_product] at hec
    have h :=
      fun i => stripPrimes_keepPrimes_mul (Nat.ne_zero_of_mem_finMulAntidiag hec.1 i)
        (Nat.ne_zero_of_mem_finMulAntidiag hec.2 i)
        (fun p hp => not_mem_of_dvd_stripPrimes (Nat.dvd_of_mem_finMulAntidiag hec.1 i) hp)
        fun p hp => mem_of_dvd_keepPrimes (Nat.dvd_of_mem_finMulAntidiag hec.2 i) hp
    simp_all

/-- There are at most `d^{Ω(n)}` ways to write `n` as a product of `d`
factors. -/
theorem card_finMulAntidiag_le (d : ℕ) :
    ∀ n : ℕ, (Nat.finMulAntidiag d n).card ≤ d ^ ArithmeticFunction.cardFactors n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 2 with hn | hn
    · interval_cases n
      · positivity
      · simp [Nat.finMulAntidiag_one]
    obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd <| show n ≠ 1 by omega
    obtain ⟨m, rfl⟩ := hpn
    have hm : m ≠ 0 := by rintro rfl; omega
    have hlt := lt_mul_left (Nat.pos_of_ne_zero hm) hp.one_lt
    rw [ArithmeticFunction.cardFactors_mul hp.ne_zero hm,
      ArithmeticFunction.cardFactors_apply_prime hp, add_comm, pow_succ']
    -- every factorization of `p m` multiplies one factor of a factorization of `m` by `p`
    calc _
        ≤ ((univ : Finset (Fin d)) ×ˢ Nat.finMulAntidiag d m).card := by
          refine card_le_card_of_surjOn
            (fun ig => Function.update ig.2 ig.1 <| p * ig.2 ig.1) fun f hf => ?_
          have hf' := Nat.prod_eq_of_mem_finMulAntidiag hf
          obtain ⟨i, -, hi⟩ := Prime.dvd_finsetProd_iff hp.prime _ |>.1
            <| hf' ▸ dvd_mul_right p m
          obtain ⟨a, ha⟩ := hi
          refine ⟨(i, Function.update f i a), ?_, ?_⟩
          · simp only [coe_product, coe_univ, Set.mem_prod, Set.mem_univ, mem_coe,
              Nat.mem_finMulAntidiag, true_and]
            refine ⟨?_, hm⟩
            rw [← mul_prod_erase univ f <| mem_univ i, ha, mul_assoc] at hf'
            rw [prod_update_of_mem <| mem_univ i, ← Nat.eq_of_mul_eq_mul_left hp.pos hf']
            congr 1
            exact prod_congr (by ext; simp) fun _ _ => rfl
          · simp [← ha]
      _ ≤ _ := by
          rw [card_product, card_univ, Fintype.card_fin]
          exact Nat.mul_le_mul_left _ <| ih m hlt

end

/-!
# The proxy coefficient and its core

For `v = m₁ ⋯ m_j`, the proxy sum weights `v` by the proxy coefficient
`A_j(v) = ∑_{m₁ ⋯ m_j = v} ∏ a_j(m_i)`. The stripped proxy splits as
`a_j(m) = b(m̄) j^{-Ω_P(m)}` with `b(e) = [e > x^γ] [e Y-rough] / (D_j log e)`,
so the allocation identity gives `A_j(v) = G_j(v) ρ_j(v)` with the core
`G_j(v) = ∑_{e₁ ⋯ e_j = v̄} ∏ b(e_i)` and the allocation factor
`ρ_j(v) = d_j(v_P) j^{-Ω_P(v)} ∈ [0, 1]`, equal to `1` unless a candidate
square divides `v`. The core depends only on `v̄`, so it is invariant
under every candidate prime, active or not.
-/

section
open Finset

/-- The candidate groups `𝒞`, small and big. -/
def candidateGroups (x : ℝ) : Finset <| Finset ℕ :=
  smallGroups x ∪ bigGroups x

section
variable (x γ : ℝ)

/-- The factor `b(e) = [e > x^γ] [e Y-rough] / (D_j log e)` of the core. -/
def coreFactor (j e : ℕ) : ℝ :=
  if x ^ γ < e ∧ ∀ p ∈ e.primeFactors, proxyCutoff x < p then
    1 / (dampedDensity x j * Real.log e)
  else 0

/-- The core `G_j(v) = ∑_{e₁ ⋯ e_j = v̄} ∏ b(e_i)`. -/
def proxyCore (j v : ℕ) : ℝ :=
  ∑ e ∈ Nat.finMulAntidiag j <| candidateStrip x v, ∏ i, coreFactor x γ j (e i)

/-- The proxy coefficient `A_j(v) = ∑_{m₁ ⋯ m_j = v} ∏ a_j(m_i)`. -/
def proxyCoeff (j v : ℕ) : ℝ :=
  ∑ m ∈ Nat.finMulAntidiag j v, ∏ i, strippedProxy x γ j (m i)

end

/-- The allocation factor `ρ_j(v) = d_j(v_P) j^{-Ω_P(v)}`. -/
def allocationFactor (x : ℝ) (j v : ℕ) : ℝ :=
  (Nat.finMulAntidiag j <| keepPrimes (candidatePrimes x) v).card *
    ((j : ℝ)⁻¹) ^ candidateOmega x v

/-! ### The allocation identity -/

section
variable (x : ℝ) (n : ℕ)

/-- `Ω_P(n) = Ω(n_P)`. -/
lemma candidateOmega_eq_cardFactors :
    candidateOmega x n = ArithmeticFunction.cardFactors (keepPrimes (candidatePrimes x) n) := by
  rw [ArithmeticFunction.cardFactors_eq_sum_factorization, factorization_keepPrimes,
    Finsupp.sum, Finsupp.support_filter, Nat.support_factorization, candidateOmega]
  refine sum_congr rfl fun p hp => ?_
  rw [Finsupp.filter_apply_pos _ _ (mem_filter.1 hp).2]

/-- `Ω_P(n) = Ω_P(n_P)`. -/
lemma candidateOmega_keepPrimes :
    candidateOmega x (keepPrimes (candidatePrimes x) n) = candidateOmega x n := by
  rw [candidateOmega_eq_cardFactors, candidateOmega_eq_cardFactors]
  congr 1
  refine Nat.eq_of_factorization_eq (keepPrimes_ne_zero _ _) (keepPrimes_ne_zero _ _)
    fun p => ?_
  rw [factorization_keepPrimes, factorization_keepPrimes]
  simp only [Finsupp.filter_apply]
  split_ifs <;> rfl

end

/-- The stripped proxy splits as `a_j(m) = b(m̄) j^{-Ω_P(m_P)}`. -/
lemma strippedProxy_eq (x γ : ℝ) (j m : ℕ) :
    strippedProxy x γ j m = coreFactor x γ j (candidateStrip x m) *
      ((j : ℝ)⁻¹) ^ candidateOmega x (keepPrimes (candidatePrimes x) m) := by
  rw [candidateOmega_keepPrimes]
  unfold strippedProxy coreFactor dampedWeight
  grind

/-- `Ω` is additive over products of nonzero factors. -/
lemma cardFactors_prod {ι : Type*} (s : Finset ι) {f : ι → ℕ} (hf : ∀ i ∈ s, f i ≠ 0) :
    ArithmeticFunction.cardFactors (∏ i ∈ s, f i) =
      ∑ i ∈ s, ArithmeticFunction.cardFactors (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, ArithmeticFunction.cardFactors_mul
      (hf a <| mem_insert_self a s) <| prod_ne_zero_iff.2 fun i hi => hf i <| mem_insert_of_mem hi,
      ih fun i hi => hf i <| mem_insert_of_mem hi]

/-- The allocation identity `A_j(v) = G_j(v) ρ_j(v)`. -/
theorem proxyCoeff_eq (x γ : ℝ) (j : ℕ) {v : ℕ} (hv : v ≠ 0) :
    proxyCoeff x γ j v = proxyCore x γ j v * allocationFactor x j v := by
  simp only [proxyCoeff, proxyCore, strippedProxy_eq, candidateStrip]
  rw [sum_finMulAntidiag_eq_mul _ _ hv (coreFactor x γ j)
    fun c => ((j : ℝ)⁻¹) ^ candidateOmega x c]
  congr 1
  rw [allocationFactor, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun c hc => ?_
  rw [prod_pow_eq_pow_sum]
  congr 1
  have hc0 := Nat.ne_zero_of_mem_finMulAntidiag hc
  simp_rw [candidateOmega_eq_cardFactors]
  rw [← cardFactors_prod _ fun i _ => keepPrimes_ne_zero _ _, keepPrimes_prod hc0,
    Nat.prod_eq_of_mem_finMulAntidiag hc, ← candidateOmega_eq_cardFactors,
    ← candidateOmega_eq_cardFactors, candidateOmega_keepPrimes]

section
variable (x : ℝ)

/-- The allocation factor is nonnegative. -/
lemma allocationFactor_nonneg (j v : ℕ) : 0 ≤ allocationFactor x j v := by
  unfold allocationFactor
  positivity

section
variable {j : ℕ} (hj : 1 ≤ j)
include hj

/-- The allocation factor is at most `1`, since `d_j(n) ≤ j^{Ω(n)}`. -/
lemma allocationFactor_le_one (v : ℕ) :
    allocationFactor x j v ≤ 1 := by
  rw [allocationFactor, candidateOmega_eq_cardFactors, inv_pow, ← div_eq_mul_inv,
    div_le_one <| by positivity]
  exact_mod_cast card_finMulAntidiag_le j _

/-- Off the candidate-square multiples the allocation factor is exactly `1`:
`j^{ω_P(v)} j^{-ω_P(v)} = 1`. -/
lemma allocationFactor_eq_one {v : ℕ}
    (hv : Squarefree <| keepPrimes (candidatePrimes x) v) : allocationFactor x j v = 1 := by
  have hj0 : (j : ℝ) ≠ 0 := by positivity
  rw [allocationFactor, Nat.card_finMulAntidiag_of_squarefree hv,
    ArithmeticFunction.cardDistinctFactors_eq_cardFactors_iff_squarefree
      (keepPrimes_ne_zero _ _) |>.2 hv, ← candidateOmega_eq_cardFactors]
  push_cast
  simp [*]

end

/-- If the candidate part of `v ≠ 0` is not squarefree, then `p² ∣ v` for a
candidate prime `p`. -/
lemma exists_sq_dvd_of_not_squarefree {v : ℕ} (hv : v ≠ 0)
    (h : ¬ Squarefree (keepPrimes (candidatePrimes x) v)) :
    ∃ p ∈ candidatePrimes x, p * p ∣ v := by
  rw [Nat.squarefree_iff_prime_squarefree] at h
  push Not at h
  obtain ⟨p, hp, hpp⟩ := h
  refine ⟨p, mem_of_mem_primeFactors_keepPrimes <| Nat.mem_primeFactors.2
    ⟨hp, dvd_mul_right p p |>.trans hpp, keepPrimes_ne_zero _ _⟩, hpp.trans ?_⟩
  exact ⟨stripPrimes _ v, by rw [mul_comm, stripPrimes_mul_keepPrimes _ hv]⟩

end

/-! ### Positivity and invariance -/

/-- The candidate primes are prime. -/
lemma prime_of_mem_candidatePrimes {x : ℝ} {p : ℕ} (hp : p ∈ candidatePrimes x) :
    p.Prime := by
  obtain ⟨g, hg, hpg⟩ := mem_biUnion.1 hp
  rcases mem_union.1 hg with hg | hg <;>
  · obtain ⟨i, -, rfl⟩ := mem_image.1 hg
    exact mem_filter.1 hpg |>.2

/-- The damped density is positive for `j ≥ 1`. -/
lemma dampedDensity_pos (x : ℝ) {j : ℕ} (hj : 1 ≤ j) : 0 < dampedDensity x j := by
  have hj1 : (j : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ <| by exact_mod_cast hj
  refine mul_pos (prod_pos fun p hp => ?_) <| prod_pos fun p hp => inv_pos.2 ?_
  · have hp2 : (2 : ℝ) ≤ p := by
      have := mem_filter.1 hp |>.1
      rw [mem_Icc, Nat.ceil_le] at this
      exact this.1
    rw [sub_pos, div_lt_one <| by linarith]
    linarith
  · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast prime_of_mem_candidatePrimes hp |>.two_le
    rw [sub_pos, div_lt_one <| by linarith]
    linarith

variable {x γ : ℝ} {j : ℕ}

section
variable (hj : 1 ≤ j) (hxγ : 1 ≤ x ^ γ)
include hj hxγ

/-- The core factor is nonnegative when `x^γ ≥ 1`. -/
lemma coreFactor_nonneg (e : ℕ) :
    0 ≤ coreFactor x γ j e := by
  unfold coreFactor
  split_ifs with h
  · have := dampedDensity_pos x hj
    positivity
  · exact le_rfl

/-- The core is nonnegative when `x^γ ≥ 1`. -/
lemma proxyCore_nonneg (v : ℕ) :
    0 ≤ proxyCore x γ j v :=
  sum_nonneg fun _ _ => prod_nonneg fun _ _ => coreFactor_nonneg hj hxγ _

end

/-- The core is invariant under stripping any set of candidate primes. -/
lemma proxyCore_stripPrimes {S : Finset ℕ} (hS : S ⊆ candidatePrimes x)
    (v : ℕ) : proxyCore x γ j (stripPrimes S v) = proxyCore x γ j v := by
  rw [proxyCore, proxyCore, candidateStrip, candidateStrip, stripPrimes_stripPrimes hS]

end

/-!
# Success coins and the signed expansions

E6–E7 of the blueprint. Toss independent coins in the candidate groups `𝒞`
with success probability
`s_g(w) = c₁ [q₀^{ω_g(w) - 1} ω_g(w) / V_g] [q₀^{ω_g(w+1) - 1} ω_g(w+1) / V_g]`,
with `q₀ = 1/2` on both endpoints `u = w` and `v = w + 1`. The success
patterns `P ⊆ 𝒞` have weights `∏_{g ∈ P} s_g ∏_{g ∉ P} (1 - s_g)`, summing to
`1`. Those with at least `c₂ T` successes of each kind form the success
probability; the rest is the failure probability, removed before any signed
expansion. Expanding the failure factors of a retained pattern gives
`∑_{Q ⊆ 𝒞 ∖ P} (-1)^{|Q|} ∏_{g ∈ P ∪ Q} s_g`, and the product of coins over
a set `S` is `c₁^{|S|} W_{1,q₀}(w) W_{1,q₀}(w+1)` for the active groups `S`.

The clustered inert polynomial likewise expands into monomials
`∏_{(c,i) ∈ S} w_{c,i}`, each a marked weight of `|S|` bands.
-/

/-! ### Products of marked weights -/

section
open Finset

section
variable {ι : Type*} (s : Finset ι) {q : ℝ} (hq : q ≠ 0)
include hq

/-- A product of `zpow`s of a nonzero number is the `zpow` of the sum. -/
lemma prod_zpow_eq_zpow_sum (f : ι → ℤ) :
    ∏ i ∈ s, q ^ f i = q ^ ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [prod_insert ha, sum_insert ha, ih, zpow_add₀ hq]

/-- A marked weight is the product of its single-group weights. -/
lemma markedWeight_eq_prod (G : ι → Finset ℕ) (n : ℕ) :
    markedWeight s q G n = ∏ i ∈ s, markedWeight {i} q G n := by
  simp only [markedWeight, sum_singleton, card_singleton, prod_singleton]
  rw [prod_mul_distrib, prod_zpow_eq_zpow_sum s hq]
  congr 2
  simp

end

/-- The single-band weight is the marked weight of one band. -/
lemma bandWeight_eq (q x a : ℝ) (n : ℕ) {ι : Type*} (i : ι) (G : ι → Finset ℕ)
    (hG : G i = band x a) : bandWeight q x a n = markedWeight {i} q G n := by
  simp [bandWeight, markedWeight, hG]

/-! ### Expanding products of `1 - y` -/

/-- `∏_{i ∈ s} (1 - y_i) = ∑_{t ⊆ s} (-1)^{|t|} ∏_{i ∈ t} y_i`. -/
lemma prod_one_sub_eq_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (y : ι → ℝ) :
    ∏ i ∈ s, (1 - y i) = ∑ t ∈ s.powerset, (-1) ^ t.card * ∏ i ∈ t, y i := by
  have h := prod_add (-y ·) (fun _ => (1 : ℝ)) s
  simp only [prod_const_one, mul_one, prod_neg] at h
  rw [← h]
  exact prod_congr rfl fun i _ => by ring

/-! ### Success coins -/

/-- The success coin `s_g(w)` with `q₀ = 1/2` at `u = w` and `v = w + 1`. -/
def successCoin (c₁ : ℝ) (g : Finset ℕ) (w : ℕ) : ℝ :=
  c₁ * markedWeight {g} (1 / 2) id w * markedWeight {g} (1 / 2) id (w + 1)

/-- A pattern has many successes: at least `c₂ T` groups of each kind. -/
def ManySuccesses (c₂ x : ℝ) (P : Finset <| Finset ℕ) : Prop :=
  c₂ * logLog x ≤ (P ∩ smallGroups x).card ∧ c₂ * logLog x ≤ (P ∩ bigGroups x).card

/-- Many successes is decided classically. -/
noncomputable instance (c₂ x : ℝ) : DecidablePred <| ManySuccesses c₂ x :=
  fun _ => Classical.dec _

/-- The weight `∏_{g ∈ P} s_g ∏_{g ∈ 𝒞 ∖ P} (1 - s_g)` of the success pattern
`P`. -/
def patternWeight (c₁ x : ℝ) (P : Finset <| Finset ℕ) (w : ℕ) : ℝ :=
  (∏ g ∈ P, successCoin c₁ g w) * ∏ g ∈ candidateGroups x \ P, (1 - successCoin c₁ g w)

section
variable (c₁ c₂ x : ℝ) (w : ℕ)

/-- The probability of many successes. -/
def successProb : ℝ :=
  ∑ P ∈ candidateGroups x |>.powerset with ManySuccesses c₂ x P, patternWeight c₁ x P w

/-- The probability of few successes in either family. -/
def failureProb : ℝ :=
  ∑ P ∈ candidateGroups x |>.powerset with ¬ ManySuccesses c₂ x P, patternWeight c₁ x P w

/-- The success and failure probabilities add up to `1`. -/
lemma successProb_add_failureProb :
    successProb c₁ c₂ x w + failureProb c₁ c₂ x w = 1 := by
  rw [successProb, failureProb, sum_filter_add_sum_filter_not]
  have h := prod_add (successCoin c₁ · w) (1 - successCoin c₁ · w)
    <| candidateGroups x
  simp only [add_sub_cancel, prod_const_one] at h
  exact h.symm

end

/-- With coins in `[0, 1]`, pattern weights are nonnegative. -/
lemma patternWeight_nonneg {c₁ x : ℝ} {w : ℕ}
    (hs : ∀ g ∈ candidateGroups x, 0 ≤ successCoin c₁ g w ∧ successCoin c₁ g w ≤ 1)
    {P : Finset <| Finset ℕ} (hP : P ⊆ candidateGroups x) : 0 ≤ patternWeight c₁ x P w :=
  mul_nonneg (prod_nonneg fun g hg => hs g (hP hg) |>.1)
    <| prod_nonneg fun g hg => sub_nonneg.2 (hs g (mem_sdiff.1 hg).1).2

section
variable {c₁ c₂ x : ℝ} {w : ℕ}
  (hs : ∀ g ∈ candidateGroups x, 0 ≤ successCoin c₁ g w ∧ successCoin c₁ g w ≤ 1)
include hs

/-- With coins in `[0, 1]`, the success probability lies in `[0, 1]`. -/
lemma successProb_mem_Icc :
    0 ≤ successProb c₁ c₂ x w ∧ successProb c₁ c₂ x w ≤ 1 := by
  have h₁ : 0 ≤ successProb c₁ c₂ x w :=
    sum_nonneg fun _ hP => patternWeight_nonneg hs <| mem_powerset.1 (mem_filter.1 hP).1
  have h₂ : 0 ≤ failureProb c₁ c₂ x w :=
    sum_nonneg fun _ hP => patternWeight_nonneg hs <| mem_powerset.1 (mem_filter.1 hP).1
  have := successProb_add_failureProb c₁ c₂ x w
  exact ⟨h₁, by linarith⟩

/-- The failure probability is nonnegative when the coins lie in `[0, 1]`. -/
lemma failureProb_nonneg :
    0 ≤ failureProb c₁ c₂ x w :=
  sum_nonneg fun _ hP => patternWeight_nonneg hs <| mem_powerset.1 (mem_filter.1 hP).1

end

/-- The product of the coins over `S` is `c₁^{|S|} W_{1,q₀}(w) W_{1,q₀}(w + 1)`. -/
lemma prod_successCoin (c₁ : ℝ) (S : Finset <| Finset ℕ) (w : ℕ) :
    ∏ g ∈ S, successCoin c₁ g w =
      c₁ ^ S.card * markedWeight S (1 / 2) id w * markedWeight S (1 / 2) id (w + 1) := by
  rw [markedWeight_eq_prod S (by norm_num) id w, markedWeight_eq_prod S (by norm_num) id <| w + 1,
    ← prod_const, ← prod_mul_distrib, ← prod_mul_distrib]
  rfl

/-- The signed expansion of the success probability:
`∑_{P good} ∑_{Q ⊆ 𝒞 ∖ P} (-1)^{|Q|} c₁^{|P ∪ Q|} W_{1,q₀}(w) W_{1,q₀}(w + 1)`,
with the active set `P ∪ Q`. -/
lemma successProb_eq (c₁ c₂ x : ℝ) (w : ℕ) :
    successProb c₁ c₂ x w =
      ∑ P ∈ candidateGroups x |>.powerset with ManySuccesses c₂ x P,
        ∑ Q ∈ (candidateGroups x \ P).powerset, (-1) ^ Q.card * c₁ ^ (P ∪ Q).card *
          (markedWeight (P ∪ Q) (1 / 2) id w * markedWeight (P ∪ Q) (1 / 2) id (w + 1)) := by
  refine sum_congr rfl fun P _ => ?_
  rw [patternWeight, prod_one_sub_eq_sum, mul_sum]
  refine sum_congr rfl fun Q hQ => ?_
  rw [show ∀ a b c d : ℝ, a * b * (c * d) = a * (b * c * d) by intros; ring,
    ← prod_successCoin, prod_union <| disjoint_of_subset_right (mem_powerset.1 hQ) disjoint_sdiff]
  ring

/-! ### The inert polynomial -/

/-- The monomial `∏_{(c,i) ∈ S} w_{c,i}(n)` of the inert polynomial. -/
def inertMonomial (q : ℝ) (K : ℕ) (x : ℝ) (S : Finset (ℕ × ℕ)) (n : ℕ) : ℝ :=
  ∏ p ∈ S, bandWeight q x (inertExponent K x p.1 p.2) n

/-- The expansion of the clustered inert polynomial into monomials. -/
lemma inertPoly_eq_sum (q cw : ℝ) (K : ℕ) (CN x : ℝ) (n : ℕ) :
    inertPoly q cw K CN x n =
      ∑ U ∈ range K |>.powerset, ∑ S ∈ (U ×ˢ range (inertPerCluster K CN x)).powerset,
        (-1) ^ (U.card + S.card) * cw ^ S.card * inertMonomial q K x S n := by
  rw [inertPoly, prod_one_sub_eq_sum]
  refine sum_congr rfl fun U _ => ?_
  rw [← prod_product' (f := fun c i => 1 - cw * bandWeight q x (inertExponent K x c i) n),
    prod_one_sub_eq_sum, mul_sum]
  refine sum_congr rfl fun S _ => ?_
  rw [inertMonomial, prod_mul_distrib, prod_const, pow_add]
  ring

/-- A monomial is the marked weight of its bands, enumerated by `Fin |S|`. -/
lemma inertMonomial_eq (q : ℝ) (hq : q ≠ 0) (K : ℕ) (x : ℝ) (S : Finset (ℕ × ℕ)) (n : ℕ) :
    inertMonomial q K x S n =
      markedWeight Finset.univ q (fun i : Fin S.card =>
        band x <| inertExponent K x (S.equivFin.symm i).1.1 (S.equivFin.symm i).1.2) n := by
  rw [markedWeight_eq_prod _ hq, inertMonomial, ← prod_coe_sort S, ← (S.equivFin.symm).prod_comp]
  rfl

end

/-!
# Regrouping the proxy sum by the product

Group the `j`-tuples of the proxy sum by `w = m₁ ⋯ m_j - 1`. The cutoff
forces `x/κ ≤ w ≤ κ x`, so every factorization of `w + 1` lies in the box
`[1, κ x + 1]^j`, and
`Prox_j = ∑_{1 ≤ w ≤ κ x} Φ(w/x) P(w) (f_𝔟(w) - C_𝔟) A_j(w + 1)`.
-/

open Finset

/-- The proxy sum regrouped by `w = ∏ m_i - 1`. -/
theorem proxySum_eq_sum (q cw : ℝ) (K : ℕ) (CN : ℝ) {x : ℝ} (γ : ℝ) {κ : ℝ} (j : ℕ)
    {Φ : ℝ → ℝ} {k : ℕ} (u v : Fin (k + 1) → ℝ) (B : (Fin k → ℕ) → ℝ) (hx : 0 < x)
    (hκ : 0 < κ) (hsupp : ∀ y, Φ y ≠ 0 → κ⁻¹ ≤ y ∧ y ≤ κ) :
    proxySum q cw K CN x γ κ j Φ u v B =
      ∑ w ∈ Icc 1 ⌊κ * x⌋₊,
        Φ (w / x) * endpoint q cw K CN x u v B w * proxyCoeff x γ j (w + 1) := by
  set box := Fintype.piFinset fun _ : Fin j => Icc 1 ⌊κ * x + 1⌋₊
  set G : (Fin j → ℕ) → ℝ := fun m =>
    Φ (((∏ i, m i : ℕ) - 1 : ℝ) / x) * endpoint q cw K CN x u v B ((∏ i, m i) - 1) *
      ∏ i, strippedProxy x γ j (m i)
  have hκx : 0 ≤ κ * x := by positivity
  -- a nonzero term has `1 ≤ ∏ m - 1 ≤ κ x`
  have hrange : ∀ m ∈ box, G m ≠ 0 → (∏ i, m i) - 1 ∈ Icc 1 ⌊κ * x⌋₊ := by
    intro m _ hm
    have hΦ : Φ (((∏ i, m i : ℕ) - 1 : ℝ) / x) ≠ 0 := fun h => hm <| by simp only [G, h, zero_mul]
    obtain ⟨h1, h2⟩ := hsupp _ hΦ
    have hgt : (1 : ℝ) < (∏ i, m i : ℕ) := by
      have := div_pos_iff_of_pos_right hx |>.1 <| lt_of_lt_of_le (inv_pos.2 hκ) h1
      linarith
    have hgt' : 1 < ∏ i, m i := by exact_mod_cast hgt
    rw [mem_Icc]
    refine ⟨by omega, Nat.le_floor ?_⟩
    rw [Nat.cast_sub hgt'.le, Nat.cast_one]
    rwa [div_le_iff₀ hx] at h2
  rw [proxySum, ← sum_filter_of_ne hrange, ← sum_fiberwise_of_maps_to (t := Icc 1 ⌊κ * x⌋₊)
    (g := fun m => (∏ i, m i) - 1) (f := G) fun m hm => mem_filter.1 hm |>.2]
  refine sum_congr rfl fun w hw => ?_
  have hw1 := mem_Icc.1 hw |>.1
  -- the fiber over `w` is the set of factorizations of `w + 1`
  have hfiber : (box.filter fun m => (∏ i, m i) - 1 ∈ Icc 1 ⌊κ * x⌋₊).filter
      (fun m => (∏ i, m i) - 1 = w) = Nat.finMulAntidiag j (w + 1) := by
    ext m
    simp only [mem_filter, Nat.mem_finMulAntidiag, box, Fintype.mem_piFinset]
    constructor
    · grind
    · rintro ⟨h, -⟩
      have hm := Nat.mem_finMulAntidiag.2 ⟨h, by omega⟩
      refine ⟨⟨fun i => mem_Icc.2 ⟨Nat.pos_of_ne_zero <| Nat.ne_zero_of_mem_finMulAntidiag hm i,
        Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_finMulAntidiag hm i) |>.trans <| by
          rw [Nat.floor_add_one hκx]
          exact Nat.succ_le_succ (mem_Icc.1 hw).2⟩, ?_⟩, ?_⟩
      · rw [h]
        simpa using hw
      · omega
  rw [hfiber, proxyCoeff, mul_sum]
  refine sum_congr rfl fun m hm => ?_
  simp only [G, Nat.prod_eq_of_mem_finMulAntidiag hm, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]

end Erdos408
