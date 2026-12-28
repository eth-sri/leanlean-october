module

public import Erdos408.Extraction.TypeII.Proxy
public import Erdos408.Extraction.TypeII.Rough
public import Mathlib.Algebra.Order.Field.GeomSum

/-!
# Sums of the damped weight

Write `Π_P(u) = ∏_{p ∈ P} (1 - u/p)⁻¹` and `Π_{(Y,N]}(u) = ∏_{Y < p ≤ N} (1 - u/p)⁻¹`, so
that `D_j = ∏_{p ≤ Y} (1 - 1/p) · Π_P(1/j)`.

* Log densities, by the Euler product: `∑_{m ≤ N} g(m)/m ≤ Π_P(t) Π_{(Y,N]}(1)` and
  `∑_{m ≤ N} g(m)² r^{Ω(m)}/m ≤ Π_P(r t²) Π_{(Y,N]}(r)`.
* The candidate logarithm: `∑_{m ≤ N} g(m) log(m/m̄)/m ≤ 2t (∑_P log p/p) ∑_{m ≤ N} g(m)/m`,
  from `g(p^a m) = t^a g(m)`.
* The rough-count bound `∑_{m ≤ W} g(m) ≤ (A W / log Y) Π_P(t) + W^θ ∏_P (1 - p^{-θ})⁻¹`:
  split `m = m̄ · m_P`, count the rough `m̄ ≤ W / m_P` by `roughCount_le`, and bound the
  number of `P`-numbers by Rankin's trick.
-/

public section

namespace Erdos408.TypeII

open Finset

section
variable {x : ℝ} (hL : 1 ≤ Real.log x) (hYP : Real.exp (Real.log x ^ (45 / 100 : ℝ)) < proxyCutoff x)
include hL hYP

/-- Candidate primes lie below `Y` when `exp(L^{0.45}) < Y`. -/
theorem candidate_lt_cutoff {p }
    (hp : p ∈ candidatePrimes x) : p < proxyCutoff x :=
  lt_of_le_of_lt (mem_candidatePrimes hL hp).2.2 hYP

/-- The Euler product over the primes up to `N` splits into the candidate primes and the
primes in `(Y, N]` when the weight vanishes on the other primes up to `Y`. -/
theorem prod_primes_split {N : ℕ}
    (hYN : proxyCutoff x ≤ N) (loc : ℕ → ℝ)
    (hloc : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ proxyCutoff x → p ∉ candidatePrimes x → loc p = 0) :
    ∏ p ∈ (range (N + 1)).filter Nat.Prime, (1 - loc p)⁻¹ =
      (∏ p ∈ candidatePrimes x, (1 - loc p)⁻¹) *
        ∏ p ∈ primesIoc (proxyCutoff x) N, (1 - loc p)⁻¹ := by
  rw [← prod_union (by
      refine disjoint_left.2 fun p hp hp' => ?_
      linarith [candidate_lt_cutoff hL hYP hp, (mem_primesIoc.1 hp').2.1])]
  symm
  refine prod_subset (fun p hp => ?_) fun p hp hnot => ?_
  · rw [mem_filter, mem_range]
    rcases mem_union.1 hp with h | h
    · obtain ⟨hpp, -, hle⟩ := mem_candidatePrimes hL h
      have : (p : ℝ) ≤ N := by linarith
      exact ⟨by exact_mod_cast show (p : ℝ) < N + 1 by linarith, hpp⟩
    · obtain ⟨hpp, -, hle⟩ := mem_primesIoc.1 h
      exact ⟨by exact_mod_cast show (p : ℝ) < N + 1 by linarith, hpp⟩
  · rw [mem_filter, mem_range] at hp
    rw [mem_union, not_or] at hnot
    have hpY : p ≤ proxyCutoff x := by
      by_contra h
      push Not at h
      exact hnot.2 (mem_primesIoc.2 ⟨hp.2, h, by exact_mod_cast by omega⟩)
    grind

end

theorem proxyLoc_nonneg (x) (j p) : 0 ≤ proxyLoc x j p := by
  unfold proxyLoc; positivity

section
variable {x : ℝ}

theorem proxyLoc_of_candidate {j p } (hp : p ∈ candidatePrimes x) :
    proxyLoc x j p = (j : ℝ)⁻¹ := by simp [proxyLoc, hp]

theorem proxyLoc_of_gt (hL : 1 ≤ Real.log x)
    (hYP : Real.exp (Real.log x ^ (45 / 100 : ℝ)) < proxyCutoff x) {j p : ℕ}
    (hp : proxyCutoff x < p) : proxyLoc x j p = 1 := by
  simp [proxyLoc, show p ∉ candidatePrimes x from fun h => by linarith [candidate_lt_cutoff hL hYP h], not_le.2 hp]

theorem proxyLoc_of_le {j p : ℕ} (hpY : p ≤ proxyCutoff x)
    (hP : p ∉ candidatePrimes x) : proxyLoc x j p = 0 := by
  simp [proxyLoc, hP, hpY]

section
variable (hL : 1 ≤ Real.log x)
include hL

section
variable (hYP : Real.exp (Real.log x ^ (45 / 100 : ℝ)) < proxyCutoff x) {N : ℕ} (hYN : proxyCutoff x ≤ N) {j : ℕ} (hj : 1 ≤ j)
include hYP hYN hj

/-- The log density `∑_{m ≤ N} g(m)/m ≤ Π_P(t) Π_{(Y,N]}(1)`. -/
theorem sum_dampedWeight_div_le :
    ∑ m ∈ Icc 1 N, dampedWeight x j m / m ≤
      (∏ p ∈ candidatePrimes x, (1 - (j : ℝ)⁻¹ / p)⁻¹) *
        ∏ p ∈ primesIoc (proxyCutoff x) N, (1 - (1 : ℝ) / p)⁻¹ := by
  have hsum : ∑ m ∈ Icc 1 N, dampedWeight x j m / m =
      ∑ m ∈ Icc 1 N, cmul (fun p => proxyLoc x j p / p) m := by
    refine sum_congr rfl fun m hm => ?_
    have hm0 : m ≠ 0 := by grind
    rw [dampedWeight_eq_cmul x j hm0, cmul_div hm0]
  rw [hsum]
  refine (sum_cmul_le_prod (fun p hp => by have := proxyLoc_nonneg x j p; positivity)
    (fun p hp => ?_) N).trans (le_of_eq ?_)
  · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    rw [div_lt_one (by linarith)]
    linarith [show proxyLoc x j p ≤ 1 by
        unfold proxyLoc
        split_ifs
        · exact inv_le_one_of_one_le₀ (by exact_mod_cast hj)
        · exact zero_le_one
        · exact le_rfl]
  · rw [prod_primes_split hL hYP hYN _ fun p hp hpY hP => by
      rw [proxyLoc_of_le hpY hP, zero_div]]
    congr 1
    · exact prod_congr rfl fun p hp => by rw [proxyLoc_of_candidate hp]
    · exact prod_congr rfl fun p hp => by
        rw [proxyLoc_of_gt hL hYP (mem_primesIoc.1 hp).2.1]

/-- The twisted second log density `∑_{m ≤ N} g(m)² r^{Ω(m)}/m ≤ Π_P(r t²) Π_{(Y,N]}(r)`. -/
theorem sum_dampedWeight_sq_div_le {r : ℝ} (hr : 0 ≤ r) (hrj : r ≤ j)
    (hrY : r < proxyCutoff x) :
    ∑ m ∈ Icc 1 N, dampedWeight x j m ^ 2 * cmul (fun _ => r) m / m ≤
      (∏ p ∈ candidatePrimes x, (1 - r * (j : ℝ)⁻¹ ^ 2 / p)⁻¹) *
        ∏ p ∈ primesIoc (proxyCutoff x) N, (1 - r / p)⁻¹ := by
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hsum : ∑ m ∈ Icc 1 N, dampedWeight x j m ^ 2 * cmul (fun _ => r) m / m =
      ∑ m ∈ Icc 1 N, cmul (fun p => proxyLoc x j p * proxyLoc x j p * r / p) m := by
    refine sum_congr rfl fun m hm => ?_
    have hm0 : m ≠ 0 := by grind
    rw [dampedWeight_eq_cmul x j hm0, sq, ← cmul_mul_loc, ← cmul_mul_loc, cmul_div hm0]
  rw [hsum]
  refine (sum_cmul_le_prod (fun p hp => by have := proxyLoc_nonneg x j p; positivity)
    (fun p hp => ?_) N).trans (le_of_eq ?_)
  · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    rw [div_lt_one (by linarith)]
    unfold proxyLoc
    split_ifs with h1 h2
    · have : (j : ℝ)⁻¹ * (j : ℝ)⁻¹ * r ≤ 1 := by
        rw [mul_assoc, inv_mul_le_iff₀ (by linarith), mul_one]
        calc (j : ℝ)⁻¹ * r ≤ (j : ℝ)⁻¹ * j := by gcongr
          _ = 1 := inv_mul_cancel₀ (by linarith)
          _ ≤ j := hj'
      linarith
    · linarith
    linarith
  · rw [prod_primes_split hL hYP hYN _ fun p hp hpY hP => by
      rw [proxyLoc_of_le hpY hP, zero_mul, zero_mul, zero_div]]
    congr 1
    · exact prod_congr rfl fun p hp => by rw [proxyLoc_of_candidate hp]; ring_nf
    · exact prod_congr rfl fun p hp => by
        rw [proxyLoc_of_gt hL hYP (mem_primesIoc.1 hp).2.1, one_mul, one_mul]

end

/-- The candidate logarithm: `∑_{m ≤ N} g(m) log(m / m̄) / m ≤ 2t (∑_P log p / p) ∑ g(m)/m`. -/
theorem sum_dampedWeight_log_div_le {j } (hj : 1 ≤ j)
    (N) :
    ∑ m ∈ Icc 1 N, dampedWeight x j m *
        (Real.log m - Real.log (candidateStrip x m)) / m ≤
      2 * (j : ℝ)⁻¹ * (∑ p ∈ candidatePrimes x, Real.log p / p) *
        ∑ m ∈ Icc 1 N, dampedWeight x j m / m := by
  have ht1 : (j : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (show (1 : ℝ) ≤ j by exact_mod_cast hj)
  set S := ∑ m ∈ Icc 1 N, dampedWeight x j m / m with hS
  -- expand `log(m / m̄)` over the candidate prime powers dividing `m`
  have hgeom : ∀ p ∈ candidatePrimes x, ∑ a ∈ Icc 1 N, ((j : ℝ)⁻¹ / p) ^ a ≤
      2 * (j : ℝ)⁻¹ / p := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_candidatePrimes hL hp).1.two_le
    have hq0 : 0 ≤ (j : ℝ)⁻¹ / p := by positivity
    have hq1 : (j : ℝ)⁻¹ / p ≤ 1 / 2 := by
      gcongr
    rw [show Icc 1 N = Ico 1 (N + 1) from rfl]
    refine (geom_sum_Ico_le_of_lt_one hq0 (by linarith)).trans ?_
    rw [pow_one, div_le_iff₀ (by linarith)]
    have : (j : ℝ)⁻¹ / p * 2 = 2 * (j : ℝ)⁻¹ / p := by ring
    nlinarith
  have hS0 : 0 ≤ S := sum_nonneg fun m _ =>
    div_nonneg (dampedWeight_nonneg x j m) (Nat.cast_nonneg m)
  clear_value S
  calc _
      = _ := by
        rw [sum_congr rfl fun m hm => by rw [(show ∀ m ∈ Icc 1 N, Real.log m - Real.log (candidateStrip x m) = ∑ p ∈ candidatePrimes x, ∑ a ∈ Icc 1 N, if p ^ a ∣ m then Real.log p else 0 by
            intro m hm
            obtain ⟨h1, hmN⟩ := mem_Icc.1 hm
            have hm0 : m ≠ 0 := by omega
            rw [candidateStrip, log_eq_log_stripPrimes_add _ hm0, add_sub_cancel_left,
              filter_mem_eq_inter, inter_comm, ← filter_mem_eq_inter, sum_filter]
            refine sum_congr rfl fun p hp => ?_
            split_ifs with hpm
            · rw [show (m.factorization p : ℝ) = ∑ a ∈ Icc 1 N, if p ^ a ∣ m then (1 : ℝ) else 0 by
                rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_one]
                have : (Icc 1 N).filter (fun a => p ^ a ∣ m) = Icc 1 (m.factorization p) := by
                  ext a
                  simp only [mem_filter, mem_Icc, (Nat.prime_of_mem_primeFactors hpm).pow_dvd_iff_le_factorization hm0]
                  have := Nat.factorization_lt p hm0
                  omega
                rw [this, Nat.card_Icc, Nat.add_sub_cancel], sum_mul]
              simp
            · refine (sum_eq_zero fun a ha => ?_).symm
              rw [ite_eq_right_iff]
              intro hdvd
              have hpp := (mem_candidatePrimes hL hp).1
              have ha1 := (mem_Icc.1 ha).1
              exact absurd (Nat.mem_primeFactors.2 ⟨hpp, (dvd_pow_self p (by omega)).trans hdvd, hm0⟩)
                hpm) m hm]]
        simp only [mul_sum, sum_div]
        rw [sum_comm]
        exact sum_congr rfl fun p _ => sum_comm
    _ ≤ _ :=
        sum_le_sum fun p hp => sum_le_sum fun a ha => (show ∀ p ∈ candidatePrimes x, ∀ a ∈ Icc 1 N, ∑ m ∈ Icc 1 N, dampedWeight x j m * (if p ^ a ∣ m then Real.log p else 0) / m ≤ Real.log p * ((j : ℝ)⁻¹ / p) ^ a * S by
            intro p hp a ha
            have hpp := (mem_candidatePrimes hL hp).1
            have h1 : ∑ m ∈ Icc 1 N, dampedWeight x j m * (if p ^ a ∣ m then Real.log p else 0) / m =
                Real.log p * ∑ m ∈ (Icc 1 N).filter (p ^ a ∣ ·), dampedWeight x j m / m := by
              rw [mul_sum, sum_filter]
              grind
            rw [h1, mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            calc _
                ≤ _ :=
                  sum_le_sum_of_subset_of_nonneg (by
                      intro m hm
                      obtain ⟨hmI, ⟨c, rfl⟩⟩ := mem_filter.1 hm
                      obtain ⟨h1, h2⟩ := mem_Icc.1 hmI
                      have hc : 1 ≤ c := by
                        grind
                      exact mem_image.2 ⟨c, mem_Icc.2 ⟨hc, le_trans (Nat.le_mul_of_pos_left c
                        (pow_pos hpp.pos a)) h2⟩, rfl⟩) fun m _ _ => (fun m =>
                        div_nonneg (dampedWeight_nonneg x j m) (Nat.cast_nonneg m)) m
              _ = _ :=
                  sum_image fun c _ c' _ h =>
                    Nat.eq_of_mul_eq_mul_left (pow_pos hpp.pos a) h
              _ = _ := by
                  rw [hS, mul_sum]
                  refine sum_congr rfl fun c hc => ?_
                  rw [show dampedWeight x j (p ^ a * c) = (j : ℝ)⁻¹ ^ a * dampedWeight x j c by
                      have hm : c ≠ 0 := (by grind)
                      rw [dampedWeight_eq_cmul x j (mul_ne_zero (pow_ne_zero _ hpp.ne_zero) hm),
                        dampedWeight_eq_cmul x j hm, map_mul, cmul_prime_pow _ hpp, proxyLoc_of_candidate hp]]
                  push_cast
                  ring) p hp a ha
    _ = ∑ p ∈ candidatePrimes x, Real.log p * (∑ a ∈ Icc 1 N, ((j : ℝ)⁻¹ / p) ^ a) * S := by
        refine sum_congr rfl fun p _ => ?_
        rw [mul_sum, sum_mul]
    _ ≤ ∑ p ∈ candidatePrimes x, Real.log p * (2 * (j : ℝ)⁻¹ / p) * S := by
        refine sum_le_sum fun p hp => ?_
        have hlogp : 0 ≤ Real.log p := by positivity
        gcongr
        grind
    _ = _ := by
        rw [mul_sum, sum_mul]
        refine sum_congr rfl fun p _ => ?_
        ring

end

end

/-- An Euler product supported on `P` is at most the full product over `P`. -/
theorem prod_primes_ite_le (P : Finset ℕ) (u : ℕ → ℝ) (h0 : ∀ p ∈ P, 0 ≤ u p)
    (h1 : ∀ p ∈ P, u p < 1) (N) :
    ∏ p ∈ (range (N + 1)).filter Nat.Prime, (1 - if p ∈ P then u p else 0)⁻¹ ≤
      ∏ p ∈ P, (1 - u p)⁻¹ := by
  have : ∏ p ∈ (range (N + 1)).filter Nat.Prime, (1 - if p ∈ P then u p else 0)⁻¹ =
      ∏ p ∈ ((range (N + 1)).filter Nat.Prime).filter (· ∈ P), (1 - u p)⁻¹ := by
    simp only [apply_ite (fun y : ℝ => (1 - y)⁻¹), sub_zero, inv_one]
    rw [← prod_filter]
  rw [this]
  refine prod_le_prod_of_subset_of_one_le₀ (fun p hp => (mem_filter.1 hp).2)
    (fun p hp => inv_nonneg.2 (by grind)) fun p hp _ => ?_
  rw [one_le_inv₀ (by grind)]
  grind
