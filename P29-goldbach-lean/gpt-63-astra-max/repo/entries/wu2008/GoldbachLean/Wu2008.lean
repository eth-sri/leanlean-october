module

public import Mathlib

/-!
# Chen's double sieve inequality, with the last summation range repaired

* J. Wu, *Chen's double sieve, Goldbach's conjecture and the twin prime problem, 2*,
  Acta Arith. 131 (2008), Lemma 2.2, (2.2), p. 371.
* R. Li, *On Chen's theorem, Goldbach's conjecture and almost prime twins II*,
  arXiv:2405.05727v4, Lemma 3.1.

We count the contributions of each `a ∈ A` directly. The key is to extend a pair of
prime divisors to a quadruple by prepending the two least distinct prime divisors.
For Υ₁₁ (Li's S₁₅) this requires the full range `Z ≤ p₄ < M`, not the printed
upper bound `N^(1/2 - 2κ₁) / p₃`. See `C11` and the cover in `lemma22_sum`.

The sieve uses strict upper cutoffs. The primes excluded from sifting divide
`N p₁ p₂` for Υ₉ and `N p₁` for Υ₁₀ and Υ₁₁. The explicit error for Wu's
sequence is `4N / (N^κ₁ - 1)`.
-/

@[expose] public noncomputable section
open Finset Classical

variable (A : Finset ℕ) (N e D : ℕ) (k1 k2 y w z : ℝ) (p q r s : ℕ)

namespace GoldbachLean.Wu2008

/-- Every prime divisor of `a` below `y` divides `D`. -/
def WuSieve.Sifted a :=
  ∀ q, Nat.Prime q → q < y → ¬ q ∣ D → ¬ q ∣ a

/-- Wu's `S(Aₑ; P(D), y)`. -/
abbrev WuSieve.S :=
  #{a ∈ A | e ∣ a ∧ WuSieve.Sifted D y a}

/-- Primes in `[w, z)` coprime to `N`. -/
abbrev WuSieve.PS :=
  {p ∈ range ⌈z⌉₊ | Nat.Prime p ∧ w ≤ p ∧ p < z ∧ p.Coprime N}

abbrev WuReal.wk1 : ℝ := 100 / 1327
abbrev WuReal.wk2 : ℝ := 100 / 824
def WuReal.em := 1 / 2 - 3 * k1
abbrev WuReal.e13 : ℝ := 1 / 3

/-- Wu's conditions, allowing equality in the last one. -/
abbrev WuReal.Admissible :=
  1 / 18 ≤ k1 ∧ k1 < k2 ∧ 3 * k1 + k2 < 1 / 2 ∧ 3 * k1 - k2 ≤ 1 / 6

theorem WuReal.wu_admissible : WuReal.Admissible WuReal.wk1 WuReal.wk2 := by
  grind

end GoldbachLean.Wu2008

open GoldbachLean.Wu2008.WuSieve GoldbachLean.Wu2008.WuReal

-- The four cutoffs, in nondecreasing order for `1 < N` and admissible exponents.
local notation "powN" => HPow.hPow (N : ℝ)
local notation "W" => powN k1
local notation "Z" => powN k2
local notation "M" => powN (GoldbachLean.Wu2008.WuReal.em k1)
local notation "T" => powN e13

namespace GoldbachLean.Wu2008.WuSum

/-- Prime pairs below `N`, coprime to `N` and subject to `C`. -/
def P2 C :=
  {q ∈ range N ×ˢ range N |
    q.fst.Prime ∧ q.snd.Prime ∧ q.fst.Coprime N ∧ q.snd.Coprime N ∧ Function.uncurry C q}

/-- The analogous quadruples. Apply `C` to the first two, then the last two primes. -/
def P4 C :=
  {q ∈ range N ×ˢ range N ×ˢ range N ×ˢ range N |
    q.fst.Prime ∧ q.snd.fst.Prime ∧ q.snd.snd.fst.Prime ∧ q.snd.snd.snd.Prime ∧
    q.fst.Coprime N ∧ q.snd.fst.Coprime N ∧ q.snd.snd.fst.Coprime N ∧ q.snd.snd.snd.Coprime N ∧
    Function.uncurry (Function.uncurry C (q.fst, q.snd.fst)) q.snd.snd}

-- Υ₁ and Υ₂ are the same function evaluated at different exponents.
abbrev Y1 := S A 1 N W
abbrev Y2 := Y1

local notation "singles " u => ∑ p ∈ PS N W u, S A p N W
abbrev Y3 := singles T
abbrev Y4 := singles M

-- Each range starts with a half-open interval for the first prime p.
-- `pBetween lo hi rest` prefixes `rest` with the two bounds lo ≤ p < hi.
local notation "pBetween " lo:arg hi:arg rest => lo ≤ p ∧ p < hi ∧ rest
local notation "fits" => p * q ^ 2 < N

abbrev C5 := pBetween W q
  q < Z
abbrev C6 := pBetween W Z
  Z ≤ q ∧ q < M
abbrev C7 := pBetween M q
  fits
abbrev C8 := pBetween W T
  T ≤ q ∧ fits
abbrev C9 := pBetween Z M
  M ≤ q ∧ fits
abbrev C10 := pBetween W q
  q < r ∧ r < s ∧ s < Z
/-- Repaired range: `W ≤ p < q < r < Z ≤ s < M`. -/
abbrev C11 := pBetween W q
  q < r ∧ r < Z ∧ Z ≤ s ∧ s < M

-- In `sievePairs q C ignoring D below u`, q ranges over P2 N C. We count
-- multiples of the product, ignoring the prime divisors of D when sifting at u.
local notation "sievePairs " q:arg c " ignoring " d " below " u =>
  ∑ q ∈ P2 N c, S A (Prod.fst q * Prod.snd q) d u
abbrev Y5 := sievePairs q C5 N k1 k2 ignoring N         below W
abbrev Y6 := sievePairs q C6 N k1 k2 ignoring N         below W
abbrev Y7 := sievePairs q C7 N k1    ignoring N * q.fst below q.snd
abbrev Y8 := sievePairs q C8 N k1    ignoring N * q.fst below q.snd
abbrev Y9 := sievePairs q C9 N k1 k2 ignoring N * q.fst * q.snd
  below Real.sqrt (N / (q.fst * q.snd))

local notation "quads " c => ∑ q ∈ P4 N (c N k1 k2),
  S A (q.fst * q.snd.fst * q.snd.snd.fst * q.snd.snd.snd) (N * q.fst) q.snd.fst
abbrev Y10 := quads C10
abbrev Y11 := quads C11

/-- Number of members of `A` with at most two prime factors, counted with multiplicity. -/
abbrev D12 := #{a ∈ A | ArithmeticFunction.cardFactors a ≤ 2}
/-- The exceptional sifted members. -/
abbrev Esq := #{a ∈ A | Sifted N W a ∧ ¬ Squarefree a}
/-- Wu's sequence `{N - p | p < N prime, p ∤ N}`. -/
abbrev wuA := {p ∈ range N | p.Prime ∧ ¬ p ∣ N}.image N.sub

end GoldbachLean.Wu2008.WuSum
open GoldbachLean.Wu2008.WuSum

-- Use the same inequality over ℤ for the count and over ℝ for the explicit estimate.
local notation "Wu " a:arg k:arg l:arg R " withError " e =>
  (3 * Y1 a N k + Y2 a N l + Y5 a N k l + Y6 a N k l : R) - Y3 a N k - Y4 a N k
    - 2 * Y7 a N k - Y8 a N k - Y9 a N k l - Y10 a N k l - Y11 a N k l
    ≤ 4 * D12 a + 4 * e

local notation "WuA " k:arg l =>
  1 < N → 1 < powN k → Wu (wuA N) k l ℝ withError N / (powN k - 1)

-- Local rules for translating between sieve membership and prime divisibility.
-- In particular, products of distinct prime divisors still divide `a`.
attribute [local grind →] dvd_of_mul_left_dvd dvd_of_mul_right_dvd Nat.Coprime.of_dvd_left
  Nat.le_of_dvd Nat.Prime.pos Nat.Prime.mem_primeFactors
attribute [local grind .] Nat.squarefree_iff_prime_squarefree Nat.ceil_sub_one
  minimal_iff_forall_lt Sifted Nat.coprime_self_sub_left dvd_mul_left Nat.cast_lt
  Nat.coprime_primes Nat.coprime_mul_iff_left Nat.Coprime.mul_dvd_of_dvd_of_dvd
attribute [local grind =_] Nat.pow_two Nat.Prime.coprime_iff_not_dvd card_pos Nat.lt_ceil
  ArithmeticFunction.cardDistinctFactors_eq_cardFactors_iff_squarefree

set_option maxHeartbeats 2000000 in
/-- Wu, Lemma 2.2 (2.2), with the repaired Υ₁₁ and the exact exceptional count. -/
theorem GoldbachLean.Wu2008.WuSum.lemma22_sum : Admissible k1 k2 → 1 < N →
    (∀ a ∈ A, 0 < a ∧ a < N ∧ a.Coprime N) →
    Wu A k1 k2 ℤ withError Esq A N k1 := by
  -- Expand each count as a sum of indicators, then sum over `A` on the outside.
  intros
  simp only [card_filter, sum_comm (t := A), Nat.cast_sum, mul_sum A,
    ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_le_sum
  unfold P2 P4 Function.uncurry
  intro a ha
  -- The first bound uses κ₂ + (1/2 - 3κ₁) ≥ 1/3, i.e. ZM ≥ T.
  have limits : Real.sqrt (N / (Z * M)) ≤ T ∧ W ≤ Z ∧ Z ≤ M ∧ M ≤ T := by
    unfold GoldbachLean.Wu2008.WuReal.em
    simp (disch := positivity) only [Real.sqrt_le_left, div_le_iff₀, sq, ← Real.rpow_add]
    bound [@Real.self_le_rpow_of_one_le]
  -- If `a` fails the first sieve it contributes to no positive term, since W ≤ Z.
  by_cases sift : Sifted N W a <;> simp [sift, -Real.sqrt_div]
  swap
  grind

  -- Iᵢ is the set of indices contributing to Υᵢ at `a`. Name the nine sets
  -- in the simplified inequality without repeating their filter predicates.
  have bindSet {α : Type} s : @card α s = let t := s; t.card := rfl
  simp -zeta +singlePass only [bindSet]
  extract_lets I₅ I₆ I₁₁ I₁₀ I₉ I₈ I₇ I₄ I₃
  let pairs := I₅ ∪ I₆
  have := card_union_of_disjoint <| show Disjoint I₅ I₆ by
    intro
    grind

  by_cases few : a.primeFactors.card ≤ 2
  · -- The second prime determines the pair. The remaining weight is at most four,
    -- paid by D₁,₂ if squarefree, and by the exceptional count otherwise.
    have : pairs.card ≤ I₄.card := by
      apply card_le_card_of_injOn Prod.snd <;> intro <;> grind [@two_lt_card_iff _ a.primeFactors]
    change ArithmeticFunction.cardDistinctFactors a ≤ 2 at few
    grind

  -- Let x < y be the first two distinct prime factors. Keep the rows starting
  -- with x or y; their second primes belong to I₄ or I₃ respectively. Neither
  -- row is needed if `a` survives to Z, since every pair starts below Z.
  choose x hx using a.primeFactors.exists_minimal <| by grind
  let rest := a.primeFactors.erase x
  choose y hy using rest.exists_minimal <| by grind
  let afterX := I₃.erase x
  have : pairs ⊆
      (if Sifted N Z a then ∅ else {x} ×ˢ I₄.erase x ∪ {y} ×ˢ afterX.erase y) ∪
        (I₁₀ ∪ I₁₁).image (·.snd.snd) := by
    intro pq
    -- For a later pair (p,q), prepend x,y. Minimality gives sifting at y
    -- away from Nx. For q ≥ Z the only upper bound we have is q < M.
    grind [mem_image_of_mem (a := (x, y, pq))]

  -- Choose the third factor z with minimality expressed in ℝ for the sieve in Υ₉.
  choose z hz using (rest.erase y).exists_min_image Real.instNatCast.natCast <| by grind
  have : x * y * z ∣ a := by grind
  have product : x * y ^ 2 < N := by
    rw [sq]
    nth_grw 2 [show y ≤ z by grind]
    grind
  have : x < T := by
    simp [Real.lt_rpow_inv_iff_of_pos]
    norm_cast
    grw [pow_succ', ← product]
    gcongr
    grind

  -- The two rows leave at least three units of negative weight: one from x
  -- in I₃, one from y in I₃ or (x,y) in I₈, and one from x in I₄ or (x,y) in I₇.
  let xy := (x, y)
  have : x ∈ I₃ ∧ (y ∈ afterX ∨ xy ∈ I₈) ∧ (x ∈ I₄ ∨ xy ∈ I₇) := by grind
  -- If Υ₂ contributes, we need four units. The coefficient of Υ₇ is two;
  -- otherwise look for y in I₄ or z in I₃. Only the following case needs Υ₉.
  suffices Sifted N Z a → x ∈ I₄ → y ∉ I₄.erase x → z ∉ afterX.erase y → xy ∈ I₉ by
    grind only [→ card_le_card, card_union_le, card_product, card_singleton, card_empty,
      card_image_le, card_erase_add_one, card_erase_le, mem_erase]
  intros
  -- Now Z ≤ x < M ≤ y and T ≤ z. Any prime divisor not dividing Nxy is at
  -- least z, so the sifting level for (x,y) cannot remove `a`.
  suffices Real.sqrt (N / (x * y)) ≤ T by grind
  grw [← limits.left]
  gcongr <;> grind

/-- The repaired inequality for Wu's sequence, with the error made explicit. -/
theorem GoldbachLean.Wu2008.WuSum.lemma22_wuA : Admissible k1 k2 → WuA k1 k2 := by
  intro hA hN hNk
  have key := lemma22_sum (wuA N) N k1 k2 hA hN <| by grind
  rify at *
  -- Every exception has a prime square divisor p². Coprimality and sifting
  -- force p ≥ W, hence p > m. Taking max avoids a separate proof of m ≤ N.
  let m := ⌈W - 1⌉₊
  grw [key, Esq, card_le_card (t := (Ioc m (max m N)).biUnion fun p =>
    {a ∈ Ioc 0 N | p ^ 2 ∣ a}), card_biUnion_le]
  all_goals simp [subset_iff, Sifted, ← Nat.lt_ceil, Nat.Ioc_filter_dvd_card_eq_div]
  swap
  grind
  -- Bound the floors ⌊N/p²⌋ by N/p² and use ∑_{m < p ≤ n} p⁻² ≤ 1/m - 1/n.
  grw [Nat.cast_div_le]
  simp [← mul_sum, div_eq_mul_inv]
  grw [sum_Ioc_inv_sq_le_sub _ le_sup_left, sub_le_self]
  gcongr
  apply Nat.le_ceil
  all_goals positivity

namespace GoldbachLean.Li2024.Lemma31

abbrev lk1 : ℝ := 100 / 1149
abbrev lk2 : ℝ := 100 / 618

theorem li_admissible : Admissible lk1 lk2 := by
  grind

/-- Li's Lemma 3.1 with S₁₅ repaired: specialize Wu at 1/11.49 and 1/6.18. -/
theorem lemma31_repaired : WuA lk1 lk2 :=
  lemma22_wuA N lk1 lk2 li_admissible

end GoldbachLean.Li2024.Lemma31
