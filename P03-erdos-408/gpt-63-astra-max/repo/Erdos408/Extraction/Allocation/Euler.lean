module

public import Erdos408.Extraction.Allocation.Asymptotics
public import Erdos408.Extraction.Allocation.Expansion
public import Erdos408.Mertens
public import Mathlib.NumberTheory.EulerProduct.Basic
public import Mathlib.NumberTheory.SmoothNumbers

/-!
# The candidate groups and the inert bands

The admissibility conditions of `TwoSidedCorrelation` for the active groups
and the inert bands, for large `x`.

* Every candidate group is a dyadic group `[e^y, e^{2y})` of primes, with
  `L^{0.28} ≤ y` and `2y ≤ L^{0.35}` (small) or `L^{0.40} ≤ y` and
  `2y ≤ L^{0.45}` (big). Any two distinct scales differ by a factor of at
  least `2`, so the groups are pairwise disjoint, and by Mertens each has
  reciprocal mass in `[1/2, 3]`. In particular the groups are nonempty, so
  the two families are disjoint. There are at most `T` groups of each kind,
  and the big groups are `primesIcc` intervals by definition.
* The band exponents `0.11 + c · 0.08/K + i · 2/T` lie in `[0.11, 0.195]`,
  and any two differ by at least `1/T`, so the bands
  `[exp(L^a), exp(2 L^a)]` are pairwise disjoint. A monomial has at most
  `K ⌈C_N s / K⌉ ≤ K + C_N s` bands. Each band has reciprocal mass at least
  `1/2`.
-/

/-! ### Membership -/

@[expose] public section

namespace Erdos408

section
open Finset Filter Real

/-- `q ∈ primesIcc a b` iff `q` is a prime in `[a, b]`. -/
lemma mem_primesIcc {a b : ℝ} {q : ℕ} : q ∈ primesIcc a b ↔ q.Prime ∧ a ≤ q ∧ (q : ℝ) ≤ b := by
  simp only [primesIcc, mem_filter, mem_Icc]
  constructor
  · rintro ⟨⟨ha, hb⟩, hq⟩
    exact ⟨hq, Nat.ceil_le.1 ha, Nat.le_floor_iff' hq.ne_zero |>.1 hb⟩
  · rintro ⟨hq, ha, hb⟩
    exact ⟨⟨Nat.ceil_le.2 ha, Nat.le_floor_iff' hq.ne_zero |>.2 hb⟩, hq⟩

/-- `q ∈ dyadicGroup y` iff `q` is a prime in `[e^y, e^{2y})`. -/
lemma mem_dyadicGroup {y : ℝ} {q : ℕ} :
    q ∈ dyadicGroup y ↔ q.Prime ∧ Real.exp y ≤ q ∧ (q : ℝ) < Real.exp (2 * y) := by
  rw [dyadicGroup, mem_primesIcc, Nat.cast_le,
    Nat.le_sub_one_iff_lt <| Nat.ceil_pos.2 <| exp_pos _, Nat.lt_ceil]

/-- The band of exponent `a` is the prime interval `[exp(L^a), exp(2 L^a)]`. -/
lemma band_eq_primesIcc (x a : ℝ) :
    band x a = primesIcc (Real.exp <| Real.log x ^ a) (Real.exp <| 2 * Real.log x ^ a) :=
  rfl

/-- The groups of `doublingGroups x a b` are the dyadic groups at the scales
`y = 2^i L^a` with `2y ≤ L^b`. -/
lemma exists_of_mem_doublingGroups {x a b : ℝ} {g : Finset ℕ} (hg : g ∈ doublingGroups x a b) :
    ∃ i : ℕ, g = dyadicGroup (2 ^ i * Real.log x ^ a) ∧
      2 * (2 ^ i * Real.log x ^ a) ≤ Real.log x ^ b := by
  obtain ⟨i, hi, rfl⟩ := mem_image.1 hg
  refine ⟨i, rfl, ?_⟩
  have := mem_filter.1 hi |>.2
  rw [pow_succ] at this
  linarith

/-- There are at most `(b - a) T / log 2` doubling groups. -/
lemma card_doublingGroups_le {x : ℝ} (hx : 1 ≤ Real.log x) {a b : ℝ} (hab : a ≤ b) :
    (doublingGroups x a b |>.card : ℝ) ≤ (b - a) * logLog x / Real.log 2 := by
  have hlog : Real.logb 2 (Real.log x ^ (b - a)) = (b - a) * logLog x / Real.log 2 := by
    rw [Real.logb, Real.log_rpow <| by linarith, logLog]
  calc _
      ≤ (⌊Real.logb 2 (Real.log x ^ (b - a))⌋₊ : ℝ) := by
        exact_mod_cast card_image_le.trans <| card_filter_le _ _ |>.trans (card_range _).le
    _ ≤ _ := hlog ▸ Nat.floor_le (Real.logb_nonneg (by norm_num) <| Real.one_le_rpow hx <| by linarith)

/-! ### Disjointness and mass of dyadic groups -/

/-- Dyadic groups at scales `y` and `y' ≥ 2y` are disjoint. -/
lemma disjoint_dyadicGroup {y y' : ℝ} (h : 2 * y ≤ y') :
    Disjoint (dyadicGroup y) <| dyadicGroup y' := by
  rw [Finset.disjoint_left]
  intro q hq hq'
  have h1 := mem_dyadicGroup.1 hq |>.2.2
  have h2 := mem_dyadicGroup.1 hq' |>.2.1
  have := exp_le_exp.2 h
  linarith

/-- `e^y - 1 ≥ e^{y - 1}` once `e^y ≥ 2`. -/
private lemma exp_sub_one_ge {y : ℝ} (hy : 2 ≤ Real.exp y) :
    Real.exp (y - 1) ≤ Real.exp y - 1 := by
  rw [exp_sub]
  have he : 2 ≤ Real.exp 1 := by linarith [exp_one_gt_d9]
  rw [div_le_iff₀ <| exp_pos 1]
  nlinarith

/-- The reciprocal mass of a dyadic group at a large scale lies in `[1/2, 3]`. -/
lemma harmonicMass_dyadicGroup : ∃ Y₀ : ℝ, ∀ y : ℝ, Y₀ ≤ y →
    1 / 2 ≤ harmonicMass (dyadicGroup y) ∧ harmonicMass (dyadicGroup y) ≤ 3 := by
  obtain ⟨E, hE, hM⟩ := mertens_second
  refine ⟨6 * (E + 2) + 4, fun y hy => ?_⟩
  have hy4 : 4 ≤ y := by linarith
  have hey : 2 ≤ Real.exp y - 1 := by
    have := add_one_le_exp y
    linarith
  have he2y : Real.exp y ≤ Real.exp (2 * y) - 1 := by
    have h := exp_add y y
    rw [show y + y = 2 * y by ring] at h
    have := add_one_le_exp y
    nlinarith
  have hlog1 : y - 1 ≤ Real.log (Real.exp y - 1) := by
    rw [← log_exp <| y - 1]
    exact log_le_log (exp_pos _) <| exp_sub_one_ge <| by linarith
  have hlog2 : 2 * y - 1 ≤ Real.log (Real.exp (2 * y) - 1) := by
    rw [← log_exp <| 2 * y - 1]
    exact log_le_log (exp_pos _) <| exp_sub_one_ge <| by linarith
  constructor
  · -- lower bound from `(e^y, e^{2y} - 1]`
    have hsub : primesIoc (Real.exp y) (Real.exp (2 * y) - 1) ⊆ dyadicGroup y := by
      intro q hq
      obtain ⟨hp, h1, h2⟩ := mem_primesIoc.1 hq
      exact mem_dyadicGroup.2 ⟨hp, h1.le, by linarith⟩
    have hS := sum_le_sum_of_subset_of_nonneg (f := fun q : ℕ => (1 : ℝ) / q) hsub
      fun q _ _ => by positivity
    have hm := abs_le.1 (hM (Real.exp y) (Real.exp (2 * y) - 1) (by linarith) he2y) |>.1
    rw [log_exp] at hm
    -- `log((2y - 1)/y) ≥ log 2 - 1/y`
    have hl : Real.log 2 - 1 / y ≤ Real.log (Real.log (Real.exp (2 * y) - 1) / y) := by
      have h1 : 2 - 1 / y ≤ Real.log (Real.exp (2 * y) - 1) / y := by
        rw [le_div_iff₀ <| by linarith]
        field_simp
        linarith
      have h2 : Real.log (2 - 1 / y) ≤ Real.log (Real.log (Real.exp (2 * y) - 1) / y) :=
        log_le_log (by
          have : 1 / y ≤ 1 / 4 := by gcongr
          linarith) h1
      have h3 : Real.log 2 - 1 / y ≤ Real.log (2 - 1 / y) := by
        have h4 : 2 - 1 / y = 2 * (1 - 1 / (2 * y)) := by field_simp
        have h5 : 0 < 1 - 1 / (2 * y) := by
          have : 1 / (2 * y) ≤ 1 / 8 := by
            rw [div_le_div_iff₀ (by linarith) <| by norm_num]
            linarith
          linarith
        rw [h4, log_mul (by norm_num) h5.ne']
        have h6 := one_sub_inv_le_log_of_pos h5
        have h7 : -(1 / y) ≤ 1 - (1 - 1 / (2 * y))⁻¹ := by
          rw [show (1 - 1 / (2 * y))⁻¹ = 1 + 1 / (2 * y - 1) by
            have : 2 * y - 1 ≠ 0 := by linarith
            field_simp
            ring]
          have : 1 / (2 * y - 1) ≤ 1 / y :=
            one_div_le_one_div_of_le (by linarith) <| by linarith
          linarith
        linarith
      linarith
    have hE' : E / y ≤ (E + 1) / y := by gcongr; linarith
    have hEy : (E + 1) / y + 1 / y ≤ 1 / 6 := by
      rw [← add_div, div_le_iff₀ <| by linarith]
      linarith
    have := log_two_gt_d9
    unfold harmonicMass
    linarith
  · -- upper bound from `(e^y - 1, e^{2y}]`
    have hsub : dyadicGroup y ⊆ primesIoc (Real.exp y - 1) (Real.exp <| 2 * y) := by
      intro q hq
      obtain ⟨hp, h1, h2⟩ := mem_dyadicGroup.1 hq
      exact mem_primesIoc.2 ⟨hp, by linarith, h2.le⟩
    have hS := sum_le_sum_of_subset_of_nonneg (f := fun q : ℕ => (1 : ℝ) / q) hsub
      fun q _ _ => by positivity
    have hm := abs_le.1 (hM (Real.exp y - 1) (Real.exp <| 2 * y) hey <| by
      have := exp_le_exp.2 <| show y ≤ 2 * y by linarith
      linarith) |>.2
    rw [log_exp] at hm
    have hl0 : 0 < Real.log (Real.exp y - 1) := by linarith
    have hl : Real.log (2 * y / Real.log (Real.exp y - 1)) ≤ 2 := by
      calc _ ≤ 2 * y / (y - 1) - 1 := le_trans (log_le_sub_one_of_pos <| by positivity) <| by gcongr; linarith
        _ ≤ 2 := by
          rw [div_sub_one <| by linarith, div_le_iff₀ <| by linarith]
          linarith
    have hE' : E / Real.log (Real.exp y - 1) ≤ 1 := by
      rw [div_le_one hl0]
      linarith
    unfold harmonicMass
    linarith

/-! ### The candidate groups -/

section
variable {x a b : ℝ} (hx : 1 ≤ Real.log x)
include hx

/-- A doubling group sits at a scale `y` with `L^a ≤ y` and `2y ≤ L^b`. -/
lemma exists_scale_of_mem_doublingGroups {g : Finset ℕ}
    (hg : g ∈ doublingGroups x a b) :
    ∃ y : ℝ, g = dyadicGroup y ∧ Real.log x ^ a ≤ y ∧ 2 * y ≤ Real.log x ^ b := by
  obtain ⟨i, rfl, hi⟩ := exists_of_mem_doublingGroups hg
  refine ⟨_, rfl, ?_, hi⟩
  have : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ <| by norm_num
  have : 0 < Real.log x ^ a := rpow_pos_of_pos (by linarith) a
  nlinarith

/-- Distinct groups of one doubling family are disjoint. -/
lemma disjoint_of_mem_doublingGroups {g g' : Finset ℕ}
    (hg : g ∈ doublingGroups x a b) (hg' : g' ∈ doublingGroups x a b) (hne : g ≠ g') :
    Disjoint g g' := by
  obtain ⟨i, rfl, -⟩ := exists_of_mem_doublingGroups hg
  obtain ⟨i', rfl, -⟩ := exists_of_mem_doublingGroups hg'
  have key : ∀ i i' : ℕ, i < i' → 2 * (2 ^ i * Real.log x ^ a) ≤ 2 ^ i' * Real.log x ^ a := by
    intro i i' h
    rw [← mul_assoc, ← pow_succ']
    gcongr
    · norm_num
    · exact h
  rcases lt_trichotomy i i' with h | rfl | h
  · exact disjoint_dyadicGroup <| key i i' h
  · exact absurd rfl hne
  · exact disjoint_dyadicGroup (key i' i h) |>.symm

end

section
variable {x : ℝ}

section
variable (hx : 1 ≤ Real.log x)
include hx

section
variable {g : Finset ℕ}

/-- A small group sits at a scale in `[L^{0.28}, L^{0.35}/2]`. -/
lemma exists_scale_of_mem_smallGroups
    (hg : g ∈ smallGroups x) : ∃ y : ℝ, g = dyadicGroup y ∧
      Real.log x ^ᵣ (28 / 100) ≤ y ∧ 2 * y ≤ Real.log x ^ᵣ (35 / 100) :=
  exists_scale_of_mem_doublingGroups hx hg

/-- A big group sits at a scale in `[L^{0.40}, L^{0.45}/2]`. -/
lemma exists_scale_of_mem_bigGroups
    (hg : g ∈ bigGroups x) : ∃ y : ℝ, g = dyadicGroup y ∧
      Real.log x ^ᵣ (40 / 100) ≤ y ∧ 2 * y ≤ Real.log x ^ᵣ (45 / 100) :=
  exists_scale_of_mem_doublingGroups hx hg

/-- Every candidate group sits at a scale in `[L^{0.28}, L^{0.45}/2]`. -/
lemma exists_scale_of_mem_candidateGroups
    (hg : g ∈ candidateGroups x) : ∃ y : ℝ, g = dyadicGroup y ∧
      Real.log x ^ᵣ (28 / 100) ≤ y ∧ 2 * y ≤ Real.log x ^ᵣ (45 / 100) := by
  rcases mem_union.1 hg with hg | hg
  · obtain ⟨y, rfl, h1, h2⟩ := exists_scale_of_mem_smallGroups hx hg
    exact ⟨y, rfl, h1, h2.trans <| rpow_le_rpow_of_exponent_le hx <| by norm_num⟩
  · obtain ⟨y, rfl, h1, h2⟩ := exists_scale_of_mem_bigGroups hx hg
    exact ⟨y, rfl, rpow_le_rpow_of_exponent_le hx (by norm_num) |>.trans h1, h2⟩

end

/-- A small group and a big group are disjoint. -/
lemma disjoint_of_mem_small_of_mem_big {g g' : Finset ℕ}
    (hg : g ∈ smallGroups x) (hg' : g' ∈ bigGroups x) : Disjoint g g' := by
  obtain ⟨y, rfl, -, h⟩ := exists_scale_of_mem_smallGroups hx hg
  obtain ⟨y', rfl, h', -⟩ := exists_scale_of_mem_bigGroups hx hg'
  exact disjoint_dyadicGroup <| h.trans <| rpow_le_rpow_of_exponent_le hx (by norm_num) |>.trans h'

/-- Distinct candidate groups are disjoint. -/
lemma pairwiseDisjoint_candidateGroups :
    (candidateGroups x : Set (Finset ℕ)).PairwiseDisjoint id := by
  intro g hg g' hg' hne
  rcases mem_union.1 hg with hg | hg <;> rcases mem_union.1 hg' with hg' | hg'
  · exact disjoint_of_mem_doublingGroups hx hg hg' hne
  · exact disjoint_of_mem_small_of_mem_big hx hg hg'
  · exact disjoint_of_mem_small_of_mem_big hx hg' hg |>.symm
  · exact disjoint_of_mem_doublingGroups hx hg hg' hne

end

/-- The big groups are prime intervals. -/
lemma exists_eq_primesIcc_of_mem_bigGroups {g : Finset ℕ} (hg : g ∈ bigGroups x) :
    ∃ y z : ℝ, g = primesIcc y z := by
  obtain ⟨i, rfl, -⟩ := exists_of_mem_doublingGroups hg
  exact ⟨_, _, rfl⟩

end

/-- The candidate groups for large `x`: masses in `[1/2, 3]`, disjoint
families, ranges as in PD (6.1), at most `T` groups of each kind, and every
candidate prime at least `exp(L^{0.28})`. -/
lemma eventually_candidateGroups : ∀ᶠ x : ℝ in atTop,
    (∀ g ∈ candidateGroups x, 1 / 2 ≤ harmonicMass g ∧ harmonicMass g ≤ 3) ∧
    Disjoint (smallGroups x) (bigGroups x) ∧
    (∀ g ∈ smallGroups x, g ⊆ primesIcc (Real.exp (Real.log x ^ᵣ 0.27))
      (Real.exp (Real.log x ^ᵣ 0.36))) ∧
    (∀ g ∈ bigGroups x, g ⊆ primesIcc (Real.exp (Real.log x ^ᵣ 0.39))
      (Real.exp (Real.log x ^ᵣ 0.46))) ∧
    (smallGroups x |>.card : ℝ) ≤ logLog x ∧ (bigGroups x |>.card : ℝ) ≤ logLog x ∧
    ∀ p ∈ candidatePrimes x, Real.exp (Real.log x ^ᵣ (28 / 100)) ≤ p := by
  obtain ⟨Y₀, hY₀⟩ := harmonicMass_dyadicGroup
  have hL : Tendsto (Real.log · ^ᵣ (28 / 100)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num) |>.comp tendsto_log_atTop
  filter_upwards [hL.eventually_ge_atTop Y₀, eventually_le_log 1] with x hY hx
  have hmass : ∀ g ∈ candidateGroups x, 1 / 2 ≤ harmonicMass g ∧ harmonicMass g ≤ 3 := by
    intro g hg
    obtain ⟨y, rfl, h1, -⟩ := exists_scale_of_mem_candidateGroups hx hg
    exact hY₀ y <| hY.trans h1
  have hcard : ∀ a b : ℝ, a ≤ b → b - a ≤ 1 / 2 →
      (doublingGroups x a b |>.card : ℝ) ≤ logLog x := by
    intro a b hab hba
    have hT : 0 ≤ logLog x := Real.log_nonneg hx
    refine card_doublingGroups_le hx hab |>.trans ?_
    rw [div_le_iff₀ <| Real.log_pos <| by norm_num]
    have := log_two_gt_d9
    nlinarith
  refine ⟨hmass, ?_, ?_, ?_, hcard _ _ (by norm_num) <| by norm_num,
    hcard _ _ (by norm_num) <| by norm_num, ?_⟩
  · rw [Finset.disjoint_left]
    intro g hg hg'
    have h := disjoint_of_mem_small_of_mem_big hx hg hg'
    rw [disjoint_self, bot_eq_empty] at h
    have := hmass g (mem_union_left _ hg) |>.1
    simp [h, harmonicMass] at this
    linarith
  · intro g hg q hq
    obtain ⟨y, rfl, h1, h2⟩ := exists_scale_of_mem_smallGroups hx hg
    obtain ⟨hp, h3, h4⟩ := mem_dyadicGroup.1 hq
    refine mem_primesIcc.2 ⟨hp, le_trans (exp_le_exp.2 ?_) h3, le_trans h4.le <| exp_le_exp.2 ?_⟩
    · exact rpow_le_rpow_of_exponent_le hx (by norm_num) |>.trans h1
    · exact h2.trans <| rpow_le_rpow_of_exponent_le hx <| by norm_num
  · intro g hg q hq
    obtain ⟨y, rfl, h1, h2⟩ := exists_scale_of_mem_bigGroups hx hg
    obtain ⟨hp, h3, h4⟩ := mem_dyadicGroup.1 hq
    refine mem_primesIcc.2 ⟨hp, le_trans (exp_le_exp.2 ?_) h3, le_trans h4.le <| exp_le_exp.2 ?_⟩
    · exact rpow_le_rpow_of_exponent_le hx (by norm_num) |>.trans h1
    · exact h2.trans <| rpow_le_rpow_of_exponent_le hx <| by norm_num
  · intro p hp
    obtain ⟨g, hg, hpg⟩ := mem_biUnion.1 hp
    obtain ⟨y, rfl, h1, -⟩ := exists_scale_of_mem_candidateGroups hx hg
    exact exp_le_exp.2 h1 |>.trans (mem_dyadicGroup.1 hpg).2.1

/-- The facts about the candidate groups at a large `x`
(`eventually_candidateGroups`). -/
def GroupFacts (x : ℝ) : Prop :=
  (∀ g ∈ candidateGroups x, 1 / 2 ≤ harmonicMass g ∧ harmonicMass g ≤ 3) ∧
    Disjoint (smallGroups x) (bigGroups x) ∧
    (∀ g ∈ smallGroups x, g ⊆ primesIcc (Real.exp (Real.log x ^ᵣ 0.27))
      (Real.exp (Real.log x ^ᵣ 0.36))) ∧
    (∀ g ∈ bigGroups x, g ⊆ primesIcc (Real.exp (Real.log x ^ᵣ 0.39))
      (Real.exp (Real.log x ^ᵣ 0.46))) ∧
    (smallGroups x |>.card : ℝ) ≤ logLog x ∧ (bigGroups x |>.card : ℝ) ≤ logLog x ∧
    ∀ p ∈ candidatePrimes x, Real.exp (Real.log x ^ᵣ (28 / 100)) ≤ p

/-- The reciprocal sum of the candidate primes is at most `6 T`. -/
lemma sum_one_div_candidatePrimes_le {x : ℝ} (hx : 1 ≤ Real.log x) (hg : GroupFacts x) :
    ∑ p ∈ candidatePrimes x, (1 : ℝ) / p ≤ 6 * logLog x := by
  obtain ⟨hmass, -, -, -, hcs, hcb, -⟩ := hg
  rw [candidatePrimes, show smallGroups x ∪ bigGroups x = candidateGroups x from rfl,
    sum_biUnion <| pairwiseDisjoint_candidateGroups hx]
  have hcard : (candidateGroups x |>.card : ℝ) ≤ 2 * logLog x := by
    have : (candidateGroups x |>.card : ℝ) ≤ (smallGroups x).card + (bigGroups x).card := by
      exact_mod_cast (card_union_le (smallGroups x) <| bigGroups x)
    linarith
  calc _
      ≤ _ := sum_le_sum fun g hg => hmass g hg |>.2
    _ = 3 * (candidateGroups x).card := by rw [sum_const, nsmul_eq_mul, mul_comm]
  linarith

/-! ### The inert bands -/

/-- Bands whose exponents differ by at least `1/T` are disjoint. -/
lemma disjoint_band {x a a' : ℝ} (hx : 1 ≤ Real.log x) (h : 1 ≤ (a' - a) * logLog x) :
    Disjoint (band x a) <| band x a' := by
  rw [Finset.disjoint_left]
  intro q hq hq'
  rw [band_eq_primesIcc, mem_primesIcc] at hq hq'
  -- `L^{a'} = L^a L^{a' - a} ≥ e L^a > 2 L^a`
  have hL : 0 < Real.log x := by linarith
  have h2 : 2 < Real.log x ^ (a' - a) := by
    rw [rpow_def_of_pos hL, mul_comm]
    have := exp_one_gt_d9
    have := exp_le_exp.2 h
    rw [logLog] at this
    linarith
  have h3 : Real.log x ^ a' = Real.log x ^ a * Real.log x ^ (a' - a) := by
    rw [← rpow_add hL]
    ring_nf
  have h4 := rpow_pos_of_pos hL a
  have h5 : Real.exp (2 * Real.log x ^ a) < Real.exp (Real.log x ^ a') :=
    exp_lt_exp.2 <| by rw [h3]; nlinarith
  linarith [hq.2.2, hq'.2.1]

/-- For large `x`, every band of exponent at least `0.11` has reciprocal mass
at least `1/2`. -/
lemma eventually_harmonicMass_band : ∀ᶠ x : ℝ in atTop,
    ∀ a : ℝ, 11 / 100 ≤ a → 1 / 2 ≤ harmonicMass (band x a) := by
  obtain ⟨E, hE, hM⟩ := mertens_second
  have hL : Tendsto (Real.log · ^ᵣ (11 / 100)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num) |>.comp tendsto_log_atTop
  filter_upwards [hL.eventually_ge_atTop (6 * (E + 1)), eventually_le_log 1] with x hY hx a ha
  have hLa :=
    hY.trans <| rpow_le_rpow_of_exponent_le hx ha
  have hLa0 : 0 < Real.log x ^ a := by linarith
  have hS := sum_le_sum_of_subset_of_nonneg (f := fun q : ℕ => (1 : ℝ) / q) (by
    intro q hq
    obtain ⟨hp, h1, h2⟩ := mem_primesIoc.1 hq
    exact band_eq_primesIcc x a ▸ mem_primesIcc.2 ⟨hp, h1.le, h2⟩)
    fun q _ _ => by positivity
  have hm := abs_le.1 (hM _ _ (by
    have := add_one_le_exp <| Real.log x ^ a
    linarith)
    <| exp_le_exp.2 (by linarith : Real.log x ^ a ≤ 2 * Real.log x ^ a)) |>.1
  rw [log_exp, log_exp, mul_div_assoc, div_self hLa0.ne', mul_one] at hm
  have hE' : E / Real.log x ^ a ≤ 1 / 6 := by
    rw [div_le_iff₀ hLa0]
    linarith
  have := log_two_gt_d9
  unfold harmonicMass
  linarith

/-- `⌈y⌉₊ ≤ max y 0 + 1`. -/
private lemma natCeil_le_max_add_one (y : ℝ) : (⌈y⌉₊ : ℝ) ≤ max y 0 + 1 :=
  Nat.cast_le.2 (Nat.ceil_mono <| le_max_left y 0) |>.trans
    (Nat.ceil_lt_add_one <| le_max_right y 0).le

variable {K : ℕ} (hK : 1 ≤ K) (CN : ℝ)
include hK

/-- The number of bands per cluster is at most `C_N⁺ s / K + 1`. -/
lemma inertPerCluster_le {x : ℝ} (hs : 0 ≤ logLogLog x) :
    (inertPerCluster K CN x : ℝ) ≤ max CN 0 * logLogLog x / K + 1 := by
  refine natCeil_le_max_add_one _ |>.trans ?_
  gcongr
  refine max_le ?_ <| by positivity
  gcongr
  exact le_max_left _ _

/-- The inert bands for large `x`: exponents in `[0.11, 0.195]`, pairwise
disjoint bands, and at most `K + C_N⁺ s` bands in all. -/
lemma eventually_inertBands : ∀ᶠ x : ℝ in atTop,
    (∀ p ∈ range K ×ˢ range (inertPerCluster K CN x),
      11 / 100 ≤ inertExponent K x p.1 p.2 ∧ inertExponent K x p.1 p.2 ≤ 39 / 200) ∧
    (∀ p ∈ range K ×ˢ range (inertPerCluster K CN x),
      ∀ p' ∈ range K ×ˢ range (inertPerCluster K CN x), p ≠ p' →
        Disjoint (band x <| inertExponent K x p.1 p.2) (band x <| inertExponent K x p'.1 p'.2)) ∧
    ((K * inertPerCluster K CN x : ℕ) : ℝ) ≤ K + max CN 0 * logLogLog x := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hε : 0 < min (1 / 200 : ℝ) (1 / (25 * K)) := lt_min (by norm_num) <| by positivity
  filter_upwards [eventually_mul_logLogLog_le (2 * max CN 0) hε,
    eventually_le_logLog (25 * K + Real.exp 1), eventually_le_log 1] with x hsT hT hx
  have he1 := one_le_exp zero_le_one
  have hT1 : 1 ≤ logLog x := by nlinarith
  have hT0 : 0 < logLog x := by linarith
  have hs : 0 ≤ logLogLog x := by
    rw [logLogLog]
    exact Real.log_nonneg hT1
  have hN := inertPerCluster_le hK CN hs
  set N := inertPerCluster K CN x
  -- the band offsets `i · 2/T` are at most `min (1/200) (1/(25K))`
  have hoff : ∀ i < N, (i : ℝ) * (2 / logLog x) ≤ min (1 / 200 : ℝ) (1 / (25 * K)) := by
    intro i hi
    have hi' : (i : ℝ) + 1 ≤ N := by exact_mod_cast hi
    have h1 : (i : ℝ) ≤ max CN 0 * logLogLog x / K := by linarith
    have h2 : max CN 0 * logLogLog x / K ≤ max CN 0 * logLogLog x := by
      rw [div_le_iff₀ hK0]
      have : 0 ≤ max CN 0 * logLogLog x := mul_nonneg (le_max_right _ _) hs
      have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
      nlinarith
    rw [mul_div_assoc', div_le_iff₀ hT0]
    nlinarith
  have hcl : ∀ c < K, (c : ℝ) * (8 / 100 / K) ≤ 8 / 100 - 8 / 100 / K := by
    intro c hc
    have : (c : ℝ) + 1 ≤ K := by exact_mod_cast hc
    rw [show (8 / 100 : ℝ) - 8 / 100 / K = (K - 1) * (8 / 100 / K) by field_simp]
    gcongr
    linarith
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨c, i⟩ hp
    simp only [mem_product, mem_range] at hp
    have h1 := hoff i hp.2
    have h2 := hcl c hp.1
    have h3 : min (1 / 200 : ℝ) (1 / (25 * K)) ≤ 1 / 200 := min_le_left _ _
    have h4 : 0 ≤ (c : ℝ) * (8 / 100 / K) := by positivity
    have h5 : 0 ≤ (i : ℝ) * (2 / logLog x) := by positivity
    have h6 : 0 ≤ 8 / 100 / (K : ℝ) := by positivity
    simp only [inertExponent]
    constructor <;> linarith
  · -- lexicographically ordered pairs of exponents are `1/T` apart
    have key : ∀ p ∈ range K ×ˢ range N, ∀ p' ∈ range K ×ˢ range N,
        p.1 < p'.1 ∨ p.1 = p'.1 ∧ p.2 < p'.2 →
        1 ≤ (inertExponent K x p'.1 p'.2 - inertExponent K x p.1 p.2) * logLog x := by
      rintro ⟨c, i⟩ hp ⟨c', i'⟩ hp' h
      simp only [mem_product, mem_range] at hp hp'
      simp only [inertExponent]
      rcases h with h | ⟨rfl, h⟩
      · have h1 := hoff i hp.2
        have h2 : (c : ℝ) + 1 ≤ c' := by exact_mod_cast h
        have h3 : min (1 / 200 : ℝ) (1 / (25 * K)) ≤ 1 / (25 * K) := min_le_right _ _
        have h4 : 0 ≤ (i' : ℝ) * (2 / logLog x) := by positivity
        have h5 : (c' : ℝ) * (8 / 100 / K) - c * (8 / 100 / K) ≥ 8 / 100 / K := by
          rw [← sub_mul]
          have : (1 : ℝ) ≤ c' - c := by linarith
          have : 0 ≤ 8 / 100 / (K : ℝ) := by positivity
          nlinarith
        have h6 : 1 ≤ (8 / 100 / K - 1 / (25 * K)) * logLog x := by
          rw [show (8 / 100 / K - 1 / (25 * K) : ℝ) = 1 / (25 * K) by field_simp; ring,
            one_div_mul_eq_div, le_div_iff₀ <| by positivity]
          linarith
        nlinarith
      · have h2 : (i : ℝ) + 1 ≤ i' := by exact_mod_cast h
        have : (11 / 100 + c * (8 / 100 / K) + i' * (2 / logLog x) -
            (11 / 100 + c * (8 / 100 / K) + i * (2 / logLog x))) * logLog x =
            2 * (i' - i) := by
          field_simp
          ring
        rw [this]
        linarith
    intro p hp p' hp' hne
    have hlex : p.1 < p'.1 ∨ p.1 = p'.1 ∧ p.2 < p'.2 ∨ p'.1 < p.1 ∨
        p'.1 = p.1 ∧ p'.2 < p.2 := by
      rcases lt_trichotomy p.1 p'.1 with h | h | h
      · exact Or.inl h
      · grind
      · exact Or.inr <| Or.inr <| Or.inl h
    rcases hlex with h | h | h | h
    · exact disjoint_band hx <| key p hp p' hp' <| Or.inl h
    · exact disjoint_band hx <| key p hp p' hp' <| Or.inr h
    · exact disjoint_band hx (key p' hp' p hp <| Or.inl h) |>.symm
    · exact disjoint_band hx (key p' hp' p hp <| Or.inr h) |>.symm
  · push_cast
    have : (K : ℝ) * N ≤ K * (max CN 0 * logLogLog x / K + 1) := by gcongr
    rw [mul_add, mul_div_cancel₀ _ hK0.ne', mul_one] at this
    linarith

end

/-!
# Reciprocal sums over factored numbers

Elementary Euler-product bounds used for the mean square of the core.

* The reciprocals of the `S`-factored numbers in a finite set sum to at most
  `∏_{p ∈ S} (1 - 1/p)⁻¹ ≤ exp(2 ∑_{p ∈ S} 1/p)`.
* `∏_{p ≤ Y} (1 - 1/p) ≥ C₁ / log Y` (Mertens' product theorem, lower
  bound), from `log(1 - t) ≥ -t - 2t²` on `[0, 1/2]` and Mertens' second
  theorem.
-/

open Finset Real

/-- The reciprocals of finitely many `S`-factored numbers sum to at most
`∏_{p ∈ S} (1 - 1/p)⁻¹`. -/
lemma sum_inv_le_prod_of_factored (S F : Finset ℕ)
    (hF : ∀ n ∈ F, n ∈ Nat.factoredNumbers S) :
    ∑ n ∈ F, (1 : ℝ) / n ≤ ∏ p ∈ S with p.Prime, (1 - (1 : ℝ) / p)⁻¹ := by
  -- the Euler product for `n ↦ 1/n`
  have hmul : ∀ {m n : ℕ}, Nat.Coprime m n → (1 : ℝ) / (m * n : ℕ) = 1 / m * (1 / n) := by
    intro m n _
    push_cast
    rw [one_div_mul_one_div]
  obtain ⟨-, hhas⟩ := EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
    (f := fun n : ℕ => (1 : ℝ) / n) (by simp) hmul (by
      intro p hp
      have h1 : (1 : ℝ) / p < 1 := by
        rw [div_lt_one <| by exact_mod_cast hp.pos]
        exact_mod_cast hp.one_lt
      refine summable_geometric_of_lt_one (by positivity) h1 |>.congr fun n => ?_
      rw [norm_of_nonneg <| by positivity]
      push_cast
      rw [one_div_pow]) S
  have hgeom : ∀ p ∈ S.filter Nat.Prime, ∑' n : ℕ, (1 : ℝ) / (p ^ n : ℕ) = (1 - (1 : ℝ) / p)⁻¹ := by
    intro p hp
    have hp := mem_filter.1 hp |>.2
    rw [← tsum_geometric_of_lt_one (by positivity) <| by
      rw [div_lt_one <| by exact_mod_cast hp.pos]
      exact_mod_cast hp.one_lt]
    exact tsum_congr fun n => by simp
  rw [prod_congr rfl hgeom] at hhas
  have hle := sum_le_hasSum (F.subtype (· ∈ Nat.factoredNumbers S))
    (fun i _ => by positivity) hhas
  rw [Finset.sum_subtype_eq_sum_filter (f := fun n : ℕ => (1 : ℝ) / n),
    filter_true_of_mem hF] at hle
  exact hle

/-- `(1 - 1/p)⁻¹ ≤ exp(2/p)` for `p ≥ 2`. -/
lemma inv_one_sub_le_exp {p : ℝ} (hp : 2 ≤ p) : (1 - 1 / p)⁻¹ ≤ Real.exp (2 / p) := by
  have ht := one_div_le_one_div_of_le (by norm_num) hp
  have ht0 : 0 < 1 / p := by positivity
  rw [inv_le_comm₀ (by linarith) <| exp_pos _, ← exp_neg]
  -- `exp(-2t) ≤ 1 / (1 + 2t) ≤ 1 - t` for `0 ≤ t ≤ 1/2`
  have h1 : Real.exp (-(2 / p)) ≤ 1 / (1 + 2 / p) := by
    rw [exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) <| by linarith [add_one_le_exp (2 / p)]
  have h2 : 1 / (1 + 2 / p) ≤ 1 - 1 / p := by
    rw [div_le_iff₀ <| by positivity]
    rw [show 2 / p = 2 * (1 / p) by ring]
    nlinarith
  linarith

/-- `∏_{p ∈ S} (1 - 1/p)⁻¹ ≤ exp(2 ∑_{p ∈ S} 1/p)` over primes. -/
lemma prod_inv_one_sub_le_exp (S : Finset ℕ) :
    ∏ p ∈ S with p.Prime, (1 - (1 : ℝ) / p)⁻¹ ≤
      Real.exp (2 * ∑ p ∈ S with p.Prime, (1 : ℝ) / p) := by
  rw [mul_sum, exp_sum]
  refine prod_le_prod₀ (fun p hp => ?_) fun p hp => ?_
  · have h2 : (2 : ℝ) ≤ p := by exact_mod_cast mem_filter.1 hp |>.2.two_le
    have : 1 / (p : ℝ) < 1 := by rw [div_lt_one <| by linarith]; linarith
    positivity
  · rw [mul_one_div]
    exact inv_one_sub_le_exp <| by exact_mod_cast mem_filter.1 hp |>.2.two_le

/-- Mertens' product theorem, lower bound: `∏_{p ≤ Y} (1 - 1/p) ≥ C₁ / log Y`. -/
lemma exists_prod_one_sub_ge : ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ Y : ℝ, 2 ≤ Y →
    C₁ / Real.log Y ≤ ∏ p ∈ primesIcc 2 Y, (1 - (1 : ℝ) / p) := by
  obtain ⟨E, hE, hM⟩ := mertens_second
  have hl2 : 0 < Real.log 2 := Real.log_pos <| by norm_num
  refine ⟨Real.log 2 * Real.exp (-(5 / 2 + E / Real.log 2)), by positivity, fun Y hY => ?_⟩
  have hlY := Real.log_pos <| by linarith
  have hp2 : ∀ p ∈ primesIcc 2 Y, (2 : ℝ) ≤ p := fun p hp => by
    have := mem_filter.1 hp |>.1
    rw [mem_Icc, Nat.ceil_le] at this
    exact this.1
  have hpos : ∀ p ∈ primesIcc 2 Y, 0 < 1 - (1 : ℝ) / p := fun p hp => by
    have := hp2 p hp
    rw [sub_pos, div_lt_one <| by linarith]
    linarith
  -- `log(1 - 1/p) ≥ -1/p - 2/p²`
  have hlog : ∀ p ∈ primesIcc 2 Y, -(1 : ℝ) / p - 2 * ((p : ℝ) ^ 2)⁻¹ ≤ Real.log (1 - 1 / p) := by
    intro p hp
    have h2 := hp2 p hp
    have ht : |(1 : ℝ) / p| < 1 := by
      rw [abs_of_pos <| by positivity, div_lt_one <| by linarith]
      linarith
    have h := abs_le.1 <| Real.abs_log_sub_add_sum_range_le ht 1
    simp only [range_one, sum_singleton, pow_one, Nat.cast_zero, zero_add, div_one] at h
    have hq : |(1 : ℝ) / p| ^ (1 + 1) / (1 - |(1 : ℝ) / p|) ≤ 2 * ((p : ℝ) ^ 2)⁻¹ := by
      set t := (1 : ℝ) / p with htdef
      have ht0 : 0 < t := by positivity
      have ht2 : t ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2
      rw [abs_of_pos ht0, show ((p : ℝ) ^ 2)⁻¹ = t ^ 2 by rw [htdef, one_div_pow, one_div], div_le_iff₀ <| by linarith, show t ^ (1 + 1) = t ^ 2 by norm_num]
      nlinarith [mul_nonneg (sq_nonneg t) (show 0 ≤ 1 - 2 * t by linarith)]
    have : -(1 : ℝ) / p = -(1 / p) := by ring
    linarith [h.1]
  -- the reciprocal sums
  have hsum1 : ∑ p ∈ primesIcc 2 Y, (1 : ℝ) / p ≤ 1 / 2 + Real.log (Real.log Y / Real.log 2) +
      E / Real.log 2 := by
    have hsplit : primesIcc 2 Y ⊆ insert 2 (primesIoc 2 Y) := by
      intro p hp
      obtain ⟨hpr, h1, h2⟩ := (mem_primesIcc.1 hp)
      rcases eq_or_lt_of_le <| show (2 : ℝ) ≤ p from h1 with h | h
      · rw [show p = 2 by exact_mod_cast h.symm]
        exact mem_insert_self _ _
      · exact mem_insert_of_mem <| mem_primesIoc.2 ⟨hpr, h, h2⟩
    calc _ ≤ _ :=
          sum_le_sum_of_subset_of_nonneg hsplit fun _ _ _ => by positivity
      _ = 1 / 2 + ∑ p ∈ primesIoc 2 Y, (1 : ℝ) / p := by
          rw [sum_insert <| by simp [mem_primesIoc]]
          norm_num
      _ ≤ _ := by
          have := abs_le.1 (hM 2 Y le_rfl hY) |>.2
          linarith
  have hsum2 : ∑ p ∈ primesIcc 2 Y, ((p : ℝ) ^ 2)⁻¹ ≤ 1 := by
    exact le_trans (sum_le_sum_of_subset_of_nonneg (by
            intro p hp
            obtain ⟨hpr, -, h2⟩ := mem_primesIcc.1 hp
            exact mem_Ioo.2 ⟨hpr.one_lt, Nat.lt_succ_of_le <| Nat.le_floor h2⟩) fun _ _ _ => by positivity) <| le_of_le_of_eq (sum_Ioo_inv_sq_le 1 _) <| by norm_num
  have hprod_pos := prod_pos hpos
  have hlogprod : -(5 / 2 + E / Real.log 2) - Real.log (Real.log Y / Real.log 2) ≤
      Real.log (∏ p ∈ primesIcc 2 Y, (1 - (1 : ℝ) / p)) := by
    rw [Real.log_prod fun p hp => hpos p hp |>.ne']
    exact le_trans (by
          rw [sum_sub_distrib, ← mul_sum]
          simp only [neg_div, sum_neg_distrib]
          linarith)
      <| sum_le_sum hlog
  rw [← exp_log hprod_pos]
  exact le_of_eq_of_le (by
        rw [exp_sub, exp_log <| div_pos hlY hl2]
        field_simp)
    <| exp_le_exp.2 hlogprod

end Erdos408
