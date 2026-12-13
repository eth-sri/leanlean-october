module

public import Erdos408.Extraction.Allocation.Endpoint
public import Erdos408.Extraction.Allocation.Failure.Sieve

/-!
# The coin generating function

The algebra of E6 before any arithmetic.

* Chernoff: with `θ = 1 - e⁻¹`, the probability of fewer than `c₂ T` successes
  in a family `F` is at most `e^{c₂ T} ∏_{g ∈ F} (1 - θ s_g)`, since
  `∑_P w(P) e^{-|P ∩ F|} = ∏_{g ∈ F} (1 - θ s_g)`.
* The depth-two Bonferroni bound `ℓ(ω) = ω - C(ω, 2) ≤ ω 2^{1 - ω}`, so the
  `u`-side weight of a group is at least `ℓ(ω_g(u)) / V_g`, and
  `1 - θ s_g ≤ 1 - α_g ℓ(ω_g(u))` with `α_g = θ c₁ W_g(v) / V_g`.
* The expansion `1 - α ℓ(ω_g(u)) = ∑_{K ⊆ g, |K| ≤ 2} c_α(|K|) [K ∣ u]`, with
  `c_α(0) = 1`, `c_α(1) = -α`, `c_α(2) = α`, and its product over a family.
-/

/-! ### Chernoff -/

@[expose] public noncomputable section

namespace Erdos408

section
open Finset Real

/-- The Chernoff parameter `θ = 1 - e⁻¹`. -/
def chernoffTheta : ℝ := 1 - Real.exp (-1)

/-- `θ > 0`. -/
lemma chernoffTheta_pos : 0 < chernoffTheta := by
  rw [chernoffTheta, sub_pos]
  linarith [Real.exp_neg_one_lt_d9]

/-- `θ ≤ 1`. -/
lemma chernoffTheta_le_one : chernoffTheta ≤ 1 := by
  rw [chernoffTheta]
  linarith [exp_pos (-1)]

/-- `∑_P w(P) e^{-|P ∩ F|} = ∏_{g ∈ F} (1 - θ s_g)` for a family `F ⊆ 𝒞`. -/
lemma sum_patternWeight_mul_exp_eq (c₁ x : ℝ) (w : ℕ) {F : Finset <| Finset ℕ}
    (hF : F ⊆ candidateGroups x) :
    ∑ P ∈ candidateGroups x |>.powerset,
        patternWeight c₁ x P w * Real.exp (-((P ∩ F).card : ℝ)) =
      ∏ g ∈ F, (1 - chernoffTheta * successCoin c₁ g w) := by
  have hε : ∀ P : Finset <| Finset ℕ, Real.exp (-((P ∩ F).card : ℝ)) =
      ∏ g ∈ P, (if g ∈ F then Real.exp <| -1 else 1) := by
    intro P
    rw [prod_ite_mem, prod_const, ← Real.exp_nat_mul]
    ring_nf
  have h := prod_add (fun g => successCoin c₁ g w * (if g ∈ F then Real.exp <| -1 else 1))
    (1 - successCoin c₁ · w) <| candidateGroups x
  have hl : ∏ g ∈ candidateGroups x,
      (successCoin c₁ g w * (if g ∈ F then Real.exp <| -1 else 1) + (1 - successCoin c₁ g w)) =
      ∏ g ∈ candidateGroups x, (if g ∈ F then 1 - chernoffTheta * successCoin c₁ g w else 1) :=
    prod_congr rfl fun g _ => by
      unfold chernoffTheta
      split_ifs <;> ring
  rw [hl, prod_ite_mem, inter_eq_right.2 hF] at h
  rw [h]
  refine sum_congr rfl fun P _ => ?_
  rw [patternWeight, hε, prod_mul_distrib]
  ring

/-- Chernoff: few successes in either family have probability at most
`e^{c₂ T} (∏_{small} (1 - θ s_g) + ∏_{big} (1 - θ s_g))`. -/
theorem failureProb_le_exp_mul {c₁ c₂ x : ℝ} {w : ℕ}
    (hs : ∀ g ∈ candidateGroups x, 0 ≤ successCoin c₁ g w ∧ successCoin c₁ g w ≤ 1) :
    failureProb c₁ c₂ x w ≤ Real.exp (c₂ * logLog x) *
      (∏ g ∈ smallGroups x, (1 - chernoffTheta * successCoin c₁ g w) +
        ∏ g ∈ bigGroups x, (1 - chernoffTheta * successCoin c₁ g w)) := by
  set τ := c₂ * logLog x
  have hpw : ∀ P ∈ candidateGroups x |>.powerset, 0 ≤ patternWeight c₁ x P w :=
    fun P hP => patternWeight_nonneg hs <| mem_powerset.1 hP
  -- pointwise: `[¬ many] ≤ e^{τ - |P ∩ S|} + e^{τ - |P ∩ B|}`
  have hpt : ∀ P : Finset <| Finset ℕ, ¬ ManySuccesses c₂ x P →
      1 ≤ Real.exp (τ - ((P ∩ smallGroups x).card : ℝ)) +
        Real.exp (τ - ((P ∩ bigGroups x).card : ℝ)) := by
    intro P hP
    rw [ManySuccesses, not_and_or] at hP
    rcases hP with h | h <;> push Not at h
    · have := one_le_exp <| show 0 ≤ τ - ((P ∩ smallGroups x).card : ℝ) by linarith
      linarith [exp_pos (τ - ((P ∩ bigGroups x).card : ℝ))]
    · have := one_le_exp <| show 0 ≤ τ - ((P ∩ bigGroups x).card : ℝ) by linarith
      linarith [exp_pos (τ - ((P ∩ smallGroups x).card : ℝ))]
  calc _ ≤ ∑ P ∈ candidateGroups x |>.powerset, patternWeight c₁ x P w *
          (Real.exp (τ - ((P ∩ smallGroups x).card : ℝ)) +
            Real.exp (τ - ((P ∩ bigGroups x).card : ℝ))) :=
      le_trans (sum_le_sum fun P hP => le_mul_of_one_le_right (hpw P (mem_filter.1 hP).1)
          <| hpt P (mem_filter.1 hP).2) <| sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun P hP _ =>
          mul_nonneg (hpw P hP) <| by positivity
    _ = Real.exp τ * (∑ P ∈ candidateGroups x |>.powerset,
            patternWeight c₁ x P w * Real.exp (-((P ∩ smallGroups x).card : ℝ)) +
          ∑ P ∈ candidateGroups x |>.powerset,
            patternWeight c₁ x P w * Real.exp (-((P ∩ bigGroups x).card : ℝ))) := by
        rw [mul_add, mul_sum, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun P _ => ?_
        rw [sub_eq_add_neg, sub_eq_add_neg, exp_add, exp_add]
        ring
    _ = _ := by
        rw [sum_patternWeight_mul_exp_eq c₁ x w subset_union_left,
          sum_patternWeight_mul_exp_eq c₁ x w subset_union_right]

/-! ### The depth-two lower bound -/

section
variable (n : ℕ)

/-- The depth-two Bonferroni polynomial `ℓ(ω) = ω - C(ω, 2)`. -/
def ell : ℝ := n - (n.choose 2 : ℝ)

/-- `ℓ(ω) ≤ 1`. -/
lemma ell_le_one : ell n ≤ 1 := by
  unfold ell
  rcases Nat.lt_or_ge n 3 with h | h
  · interval_cases n <;> norm_num [Nat.choose]
  · rw [Nat.choose_two_right]
    have h2 : (n : ℝ) * (n - 1) / 2 ≤ ((n * (n - 1) / 2 : ℕ) : ℝ) + 1 := by
      have := Nat.div_add_mod (n * (n - 1)) 2
      have hm := Nat.mod_lt (n * (n - 1)) <| show 0 < 2 by norm_num
      have : ((n * (n - 1) : ℕ) : ℝ) = 2 * ((n * (n - 1) / 2 : ℕ) : ℝ) +
          ((n * (n - 1) % 2 : ℕ) : ℝ) := by exact_mod_cast this.symm
      have hm' : ((n * (n - 1) % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (by omega)
      rw [Nat.cast_mul, Nat.cast_sub <| by omega, Nat.cast_one] at this
      linarith
    have h3 : (3 : ℝ) ≤ n := by exact_mod_cast h
    nlinarith

/-- `ℓ(ω) ≤ ω 2^{1 - ω}`. -/
lemma ell_le_natCast_mul_zpow : ell n ≤ (n : ℝ) * (1 / 2 : ℝ) ^ ((n : ℤ) - 1) := by
  unfold ell
  rcases Nat.lt_or_ge n 3 with h | h
  · interval_cases n <;> norm_num [Nat.choose]
  · have h0 : 0 ≤ (n : ℝ) * (1 / 2 : ℝ) ^ ((n : ℤ) - 1) := by positivity
    have : (n : ℝ) ≤ (n.choose 2 : ℝ) := by
      rw [Nat.choose_two_right]
      have : n ≤ n * (n - 1) / 2 := by
        rw [Nat.le_div_iff_mul_le <| by norm_num]
        exact Nat.mul_le_mul_left n <| by omega
      exact_mod_cast this
    linarith

end

/-- The weight of one group is at least `ℓ(ω_g(n)) / V_g`. -/
lemma ell_div_le_markedWeight {g : Finset ℕ} (hg : 0 < harmonicMass g) (n : ℕ) :
    ell (primeCount g n) / harmonicMass g ≤ markedWeight {g} (1 / 2) id n := by
  rw [markedWeight_singleton]
  exact div_le_div_of_nonneg_right (ell_le_natCast_mul_zpow _) hg.le

/-- `1 - θ s_g(u) ≤ 1 - α_g ℓ(ω_g(u))` with `α_g = θ c₁ W_g(u + 1) / V_g`. -/
lemma one_sub_mul_successCoin_le {c₁ : ℝ} (hc₁ : 0 ≤ c₁) {g : Finset ℕ}
    (hg : 0 < harmonicMass g) (w : ℕ) :
    1 - chernoffTheta * successCoin c₁ g w ≤
      1 - chernoffTheta * c₁ * markedWeight {g} (1 / 2) id (w + 1) / harmonicMass g *
        ell (primeCount g w) := by
  have hmw : 0 ≤ markedWeight {g} (1 / 2) id (w + 1) := by
    rw [markedWeight_singleton]
    exact div_nonneg (by positivity) hg.le
  have h := ell_div_le_markedWeight hg w
  have hθ := chernoffTheta_pos.le
  unfold successCoin
  have : chernoffTheta * c₁ * markedWeight {g} (1 / 2) id (w + 1) / harmonicMass g *
      ell (primeCount g w) = chernoffTheta * c₁ * markedWeight {g} (1 / 2) id (w + 1) *
        (ell (primeCount g w) / harmonicMass g) := by ring
  rw [this]
  have := mul_le_mul_of_nonneg_left h (by positivity :
    0 ≤ chernoffTheta * c₁ * markedWeight {g} (1 / 2) id (w + 1))
  nlinarith

/-! ### The expansion -/

/-- The subsets of at most two primes of a group. -/
def lowSubsets (g : Finset ℕ) : Finset <| Finset ℕ :=
  g.powerset.filter (·.card ≤ 2)

/-- The coefficients `c_α(0) = 1`, `c_α(1) = -α`, `c_α(2) = α` of the expansion. -/
def lowCoeff (α : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 1 else if k = 1 then -α else α

/-- `∑_{m ≤ n} C(n, m) f(m) = f(0) + n f(1) + C(n, 2) f(2)` when `f` vanishes beyond `2`. -/
private lemma sum_range_choose_mul_eq (n : ℕ) (f : ℕ → ℝ) (hf : ∀ m, 2 < m → f m = 0) :
    ∑ m ∈ range <| n + 1, (n.choose m : ℝ) * f m = f 0 + n * f 1 + (n.choose 2 : ℝ) * f 2 := by
  have h1 : ∑ m ∈ range <| n + 1, (n.choose m : ℝ) * f m =
      ∑ m ∈ range <| n + 3, (n.choose m : ℝ) * f m := by
    refine sum_subset (range_subset_range.2 <| by omega) fun m hm hm' => ?_
    rw [mem_range] at hm'
    rw [Nat.choose_eq_zero_of_lt <| by omega, Nat.cast_zero, zero_mul]
  have h2 : ∑ m ∈ range 3, (n.choose m : ℝ) * f m =
      ∑ m ∈ range <| n + 3, (n.choose m : ℝ) * f m := by
    refine sum_subset (range_subset_range.2 <| by omega) fun m hm hm' => ?_
    rw [mem_range] at hm'
    rw [hf m <| by omega, mul_zero]
  rw [h1, ← h2]
  simp [sum_range_succ]

/-- `1 - α ℓ(ω_g(u)) = ∑_{K ⊆ g, |K| ≤ 2} c_α(|K|) [∀ p ∈ K, p ∣ u]`. -/
lemma sum_lowSubsets_eq (g : Finset ℕ) (α : ℝ) (w : ℕ) :
    ∑ K ∈ lowSubsets g, lowCoeff α K.card * (if ∀ p ∈ K, p ∣ w then 1 else 0) =
      1 - α * ell (primeCount g w) := by
  set s := g.filter (· ∣ w)
  have hfilt : (lowSubsets g).filter (∀ p ∈ ·, p ∣ w) =
      s.powerset.filter (·.card ≤ 2) := by
    ext K
    simp only [lowSubsets, mem_filter, mem_powerset, s, subset_iff]
    constructor
    · simp_all
    · simp_all
  have : ∑ K ∈ lowSubsets g, lowCoeff α K.card * (if ∀ p ∈ K, p ∣ w then 1 else 0) =
      ∑ K ∈ lowSubsets g |>.filter (∀ p ∈ ·, p ∣ w), lowCoeff α K.card := by
    rw [sum_filter]
    exact sum_congr rfl fun K _ => by split_ifs <;> ring
  rw [this, hfilt, sum_filter,
    sum_powerset_apply_card fun m => if m ≤ 2 then lowCoeff α m else 0]
  simp only [nsmul_eq_mul]
  rw [sum_range_choose_mul_eq _ _ fun m hm => by simp [*]]
  simp only [lowCoeff, ell, primeCount, s]
  norm_num
  ring

/-- The expansion of `∏_{g ∈ F} (1 - α_g ℓ(ω_g(u)))` over choices of at most two primes in each
group: the term of `κ` is `∏_g c_{α_g}(|κ_g|)` times `[∀ p ∈ ⋃ κ_g, p ∣ u]`. -/
theorem prod_one_sub_mul_ell_eq (F : Finset <| Finset ℕ) (α : Finset ℕ → ℝ) (w : ℕ) :
    ∏ g ∈ F, (1 - α g * ell (primeCount g w)) =
      ∑ κ ∈ Fintype.piFinset (lowSubsets ·.1),
        (∏ g, lowCoeff (α g.1) (κ g).card) *
          (if ∀ p ∈ (Finset.univ : Finset F).biUnion κ, p ∣ w then 1 else 0) := by
  rw [← prod_coe_sort F]
  simp_rw [← sum_lowSubsets_eq]
  rw [prod_univ_sum]
  refine sum_congr rfl fun κ _ => ?_
  rw [prod_mul_distrib]
  congr 1
  rw [prod_ite_zero, prod_const_one]
  congr 1
  apply propext
  simp only [mem_biUnion, mem_univ, true_and, forall_exists_index]
  grind

end

/-!
# The `u`-side comparison

For one free factor `e` (the first core factor of the product `v = e c`, with
`c = r d` fixed), the expanded generating function
`Ψ(u) = ∏_{g ∈ F} (1 - α_g ℓ(ω_g(u)))` at `u = e c - 1` is summed against the
rough weight `w(e)`. Each term of the expansion is a residue condition
`e c ≡ 1 (mod p)`, `p ∈ U`, so the relative residue estimate gives
`S_U = S_∅ π^U + O(δ S_∅ π^U + E)` with the independent model `π_p = 1/(p - 1)`
for `p ∤ c` and `π_p = 0` for `p ∣ c`. Summing the expansion:

`∑ w Ψ ≤ S_∅ ∏_g (1 - α_g (μ_g - e₂,g)) + δ S_∅ ∏_g (1 + |α_g| (μ_g + e₂,g)) + E ∏_g #K_g`,

with `μ_g = ∑_{p ∈ g} π_p` and `e₂,g = ∑_{|K| = 2} π^K`.
-/

open Finset

/-- `∑_{K ⊆ g, |K| ≤ 2} f(K) = f(∅) + ∑_{p ∈ g} f({p}) + ∑_{|K| = 2} f(K)`. -/
lemma sum_lowSubsets_eq_add (g : Finset ℕ) (f : Finset ℕ → ℝ) :
    ∑ K ∈ lowSubsets g, f K = f ∅ + ∑ p ∈ g, f {p} + ∑ K ∈ g.powersetCard 2, f K := by
  have hsplit : lowSubsets g = g.powersetCard 0 ∪ g.powersetCard 1 ∪ g.powersetCard 2 := by
    ext K
    simp only [lowSubsets, mem_filter, mem_powerset, mem_union, mem_powersetCard]
    by_cases h : K ⊆ g
    · grind
    · simp [h]
  have hd1 : Disjoint (g.powersetCard 0) <| g.powersetCard 1 := by
    rw [disjoint_left]
    intro K h1 h2
    have := mem_powersetCard.1 h1 |>.2
    have := mem_powersetCard.1 h2 |>.2
    omega
  rw [hsplit, sum_union <| by
    rw [disjoint_left]
    intro K h1 h2
    have := mem_powersetCard.1 h2 |>.2
    rcases mem_union.1 h1 with h | h <;> have := mem_powersetCard.1 h |>.2 <;> omega, sum_union hd1, powersetCard_zero, sum_singleton, powersetCard_one,
    sum_map]
  rfl

/-- The model weight `π_p = [p ∤ c] / (p - 1)`. -/
def modelWeight (c p : ℕ) : ℝ :=
  if p ∣ c then 0 else 1 / ((p : ℝ) - 1)

/-- The model weights are nonnegative. -/
lemma modelWeight_nonneg {c p : ℕ} (hp : p.Prime) : 0 ≤ modelWeight c p := by
  unfold modelWeight
  have : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  split_ifs
  · exact le_rfl
  · exact one_div_nonneg.2 <| by linarith

section
variable (g : Finset ℕ) (α : ℝ) (π : ℕ → ℝ)

/-- The model sum over the expansion of one group. -/
lemma sum_lowSubsets_lowCoeff_mul_prod :
    ∑ K ∈ lowSubsets g, lowCoeff α K.card * ∏ p ∈ K, π p =
      1 - α * (∑ p ∈ g, π p - ∑ K ∈ g.powersetCard 2, ∏ p ∈ K, π p) := by
  rw [sum_lowSubsets_eq_add]
  have h2 : ∀ K ∈ g.powersetCard 2, lowCoeff α K.card * ∏ p ∈ K, π p = α * ∏ p ∈ K, π p := by
    intro K hK
    rw [mem_powersetCard.1 hK |>.2]
    simp [lowCoeff]
  rw [sum_congr rfl h2, ← mul_sum]
  simp [lowCoeff, ← mul_sum]
  ring

/-- The absolute model sum over the expansion of one group. -/
lemma sum_lowSubsets_abs_lowCoeff_mul_prod :
    ∑ K ∈ lowSubsets g, |lowCoeff α K.card| * ∏ p ∈ K, π p =
      1 + |α| * (∑ p ∈ g, π p + ∑ K ∈ g.powersetCard 2, ∏ p ∈ K, π p) := by
  rw [sum_lowSubsets_eq_add]
  have h2 : ∀ K ∈ g.powersetCard 2, |lowCoeff α K.card| * ∏ p ∈ K, π p =
      |α| * ∏ p ∈ K, π p := by
    intro K hK
    rw [mem_powersetCard.1 hK |>.2]
    simp [lowCoeff]
  rw [sum_congr rfl h2, ← mul_sum]
  simp [lowCoeff, ← mul_sum, abs_neg]
  ring

end

/-- `|c_α(k)| ≤ 1` for `|α| ≤ 1`. -/
lemma abs_lowCoeff_le {α : ℝ} (hα : |α| ≤ 1) (k : ℕ) : |lowCoeff α k| ≤ 1 := by
  unfold lowCoeff
  split_ifs <;> simp [abs_neg, hα]

/-- The `u`-side comparison for one free factor. -/
theorem sum_rough_mul_prod_le (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (F : Finset <| Finset ℕ)
    (hFS : ∀ g ∈ F, g ⊆ S) (hdisj : (F : Set (Finset ℕ)).PairwiseDisjoint id)
    (α : Finset ℕ → ℝ) (hα : ∀ g ∈ F, |α g| ≤ 1) {c : ℕ} (hc : 1 ≤ c) {A B : ℕ} (hA : 1 ≤ A)
    {w : ℕ → ℝ} (hw0 : ∀ e, 0 ≤ w e) {δ E : ℝ} (hE : 0 ≤ E)
    (hstar : ∀ U ⊆ S, (∀ p ∈ U, ¬ p ∣ c) →
      |∑ e ∈ Ioc A B, (if (∀ p ∈ S, ¬ p ∣ e) ∧ ∀ p ∈ U, e * c ≡ 1 [MOD p] then w e else 0) -
          (∑ e ∈ Ioc A B, (if ∀ p ∈ S, ¬ p ∣ e then w e else 0)) / ∏ p ∈ U, ((p : ℝ) - 1)| ≤
        δ * ((∑ e ∈ Ioc A B, (if ∀ p ∈ S, ¬ p ∣ e then w e else 0)) /
          ∏ p ∈ U, ((p : ℝ) - 1)) + E) :
    ∑ e ∈ Ioc A B, (if ∀ p ∈ S, ¬ p ∣ e then w e else 0) *
        ∏ g ∈ F, (1 - α g * ell (primeCount g <| e * c - 1)) ≤
      (∑ e ∈ Ioc A B, (if ∀ p ∈ S, ¬ p ∣ e then w e else 0)) *
          ∏ g ∈ F, (1 - α g * (∑ p ∈ g, modelWeight c p -
            ∑ K ∈ g.powersetCard 2, ∏ p ∈ K, modelWeight c p)) +
        δ * (∑ e ∈ Ioc A B, (if ∀ p ∈ S, ¬ p ∣ e then w e else 0)) *
          ∏ g ∈ F, (1 + |α g| * (∑ p ∈ g, modelWeight c p +
            ∑ K ∈ g.powersetCard 2, ∏ p ∈ K, modelWeight c p)) +
        E * ∏ g ∈ F, (lowSubsets g |>.card : ℝ) := by
  classical
  set S0 := ∑ e ∈ Ioc A B, (if ∀ p ∈ S, ¬ p ∣ e then w e else 0) with hS0
  clear_value S0
  set SU : Finset ℕ → ℝ := fun U =>
    ∑ e ∈ Ioc A B, (if (∀ p ∈ S, ¬ p ∣ e) ∧ ∀ p ∈ U, e * c ≡ 1 [MOD p] then w e else 0)
  set π : ℕ → ℝ := modelWeight c
  set ι := Fintype.piFinset fun g : F => lowSubsets g.1
  have hUS : ∀ κ ∈ ι, (Finset.univ : Finset F).biUnion κ ⊆ S := by
    intro κ hκ p hp
    obtain ⟨g, -, hpg⟩ := mem_biUnion.1 hp
    exact hFS g.1 g.2 <| mem_powerset.1 (mem_filter.1 <| Fintype.mem_piFinset.1 hκ g).1 hpg
  -- each `S_U` is `π^U S_∅ + O(δ π^U S_∅ + E)`
  have hcomp : ∀ κ ∈ ι, |SU ((Finset.univ : Finset F).biUnion κ) -
      (∏ p ∈ (Finset.univ : Finset F).biUnion κ, π p) * S0| ≤
        δ * ((∏ p ∈ (Finset.univ : Finset F).biUnion κ, π p) * S0) + E := by
    intro κ hκ
    by_cases hdv : ∃ p ∈ (Finset.univ : Finset F).biUnion κ, p ∣ c
    · obtain ⟨p, hp, hpc⟩ := hdv
      have hπ0 : ∏ p ∈ (Finset.univ : Finset F).biUnion κ, π p = 0 :=
        prod_eq_zero hp <| by simp [π, modelWeight, hpc]
      have hSU0 : SU ((Finset.univ : Finset F).biUnion κ) = 0 := by
        refine sum_eq_zero fun e _ => ?_
        rw [ite_eq_right]
        rintro ⟨-, h⟩
        have h1 := h p hp
        have h3 := h1.symm.trans <| Nat.modEq_zero_iff_dvd.2 <| dvd_mul_of_dvd_right hpc e
        rw [Nat.ModEq, Nat.zero_mod, Nat.mod_eq_of_lt (hS p <| hUS κ hκ hp).one_lt] at h3
        exact one_ne_zero h3
      rw [hπ0, hSU0]
      simpa using hE
    · push Not at hdv
      have hπ : ∏ p ∈ (Finset.univ : Finset F).biUnion κ, π p =
          1 / ∏ p ∈ (Finset.univ : Finset F).biUnion κ, ((p : ℝ) - 1) := by
        rw [one_div, ← prod_inv_distrib]
        exact prod_congr rfl fun p hp => by simp [π, modelWeight, hdv p hp]
      have h := hstar ((Finset.univ : Finset F).biUnion κ) (hUS κ hκ) hdv
      rw [hπ, div_mul_eq_mul_div, one_mul]
      exact h
  -- the expansion
  have hexp : ∀ e ∈ Ioc A B, (if ∀ p ∈ S, ¬ p ∣ e then w e else 0) *
      ∏ g ∈ F, (1 - α g * ell (primeCount g <| e * c - 1)) =
      ∑ κ ∈ ι, (∏ g, lowCoeff (α g.1) (κ g).card) *
        (if (∀ p ∈ S, ¬ p ∣ e) ∧ ∀ p ∈ (Finset.univ : Finset F).biUnion κ, e * c ≡ 1 [MOD p]
          then w e else 0) := by
    intro e he
    have he1 : 1 ≤ e * c := one_le_mul (by grind) hc
    rw [prod_one_sub_mul_ell_eq, mul_sum]
    refine sum_congr rfl fun κ _ => ?_
    have hcong : (∀ p ∈ (Finset.univ : Finset F).biUnion κ, p ∣ e * c - 1) ↔
        ∀ p ∈ (Finset.univ : Finset F).biUnion κ, e * c ≡ 1 [MOD p] :=
      forall₂_congr fun p _ => (Nat.modEq_iff_dvd' he1 |>.symm.trans ⟨Nat.ModEq.symm,
        Nat.ModEq.symm⟩)
    by_cases hr : ∀ p ∈ S, ¬ p ∣ e
    · grind
    · grind
  rw [sum_congr rfl hexp, sum_comm]
  -- the model sums factor over the groups
  have hdisjκ : ∀ κ ∈ ι, ((Finset.univ : Finset F) : Set F).PairwiseDisjoint κ := by
    intro κ hκ g _ g' _ hgg'
    have h1 := mem_powerset.1 (mem_filter.1 <| Fintype.mem_piFinset.1 hκ g).1
    exact disjoint_of_subset_left h1 <| disjoint_of_subset_right (mem_powerset.1 (mem_filter.1 <| Fintype.mem_piFinset.1 hκ g').1)
      <| hdisj g.2 g'.2 fun h => hgg' <| Subtype.ext h
  have hmodel : ∑ κ ∈ ι, (∏ g, lowCoeff (α g.1) (κ g).card) *
      ∏ p ∈ (Finset.univ : Finset F).biUnion κ, π p =
      ∏ g ∈ F, (1 - α g * (∑ p ∈ g, π p - ∑ K ∈ g.powersetCard 2, ∏ p ∈ K, π p)) := by
    rw [← prod_coe_sort F]
    simp_rw [← sum_lowSubsets_lowCoeff_mul_prod]
    rw [prod_univ_sum]
    refine sum_congr rfl fun κ hκ => ?_
    rw [prod_mul_distrib, prod_biUnion <| hdisjκ κ hκ]
  have habs : ∑ κ ∈ ι, |(∏ g, lowCoeff (α g.1) (κ g).card)| *
      ∏ p ∈ (Finset.univ : Finset F).biUnion κ, π p =
      ∏ g ∈ F, (1 + |α g| * (∑ p ∈ g, π p + ∑ K ∈ g.powersetCard 2, ∏ p ∈ K, π p)) := by
    rw [← prod_coe_sort F]
    simp_rw [← sum_lowSubsets_abs_lowCoeff_mul_prod]
    rw [prod_univ_sum]
    refine sum_congr rfl fun κ hκ => ?_
    rw [prod_mul_distrib, prod_biUnion <| hdisjκ κ hκ, abs_prod]
  have hcard : ∑ κ ∈ ι, |∏ g, lowCoeff (α g.1) (κ g).card| ≤
      ∏ g ∈ F, (lowSubsets g |>.card : ℝ) := by
    have h : ∑ κ ∈ ι, |∏ g, lowCoeff (α g.1) (κ g).card| =
        ∏ g : F, ∑ K ∈ lowSubsets g.1, |lowCoeff (α g.1) K.card| := by
      rw [prod_univ_sum]
      exact sum_congr rfl fun κ _ => abs_prod _ _
    rw [h, ← prod_coe_sort F]
    refine prod_le_prod₀ (fun g _ => sum_nonneg fun K _ => abs_nonneg _) fun g _ => ?_
    exact le_of_le_of_eq (sum_le_sum fun K _ => abs_lowCoeff_le (hα g.1 g.2) _) <| by simp
  -- assembling
  calc _
      = ∑ κ ∈ ι, (∏ g, lowCoeff (α g.1) (κ g).card) *
          SU ((Finset.univ : Finset F).biUnion κ) := sum_congr rfl fun κ _ => by rw [mul_sum]
    _ ≤ ∑ κ ∈ ι, ((∏ g, lowCoeff (α g.1) (κ g).card) *
          ((∏ p ∈ (Finset.univ : Finset F).biUnion κ, π p) * S0) +
          |(∏ g, lowCoeff (α g.1) (κ g).card)| *
            (δ * ((∏ p ∈ (Finset.univ : Finset F).biUnion κ, π p) * S0) + E)) := by
        refine sum_le_sum fun κ hκ => ?_
        have : (∏ g, lowCoeff (α g.1) (κ g).card) * SU ((Finset.univ : Finset F).biUnion κ) -
            (∏ g, lowCoeff (α g.1) (κ g).card) *
              ((∏ p ∈ (Finset.univ : Finset F).biUnion κ, π p) * S0) ≤
            |(∏ g, lowCoeff (α g.1) (κ g).card)| *
              (δ * ((∏ p ∈ (Finset.univ : Finset F).biUnion κ, π p) * S0) + E) := by
          rw [← mul_sub]
          refine le_abs_self _ |>.trans ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hcomp κ hκ) <| abs_nonneg _
        linarith
    _ = S0 * (∑ κ ∈ ι, (∏ g, lowCoeff (α g.1) (κ g).card) *
            ∏ p ∈ (Finset.univ : Finset F).biUnion κ, π p) +
          δ * S0 * (∑ κ ∈ ι, |(∏ g, lowCoeff (α g.1) (κ g).card)| *
            ∏ p ∈ (Finset.univ : Finset F).biUnion κ, π p) +
          E * ∑ κ ∈ ι, |(∏ g, lowCoeff (α g.1) (κ g).card)| := by
        simp only [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun κ _ => by ring
    _ ≤ _ := by
        rw [hmodel, habs]
        gcongr

end Erdos408
