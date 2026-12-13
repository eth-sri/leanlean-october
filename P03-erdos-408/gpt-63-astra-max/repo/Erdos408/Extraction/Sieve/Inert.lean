module

public import Erdos408.Extraction.Sieve.Smooth

/-!
# The independent divisor model

In the independent divisor model on a finite set `A` of primes (PD §7.1),
each `p ∈ A` divides independently with probability `1 / p`. The set
`S ⊆ A` of divisors then has weight `π_A(S) = ∏_{p ∈ S} 1/p ∏_{p ∈ A \ S} (1 - 1/p)`,
and the model mean of `f` is `E_A[f] = ∑_{S ⊆ A} π_A(S) f(S)`. For an
arithmetic function `H`, `M_A(H) = E_A[S ↦ H(∏ S)]`.

This file proves the facts about the model that the extraction uses:
`∑ π_A = 1`, linearity and monotonicity, the one-prime recursion, the
product rule `E_{A ∪ B} = E_A E_B` for disjoint `A, B`, and independence of
functions of disjoint blocks.
-/

@[expose] public noncomputable section

namespace Erdos408.Sieve

section
open Finset

/-- The weight `π_A(S) = ∏_{p ∈ S} 1/p ∏_{p ∈ A \ S} (1 - 1/p)` of `S ⊆ A`. -/
def modelWeight (A S : Finset ℕ) : ℝ :=
  (∏ p ∈ S, (1 : ℝ) / p) * ∏ p ∈ A \ S, (1 - (1 : ℝ) / p)

/-- The model mean `E_A[f] = ∑_{S ⊆ A} π_A(S) f(S)`. -/
def modelMean (A : Finset ℕ) (f : Finset ℕ → ℝ) : ℝ :=
  ∑ S ∈ A.powerset, modelWeight A S * f S

/-- The independent divisor model mean `M_A(H) = E_A[S ↦ H(∏ S)]` of an
arithmetic function. -/
def divisorModel (A : Finset ℕ) (H : ℕ → ℝ) : ℝ :=
  modelMean A fun S => H <| ∏ p ∈ S, p

/-! ### Basic properties -/

/-- The model weights are nonnegative when every element of `A` is positive. -/
lemma modelWeight_nonneg {A : Finset ℕ} (hA : ∀ p ∈ A, 0 < p) (S : Finset ℕ) :
    0 ≤ modelWeight A S := by
  refine mul_nonneg (prod_nonneg fun p _ => by positivity) <| prod_nonneg fun p hp => ?_
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hA p (mem_sdiff.1 hp).1
  rw [sub_nonneg, div_le_one <| by linarith]
  exact hp1

/-- The model weights sum to one. -/
lemma sum_modelWeight (A : Finset ℕ) : ∑ S ∈ A.powerset, modelWeight A S = 1 := by
  have h := prod_add (fun p : ℕ => (1 : ℝ) / p) (fun p => 1 - (1 : ℝ) / p) A
  simp only [add_sub_cancel, prod_const_one] at h
  exact h.symm

/-- The mean over the empty set is the value at `∅`. -/
lemma modelMean_empty (f : Finset ℕ → ℝ) : modelMean ∅ f = f ∅ := by
  simp [modelMean, modelWeight]

/-- The model mean only sees the values on subsets of `A`. -/
lemma modelMean_congr {A : Finset ℕ} {f g : Finset ℕ → ℝ} (h : ∀ S ⊆ A, f S = g S) :
    modelMean A f = modelMean A g :=
  sum_congr rfl fun S hS => by rw [h S <| mem_powerset.1 hS]

section
variable (A : Finset ℕ)

/-- The mean of a constant. -/
lemma modelMean_const (c : ℝ) : modelMean A (fun _ => c) = c := by
  rw [modelMean, ← sum_mul, sum_modelWeight, one_mul]

/-- The model mean is additive. -/
lemma modelMean_add (f g : Finset ℕ → ℝ) :
    modelMean A (fun S => f S + g S) = modelMean A f + modelMean A g := by
  simp only [modelMean, mul_add, sum_add_distrib]

/-- The model mean commutes with scalars. -/
lemma modelMean_mul_left (c : ℝ) (f : Finset ℕ → ℝ) :
    modelMean A (c * f ·) = c * modelMean A f := by
  simp only [modelMean, mul_sum]
  exact sum_congr rfl fun S _ => by ring

/-- The model mean commutes with subtraction. -/
lemma modelMean_sub (f g : Finset ℕ → ℝ) :
    modelMean A (fun S => f S - g S) = modelMean A f - modelMean A g := by
  simp only [modelMean, mul_sub, sum_sub_distrib]

end

/-- The model mean of a finite sum. -/
lemma modelMean_sum {ι : Type*} (A : Finset ℕ) (I : Finset ι) (f : ι → Finset ℕ → ℝ) :
    modelMean A (∑ i ∈ I, f i ·) = ∑ i ∈ I, modelMean A (f i) := by
  simp only [modelMean, mul_sum]
  exact sum_comm

section
variable {A : Finset ℕ} (hA : ∀ p ∈ A, 0 < p)
include hA

/-- The model mean is monotone. -/
lemma modelMean_mono {f g : Finset ℕ → ℝ}
    (h : ∀ S ⊆ A, f S ≤ g S) : modelMean A f ≤ modelMean A g :=
  sum_le_sum fun S hS => mul_le_mul_of_nonneg_left (h S <| mem_powerset.1 hS)
    <| modelWeight_nonneg hA S

variable {f : Finset ℕ → ℝ}

/-- The model mean of a nonnegative function is nonnegative. -/
lemma modelMean_nonneg (h : ∀ S ⊆ A, 0 ≤ f S) : 0 ≤ modelMean A f := by
  have := modelMean_mono hA (f := fun _ => 0) h
  rwa [modelMean_const] at this

/-- The model mean of a function at most one is at most one. -/
lemma modelMean_le_one (h : ∀ S ⊆ A, f S ≤ 1) : modelMean A f ≤ 1 := by
  have := modelMean_mono hA (g := fun _ => 1) h
  rwa [modelMean_const] at this

end

/-! ### The product structure -/

/-- Adding one prime `b ∉ A`: `E_{A ∪ {b}}[f] = (1 - 1/b) E_A[f] + (1/b) E_A[f(· ∪ {b})]`. -/
lemma modelMean_insert {A : Finset ℕ} {b : ℕ} (hb : b ∉ A) (f : Finset ℕ → ℝ) :
    modelMean (insert b A) f =
      (1 - (1 : ℝ) / b) * modelMean A f + (1 : ℝ) / b * modelMean A fun T => f <| insert b T := by
  rw [modelMean, sum_powerset_insert hb, modelMean, modelMean, mul_sum, mul_sum]
  congr 1
  · refine sum_congr rfl fun T hT => ?_
    have : insert b A \ T = insert b (A \ T) := by
      rw [insert_sdiff_of_notMem _ fun h => hb <| mem_powerset.1 hT h]
    rw [modelWeight, modelWeight, this, prod_insert fun h => hb (mem_sdiff.1 h).1]
    ring
  · refine sum_congr rfl fun T hT => ?_
    have hbT := fun h => hb <| mem_powerset.1 hT h
    rw [modelWeight, modelWeight, show insert b A \ insert b T = A \ T by
      rw [insert_sdiff_insert, sdiff_insert_of_notMem hb], prod_insert hbT]
    ring

/-- The product rule (Fubini): for disjoint `A` and `B`,
`E_{A ∪ B}[f] = E_A[S ↦ E_B[T ↦ f(S ∪ T)]]`. -/
lemma modelMean_union {A B : Finset ℕ} (hAB : Disjoint A B) (f : Finset ℕ → ℝ) :
    modelMean (A ∪ B) f = modelMean A fun S => modelMean B fun T => f <| S ∪ T := by
  induction B using Finset.induction_on generalizing f with
  | empty =>
    simp only [union_empty, modelMean_empty]
  | insert b B hbB ih =>
    have hbA : b ∉ A := fun h => disjoint_left.1 hAB h <| mem_insert_self b B
    have hAB' : Disjoint A B := disjoint_of_subset_right (subset_insert b B) hAB
    have hb : b ∉ A ∪ B := by simp [hbA, hbB]
    rw [union_insert, modelMean_insert hb, ih hAB', ih hAB']
    simp only [modelMean_insert hbB, union_insert]
    rw [modelMean_add, modelMean_mul_left, modelMean_mul_left]

/-- The marginal: if `f(S)` depends only on `S ∩ U` with `U ⊆ A`, then
`E_A[f] = E_U[f]`. -/
lemma modelMean_eq_of_subset {A U : Finset ℕ} (hUA : U ⊆ A) {f : Finset ℕ → ℝ}
    (hf : ∀ S ⊆ A, f S = f (S ∩ U)) : modelMean A f = modelMean U f := by
  rw [union_sdiff_of_subset hUA |>.symm, modelMean_union disjoint_sdiff]
  refine modelMean_congr fun S hS => ?_
  rw [← modelMean_const (A \ U) <| f S]
  refine modelMean_congr fun T hT => ?_
  rw [hf _ <| union_subset (hS.trans hUA) <| hT.trans sdiff_subset, union_inter_distrib_right, inter_eq_left.2 hS,
    disjoint_iff_inter_eq_empty.1 <| disjoint_of_subset_left hT sdiff_disjoint, union_empty]

/-- Independence: functions of pairwise disjoint blocks `B_i ⊆ A` have
`E_A[∏ f_i(S ∩ B_i)] = ∏ E_{B_i}[f_i]`. -/
lemma modelMean_prod {ι : Type*} [DecidableEq ι] (I : Finset ι) (B : ι → Finset ℕ)
    (hB : (I : Set ι).PairwiseDisjoint B) {A : Finset ℕ} (hA : I.biUnion B ⊆ A)
    (f : ι → Finset ℕ → ℝ) :
    modelMean A (fun S => ∏ i ∈ I, f i (S ∩ B i)) = ∏ i ∈ I, modelMean (B i) (f i) := by
  rw [modelMean_eq_of_subset hA fun S _ => prod_congr rfl fun i hi => by
    rw [inter_assoc, inter_eq_right.2 <| subset_biUnion_of_mem B hi]]
  clear hA
  induction I using Finset.induction_on with
  | empty => simp [modelMean_empty]
  | insert i₀ I hi₀ ih =>
    have hdisj : Disjoint (B i₀) <| I.biUnion B := by
      rw [disjoint_biUnion_right]
      intro i hi
      exact hB (by simp) (by simp [hi]) fun h => hi₀ <| h ▸ hi
    rw [biUnion_insert, modelMean_union hdisj, prod_insert hi₀, ← ih <| hB.subset <| by simp, mul_comm,
      ← modelMean_mul_left]
    refine modelMean_congr fun S hS => ?_
    rw [mul_comm, ← modelMean_mul_left]
    refine modelMean_congr fun T hT => ?_
    rw [prod_insert hi₀]
    congr 1
    · rw [union_inter_distrib_right, inter_eq_left.2 hS, disjoint_iff_inter_eq_empty.1 <| disjoint_of_subset_left hT hdisj.symm, union_empty]
    · refine prod_congr rfl fun i hi => ?_
      rw [union_inter_distrib_right, disjoint_iff_inter_eq_empty.1
        <| disjoint_of_subset_left hS <| hB (by simp) (by simp [hi]) fun h => hi₀ <| h ▸ hi, empty_union]

/-! ### Two explicit means -/

/-- `E_A[t^{|S|}] = ∏_{p ∈ A} (1 - (1 - t)/p)`. -/
lemma modelMean_pow_card (A : Finset ℕ) (t : ℝ) :
    modelMean A (t ^ #·) = ∏ p ∈ A, (1 - (1 - t) / p) := by
  have h := prod_add (fun p : ℕ => t * ((1 : ℝ) / p)) (fun p => 1 - (1 : ℝ) / p) A
  rw [modelMean]
  convert h.symm using 1
  · refine sum_congr rfl fun S _ => ?_
    rw [modelWeight, prod_mul_distrib, prod_const]
    ring
  ring

/-- The marked count `|S| t^{|S| - 1}` has mean at least
`(∑_{p ∈ A} 1/p) ∏_{p ∈ A} (1 - (1 - t)/p)` for `0 ≤ t ≤ 1`. -/
lemma le_modelMean_card_mul_zpow {A : Finset ℕ} (hA : ∀ p ∈ A, 0 < p) {t : ℝ} (ht : 0 ≤ t)
    (ht₁ : t ≤ 1) :
    (∑ p ∈ A, (1 : ℝ) / p) * ∏ p ∈ A, (1 - (1 - t) / p) ≤
      modelMean A (fun S => t ^ ((#S : ℤ) - 1) * #S) := by
  -- the factors lie in `[0, 1]`
  have hfac : ∀ p ∈ A, 0 ≤ 1 - (1 - t) / p ∧ 1 - (1 - t) / p ≤ 1 := by
    intro p hp
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hA p hp
    constructor
    · rw [sub_nonneg, div_le_one <| by linarith]
      linarith
    · have : 0 ≤ (1 - t) / p := div_nonneg (by linarith) <| by linarith
      linarith
  -- `|S| t^{|S| - 1} = ∑_{p ∈ A} [p ∈ S] t^{|S \ {p}|}` on subsets of `A`
  have hid : ∀ S ⊆ A, t ^ ((#S : ℤ) - 1) * #S =
      ∑ p ∈ A, if p ∈ S then t ^ #(S.erase p) else 0 := by
    intro S hS
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.2 hS]
    rcases S.eq_empty_or_nonempty with h | h
    · simp [h]
    · have hz : t ^ ((#S : ℤ) - 1) = t ^ (#S - 1) := by
        rw [← zpow_natCast, Nat.cast_sub <| card_pos.2 h, Nat.cast_one]
      rw [hz, sum_congr rfl fun p hp => by rw [card_erase_of_mem hp], sum_const, nsmul_eq_mul,
        mul_comm]
  rw [modelMean_congr hid, modelMean_sum, sum_mul]
  refine sum_le_sum fun p hp => ?_
  -- the mean of `[p ∈ S] t^{|S \ {p}|}` is `(1/p) ∏_{A \ {p}} (1 - (1 - t)/p')`
  have hpA := notMem_erase p A
  conv_rhs => rw [← insert_erase hp, modelMean_insert hpA]
  have h0 : modelMean (A.erase p) (fun S => if p ∈ S then t ^ #(S.erase p) else 0) = 0 := by
    rw [modelMean_congr (g := fun _ => (0 : ℝ)) fun S hS => ite_eq_right fun h => hpA <| hS h]
    exact modelMean_const _ 0
  have h1 : modelMean (A.erase p) (fun T => if p ∈ insert p T then t ^ #(insert p T |>.erase p)
      else 0) = modelMean (A.erase p) fun T => t ^ #T := by
    refine modelMean_congr fun T hT => ?_
    rw [ite_eq_left <| mem_insert_self p T, erase_insert fun h => hpA <| hT h]
  rw [h0, h1, modelMean_pow_card, mul_zero, zero_add, ← prod_erase_mul _ _ hp]
  refine mul_le_mul_of_nonneg_left ?_ <| by positivity
  exact le_of_le_of_eq (mul_le_mul_of_nonneg_left (hfac p hp).2 <| prod_nonneg fun q hq => hfac q (mem_of_mem_erase hq) |>.1)
    <| mul_one _

/-! ### Marginals -/

/-- The probability that a given `p ∈ A` divides is `1/p`. -/
lemma sum_modelWeight_mem {A : Finset ℕ} {p : ℕ} (hp : p ∈ A) :
    ∑ S ∈ A.powerset with p ∈ S, modelWeight A S = 1 / p := by
  have h : ∑ S ∈ A.powerset with p ∈ S, modelWeight A S =
      modelMean A fun S => if p ∈ S then 1 else 0 := by
    rw [modelMean, sum_filter]
    exact sum_congr rfl fun S _ => by split_ifs <;> simp
  rw [h, ← insert_erase hp, modelMean_insert <| notMem_erase p A]
  have h0 : modelMean (A.erase p) (if p ∈ · then (1 : ℝ) else 0) = 0 := by
    rw [modelMean_congr (g := fun _ => (0 : ℝ)) fun S hS =>
      ite_eq_right fun h => notMem_erase p A <| hS h]
    exact modelMean_const _ 0
  rw [h0, modelMean_congr (g := fun _ => (1 : ℝ)) fun T _ => ite_eq_left <| mem_insert_self p T,
    modelMean_const]
  ring

/-- Removing primes `R ⊆ A`: for `S ⊆ A \ R`, `π_A(S) = π_{A \ R}(S) ∏_{p ∈ R} (1 - 1/p)`. -/
lemma modelWeight_sdiff {A R S : Finset ℕ} (hRA : R ⊆ A) (hS : S ⊆ A \ R) :
    modelWeight A S = modelWeight (A \ R) S * ∏ p ∈ R, (1 - (1 : ℝ) / p) := by
  have h : A \ S = ((A \ R) \ S) ∪ R := by
    ext p
    simp only [mem_sdiff, mem_union]
    constructor
    · grind
    · grind
  rw [modelWeight, modelWeight, h, prod_union <| disjoint_left.2 fun p hp hR =>
    mem_sdiff.1 (mem_sdiff.1 hp).1 |>.2 hR]
  ring

end

/-!
# The clustered inert polynomial

Facts about `P = ∏_{c < K} (1 - ∏_i (1 - c_w w_{c,i}))` at the damping
`q = 1/2` and the constant `c_w = (1 - q)² / 3 = 1/12`.

* For large `x` every band exponent lies in `[0.11, 0.2]`, every band has
  reciprocal mass in `[1/2, 1]`, and the bands of one cluster are disjoint.
* `0 ≤ c_w w ≤ 1`, hence `0 ≤ P ≤ 1`.
* `P(n)` depends only on the band primes dividing `n`.
* The divisor-model failure `M(1 - P) ≤ K exp(-N / (12 e))` (E10), where `N`
  is the number of bands per cluster: within a cluster the band weights are
  independent in the model, each with mean at least `e⁻¹`.
-/

open Filter Real Finset

/-- All band primes of the inert polynomial. -/
def inertBands (K : ℕ) (CN x : ℝ) : Finset ℕ :=
  (range K ×ˢ range (inertPerCluster K CN x)).biUnion fun ci =>
    band x <| inertExponent K x ci.1 ci.2

/-- The band part `∏_{p ∈ 𝔅, p ∣ n} p` of `n`. -/
def bandPart (𝔅 : Finset ℕ) (n : ℕ) : ℕ :=
  ∏ p ∈ 𝔅.filter (· ∣ n), p

/-! ### Bands -/

section
variable {x a : ℝ} {p : ℕ}

/-- Membership in a band. -/
lemma mem_band :
    p ∈ band x a ↔ p.Prime ∧ ⌈exp (Real.log x ^ a)⌉₊ ≤ p ∧ p ≤ ⌊exp (2 * Real.log x ^ a)⌋₊ := by
  simp only [band, mem_filter, mem_Icc]
  tauto

variable (hp : p ∈ band x a)
include hp

/-- Band primes lie in `[exp(L^a), exp(2 L^a)]`. -/
lemma le_of_mem_band :
    exp (Real.log x ^ a) ≤ p ∧ (p : ℝ) ≤ exp (2 * Real.log x ^ a) := by
  obtain ⟨-, h1, h2⟩ := mem_band.1 hp
  exact ⟨Nat.ceil_le.1 h1, Nat.le_floor_iff (exp_pos _).le |>.1 h2⟩

/-- Band primes are prime. -/
lemma prime_of_mem_band : p.Prime :=
  mem_band.1 hp |>.1

end

section
variable {K : ℕ} {CN x : ℝ}

/-- The inert band primes are prime. -/
lemma prime_of_mem_inertBands {p : ℕ} (hp : p ∈ inertBands K CN x) :
    p.Prime := by
  obtain ⟨_, _, hp⟩ := mem_biUnion.1 hp
  exact prime_of_mem_band hp

/-- Each band lies in the inert band primes. -/
lemma band_subset_inertBands {c i : ℕ} (hc : c < K)
    (hi : i < inertPerCluster K CN x) : band x (inertExponent K x c i) ⊆ inertBands K CN x := by
  intro p hp
  exact mem_biUnion.2 ⟨(c, i), mem_product.2 ⟨mem_range.2 hc, mem_range.2 hi⟩, hp⟩

end

/-- The band reciprocal mass is in `[1/2, 1]` once `L^a` is large. -/
lemma harmonicMass_band_mem : ∃ t₀ : ℝ, ∀ x a : ℝ, t₀ ≤ Real.log x ^ a →
    1 / 2 ≤ harmonicMass (band x a) ∧ harmonicMass (band x a) ≤ 1 := by
  obtain ⟨E, hE, h⟩ := mertens_second
  have hl2' := log_two_lt_d9
  have hl2'' := log_two_gt_d9
  refine ⟨6 * E + 10 * (1 + E) + 4, fun x a ht => ?_⟩
  set t := Real.log x ^ a
  have ht0 : 0 < t := by linarith
  set y := exp t
  have hy := log_exp t
  have hz : Real.log (exp <| 2 * t) = 2 * t := log_exp _
  have hy2 : 2 ≤ y := by
    have := add_one_le_exp t
    linarith
  have hnn : ∀ s : Finset ℕ, ∀ p ∈ s, 0 ≤ (1 : ℝ) / p := fun _ _ _ => by positivity
  constructor
  · -- `band ⊇ primesIoc y z`
    have hsub : primesIoc y (exp <| 2 * t) ⊆ band x a := by
      intro p hp
      obtain ⟨hp, hlo, hhi⟩ := mem_primesIoc.1 hp
      exact mem_band.2 ⟨hp, Nat.ceil_le.2 hlo.le, Nat.le_floor hhi⟩
    have h1 := h y (exp <| 2 * t) hy2 <| exp_le_exp.2 <| by linarith
    rw [hy, hz, mul_div_assoc, div_self ht0.ne', mul_one] at h1
    have h2 := abs_le.1 h1 |>.1
    have h3 : E / t ≤ 1 / 6 := by
      rw [div_le_iff₀ ht0]
      linarith
    have := sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => hnn _ p hp
    rw [harmonicMass]
    linarith
  · -- `band ⊆ primesIoc (y / 2) z`
    have hsub : band x a ⊆ primesIoc (y / 2) (exp <| 2 * t) := by
      intro p hp
      obtain ⟨hlo, hhi⟩ := le_of_mem_band hp
      exact mem_primesIoc.2 ⟨prime_of_mem_band hp, by linarith [exp_pos t], hhi⟩
    have hy' : Real.log (y / 2) = t - Real.log 2 := by
      rw [log_div (exp_pos t).ne' <| by norm_num, hy]
    have hd : 0 < t - Real.log 2 := by linarith
    have h1 := h (y / 2) (exp <| 2 * t) (by
      have := add_one_le_exp t
      linarith) <| by linarith [exp_le_exp.2 (show t ≤ 2 * t by linarith)]
    rw [hy', hz] at h1
    have h2 := abs_le.1 h1 |>.2
    -- `log (2t / (t - log 2)) ≤ log 2 + log 2 / (t - log 2)`
    have h3 : Real.log (2 * t / (t - Real.log 2)) ≤ Real.log 2 + Real.log 2 / (t - Real.log 2) := by
      rw [mul_div_assoc, log_mul (by norm_num) <| by positivity]
      have := log_le_sub_one_of_pos <| show 0 < t / (t - Real.log 2) by positivity
      have h4 : t / (t - Real.log 2) - 1 = Real.log 2 / (t - Real.log 2) := by
        field_simp
        ring
      linarith
    have h5 : Real.log 2 / (t - Real.log 2) + E / (t - Real.log 2) ≤ 3 / 10 := by
      rw [← add_div]
      exact by
        rw [div_le_iff₀ hd]
        linarith
    have := sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => hnn _ p hp
    rw [harmonicMass]
    linarith

/-- For large `x`, every band exponent of the inert polynomial lies in `[0.11, 0.2]`. -/
lemma eventually_inertExponent_mem {K : ℕ} (hK : 1 ≤ K) (CN : ℝ) : ∀ᶠ x : ℝ in atTop,
    ∀ c < K, ∀ i < inertPerCluster K CN x,
      11 / 100 ≤ inertExponent K x c i ∧ inertExponent K x c i ≤ 1 / 5 := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  filter_upwards [eventually_mul_logLogLog_le (200 * (|CN| / K + 1)),
    tendsto_logLog.eventually_ge_atTop 1] with x hT hT1
  intro c hc i hi
  set T := logLog x
  have hT0 : 0 < T := by linarith
  have hs0 : 0 ≤ logLogLog x := by
    rw [logLogLog]
    exact log_nonneg hT1
  have hc' : (c : ℝ) + 1 ≤ K := by exact_mod_cast hc
  have hi' : (i : ℝ) + 1 ≤ inertPerCluster K CN x := by exact_mod_cast hi
  have hN : (inertPerCluster K CN x : ℝ) ≤ |CN| / K * logLogLog x + 1 := by
    have := Nat.ceil_lt_add_one <| show 0 ≤ |CN| * logLogLog x / K by positivity
    have h1 : (inertPerCluster K CN x : ℝ) ≤ ⌈|CN| * logLogLog x / K⌉₊ := by
      exact_mod_cast Nat.ceil_mono <| div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_abs_self CN) hs0) hK0.le
    have h2 : |CN| * logLogLog x / K = |CN| / K * logLogLog x := by ring
    linarith
  rw [inertExponent]
  have hci : (c : ℝ) * (8 / 100 / K) ≤ 8 / 100 - 8 / 100 / K := by
    rw [show (8 : ℝ) / 100 - 8 / 100 / K = (K - 1) * (8 / 100 / K) by field_simp]
    exact mul_le_mul_of_nonneg_right (by linarith) <| by positivity
  have hii : (i : ℝ) * (2 / T) ≤ 1 / 100 := by
    rw [mul_div_assoc', div_le_iff₀ hT0]
    have : (i : ℝ) ≤ |CN| / K * logLogLog x := by linarith
    have : 0 ≤ |CN| / K := by positivity
    nlinarith
  constructor
  · have : 0 ≤ (c : ℝ) * (8 / 100 / K) := by positivity
    have : 0 ≤ (i : ℝ) * (2 / T) := by positivity
    linarith
  · have : 0 ≤ 8 / 100 / (K : ℝ) := by positivity
    linarith

/-- Bands whose exponents differ by at least `2 / T` are disjoint. -/
lemma disjoint_band {x a b : ℝ} (hL : 1 < Real.log x)
    (hab : a + 2 / logLog x ≤ b) : Disjoint (band x a) <| band x b := by
  rw [disjoint_left]
  intro p hpa hpb
  have hL0 : 0 < Real.log x := by linarith
  have hT : 0 < logLog x := log_pos hL
  obtain ⟨-, hpa⟩ := le_of_mem_band hpa
  obtain ⟨hpb, -⟩ := le_of_mem_band hpb
  -- `L^b ≥ L^a L^{2/T} = e² L^a > 2 L^a`
  have h1 : Real.log x ^ b ≥ Real.log x ^ a * exp 2 := by
    calc Real.log x ^ b ≥ Real.log x ^ (a + 2 / logLog x) :=
          rpow_le_rpow_of_exponent_le hL.le hab
      _ = Real.log x ^ a * exp 2 := by
          rw [rpow_add hL0, log_rpow_eq hL0 <| 2 / logLog x, div_mul_cancel₀ _ hT.ne']
  have h2 : (2 : ℝ) < exp 2 := by
    have := add_one_le_exp (2 : ℝ)
    linarith
  have h3 : 0 < Real.log x ^ a := rpow_pos_of_pos hL0 a
  have : 2 * Real.log x ^ a < Real.log x ^ b := by nlinarith
  have := exp_lt_exp.2 this
  linarith

/-- The bands of one cluster are pairwise disjoint. -/
lemma pairwiseDisjoint_cluster {K : ℕ} {CN x : ℝ} (hL : 1 < Real.log x) (c : ℕ) :
    ((range <| inertPerCluster K CN x : Finset ℕ) : Set ℕ).PairwiseDisjoint
      fun i => band x <| inertExponent K x c i := by
  have hT := log_pos hL
  have key : ∀ i j : ℕ, i < j →
      Disjoint (band x <| inertExponent K x c i) (band x <| inertExponent K x c j) := by
    intro i j hij
    refine disjoint_band hL ?_
    rw [inertExponent, inertExponent]
    have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    have : 0 ≤ 2 / logLog x := by positivity
    nlinarith
  intro i _ j _ hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j h
  · exact key j i h |>.symm

/-! ### The band part -/

/-- For a set `𝔅` of primes and `p ∈ 𝔅`, `p ∣ bandPart 𝔅 n ↔ p ∣ n`. -/
lemma dvd_bandPart_iff {𝔅 : Finset ℕ} (h𝔅 : ∀ p ∈ 𝔅, p.Prime) {p : ℕ} (hp : p ∈ 𝔅) (n : ℕ) :
    p ∣ bandPart 𝔅 n ↔ p ∣ n := by
  rw [bandPart, h𝔅 p hp |>.prime.dvd_finsetProd_iff]
  constructor
  · rintro ⟨q, hq, hpq⟩
    obtain ⟨hq𝔅, hqn⟩ := mem_filter.1 hq
    rwa [Nat.prime_dvd_prime_iff_eq (h𝔅 p hp) (h𝔅 q hq𝔅) |>.1 hpq]
  · exact fun h => ⟨p, mem_filter.2 ⟨hp, h⟩, dvd_rfl⟩

/-- For a set `S` of primes, a prime `p` divides `∏ S` iff `p ∈ S`. -/
lemma dvd_prod_primes_iff {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {p : ℕ} (hp : p.Prime) :
    p ∣ ∏ q ∈ S, q ↔ p ∈ S := by
  rw [hp.prime.dvd_finsetProd_iff]
  constructor
  · rintro ⟨q, hq, hpq⟩
    rwa [Nat.prime_dvd_prime_iff_eq hp (hS q hq) |>.1 hpq]
  · exact fun h => ⟨p, h, dvd_rfl⟩

/-- The prime count of a band only sees the primes of the band dividing `n`. -/
lemma primeCount_congr {G : Finset ℕ} {n m : ℕ} (h : ∀ p ∈ G, p ∣ n ↔ p ∣ m) :
    primeCount G n = primeCount G m := by
  rw [primeCount, primeCount, filter_congr h]

/-- The prime count of a band of primes at a product of primes. -/
lemma primeCount_prod {G S : Finset ℕ} (hG : ∀ p ∈ G, p.Prime) (hS : ∀ p ∈ S, p.Prime) :
    primeCount G (∏ p ∈ S, p) = #(S ∩ G) := by
  rw [primeCount, filter_congr fun p hp => dvd_prod_primes_iff hS <| hG p hp, filter_mem_eq_inter,
    inter_comm]

/-! ### Bounds on the inert polynomial -/

/-- `m (1/2)^{m - 1} ≤ 1`. -/
lemma half_zpow_mul_le_one (m : ℕ) : (1 / 2 : ℝ) ^ ((m : ℤ) - 1) * m ≤ 1 := by
  rcases Nat.eq_zero_or_pos m with h | h
  · simp [h]
  · have hz : (1 / 2 : ℝ) ^ ((m : ℤ) - 1) = ((2 : ℝ) ^ (m - 1))⁻¹ := by
      rw [show (m : ℤ) - 1 = ((m - 1 : ℕ) : ℤ) by omega, zpow_natCast, one_div, inv_pow]
    rw [hz, inv_mul_le_iff₀ <| by positivity, mul_one]
    have : m - 1 < 2 ^ (m - 1) := Nat.lt_two_pow_self
    have : m ≤ 2 ^ (m - 1) := by omega
    exact_mod_cast this

/-- The single-band weight `q^{ω - 1} ω / V`. -/
lemma bandWeight_eq (q x a : ℝ) (n : ℕ) : bandWeight q x a n =
    q ^ ((primeCount (band x a) n : ℤ) - 1) * primeCount (band x a) n /
      harmonicMass (band x a) := by
  simp [bandWeight, markedWeight, mul_div_assoc]

/-- If the band mass is at least `1/2`, then `0 ≤ c_w w ≤ 1` with `c_w = 1/12`. -/
lemma bandWeight_mem {x a : ℝ} (hV : 1 / 2 ≤ harmonicMass (band x a)) (n : ℕ) :
    0 ≤ 1 / 12 * bandWeight (1 / 2) x a n ∧ 1 / 12 * bandWeight (1 / 2) x a n ≤ 1 := by
  rw [bandWeight_eq]
  have h1 := half_zpow_mul_le_one <| primeCount (band x a) n
  constructor
  · positivity
  · rw [mul_div_assoc', div_le_one <| by linarith]
    nlinarith

section
variable {ι : Type*} (s : Finset ι)

/-- `1 - ∏ (1 - a_c) ≤ ∑ a_c` for `a_c ∈ [0, 1]`. -/
lemma one_sub_prod_one_sub_le (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1) : 1 - ∏ i ∈ s, (1 - a i) ≤ ∑ i ∈ s, a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [prod_insert hj, sum_insert hj]
    have ih := ih fun i hi => ha i <| mem_insert_of_mem hi
    have hp1 : ∏ i ∈ s, (1 - a i) ≤ 1 := prod_le_one₀ (fun i hi => by
      linarith [(ha i <| mem_insert_of_mem hi).2]) fun i hi => by
      linarith [(ha i <| mem_insert_of_mem hi).1]
    have := ha j <| mem_insert_self j s
    nlinarith

/-- A product of numbers in `[0, 1]` is in `[0, 1]`. -/
lemma prod_mem_unit (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1) :
    0 ≤ ∏ i ∈ s, f i ∧ ∏ i ∈ s, f i ≤ 1 :=
  ⟨prod_nonneg fun i hi => hf i hi |>.1, prod_le_one₀ (fun i hi => hf i hi |>.1)
    fun i hi => hf i hi |>.2⟩

end

section
variable {K : ℕ} (hK : 1 ≤ K) (CN : ℝ)
include hK

/-- For large `x`, every band of the inert polynomial has mass in `[1/2, 1]`. -/
lemma eventually_harmonicMass_inert : ∀ᶠ x : ℝ in atTop,
    ∀ c < K, ∀ i < inertPerCluster K CN x,
      1 / 2 ≤ harmonicMass (band x <| inertExponent K x c i) ∧
        harmonicMass (band x <| inertExponent K x c i) ≤ 1 := by
  obtain ⟨t₀, ht₀⟩ := harmonicMass_band_mem
  filter_upwards [eventually_inertExponent_mem hK CN,
    (tendsto_rpow_atTop <| show (0 : ℝ) < 11 / 100 by norm_num).comp tendsto_log_atTop
      |>.eventually_ge_atTop t₀, tendsto_log_atTop.eventually_ge_atTop 1] with x ha ht hL c hc i hi
  refine ht₀ x _ <| le_trans ht ?_
  exact rpow_le_rpow_of_exponent_le hL (ha c hc i hi).1

/-- For large `x`, `0 ≤ P ≤ 1`. -/
lemma eventually_inertPoly_mem : ∀ᶠ x : ℝ in atTop, ∀ n : ℕ,
    0 ≤ inertPoly (1 / 2) (1 / 12) K CN x n ∧ inertPoly (1 / 2) (1 / 12) K CN x n ≤ 1 := by
  filter_upwards [eventually_harmonicMass_inert hK CN] with x hV n
  refine prod_mem_unit _ _ fun c hc => ?_
  have h := prod_mem_unit (range <| inertPerCluster K CN x)
    (fun i => 1 - 1 / 12 * bandWeight (1 / 2) x (inertExponent K x c i) n) fun i hi => by
    have := bandWeight_mem (hV c (mem_range.1 hc) i <| mem_range.1 hi).1 n
    constructor <;> linarith
  constructor <;> linarith [h.1, h.2]

end

/-- `P(n)` only depends on the band primes dividing `n`. -/
lemma inertPoly_congr {q cw : ℝ} {K : ℕ} {CN x : ℝ} {n m : ℕ}
    (h : ∀ p ∈ inertBands K CN x, p ∣ n ↔ p ∣ m) :
    inertPoly q cw K CN x n = inertPoly q cw K CN x m := by
  unfold inertPoly
  refine prod_congr rfl fun c hc => congrArg (1 - ·) <| prod_congr rfl fun i hi => ?_
  have hsub := band_subset_inertBands (CN := CN) (mem_range.1 hc) <| mem_range.1 hi
  rw [bandWeight_eq, bandWeight_eq, primeCount_congr fun p hp => h p <| hsub hp]

/-- `P(n) = P(bandPart n)`. -/
lemma inertPoly_bandPart (q cw : ℝ) (K : ℕ) (CN x : ℝ) (n : ℕ) :
    inertPoly q cw K CN x n = inertPoly q cw K CN x (bandPart (inertBands K CN x) n) :=
  inertPoly_congr fun _ hp =>
    dvd_bandPart_iff (fun _ h => prime_of_mem_inertBands h) hp n |>.symm

/-! ### The divisor-model failure of the inert polynomial (E10) -/

/-- `e^{-2t} ≤ 1 - t` for `0 ≤ t ≤ 1/2`. -/
lemma exp_neg_two_mul_le {t : ℝ} (ht : 0 ≤ t) (ht₁ : t ≤ 1 / 2) : exp (-(2 * t)) ≤ 1 - t := by
  have h1 := add_one_le_exp <| 2 * t
  have h2 : 1 / (2 * t + 1) ≤ 1 - t := by
    rw [div_le_iff₀ <| by linarith]
    nlinarith
  have h3 : exp (-(2 * t)) ≤ 1 / (2 * t + 1) := by
    rw [exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by linarith) h1
  linarith

/-- In the model, the damped band weight of a band `G` with mass `V ∈ [1/2, 1]` has
`E[1 - c_w w] ≤ exp(-1 / (12 e))`. -/
lemma modelMean_one_sub_bandWeight_le {G : Finset ℕ} (hG : ∀ p ∈ G, p.Prime)
    (hV : 1 / 2 ≤ harmonicMass G) (hV₁ : harmonicMass G ≤ 1) :
    modelMean G (fun T => 1 - 1 / 12 * ((1 / 2 : ℝ) ^ ((#T : ℤ) - 1) * #T / harmonicMass G)) ≤
      exp (-(1 / (12 * exp 1))) := by
  have hG0 := fun p hp => hG p hp |>.pos
  have hV0 : 0 < harmonicMass G := by linarith
  have hlow := le_modelMean_card_mul_zpow hG0 (t := 1 / 2) (by norm_num) <| by norm_num
  -- `∏ (1 - (1/2)/p) ≥ exp(-V) ≥ e⁻¹`
  have hprod : exp (-1) ≤ ∏ p ∈ G, (1 - (1 - 1 / 2 : ℝ) / p) := by
    have h1 : ∏ p ∈ G, exp (-(2 * ((1 - 1 / 2 : ℝ) / p))) ≤ ∏ p ∈ G, (1 - (1 - 1 / 2 : ℝ) / p) := by
      refine prod_le_prod₀ (fun _ _ => exp_pos _ |>.le) fun p hp => exp_neg_two_mul_le
        (by positivity) ?_
      have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hG0 p hp
      rw [div_le_iff₀ <| by linarith]
      linarith
    rw [← exp_sum] at h1
    refine le_trans (exp_le_exp.2 ?_) h1
    rw [sum_neg_distrib, neg_le_neg_iff]
    have : ∑ p ∈ G, 2 * ((1 - 1 / 2 : ℝ) / p) = harmonicMass G := by
      rw [harmonicMass]
      exact sum_congr rfl fun p _ => by ring
    linarith
  have hmean : exp (-1) ≤ modelMean G (fun T => (1 / 2 : ℝ) ^ ((#T : ℤ) - 1) * #T) /
      harmonicMass G := by
    rw [le_div_iff₀ hV0]
    have :=
      mul_le_mul_of_nonneg_left hprod hV0.le
    rw [harmonicMass] at this ⊢
    linarith
  have hfun : (fun T : Finset ℕ =>
      1 - 1 / 12 * ((1 / 2 : ℝ) ^ ((#T : ℤ) - 1) * #T / harmonicMass G)) =
      fun T => 1 - 1 / 12 * (harmonicMass G)⁻¹ * ((1 / 2 : ℝ) ^ ((#T : ℤ) - 1) * #T) := by
    funext T
    rw [div_eq_mul_inv]
    ring
  rw [hfun, modelMean_sub, modelMean_const, modelMean_mul_left]
  have he : (exp 1)⁻¹ ≤ (harmonicMass G)⁻¹ *
      modelMean G (fun T => (1 / 2 : ℝ) ^ ((#T : ℤ) - 1) * #T) := by
    rw [← exp_neg, mul_comm, ← div_eq_mul_inv]
    exact hmean
  calc _
      = 1 - 1 / 12 * ((harmonicMass G)⁻¹ *
        modelMean G (fun T => (1 / 2 : ℝ) ^ ((#T : ℤ) - 1) * #T)) := by ring
    _ ≤ 1 - 1 / 12 * (exp 1)⁻¹ := by linarith
    _ = _ := by ring
    _ ≤ _ := one_sub_le_exp_neg _

/-- E10: for large `x`, the divisor-model failure of the inert polynomial is
`M(1 - P) ≤ K exp(-N / (12 e))`, where `N = ⌈C_N s / K⌉` is the number of bands
per cluster. -/
lemma eventually_divisorModel_one_sub_inertPoly_le {K : ℕ} (hK : 1 ≤ K) (CN : ℝ) :
    ∀ᶠ x : ℝ in atTop,
      divisorModel (inertBands K CN x) (1 - inertPoly (1 / 2) (1 / 12) K CN x ·) ≤
        K * exp (-(inertPerCluster K CN x / (12 * exp 1))) := by
  filter_upwards [eventually_harmonicMass_inert hK CN, eventually_gt_atTop (exp 1)]
    with x hV hx
  have hL : 1 < Real.log x := by
    rw [lt_log_iff_exp_lt <| by linarith [exp_pos 1]]
    exact hx
  set 𝔅 := inertBands K CN x
  set N := inertPerCluster K CN x
  have h𝔅 : ∀ p ∈ 𝔅, p.Prime := fun p hp => prime_of_mem_inertBands hp
  have h𝔅0 := fun p hp => h𝔅 p hp |>.pos
  set G : ℕ → ℕ → Finset ℕ := fun c i => band x <| inertExponent K x c i
  have hG𝔅 : ∀ c ∈ range K, ∀ i ∈ range N, G c i ⊆ 𝔅 := fun c hc i hi =>
    band_subset_inertBands (mem_range.1 hc) <| mem_range.1 hi
  -- the cluster failure functions on subsets of `𝔅`
  set f : ℕ → ℕ → Finset ℕ → ℝ := fun c i T =>
    1 - 1 / 12 * ((1 / 2 : ℝ) ^ ((#T : ℤ) - 1) * #T / harmonicMass (G c i))
  have hf : ∀ c ∈ range K, ∀ i ∈ range N, ∀ T, 0 ≤ f c i T ∧ f c i T ≤ 1 := by
    intro c hc i hi T
    have hV' := hV c (mem_range.1 hc) i (mem_range.1 hi) |>.1
    have hV0 : 0 < harmonicMass (G c i) := by linarith
    have h1 := half_zpow_mul_le_one #T
    have h0 : 0 ≤ (1 / 2 : ℝ) ^ ((#T : ℤ) - 1) * #T := by positivity
    have h2 : (1 / 2 : ℝ) ^ ((#T : ℤ) - 1) * #T / harmonicMass (G c i) ≤ 2 := by
      rw [div_le_iff₀ hV0]
      nlinarith
    have h3 : 0 ≤ (1 / 2 : ℝ) ^ ((#T : ℤ) - 1) * #T / harmonicMass (G c i) := by positivity
    simp only [f]
    constructor <;> linarith
  -- `P(∏ S) = ∏_c (1 - ∏_i f_{c,i}(S ∩ G_{c,i}))` for `S ⊆ 𝔅`
  have hP : ∀ S ⊆ 𝔅, inertPoly (1 / 2) (1 / 12) K CN x (∏ p ∈ S, p) =
      ∏ c ∈ range K, (1 - ∏ i ∈ range N, f c i (S ∩ G c i)) := by
    intro S hS
    unfold inertPoly
    refine prod_congr rfl fun c hc => congrArg (1 - ·) <| prod_congr rfl fun i hi => ?_
    have hpc := primeCount_prod (G := G c i) (S := S) (fun p hp => prime_of_mem_band hp)
      fun p hp => h𝔅 p <| hS hp
    simp only [f, G]
    rw [bandWeight_eq, hpc]
  -- `1 - P ≤ ∑_c ∏_i f_{c,i}`
  have hle : ∀ S ⊆ 𝔅, 1 - inertPoly (1 / 2) (1 / 12) K CN x (∏ p ∈ S, p) ≤
      ∑ c ∈ range K, ∏ i ∈ range N, f c i (S ∩ G c i) := by
    intro S hS
    rw [hP S hS]
    exact one_sub_prod_one_sub_le _ _ fun c hc =>
      prod_mem_unit _ _ fun i hi => hf c hc i hi _
  calc _ ≤ ∑ c ∈ range K, ∏ i ∈ range N, modelMean (G c i) (f c i) :=
      le_of_le_of_eq (modelMean_mono h𝔅0 hle) <| by
        rw [modelMean_sum]
        refine sum_congr rfl fun c hc => ?_
        exact modelMean_prod (range N) (G c) (pairwiseDisjoint_cluster hL c)
          (biUnion_subset.2 fun i hi => hG𝔅 c hc i hi) <| f c
    _ ≤ ∑ _c ∈ range K, ∏ _i ∈ range N, exp (-(1 / (12 * exp 1))) := by
        refine sum_le_sum fun c hc => prod_le_prod₀ (fun i hi => ?_) fun i hi => ?_
        · exact modelMean_nonneg (fun p hp => prime_of_mem_band hp |>.pos)
            fun T _ => hf c hc i hi T |>.1
        · have hVci := hV c (mem_range.1 hc) i <| mem_range.1 hi
          exact modelMean_one_sub_bandWeight_le (fun p hp => prime_of_mem_band hp) hVci.1 hVci.2
    _ = _ := by
        rw [prod_const, card_range, ← exp_nat_mul, sum_const, card_range, nsmul_eq_mul]
        congr 2
        ring

end Erdos408.Sieve
