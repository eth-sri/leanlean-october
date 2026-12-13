module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Bonferroni truncation

The pointwise sandwich of PD Lemma 3.4 (`blueprint/one_sided_type_ii.md` §5.4 and §15). For
`x_i ∈ [0, 1]`, truncating the inclusion–exclusion expansion
`∏_i (1 - x_i) = ∑_I (-1)^{|I|} ∏_{i ∈ I} x_i` below degree `T` errs by at most the degree-`T`
elementary symmetric polynomial `e_T(x)`. On `{0, 1}^n` this is Bonferroni's inequality; both
one-sided inequalities are multilinear, so they extend from the vertices to the cube. The
elementary symmetric polynomial is at most `(∑ x_i)^T / T!`.
-/

@[expose] public section

namespace Erdos408.OneSided

section
open Finset
variable {ι : Type*} [DecidableEq ι]

section
variable (s : Finset ι)

/-- The elementary symmetric polynomial satisfies the Pascal recurrence when a variable is
inserted. -/
private lemma sum_powersetCard_succ_insert (a : ι) (ha : a ∉ s) (x : ι → ℝ)
    (T : ℕ) :
    ∑ I ∈ insert a s |>.powersetCard <| T + 1, ∏ i ∈ I, x i =
      ∑ I ∈ s.powersetCard <| T + 1, ∏ i ∈ I, x i + x a * ∑ I ∈ s.powersetCard T, ∏ i ∈ I, x i := by
  rw [powersetCard_succ_insert ha, sum_union, sum_image, mul_sum]
  · refine congrArg _ <| sum_congr rfl fun I hI => ?_
    grind
  · intro I hI J hJ h
    have hI' := fun h => ha <| mem_powersetCard.1 hI |>.1 h
    rw [← erase_insert hI', ← erase_insert fun h => ha <| mem_powersetCard.1 hJ |>.1 h]
    exact congrArg (·.erase a) h
  · refine disjoint_left.2 fun I hI hI' => ?_
    grind

omit [DecidableEq ι] in
/-- Summing over subsets of size `< T` is summing over the sizes `k < T` of the sum over subsets
of size `k`. -/
private lemma sum_powerset_filter_card_lt (f : Finset ι → ℝ) (T : ℕ) :
    ∑ I ∈ s.powerset with #I < T, f I = ∑ k ∈ range T, ∑ I ∈ s.powersetCard k, f I := by
  rw [← sum_fiberwise_of_maps_to (g := card) (t := range T)
    fun I hI => mem_range.2 (mem_filter.1 hI).2]
  refine sum_congr rfl fun k hk => ?_
  rw [powersetCard_eq_filter, filter_filter]
  refine sum_congr (filter_congr fun I hI => ?_) fun _ _ => rfl
  have := mem_range.1 hk
  omega

variable (x : ι → ℝ) (hx : ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ 1) (T : ℕ)
include hx

/-- The signed Bonferroni sandwich in terms of the elementary symmetric polynomials
`e_k(x) = ∑_{|I| = k} ∏_{i ∈ I} x_i`: the error `(-1)^T (∏_i (1 - x_i) - ∑_{k < T} (-1)^k e_k)`
lies in `[0, e_T]`. -/
private lemma signed_bonferroni :
    0 ≤ (-1) ^ T * (∏ i ∈ s, (1 - x i) -
        ∑ k ∈ range T, (-1) ^ k * ∑ I ∈ s.powersetCard k, ∏ i ∈ I, x i) ∧
      (-1) ^ T * (∏ i ∈ s, (1 - x i) -
        ∑ k ∈ range T, (-1) ^ k * ∑ I ∈ s.powersetCard k, ∏ i ∈ I, x i) ≤
      ∑ I ∈ s.powersetCard T, ∏ i ∈ I, x i := by
  induction s using Finset.induction_on generalizing T with
  | empty =>
    cases T with
    | zero => simp
    | succ T =>
      have h : ∀ k, (∅ : Finset ι).powersetCard (k + 1) = ∅ := fun k =>
        powersetCard_eq_empty.2 <| by simp
      simp [sum_range_succ', powersetCard_zero, h]
  | insert a s ha ih =>
    have hx' := fun i hi => hx i <| mem_insert_of_mem hi
    obtain ⟨hxa0, hxa1⟩ := hx a <| mem_insert_self a s
    cases T with
    | zero =>
      obtain ⟨h0, h1⟩ := ih hx' 0
      simp only [powersetCard_zero, sum_singleton, prod_empty, range_zero, sum_empty, sub_zero,
        pow_zero, one_mul, prod_insert ha] at h0 h1 ⊢
      exact ⟨mul_nonneg (sub_nonneg.2 hxa1) h0,
        by simpa using mul_le_mul (by linarith) h1 h0 zero_le_one⟩
    | succ T =>
      obtain ⟨h1, h1'⟩ := ih hx' <| T + 1
      obtain ⟨h0, h0'⟩ := ih hx' T
      have hS : ∑ k ∈ range <| T + 1, (-1 : ℝ) ^ k *
            ∑ I ∈ insert a s |>.powersetCard k, ∏ i ∈ I, x i =
          ∑ k ∈ range <| T + 1, (-1 : ℝ) ^ k * ∑ I ∈ s.powersetCard k, ∏ i ∈ I, x i -
            x a * ∑ k ∈ range T, (-1 : ℝ) ^ k * ∑ I ∈ s.powersetCard k, ∏ i ∈ I, x i := by
        have key : ∑ k ∈ range T, (-1 : ℝ) ^ (k + 1) * (∑ I ∈ s.powersetCard <| k + 1, ∏ i ∈ I, x i +
              x a * ∑ I ∈ s.powersetCard k, ∏ i ∈ I, x i) =
            ∑ k ∈ range T, (-1 : ℝ) ^ (k + 1) * ∑ I ∈ s.powersetCard <| k + 1, ∏ i ∈ I, x i -
              x a * ∑ k ∈ range T, (-1 : ℝ) ^ k * ∑ I ∈ s.powersetCard k, ∏ i ∈ I, x i := by
          rw [mul_sum, ← sum_sub_distrib]
          exact sum_congr rfl fun k _ => by ring
        rw [sum_range_succ', sum_range_succ' fun k => (-1 : ℝ) ^ k * ∑ I ∈ s.powersetCard k,
          ∏ i ∈ I, x i]
        simp only [sum_powersetCard_succ_insert s a ha, key, powersetCard_zero, sum_singleton,
          prod_empty, pow_zero, one_mul]
        ring
      rw [hS, prod_insert ha, sum_powersetCard_succ_insert s a ha]
      generalize ∏ i ∈ s, (1 - x i) = P at *
      generalize ∑ k ∈ range <| T + 1, (-1 : ℝ) ^ k * ∑ I ∈ s.powersetCard k, ∏ i ∈ I, x i = S1
        at *
      generalize ∑ k ∈ range T, (-1 : ℝ) ^ k * ∑ I ∈ s.powersetCard k, ∏ i ∈ I, x i = S0 at *
      have hid : (-1 : ℝ) ^ (T + 1) * ((1 - x a) * P - (S1 - x a * S0)) =
          (-1) ^ (T + 1) * (P - S1) + x a * ((-1) ^ T * (P - S0)) := by
        rw [pow_succ]
        ring
      rw [hid]
      exact ⟨add_nonneg h1 <| mul_nonneg hxa0 h0,
        add_le_add h1' <| mul_le_mul_of_nonneg_left h0' hxa0⟩

/-- **Bonferroni**: for `x_i ∈ [0, 1]`,
`|∏_i (1 - x_i) - ∑_{|I| < T} (-1)^{|I|} ∏_{i ∈ I} x_i| ≤ ∑_{|I| = T} ∏_{i ∈ I} x_i`. -/
theorem abs_prod_one_sub_sub_le :
    |∏ i ∈ s, (1 - x i) -
        ∑ I ∈ s.powerset with #I < T, (-1) ^ #I * ∏ i ∈ I, x i| ≤
      ∑ I ∈ s.powersetCard T, ∏ i ∈ I, x i := by
  have hS : ∑ I ∈ s.powerset with #I < T, (-1 : ℝ) ^ #I * ∏ i ∈ I, x i =
      ∑ k ∈ range T, (-1) ^ k * ∑ I ∈ s.powersetCard k, ∏ i ∈ I, x i := by
    rw [sum_powerset_filter_card_lt s fun I => (-1 : ℝ) ^ #I * ∏ i ∈ I, x i]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun I hI => by rw [mem_powersetCard.1 hI |>.2]
  obtain ⟨h0, h1⟩ := signed_bonferroni s x hx T
  rw [hS]
  exact le_of_eq_of_le (by
        simp) <| le_of_eq_of_le (abs_of_nonneg h0) h1

end

omit [DecidableEq ι] in
/-- The first two terms of the binomial expansion bound `(σ + y)^(n+1)` from below. -/
private lemma pow_succ_add_mul_le_add_pow (σ y : ℝ) (hσ : 0 ≤ σ) (hy : 0 ≤ y) (n : ℕ) :
    σ ^ (n + 1) + (n + 1) * σ ^ n * y ≤ (σ + y) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc _ ≤ (σ + y) * (σ + y) ^ (n + 1) :=
        le_trans (by
          have : 0 ≤ (n + 1) * σ ^ n * y * y := by positivity
          have hexp : (σ + y) * (σ ^ (n + 1) + (n + 1) * σ ^ n * y) =
              σ ^ (n + 1 + 1) + (n + 1 + 1) * σ ^ (n + 1) * y + (n + 1) * σ ^ n * y * y := by
            ring
          push_cast
          linarith) <| mul_le_mul_of_nonneg_left ih <| add_nonneg hσ hy
      _ = _ := pow_succ' _ _ |>.symm

/-- The elementary symmetric polynomial is at most `(∑ x_i)^T / T!` for `x_i ≥ 0`. -/
theorem sum_powersetCard_prod_le (s : Finset ι) (x : ι → ℝ) (hx : ∀ i ∈ s, 0 ≤ x i) (T : ℕ) :
    ∑ I ∈ s.powersetCard T, ∏ i ∈ I, x i ≤ (∑ i ∈ s, x i) ^ T / T.factorial := by
  induction s using Finset.induction_on generalizing T with
  | empty =>
    cases T with
    | zero => simp
    | succ T =>
      simp [powersetCard_eq_empty.2 <| show #(∅ : Finset ι) < T + 1 by simp]
  | insert a s ha ih =>
    have hx' := fun i hi => hx i <| mem_insert_of_mem hi
    have hxa := hx a <| mem_insert_self a s
    have hσ := sum_nonneg hx'
    rw [sum_insert ha, add_comm]
    cases T with
    | zero => simp
    | succ T =>
      rw [sum_powersetCard_succ_insert s a ha]
      have h1 := le_div_iff₀ (by positivity : (0 : ℝ) < (T + 1).factorial) |>.1 <| ih hx' <| T + 1
      have h0 := le_div_iff₀ (by positivity : (0 : ℝ) < T.factorial) |>.1 <| ih hx' T
      have hf : ((T + 1).factorial : ℝ) = (T + 1) * T.factorial := by
        rw [Nat.factorial_succ]
        push_cast
        ring
      have hy : 0 ≤ x a * (T + 1) := by positivity
      generalize ∑ i ∈ s, x i = σ at *
      generalize ∑ I ∈ s.powersetCard <| T + 1, ∏ i ∈ I, x i = e1 at *
      generalize ∑ I ∈ s.powersetCard T, ∏ i ∈ I, x i = e0 at *
      rw [le_div_iff₀ <| by positivity]
      exact le_trans
        (le_of_eq_of_le (by
            rw [hf]
            ring) <| add_le_add h1 <| mul_le_mul_of_nonneg_left h0 hy)
        <| le_of_eq_of_le (by ring) <| pow_succ_add_mul_le_add_pow σ (x a) hσ hxa T

end

/-!
# A weak Kloosterman bound

PD `det:weak-kloosterman`: for every `ε > 0`,
`|K_m(h, k)| ≤ C_ε m^{3/4 + ε} (h, k, m)^{1/4}`, where
`K_m(h, k) = ∑_{y ∈ (ℤ/m)^×} e((h y + k y⁻¹)/m)`. The proof is elementary.

* The fourth moment over all `(h, k)` is `m² T_m`, where `T_m` counts unit quadruples with
  equal sums and equal inverse sums. Clearing denominators gives
  `m ∣ (y₁ + y₂)(z₁ - y₁)(z₁ - y₂)`. The linear map to these three forms has kernel of size
  at most two, and `#{(A, B, C) : m ∣ A B C} ≤ (∑_A (A, m))² ≤ (m τ(m))²`, so
  `T_m ≤ 2 m² τ(m)²`.
* `K_m` is constant on the orbits `(h s, k s⁻¹)`, and the stabilizer of `(h, k)` has at
  most `(h, k, m)` elements. Hence
  `φ(m) |K_m(h, k)|⁴ ≤ (h, k, m) m² T_m`.
* With `m / φ(m) ≤ τ(m)` this gives `|K_m(h, k)|⁴ ≤ 2 (h, k, m) m³ τ(m)³`. Finish with the
  divisor bound `τ(n) ≤ C_ε n^ε`.

The sums are taken over `ZMod m` with the standard additive character, through
`kloostermanZMod`, which agrees with `kloosterman` for `m ≥ 1`.
-/

section
open Finset

/-- The Kloosterman sum `K_m(h, k) = ∑_{y ∈ (ℤ/m)^×} e((h y + k y⁻¹)/m)`, over the
representatives `0 ≤ y < m` coprime to `m`. -/
noncomputable def kloosterman (m h k : ℕ) : ℂ :=
  ∑ y ∈ Finset.range m |>.filter (Nat.Coprime · m),
    Complex.exp (2 * Real.pi * Complex.I *
      (((h * y + k * ((y : ZMod m)⁻¹).val : ℕ) : ℝ) / m))

/-! ### The divisor bound -/

section
variable {ε : ℝ} (hε : 0 < ε)
include hε

/-- Each prime power contributes a bounded factor: `a + 1 ≤ B p^{a ε}` for every prime `p`,
and `a + 1 ≤ p^{a ε}` once `p ≥ 2^{1/ε}`. -/
theorem add_one_le_rpow_pow :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ p a : ℕ, 2 ≤ p →
      (a : ℝ) + 1 ≤ B * ((p : ℝ) ^ ε) ^ a ∧
      ((2 : ℝ) ^ (1 / ε) ≤ p → (a : ℝ) + 1 ≤ ((p : ℝ) ^ ε) ^ a) := by
  set c := Real.log 2 * ε
  have hc : 0 < c := mul_pos (Real.log_pos one_lt_two) hε
  refine ⟨max 1 c⁻¹, le_max_left _ _, fun p a hp => ⟨?_, fun hP => ?_⟩⟩
  · -- `p^ε ≥ 2^ε = e^c`, and `(e^c)^a ≥ 1 + a c`
    have h2 : Real.exp c ≤ (p : ℝ) ^ ε := by
      rw [Real.rpow_def_of_pos <| by positivity]
      exact Real.exp_le_exp.2 <| mul_le_mul_of_nonneg_right
        (Real.log_le_log (by norm_num) <| by exact_mod_cast hp) hε.le
    have h3 : 1 + a * c ≤ ((p : ℝ) ^ ε) ^ a := by
      calc 1 + a * c ≤ Real.exp (a * c) := by linarith [Real.add_one_le_exp (a * c)]
        _ = Real.exp c ^ a := Real.exp_nat_mul c a
        _ ≤ _ := by gcongr
    calc (a : ℝ) + 1 ≤ max 1 c⁻¹ * (1 + a * c) := by
          have h4 : 1 ≤ max 1 c⁻¹ * c := by
            calc (1 : ℝ) = c⁻¹ * c := inv_mul_cancel₀ hc.ne' |>.symm
              _ ≤ _ := by gcongr; exact le_max_right _ _
          nlinarith [le_max_left 1 c⁻¹, (a.cast_nonneg : (0 : ℝ) ≤ a)]
      _ ≤ _ := by gcongr
  · -- `p^ε ≥ 2`, and `2^a ≥ a + 1`
    have h2 : (2 : ℝ) ≤ (p : ℝ) ^ ε := by
      calc (2 : ℝ) = ((2 : ℝ) ^ (1 / ε)) ^ ε := by
            rw [← Real.rpow_mul <| by norm_num, one_div_mul_cancel hε.ne', Real.rpow_one]
        _ ≤ _ := by gcongr
    calc (a : ℝ) + 1 ≤ 2 ^ a := by exact_mod_cast Nat.lt_two_pow_self
      _ ≤ _ := by gcongr

/-- The divisor bound `τ(n) ≤ C_ε n^ε`. -/
theorem card_divisors_le_rpow :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  obtain ⟨B, hB, hBp⟩ := add_one_le_rpow_pow hε
  set P := ⌈(2 : ℝ) ^ (1 / ε)⌉₊
  refine ⟨B ^ P, fun n hn => ?_⟩
  have hn0 : n ≠ 0 := by omega
  -- the factor of `p` in the product is at most `c p = B` or `1`
  set c : ℕ → ℝ := fun p => if p < P then B else 1
  have hfac : ∀ p ∈ n.primeFactors, ((n.factorization p + 1 : ℕ) : ℝ) ≤
      c p * ((p : ℝ) ^ n.factorization p) ^ ε := by
    intro p hp
    have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
    rw [← Real.rpow_pow_comm <| by positivity]
    push_cast
    by_cases hpP : p < P
    · grind
    · simp only [c, hpP, ite_false, one_mul]
      refine (hBp p _ hp2).2 ?_
      exact (Nat.le_ceil _).trans <| by exact_mod_cast not_lt.1 hpP
  -- the product of the `c p` is at most `B ^ P`
  have hc : ∏ p ∈ n.primeFactors, c p ≤ B ^ P := by
    rw [prod_ite, prod_const, prod_const_one, mul_one]
    refine pow_le_pow_right₀ hB <| (card_le_card fun p hp => ?_).trans (card_range P).le
    exact mem_range.2 (mem_filter.1 hp).2
  calc _ = _ := by
        rw [Nat.card_divisors hn0]; push_cast; rfl
    _ ≤ (∏ p ∈ n.primeFactors, c p) * (n : ℝ) ^ ε :=
      le_of_le_of_eq (prod_le_prod₀ (fun _ _ => by positivity) hfac) <| by
        rw [prod_mul_distrib, Real.finsetProd_rpow _ _ fun _ _ => by positivity]
        congr 2
        conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hn0]
        rw [Nat.prod_factorization_eq_prod_primeFactors]
        push_cast; rfl
  gcongr

end

/-- `m ≤ φ(m) τ(m)`: `m / φ(m) = ∏_{p ∣ m} p / (p - 1) ≤ 2^{ω(m)} ≤ τ(m)`. -/
theorem le_totient_mul_card_divisors (n : ℕ) : n ≤ n.totient * n.divisors.card := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact Nat.zero_le _
  have hpos : 0 < ∏ p ∈ n.primeFactors, (p - 1) :=
    prod_pos fun p hp => Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors hp).one_lt
  -- each `p ≤ 2 (p - 1) ≤ (a_p + 1)(p - 1)`
  have hp : ∏ p ∈ n.primeFactors, p ≤ n.divisors.card * ∏ p ∈ n.primeFactors, (p - 1) := by
    rw [Nat.card_divisors hn, ← prod_mul_distrib]
    refine prod_le_prod fun p hp => ?_
    have h2 := Nat.prime_of_mem_primeFactors hp |>.two_le
    have ha : 1 ≤ n.factorization p := Nat.pos_of_ne_zero <| Finsupp.mem_support_iff.1
      <| by assumption
    calc p ≤ 2 * (p - 1) := by omega
      _ ≤ _ := Nat.mul_le_mul_right _ <| by omega
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  rw [← Nat.totient_mul_prod_primeFactors, mul_assoc]
  exact Nat.mul_le_mul_left _ hp

/-! ### Counting solutions mod `m` -/

section Residues
variable {m : ℕ} [NeZero m]

/-- In `ZMod m`, `n C = 0` exactly when `m ∣ n C.val`. -/
theorem natCast_mul_eq_zero_iff (n : ℕ) (C : ZMod m) :
    (n : ZMod m) * C = 0 ↔ m ∣ n * C.val := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val]

/-- At most `m / d` residues mod `m` have a representative divisible by `d ∣ m`. -/
theorem card_filter_dvd_val_le {d : ℕ} (hd : d ∣ m) :
    #{A : ZMod m | d ∣ A.val} ≤ m / d := by
  calc _
      ≤ #(range (m / d) |>.image fun j => ((d * j : ℕ) : ZMod m)) := by
        refine card_le_card fun A hA => ?_
        obtain ⟨j, hj⟩ := mem_filter.1 hA |>.2
        refine mem_image.2 ⟨j, mem_range.2 ?_, by rw [← hj, ZMod.natCast_zmod_val]⟩
        rw [Nat.lt_div_iff_mul_lt' hd, ← hj]
        exact ZMod.val_lt A
    _ ≤ _ := card_image_le.trans (card_range _).le

/-- At most `(n, m)` residues `C` mod `m` satisfy `n C = 0`. -/
theorem card_filter_natCast_mul_eq_zero_le (n : ℕ) :
    #{C : ZMod m | (n : ZMod m) * C = 0} ≤ Nat.gcd n m := by
  have hm := NeZero.ne m
  have hg : 0 < Nat.gcd n m := Nat.gcd_pos_of_pos_right _ <| Nat.pos_of_ne_zero hm
  calc _ ≤ m / (m / Nat.gcd n m) :=
      le_trans (by
        refine card_le_card fun C hC => mem_filter.2 ⟨mem_univ _, ?_⟩
        have h := natCast_mul_eq_zero_iff n C |>.1 (mem_filter.1 hC).2
        -- cancel `(n, m)` and use that `m / (n, m)` is coprime to `n / (n, m)`
        refine Nat.coprime_div_gcd_div_gcd hg |>.symm.dvd_of_dvd_mul_left ?_
        obtain ⟨t, ht⟩ := h
        refine ⟨t, Nat.eq_of_mul_eq_mul_left hg ?_⟩
        rw [← mul_assoc, Nat.mul_div_cancel' <| Nat.gcd_dvd_left n m, ← mul_assoc,
          Nat.mul_div_cancel' <| Nat.gcd_dvd_right n m, ht]) <| card_filter_dvd_val_le <| Nat.div_dvd_of_dvd <| Nat.gcd_dvd_right n m
    _ = _ := Nat.div_div_self (Nat.gcd_dvd_right n m) hm

/-- `∑_{A mod m} (A, m) ≤ m τ(m)`: bound `(A, m)` by the sum of the divisors of `m` dividing
`A`, and count the `A` divisible by each one. -/
theorem sum_gcd_val_le : ∑ A : ZMod m, Nat.gcd A.val m ≤ m * m.divisors.card := by
  calc _
      ≤ ∑ A : ZMod m, ∑ d ∈ m.divisors, if d ∣ A.val then d else 0 := by
        refine sum_le_sum fun A _ => ?_
        have hmem : Nat.gcd A.val m ∈ m.divisors :=
          Nat.mem_divisors.2 ⟨Nat.gcd_dvd_right _ _, NeZero.ne m⟩
        refine le_trans ?_ <| single_le_sum (fun _ _ => Nat.zero_le _) hmem
        rw [ite_eq_left_iff.2 fun h => absurd (Nat.gcd_dvd_left _ _) h]
    _ ≤ ∑ d ∈ m.divisors, d * (m / d) :=
      le_of_eq_of_le (by
        rw [sum_comm]
        refine sum_congr rfl fun d _ => ?_
        rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]) <| sum_le_sum fun d hd =>
          Nat.mul_le_mul_left _ <| card_filter_dvd_val_le <| Nat.dvd_of_mem_divisors hd
    _ = _ := by
        rw [sum_congr rfl fun d hd => Nat.mul_div_cancel' <| Nat.dvd_of_mem_divisors hd, sum_const,
          smul_eq_mul, mul_comm]

/-- `#{(A, B, C) mod m : A B C = 0} ≤ (m τ(m))²`: for fixed `A, B` there are at most
`(A B, m) ≤ (A, m) (B, m)` choices of `C`. -/
theorem card_filter_mul_mul_eq_zero_le :
    #{v : ZMod m × ZMod m × ZMod m | v.1 * v.2.1 * v.2.2 = 0} ≤ (m * m.divisors.card) ^ 2 := by
  calc _
      = ∑ A : ZMod m, ∑ B : ZMod m, #{C : ZMod m | A * B * C = 0} := by
        simp only [card_filter, Fintype.sum_prod_type]
    _ ≤ ∑ A : ZMod m, ∑ B : ZMod m, Nat.gcd A.val m * Nat.gcd B.val m := by
        refine sum_le_sum fun A _ => sum_le_sum fun B _ => ?_
        have h := card_filter_natCast_mul_eq_zero_le (m := m) <| A.val * B.val
        rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at h
        have hm := Nat.pos_of_ne_zero <| NeZero.ne m
        exact h.trans <| Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_right _ hm)
          <| Nat.gcd_pos_of_pos_right _ hm) <| Nat.gcd_mul_left_dvd_mul_gcd m _ _
    _ ≤ (m * m.divisors.card) ^ 2 := le_of_eq_of_le (by rw [sq, sum_mul_sum]) <| Nat.pow_le_pow_left sum_gcd_val_le 2

/-- At most two residues mod `m` satisfy `2 t = 0`. -/
theorem card_filter_two_mul_eq_zero_le : #{t : ZMod m | 2 * t = 0} ≤ 2 := by
  have h := card_filter_natCast_mul_eq_zero_le (m := m) 2
  exact h.trans <| Nat.gcd_le_left _ two_pos

/-- The forms `(y₁ + y₂, z₁ - y₁, z₁ - y₂)` map `(ℤ/m)³` to itself with fibres of size at most
two, so `#{(y₁, y₂, z₁) : (y₁ + y₂)(z₁ - y₁)(z₁ - y₂) = 0} ≤ 2 (m τ(m))²`. -/
theorem card_filter_cubic_le :
    #{x : ZMod m × ZMod m × ZMod m | (x.1 + x.2.1) * (x.2.2 - x.1) * (x.2.2 - x.2.1) = 0} ≤
      2 * (m * m.divisors.card) ^ 2 := by
  set L : ZMod m × ZMod m × ZMod m → ZMod m × ZMod m × ZMod m :=
    fun x => (x.1 + x.2.1, x.2.2 - x.1, x.2.2 - x.2.1)
  refine card_le_mul_card_image_of_maps_to (f := L)
    (t := {v : ZMod m × ZMod m × ZMod m | v.1 * v.2.1 * v.2.2 = 0}) (fun x hx => ?_) 2
    (fun v _ => ?_) |>.trans <| Nat.mul_le_mul_left _ card_filter_mul_mul_eq_zero_le
  · grind
  -- a fibre injects into `{t : 2 t = 0}` through `x ↦ x.1 - x₀.1`
  by_cases hv : ∃ x₀, L x₀ = v
  · obtain ⟨x₀, rfl⟩ := hv
    refine (card_le_card_of_injOn (·.1 - x₀.1) (fun x hx => ?_) ?_).trans
      card_filter_two_mul_eq_zero_le
    · grind
    · intro x hx x' hx' hxx'
      have h := Prod.ext_iff.1 <| mem_filter.1 hx |>.2.trans (mem_filter.1 hx').2.symm
      have h' := Prod.ext_iff.1 h.2
      simp only [L] at h h' hxx'
      have h1 : x.1 = x'.1 := by simpa using hxx'
      ext
      · exact h1
      · linear_combination h.1 - h1
      · linear_combination h'.1 + h1
  · simp_all

/-- At most `(h, k, m)` residues `C` mod `m` satisfy `h C = k C = 0`. -/
theorem card_filter_mul_eq_zero_and_le (h k : ℕ) :
    #{C : ZMod m | (h : ZMod m) * C = 0 ∧ (k : ZMod m) * C = 0} ≤ Nat.gcd (Nat.gcd h k) m := by
  refine le_trans (card_le_card fun C hC => mem_filter.2 ⟨mem_univ _, ?_⟩)
    <| card_filter_natCast_mul_eq_zero_le <| Nat.gcd h k
  obtain ⟨hh, hk⟩ := mem_filter.1 hC |>.2
  rw [natCast_mul_eq_zero_iff] at hh hk ⊢
  rw [← Nat.gcd_mul_right]
  exact Nat.dvd_gcd hh hk

/-! ### The fourth moment -/

variable (m) in
/-- `T_m`: the number of unit quadruples `((y₁, y₂), (z₁, z₂))` mod `m` with
`y₁ + y₂ = z₁ + z₂` and `y₁⁻¹ + y₂⁻¹ = z₁⁻¹ + z₂⁻¹`. -/
noncomputable def quadCount : ℕ :=
  #{q : ((ZMod m)ˣ × (ZMod m)ˣ) × (ZMod m)ˣ × (ZMod m)ˣ |
    (q.1.1 : ZMod m) + q.1.2 = q.2.1 + q.2.2 ∧
      ((q.1.1⁻¹ : (ZMod m)ˣ) : ZMod m) + ↑q.1.2⁻¹ = ↑q.2.1⁻¹ + ↑q.2.2⁻¹}

/-- `T_m ≤ 2 (m τ(m))²`: the quadruple is determined by `(y₁, y₂, z₁)`, and clearing
denominators gives `(y₁ + y₂)(z₁ - y₁)(z₁ - y₂) = 0`. -/
theorem quadCount_le : quadCount m ≤ 2 * (m * m.divisors.card) ^ 2 := by
  refine le_trans (card_le_card_of_injOn
    (fun q => ((q.1.1 : ZMod m), (q.1.2 : ZMod m), (q.2.1 : ZMod m))) (fun q hq => ?_)
    fun q hq q' hq' hqq' => ?_) card_filter_cubic_le
  · obtain ⟨⟨y₁, y₂⟩, z₁, z₂⟩ := q
    obtain ⟨h₁, h₂⟩ := mem_filter.1 hq |>.2
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    have hy₁ := y₁.mul_inv
    have hy₂ := y₂.mul_inv
    have hz₁ := z₁.mul_inv
    have hz₂ := z₂.mul_inv
    grind
  · obtain ⟨⟨y₁, y₂⟩, z₁, z₂⟩ := q
    obtain ⟨⟨y₁', y₂'⟩, z₁', z₂'⟩ := q'
    simp only [Prod.mk.injEq] at hqq'
    obtain ⟨h₁, h₂, h₃⟩ := hqq'
    have h := mem_filter.1 hq |>.2.1
    have h' := mem_filter.1 hq' |>.2.1
    simp only [Prod.mk.injEq, Units.ext_iff]
    grind

variable (m) in
/-- The Kloosterman sum over `ZMod m`: `∑_{u ∈ (ℤ/m)^×} e((a u + b u⁻¹)/m)`. -/
noncomputable def kloostermanZMod (a b : ZMod m) : ℂ :=
  ∑ u : (ZMod m)ˣ, ZMod.stdAddChar (a * (u : ZMod m) + b * ((u⁻¹ : (ZMod m)ˣ) : ZMod m))

/-- The `range`-based Kloosterman sum agrees with the sum over the units of `ZMod m`. -/
theorem kloosterman_eq_kloostermanZMod (h k : ℕ) :
    kloosterman m h k = kloostermanZMod m h k := by
  rw [kloosterman, kloostermanZMod]
  symm
  refine sum_bij' (fun u _ => (u : ZMod m).val)
    (fun y hy => ZMod.unitOfCoprime y (mem_filter.1 hy).2) (fun u _ => ?_) (fun y hy => ?_)
    (fun u _ => ?_) (fun y hy => ?_) fun u _ => ?_
  · exact mem_filter.2 ⟨mem_range.2 <| ZMod.val_lt _, ZMod.val_coe_unit_coprime u⟩
  · exact mem_univ _
  · ext
    simp
  · rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast,
      Nat.mod_eq_of_lt <| mem_range.1 (mem_filter.1 hy).1]
  · have hu : (h : ZMod m) * (u : ZMod m) + k * ((u⁻¹ : (ZMod m)ˣ) : ZMod m) =
        ((h * (u : ZMod m).val + k * (((u : ZMod m).val : ZMod m)⁻¹).val : ℕ) : ZMod m) := by
      push_cast
      simp only [ZMod.natCast_zmod_val, ZMod.inv_coe_unit]
    rw [hu, ZMod.stdAddChar_apply, ZMod.toCircle_natCast]
    push_cast
    ring_nf

/-- The fourth moment `∑_{a, b mod m} |K_m(a, b)|⁴ = m² T_m`, by additive orthogonality. -/
theorem sum_norm_kloostermanZMod_pow_four :
    ∑ a : ZMod m, ∑ b : ZMod m, ‖kloostermanZMod m a b‖ ^ 4 = (m : ℝ) ^ 2 * quadCount m := by
  set Q := ((ZMod m)ˣ × (ZMod m)ˣ) × (ZMod m)ˣ × (ZMod m)ˣ
  -- the sum and inverse-sum differences of a quadruple
  set X : Q → ZMod m := fun q => q.1.1 + q.1.2 - q.2.1 - q.2.2
  set Y : Q → ZMod m := fun q =>
    ((q.1.1⁻¹ : (ZMod m)ˣ) : ZMod m) + ↑q.1.2⁻¹ - ↑q.2.1⁻¹ - ↑q.2.2⁻¹
  -- expand `|K|⁴ = K² conj(K)²` as a sum over quadruples
  have hsq : ∀ f : (ZMod m)ˣ → ℂ, (∑ u, f u) * (∑ u, f u) = ∑ p : (ZMod m)ˣ × (ZMod m)ˣ,
      f p.1 * f p.2 := fun f => by
    rw [Fintype.sum_mul_sum]; exact Fintype.sum_prod_type' _ |>.symm
  have hexp : ∀ a b : ZMod m, ((‖kloostermanZMod m a b‖ ^ 4 : ℝ) : ℂ) =
      ∑ q : Q, ZMod.stdAddChar (a * X q) * ZMod.stdAddChar (b * Y q) := by
    intro a b
    have hconj : starRingEnd ℂ (kloostermanZMod m a b) = ∑ u : (ZMod m)ˣ,
        ZMod.stdAddChar (-(a * (u : ZMod m) + b * ((u⁻¹ : (ZMod m)ˣ) : ZMod m))) := by
      rw [kloostermanZMod, map_sum]
      exact sum_congr rfl fun u _ => AddChar.map_neg_eq_conj _ _ |>.symm
    rw [show ‖kloostermanZMod m a b‖ ^ 4 = (‖kloostermanZMod m a b‖ ^ 2) ^ 2 by ring,
      Complex.ofReal_pow, Complex.ofReal_pow, ← Complex.mul_conj', hconj, mul_pow, sq, sq,
      kloostermanZMod, hsq, hsq, Fintype.sum_mul_sum]
    refine Fintype.sum_prod_type' _ |>.symm.trans <| sum_congr rfl fun q _ => ?_
    simp only [← AddChar.map_add_eq_mul]
    congr 1
    simp only [X, Y]
    ring
  -- sum over `(a, b)` first: each orthogonality sum is `m` or `0`
  apply Complex.ofReal_injective
  calc _
      = ∑ q : Q, (∑ a : ZMod m, ZMod.stdAddChar (a * X q)) *
          ∑ b : ZMod m, ZMod.stdAddChar (b * Y q) := by
        simp only [Complex.ofReal_sum, hexp, Fintype.sum_mul_sum]
        rw [sum_congr rfl fun a _ => sum_comm, sum_comm]
    _ = ∑ q : Q, (if X q = 0 then (m : ℂ) else 0) * (if Y q = 0 then (m : ℂ) else 0) := by
        simp only [AddChar.sum_mulShift _ <| ZMod.isPrimitive_stdAddChar m, ZMod.card, Nat.cast_ite,
          Nat.cast_zero]
    _ = _ := by
        simp only [ite_zero_mul_ite_zero, ← sum_filter, sum_const, nsmul_eq_mul, quadCount,
          X, Y, sub_sub, sub_eq_zero]
        push_cast
        ring

/-! ### The orbit bound -/

/-- `K_m(a s, b s⁻¹) = K_m(a, b)` for a unit `s`: substitute `u ↦ s u`. -/
theorem kloostermanZMod_mul_units (a b : ZMod m) (s : (ZMod m)ˣ) :
    kloostermanZMod m (a * s) (b * ↑s⁻¹) = kloostermanZMod m a b := by
  refine Fintype.sum_equiv (Equiv.mulLeft s) _ _ fun u => ?_
  simp only [Equiv.coe_mulLeft, mul_inv_rev, Units.val_mul]
  congr 1
  ring

/-- **The orbit bound** `φ(m) |K_m(h, k)|⁴ ≤ (h, k, m) ∑_{a, b} |K_m(a, b)|⁴`: the sum is
constant on the orbit `s ↦ (h s, k s⁻¹)`, whose fibres have at most `(h, k, m)` points. -/
theorem totient_mul_norm_pow_four_le (h k : ℕ) :
    (m.totient : ℝ) * ‖kloostermanZMod m h k‖ ^ 4 ≤
      (Nat.gcd (Nat.gcd h k) m : ℝ) *
        ∑ a : ZMod m, ∑ b : ZMod m, ‖kloostermanZMod m a b‖ ^ 4 := by
  set F : ZMod m × ZMod m → ℝ := fun p => ‖kloostermanZMod m p.1 p.2‖ ^ 4
  set f : (ZMod m)ˣ → ZMod m × ZMod m :=
    fun s => ((h : ZMod m) * s, (k : ZMod m) * ((s⁻¹ : (ZMod m)ˣ) : ZMod m))
  -- a fibre of `f` injects into `{C : h C = k C = 0}` through `s ↦ s - s₀`
  have hfib : ∀ p, #{s | f s = p} ≤ Nat.gcd (Nat.gcd h k) m := by
    intro p
    by_cases hp : ∃ s₀, f s₀ = p
    · obtain ⟨s₀, rfl⟩ := hp
      refine le_trans (card_le_card_of_injOn (fun s => (s : ZMod m) - s₀) (fun s hs => ?_)
        fun s _ s' _ hss' => Units.ext <| sub_left_inj.1 hss') <| card_filter_mul_eq_zero_and_le h k
      obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 (mem_filter.1 hs).2
      have hs := s.mul_inv
      have hs₀ := s₀.mul_inv
      refine mem_filter.2 ⟨mem_univ _, ?_, ?_⟩
      · linear_combination e₁
      grind
    · simp_all
  have hF : ∀ p, 0 ≤ F p := fun p => by positivity
  calc _ = _ := by
        simp only [F, f, kloostermanZMod_mul_units, sum_const, card_univ,
          ZMod.card_units_eq_totient, nsmul_eq_mul]
    _ ≤ ∑ p ∈ univ.image f, Nat.gcd (Nat.gcd h k) m • F p :=
      le_of_eq_of_le (sum_comp _ _) <| sum_le_sum fun p _ => nsmul_le_nsmul_left (hF p) <| hfib p
    _ ≤ _ :=
      le_of_le_of_eq (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun p _ _ => nsmul_nonneg (hF p) _) <| by
        rw [← smul_sum, nsmul_eq_mul, Fintype.sum_prod_type]

/-- `|K_m(h, k)|⁴ ≤ 2 (h, k, m) m³ τ(m)³`. -/
theorem norm_kloostermanZMod_pow_four_le (h k : ℕ) :
    ‖kloostermanZMod m h k‖ ^ 4 ≤
      2 * (Nat.gcd (Nat.gcd h k) m : ℝ) * (m : ℝ) ^ 3 * (m.divisors.card : ℝ) ^ 3 := by
  set K := ‖kloostermanZMod m h k‖
  set g := (Nat.gcd (Nat.gcd h k) m : ℝ)
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero <| NeZero.ne m
  have h₁ := totient_mul_norm_pow_four_le (m := m) h k
  rw [sum_norm_kloostermanZMod_pow_four] at h₁
  have h₂ : (quadCount m : ℝ) ≤ 2 * (m * (m.divisors.card : ℝ)) ^ 2 := by
    exact_mod_cast quadCount_le
  have h₃ : (m : ℝ) ≤ m.totient * (m.divisors.card : ℝ) := by
    exact_mod_cast le_totient_mul_card_divisors m
  refine le_of_mul_le_mul_left ?_ hm
  calc _ ≤ m.totient * (m.divisors.card : ℝ) * K ^ 4 := by gcongr
    _ = (m.divisors.card : ℝ) * (m.totient * K ^ 4) := by ring
    _ ≤ (m.divisors.card : ℝ) * (g * ((m : ℝ) ^ 2 * quadCount m)) := by gcongr
    _ ≤ (m.divisors.card : ℝ) *
          (g * ((m : ℝ) ^ 2 * (2 * (m * (m.divisors.card : ℝ)) ^ 2))) := by gcongr
    _ = _ := by ring

end Residues

/-- PD `det:weak-kloosterman`: `|K_m(h, k)| ≤ C_ε m^{3/4 + ε} (h, k, m)^{1/4}`. -/
theorem norm_kloosterman_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ m h k : ℕ, 1 ≤ m →
      ‖kloosterman m h k‖ ≤
        C * (m : ℝ) ^ (3 / 4 + ε) * ((Nat.gcd (Nat.gcd h k) m : ℕ) : ℝ) ^ (1 / 4 : ℝ) := by
  obtain ⟨D, hD⟩ := card_divisors_le_rpow (ε := 4 * ε / 3) <| by positivity
  have hD0 : 0 ≤ D := by linarith [show (1 : ℝ) ≤ D by simpa using hD 1 le_rfl]
  refine ⟨(2 * D ^ 3) ^ (1 / 4 : ℝ), fun m h k hm => ?_⟩
  have : NeZero m := ⟨by omega⟩
  rw [kloosterman_eq_kloostermanZMod]
  set g := ((Nat.gcd (Nat.gcd h k) m : ℕ) : ℝ)
  have hm0 : (0 : ℝ) ≤ m := m.cast_nonneg
  -- the fourth power of the claimed bound is `2 D³ m^{3 + 4 ε} (h, k, m)`
  have hX : ((2 * D ^ 3) ^ (1 / 4 : ℝ) * (m : ℝ) ^ (3 / 4 + ε) * g ^ (1 / 4 : ℝ)) ^ 4 =
      2 * D ^ 3 * (m : ℝ) ^ (3 + 4 * ε) * g := by
    rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast <| by positivity,
      ← Real.rpow_mul_natCast hm0, ← Real.rpow_mul_natCast <| Nat.cast_nonneg _,
      show (1 / 4 : ℝ) * (4 : ℕ) = 1 by norm_num, show (3 / 4 + ε) * (4 : ℕ) = 3 + 4 * ε by
        push_cast; ring, Real.rpow_one, Real.rpow_one]
  -- the divisor bound with exponent `4 ε / 3`
  have hτ : (m.divisors.card : ℝ) ^ 3 ≤ D ^ 3 * (m : ℝ) ^ (4 * ε) := by
    calc (m.divisors.card : ℝ) ^ 3 ≤ (D * (m : ℝ) ^ (4 * ε / 3)) ^ 3 := by
          gcongr; exact hD m hm
      _ = D ^ 3 * (m : ℝ) ^ (4 * ε) := by
          rw [mul_pow, ← Real.rpow_mul_natCast hm0]; norm_num
  refine pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) four_ne_zero |>.1 ?_
  rw [hX]
  calc _ ≤ 2 * g * (m : ℝ) ^ 3 * (D ^ 3 * (m : ℝ) ^ (4 * ε)) :=
      le_trans (norm_kloostermanZMod_pow_four_le h k) <| by gcongr
    _ = _ := by
        rw [Real.rpow_add <| by exact_mod_cast hm, Real.rpow_ofNat]
        ring

end

/-!
# Weighted `ℓ²` bounds for choice operators

The operators of PD §4 all have the same shape. Each input state makes finitely many
choices; each choice has a coefficient, and it leads to one output state. In the row
convention the operator is `(T f)(i) = ∑_c a(i, c) f(out(i, c))`. Its norm is controlled by
the weighted Schur test (PD §4, `mem:schur-weight`). With positive weights `h`, suppose
the absolute row sums against `h` are at most `R h`, and the absolute column sums against
the input measure are at most `C` times the output measure times `h`. Then the norm from
`ℓ²(ν)` to `ℓ²(μ)` is at most `√(R C)`.

Norms are recorded by the predicate `NormLe μ ν T c`, which says `‖T f‖_μ ≤ c ‖f‖_ν` for
every `f`.
-/

open Finset
variable {ι κ γ : Type*} [Fintype ι] [Fintype κ]

section
variable (μ : ι → ℝ)

/-- The weighted square norm `∑_i μ(i) |f(i)|²`. -/
noncomputable def wnormSq (f : ι → ℂ) : ℝ := ∑ i, μ i * ‖f i‖ ^ 2

/-- `‖T f‖_μ ≤ c ‖f‖_ν` for every `f`. -/
def NormLe (ν : κ → ℝ) (T : (κ → ℂ) → ι → ℂ) (c : ℝ) : Prop :=
  ∀ f, wnormSq μ (T f) ≤ c ^ 2 * wnormSq ν f

end

/-- The choice operator `(T f)(i) = ∑_{c ∈ cs} a(i, c) f(out(i, c))`. -/
def choiceOp (cs : Finset γ) (a : ι → γ → ℂ) (out : ι → γ → κ) (f : κ → ℂ) : ι → ℂ :=
  fun i => ∑ c ∈ cs, a i c * f (out i c)

theorem NormLe.comp {ρ : Type*} [Fintype ρ] {μ : ι → ℝ} {ν : κ → ℝ} {σ : ρ → ℝ}
    {S : (κ → ℂ) → ι → ℂ} {T : (ρ → ℂ) → κ → ℂ} {a b : ℝ} (hS : NormLe μ ν S a)
    (hT : NormLe ν σ T b) : NormLe μ σ (S ∘ T) <| a * b := fun f => by
  calc _ ≤ a ^ 2 * (b ^ 2 * wnormSq σ f) := le_trans (hS _) <| by gcongr; exact hT f
    _ = _ := by ring

/-- **The weighted Schur test** for a choice operator. If, for weights `h` and `h' > 0`,
`∑_c |a(i, c)| h'(out(i, c)) ≤ R h(i)` for every input `i`, and
`∑_{i, c : out(i, c) = j} μ(i) |a(i, c)| h(i) ≤ C ν(j) h'(j)` for every output `j`, then the
operator has norm at most `√(R C)` from `ℓ²(ν)` to `ℓ²(μ)`. -/
theorem normLe_choiceOp [DecidableEq κ] {cs : Finset γ} {a : ι → γ → ℂ} {out : ι → γ → κ} {μ : ι → ℝ}
    {ν : κ → ℝ} {h : ι → ℝ} {h' : κ → ℝ} {R C : ℝ} (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hμ : ∀ i, 0 ≤ μ i) (hh' : ∀ j, 0 < h' j)
    (hrow : ∀ i, ∑ c ∈ cs, ‖a i c‖ * h' (out i c) ≤ R * h i)
    (hcol : ∀ j, ∑ i, ∑ c ∈ cs with out i c = j, μ i * ‖a i c‖ * h i ≤ C * (ν j * h' j)) :
    NormLe μ ν (choiceOp cs a out) <| Real.sqrt <| R * C := by
  intro f
  rw [Real.sq_sqrt <| mul_nonneg hR hC]
  -- Cauchy–Schwarz at each input: `|T f(i)|² ≤ R h(i) ∑_c |a| |f(out)|² / h'(out)`
  have hpt : ∀ i, ‖choiceOp cs a out f i‖ ^ 2 ≤
      R * h i * ∑ c ∈ cs, ‖a i c‖ * ‖f <| out i c‖ ^ 2 / h' (out i c) := by
    intro i
    have h1 : ‖choiceOp cs a out f i‖ ≤ ∑ c ∈ cs, ‖a i c‖ * ‖f <| out i c‖ := by
      refine norm_sum_le _ _ |>.trans <| le_of_eq ?_
      exact sum_congr rfl fun c _ => norm_mul _ _
    have h2 : (∑ c ∈ cs, ‖a i c‖ * ‖f <| out i c‖) ^ 2 ≤
        (∑ c ∈ cs, ‖a i c‖ * h' (out i c)) *
          ∑ c ∈ cs, ‖a i c‖ * ‖f <| out i c‖ ^ 2 / h' (out i c) := by
      refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun c _ => ?_) (fun c _ => ?_)
        fun c _ => ?_
      · exact mul_nonneg (norm_nonneg _) (hh' _).le
      · exact div_nonneg (mul_nonneg (norm_nonneg _) <| sq_nonneg _) (hh' _).le
      · rw [show ‖a i c‖ * h' (out i c) * (‖a i c‖ * ‖f <| out i c‖ ^ 2 / h' (out i c)) =
            (‖a i c‖ * ‖f <| out i c‖) ^ 2 by field_simp [hh' (out i c) |>.ne']]
    have h3 : 0 ≤ ∑ c ∈ cs, ‖a i c‖ * ‖f <| out i c‖ ^ 2 / h' (out i c) :=
      sum_nonneg fun c _ => div_nonneg (mul_nonneg (norm_nonneg _) <| sq_nonneg _) (hh' _).le
    exact le_trans (by
          gcongr) <| le_trans h2 <| by
          gcongr; exact hrow i
  -- regroup the choices by their output
  calc _ ≤ R * ∑ i, ∑ c ∈ cs, μ i * ‖a i c‖ * h i * (‖f <| out i c‖ ^ 2 / h' (out i c)) :=
      le_of_le_of_eq (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hpt i) <| hμ i) <| by
        rw [Finset.mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine sum_congr rfl fun c _ => ?_
        ring
    _ = R * ∑ j, ‖f j‖ ^ 2 / h' j *
          ∑ i, ∑ c ∈ cs with out i c = j, μ i * ‖a i c‖ * h i := by
        congr 1
        simp_rw [Finset.mul_sum]
        conv_rhs => rw [sum_comm]
        refine sum_congr rfl fun i _ => ?_
        rw [← sum_fiberwise cs (out i)
          fun c => μ i * ‖a i c‖ * h i * (‖f <| out i c‖ ^ 2 / h' (out i c))]
        refine sum_congr rfl fun j _ => sum_congr rfl fun c hc => ?_
        rw [mem_filter.1 hc |>.2]
        ring
    _ ≤ R * ∑ j, ‖f j‖ ^ 2 / h' j * (C * (ν j * h' j)) := by
        gcongr with j
        · exact div_nonneg (sq_nonneg _) (hh' j).le
        · exact hcol j
    _ = _ := by
        rw [wnormSq, mul_sum, mul_sum]
        grind

end Erdos408.OneSided
