module

public import Erdos408.Extraction.Allocation.Euler
public import Erdos408.Extraction.Allocation.Decomposition

/-!
# The mean square of the core

E8, the case `r = 2` of the core moment bound of *The normal order of the
number of iterations of Euler's function* (Plasma AI, 2026), §6.3, with a fixed
but unoptimized log power: for large `x` and `2 ≤ j ≤ J_c`,
`∑_{w ≤ κ x} G_j(w + 1)² ≤ x L^{14}`.

* Each core factor is at most `1`: `D_j ≥ ∏_{p ≤ Y} (1 - 1/p) ≥ C₁ / log Y`
  and `log e > γ L`, so `D_j log e ≥ C₁ γ T^{25} ≥ 1`, as `γ T^{25} ≍ T^5 / s`.
* Hence `G_j(v) ≤ d_j(v̄)` if `v̄` is `Y`-rough, and `G_j(v) = 0` otherwise.
* On squarefree `v̄`, `d_j(v̄)² = d_{j²}(v̄)`. Counting `(v, f)` with
  `f₁ ⋯ f_{j²} = v̄` by `(v_P, f)` gives
  `∑_{v ≤ Z} d_{j²}(v̄) ≤ Z ∑_{c P-factored} c⁻¹ (∑_{n Y-rough} n⁻¹)^{j²}`,
  and the Euler products are `≤ L^{12}` and `≤ (2e T^{25})²`, so the last
  factor is `exp(O(s³)) ≤ L`.
* A `Y`-rough `v̄ ≤ Z` has `Ω(v̄) ≤ log Z / log Y ≤ 2 T^{25}`, so on the
  multiples of `p²`, `p > Y`, `d_j(v̄)² ≤ T^{4 T^{25}}`; there are at most
  `x (25 s + 2) / Y` of them, and `Y = exp(L / T^{25})` beats the count.
-/

@[expose] public section

namespace Erdos408

open Finset Filter Real

noncomputable section

/-- `Y`-roughness of `n`: every prime factor exceeds `Y`. -/
def IsYRough (Y : ℝ) (n : ℕ)  :=
  ∀ p ∈ n.primeFactors, Y < p

/-- Roughness is decided classically. -/
instance (Y : ℝ) : DecidablePred (IsYRough Y) := fun _ => Classical.dec _

/-- Divisors of rough numbers are rough. -/
lemma IsYRough.of_dvd {Y } {a b } (hb : IsYRough Y b) (hb0 : b ≠ 0) (hab : a ∣ b) :
    IsYRough Y a := fun p hp => hb p (Nat.primeFactors_mono hab hb0 hp)

/-! ### The core factors are at most one -/

/-- The candidate factor of `D_j` is at least `1`. -/
lemma one_le_prod_candidate (x) {j : ℕ} (hj : 1 ≤ j) :
    1 ≤ ∏ p ∈ candidatePrimes x, (1 - (j : ℝ)⁻¹ / p)⁻¹ := by
  have hj1 : (j : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hj)
  refine one_le_prod₀ fun p hp => ?_
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (prime_of_mem_candidatePrimes hp).two_le
  have h0 : 0 ≤ (j : ℝ)⁻¹ / p := by positivity
  have h1 : (j : ℝ)⁻¹ / p < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  exact one_le_inv₀ (by linarith) |>.2 (by linarith)

/-! ### The core and the divisor function -/

/-- Counting the factorizations of the stripped parts:
`∑_{v ≤ Z, v̄ rough} d_m(v̄) ≤ Z ∑_{c ≤ Z, P-factored} c⁻¹ (∑_{n ≤ Z rough} n⁻¹)^m`. -/
theorem sum_card_finMulAntidiag_le (P) (Y) (m Z) :
    ∑ v ∈ Icc 1 Z, (if IsYRough Y (stripPrimes P v) then
        ((Nat.finMulAntidiag m (stripPrimes P v)).card : ℝ) else 0) ≤
      Z * (∑ c ∈ (Icc 1 Z).filter (· ∈ Nat.factoredNumbers P), (1 : ℝ) / c) *
        (∑ n ∈ (Icc 1 Z).filter (IsYRough Y), (1 : ℝ) / n) ^ m := by
  set C := (Icc 1 Z).filter (· ∈ Nat.factoredNumbers P)
  set A := (Icc 1 Z).filter (IsYRough Y)
  set V := (Icc 1 Z).filter fun v => IsYRough Y (stripPrimes P v)
  set W := (C ×ˢ Fintype.piFinset fun _ : Fin m => A).filter fun t => t.1 * ∏ i, t.2 i ≤ Z
  -- the left side counts the pairs `(v, f)` with `f₁ ⋯ f_m = v̄`
  have h1 : ∑ v ∈ Icc 1 Z, (if IsYRough Y (stripPrimes P v) then
      ((Nat.finMulAntidiag m (stripPrimes P v)).card : ℝ) else 0) =
      ((V.sigma fun v => Nat.finMulAntidiag m (stripPrimes P v)).card : ℝ) := by
    rw [card_sigma, ← sum_filter]
    push_cast
    rfl
  -- they inject into `W` by `(v, f) ↦ (v_P, f)`
  have h4 : ∑ t ∈ W, (Z : ℝ) / (t.1 * ∏ i, (t.2 i : ℝ)) ≤
      ∑ t ∈ C ×ˢ Fintype.piFinset (fun _ : Fin m => A), (Z : ℝ) / (t.1 * ∏ i, (t.2 i : ℝ)) :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun t _ _ => by positivity
  rw [h1]
  calc ((V.sigma fun v => Nat.finMulAntidiag m (stripPrimes P v)).card : ℝ) ≤ W.card := by
        exact_mod_cast by
            refine card_le_card_of_injOn (fun vf => (keepPrimes P vf.1, vf.2)) (fun vf hvf => ?_) ?_
            · obtain ⟨hv, hf⟩ := mem_sigma.1 (mem_coe.1 hvf)
              obtain ⟨hv, hr⟩ := mem_filter.1 hv
              obtain ⟨hv1, hvZ⟩ := mem_Icc.1 hv
              have hv0 : vf.1 ≠ 0 := by omega
              have hkv : keepPrimes P vf.1 ∣ vf.1 := ⟨stripPrimes P vf.1, by
                rw [mul_comm, stripPrimes_mul_keepPrimes P hv0]⟩
              have hsv : stripPrimes P vf.1 ∣ vf.1 := ⟨keepPrimes P vf.1, by
                rw [stripPrimes_mul_keepPrimes P hv0]⟩
              refine mem_coe.2 (mem_filter.2 ⟨mem_product.2 ⟨mem_filter.2 ⟨mem_Icc.2 ⟨Nat.pos_of_ne_zero (keepPrimes_ne_zero P _), (Nat.le_of_dvd (by omega) hkv).trans hvZ⟩, ?_⟩,
                Fintype.mem_piFinset.2 fun i => mem_filter.2 ⟨mem_Icc.2 ⟨?_, ?_⟩, ?_⟩⟩, ?_⟩)
              · exact Nat.mem_factoredNumbers_of_primeFactors_subset (keepPrimes_ne_zero P _)
                  fun p hp => mem_of_mem_primeFactors_keepPrimes hp
              · exact Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_finMulAntidiag hf i)
              · exact (Nat.le_of_dvd (by omega) ((Nat.dvd_of_mem_finMulAntidiag hf i).trans hsv)).trans
                  hvZ
              · exact hr.of_dvd (stripPrimes_ne_zero P vf.1) (Nat.dvd_of_mem_finMulAntidiag hf i)
              · simp only
                rw [Nat.prod_eq_of_mem_finMulAntidiag hf, mul_comm, stripPrimes_mul_keepPrimes P hv0]
                exact hvZ
            · intro a ha b hb hab
              simp only [Prod.mk.injEq] at hab
              obtain ⟨ha1, haf⟩ := mem_sigma.1 (mem_coe.1 ha)
              obtain ⟨hb1, hbf⟩ := mem_sigma.1 (mem_coe.1 hb)
              have ha0 : a.1 ≠ 0 := by grind
              have hb0 : b.1 ≠ 0 := by grind
              have hs : stripPrimes P a.1 = stripPrimes P b.1 := by
                rw [← Nat.prod_eq_of_mem_finMulAntidiag haf, ← Nat.prod_eq_of_mem_finMulAntidiag hbf,
                  hab.2]
              have h1 : a.1 = b.1 := by
                rw [← stripPrimes_mul_keepPrimes P ha0, ← stripPrimes_mul_keepPrimes P hb0, hs, hab.1]
              grind
    _ ≤ _ := (show (W.card : ℝ) ≤ ∑ t ∈ W, (Z : ℝ) / (t.1 * ∏ i, (t.2 i : ℝ)) by
        rw [card_eq_sum_ones, Nat.cast_sum]
        refine sum_le_sum fun t ht => ?_
        obtain ⟨ht, hle⟩ := mem_filter.1 ht
        obtain ⟨hc, hf⟩ := mem_product.1 ht
        have hc1 : (1 : ℝ) ≤ t.1 := by exact_mod_cast (mem_Icc.1 (mem_filter.1 hc).1).1
        have hf1 : ∀ i, (1 : ℝ) ≤ t.2 i := fun i => by
          exact_mod_cast (mem_Icc.1 (mem_filter.1 (Fintype.mem_piFinset.1 hf i)).1).1
        have hpos : 0 < t.1 * ∏ i, (t.2 i : ℝ) :=
          mul_pos (by linarith) (prod_pos fun i _ => by grind)
        rw [Nat.cast_one, le_div_iff₀ hpos, one_mul]
        exact_mod_cast hle).trans (h4.trans (show ∑ t ∈ C ×ˢ Fintype.piFinset (fun _ : Fin m => A), (Z : ℝ) / (t.1 * ∏ i, (t.2 i : ℝ)) = Z * (∑ c ∈ C, (1 : ℝ) / c) * (∑ n ∈ A, (1 : ℝ) / n) ^ m by
            rw [show (∑ n ∈ A, (1 : ℝ) / n) ^ m = ∑ f ∈ Fintype.piFinset (fun _ : Fin m => A), ∏ i, (1 : ℝ) / f i by
                rw [← prod_univ_sum (t := fun _ => A) (f := fun _ n => (1 : ℝ) / n), prod_const, card_univ,
                  Fintype.card_fin], sum_product, mul_assoc, sum_mul, mul_sum]
            refine sum_congr rfl fun c _ => ?_
            rw [mul_sum, mul_sum]
            refine sum_congr rfl fun f _ => ?_
            rw [prod_div_distrib, prod_const_one]
            field_simp).le)

/-! ### The pointwise split -/

/-- Shifting `w ↦ w + 1` into `[1, M + 1]`. -/
lemma sum_Icc_succ_le {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (M) :
    ∑ w ∈ Icc 1 M, f (w + 1) ≤ ∑ v ∈ Icc 1 (M + 1), f v := by
  rw [← sum_image (g := (· + 1)) (fun a _ b _ h => by simpa using h)]
  refine sum_le_sum_of_subset_of_nonneg (fun v hv => ?_) fun v _ _ => hf v
  grind

/-- A rough `n ≤ Z` has `j^{2 Ω(n)} ≤ exp(2 log j · log Z / log Y)`. -/
lemma pow_two_mul_cardFactors_le {Y } (hY : 1 < Y) {j n Z : ℕ} (hj : 1 ≤ j) (hn : n ≠ 0)
    (hnZ : n ≤ Z) (hr : IsYRough Y n) :
    (j : ℝ) ^ (2 * ArithmeticFunction.cardFactors n) ≤
      Real.exp (2 * Real.log j * (Real.log Z / Real.log Y)) := by
  have hΩ : ArithmeticFunction.cardFactors n ≤ Real.log Z / Real.log Y := by
    rw [le_div_iff₀ (Real.log_pos hY)]
    have h1 := show Y ^ ArithmeticFunction.cardFactors n ≤ n by
        rw [ArithmeticFunction.cardFactors_eq_sum_factorization, Finsupp.sum, ← prod_pow_eq_pow_sum]
        conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hn]
        rw [Finsupp.prod, Nat.cast_prod]
        refine prod_le_prod₀ (fun p _ => by positivity) fun p hp => ?_
        rw [Nat.support_factorization] at hp
        push_cast
        exact pow_le_pow_left₀ (by linarith) (hr p hp).le _
    have h3 := Real.log_le_log (by positivity) (show (Y : ℝ) ^ ArithmeticFunction.cardFactors n ≤ Z from h1.trans (by exact_mod_cast hnZ))
    rwa [Real.log_pow] at h3
  rw [← exp_log (pow_pos (by exact_mod_cast hj) _), Real.log_pow]
  refine exp_le_exp.2 ?_
  push_cast
  have hlj : 0 ≤ Real.log j := by positivity
  nlinarith

/-! ### The Euler products -/

/-- The reciprocals of the `Y`-rough numbers up to `Z` sum to at most
`exp(2 (log (log Z / log Y) + E / log Y))`, given Mertens' second theorem with
constant `E`. -/
lemma sum_inv_rough_le {E }
    (hM : ∀ y z, 2 ≤ y → y ≤ z →
      |∑ p ∈ primesIoc y z, (1 : ℝ) / p - Real.log (Real.log z / Real.log y)| ≤ E / Real.log y)
    {Y : ℝ} {Z : ℕ} (hY : 2 ≤ Y) (hYZ : Y ≤ Z) :
    ∑ n ∈ (Icc 1 Z).filter (IsYRough Y), (1 : ℝ) / n ≤
      Real.exp (2 * (Real.log (Real.log Z / Real.log Y) + E / Real.log Y)) := by
  refine (sum_inv_le_prod_of_factored (primesIoc Y Z) _ fun n hn => ?_).trans
    ((prod_inv_one_sub_le_exp _).trans (exp_le_exp.2 ?_))
  · obtain ⟨hn, hr⟩ := mem_filter.1 hn
    obtain ⟨hn1, hnZ⟩ := mem_Icc.1 hn
    refine Nat.mem_factoredNumbers_of_primeFactors_subset (by omega) fun p hp => ?_
    exact mem_primesIoc.2 ⟨Nat.prime_of_mem_primeFactors hp, hr p hp,
      by exact_mod_cast (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)).trans hnZ⟩
  · rw [filter_true_of_mem fun p hp => (mem_primesIoc.1 hp).1]
    have := (abs_le.1 (hM Y Z hY hYZ)).2
    linarith

variable {x κ : ℝ}

/-! ### Assembly -/

/-- The scale facts used for the mean square: `Y ≥ 2`, `Y ≤ Z ≤ x L`, and
`log Z / log Y ≤ 2 T^{25}`, with `Z = ⌊κ x⌋ + 1`. -/
lemma core_scale_facts (hx : 1 < x) (hκ : 1 < κ) (hκL : κ + 1 ≤ Real.log x)
    (hT : 1 ≤ logLog x) (hL25 : logLog x ^ 25 ≤ Real.log x) :
    2 ≤ proxyCutoff x ∧ proxyCutoff x ≤ (⌊κ * x⌋₊ + 1 : ℕ) ∧
      (⌊κ * x⌋₊ + 1 : ℕ) ≤ x * Real.log x ∧
      Real.log (proxyCutoff x) = Real.log x / logLog x ^ 25 ∧
      0 < Real.log (⌊κ * x⌋₊ + 1 : ℕ) / Real.log (proxyCutoff x) ∧
      Real.log (⌊κ * x⌋₊ + 1 : ℕ) / Real.log (proxyCutoff x) ≤ 2 * logLog x ^ 25 := by
  set L := Real.log x
  set T := logLog x
  have hx0 : 0 < x := by linarith
  have hL := Real.log_pos hx
  have hT25 : 0 < T ^ 25 := by positivity
  have hlogY : Real.log (proxyCutoff x) = L / T ^ 25 := by rw [proxyCutoff, log_exp]
  have hlogY1 : 1 ≤ L / T ^ 25 := by rw [le_div_iff₀ hT25]; linarith
  have hY2 : 2 ≤ proxyCutoff x := by
    rw [proxyCutoff]
    have := add_one_le_exp (L / T ^ 25)
    linarith
  have hκx : 0 ≤ κ * x := by positivity
  have hZ1 : κ * x ≤ ((⌊κ * x⌋₊ + 1 : ℕ) : ℝ) := by
    push_cast
    linarith [Nat.lt_floor_add_one (κ * x)]
  have hZ2 : ((⌊κ * x⌋₊ + 1 : ℕ) : ℝ) ≤ x * L := by
    push_cast
    have := Nat.floor_le hκx
    nlinarith
  have hYx : proxyCutoff x ≤ x := by
    have h : L / T ^ 25 ≤ L := div_le_self hL.le (one_le_pow₀ hT)
    calc proxyCutoff x = Real.exp (L / T ^ 25) := rfl
      _ ≤ Real.exp L := exp_le_exp.2 h
      _ = x := exp_log hx0
  have hYZ : proxyCutoff x ≤ ((⌊κ * x⌋₊ + 1 : ℕ) : ℝ) := by nlinarith
  have hZpos : (1 : ℝ) < ((⌊κ * x⌋₊ + 1 : ℕ) : ℝ) := by linarith
  have hlogZ : Real.log ((⌊κ * x⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * L := by
    calc Real.log ((⌊κ * x⌋₊ + 1 : ℕ) : ℝ) ≤ Real.log (x * L) :=
          Real.log_le_log (by linarith) hZ2
      _ = L + Real.log L := Real.log_mul hx0.ne' hL.ne'
      _ ≤ 2 * L := by linarith [Real.log_le_sub_one_of_pos hL]
  refine ⟨hY2, hYZ, hZ2, hlogY, div_pos (Real.log_pos hZpos) (by linarith), ?_⟩
  rw [hlogY, div_div_eq_mul_div, div_le_iff₀ hL]
  nlinarith

/-- The squarefree part of the mean square: at most `x L^{14}`. -/
lemma sum_first_le_at {E } {j : ℕ}
    (hM : ∀ y z, 2 ≤ y → y ≤ z →
      |∑ p ∈ primesIoc y z, (1 : ℝ) / p - Real.log (Real.log z / Real.log y)| ≤ E / Real.log y)
    (hx : 1 < x) (hκ : 1 < κ) (hκL : κ + 1 ≤ Real.log x) (hT : 1 ≤ logLog x)
    (hL25 : logLog x ^ 25 ≤ Real.log x) (hEL : E ≤ Real.log x / logLog x ^ 25)
    (hgroups : GroupFacts x) (hj : 52 * j ^ 2 * (logLogLog x + 1) ≤ logLog x) :
    ∑ w ∈ Icc 1 ⌊κ * x⌋₊, (if IsYRough (proxyCutoff x) (candidateStrip x (w + 1)) then
        ((Nat.finMulAntidiag (j ^ 2) (candidateStrip x (w + 1))).card : ℝ) else 0) ≤
      x * Real.log x ^ (14 : ℝ) := by
  obtain ⟨hY2, hYZ, hZ, hlogY, hrpos, hratio⟩ := core_scale_facts hx hκ hκL hT hL25
  set L := Real.log x
  set T := logLog x
  set s := logLogLog x
  set Y := proxyCutoff x
  set Z := ⌊κ * x⌋₊ + 1
  have hx0 : 0 < x := by linarith
  have hL : 0 < L := Real.log_pos hx
  have hs0 : 0 ≤ s := Real.log_nonneg hT
  have hlY : 0 < Real.log Y := by rw [hlogY]; positivity
  -- the rough reciprocal sum is at most `exp(52 (s + 1))`
  have hSA : ∑ n ∈ (Icc 1 Z).filter (IsYRough Y), (1 : ℝ) / n ≤ Real.exp (52 * (s + 1)) := by
    refine (sum_inv_rough_le hM hY2 hYZ).trans (exp_le_exp.2 ?_)
    have h1 : Real.log (Real.log Z / Real.log Y) ≤ Real.log 2 + 25 * s := by
      calc Real.log (Real.log Z / Real.log Y) ≤ Real.log (2 * T ^ 25) :=
            Real.log_le_log hrpos hratio
        _ = Real.log 2 + 25 * s := by
            rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
            push_cast
            rfl
    have h2 : E / Real.log Y ≤ 1 := by
      rw [div_le_one hlY, hlogY]
      exact hEL
    have := Real.log_two_lt_d9
    nlinarith
  have hSA0 : 0 ≤ ∑ n ∈ (Icc 1 Z).filter (IsYRough Y), (1 : ℝ) / n :=
    sum_nonneg fun _ _ => by positivity
  have hSC := show ∑ c ∈ (Icc 1 Z).filter (· ∈ Nat.factoredNumbers (candidatePrimes x)), (1 : ℝ) / c ≤ Real.exp (12 * logLog x) by
      refine (sum_inv_le_prod_of_factored _ _ fun n hn => (mem_filter.1 hn).2).trans
        ((prod_inv_one_sub_le_exp _).trans (exp_le_exp.2 ?_))
      rw [filter_true_of_mem fun p hp => prime_of_mem_candidatePrimes hp]
      linarith [sum_one_div_candidatePrimes_le (by
          have := Real.log_le_sub_one_of_pos hL
          simp only [T, logLog] at hT
          linarith) hgroups]
  have hSC0 : 0 ≤ ∑ c ∈ (Icc 1 Z).filter (· ∈ Nat.factoredNumbers (candidatePrimes x)),
      (1 : ℝ) / c := by positivity
  have hpow : (∑ n ∈ (Icc 1 Z).filter (IsYRough Y), (1 : ℝ) / n) ^ j ^ 2 ≤ Real.exp T := by
    calc (∑ n ∈ (Icc 1 Z).filter (IsYRough Y), (1 : ℝ) / n) ^ j ^ 2
        ≤ Real.exp (52 * (s + 1)) ^ j ^ 2 := pow_le_pow_left₀ hSA0 hSA _
      _ = Real.exp (52 * (j : ℝ) ^ 2 * (s + 1)) := by
          rw [← exp_nat_mul]
          push_cast
          ring_nf
      _ ≤ Real.exp T := exp_le_exp.2 hj
  have hLT : Real.exp T = L := exp_log hL
  have hlogL : Real.log L = T := rfl
  have hL14 : L ^ (14 : ℝ) = L * Real.exp (12 * T) * Real.exp T := by
    rw [rpow_def_of_pos hL, hlogL, mul_assoc, ← exp_add]
    conv_rhs => rw [← hLT]
    rw [← exp_add]
    ring_nf
  calc ∑ w ∈ Icc 1 ⌊κ * x⌋₊, (if IsYRough Y (candidateStrip x (w + 1)) then
        ((Nat.finMulAntidiag (j ^ 2) (candidateStrip x (w + 1))).card : ℝ) else 0)
      ≤ ∑ v ∈ Icc 1 Z, if IsYRough Y (candidateStrip x v) then
        ((Nat.finMulAntidiag (j ^ 2) (candidateStrip x v)).card : ℝ) else 0 :=
        sum_Icc_succ_le (f := fun v => if IsYRough Y (candidateStrip x v) then
          ((Nat.finMulAntidiag (j ^ 2) (candidateStrip x v)).card : ℝ) else 0)
          (fun n => by split_ifs <;> positivity) _
    _ ≤ Z * (∑ c ∈ (Icc 1 Z).filter (· ∈ Nat.factoredNumbers (candidatePrimes x)),
          (1 : ℝ) / c) * (∑ n ∈ (Icc 1 Z).filter (IsYRough Y), (1 : ℝ) / n) ^ j ^ 2 :=
        sum_card_finMulAntidiag_le (candidatePrimes x) Y (j ^ 2) Z
    _ ≤ x * L * Real.exp (12 * T) * Real.exp T := by
        gcongr
    _ = x * L ^ (14 : ℝ) := by grind
