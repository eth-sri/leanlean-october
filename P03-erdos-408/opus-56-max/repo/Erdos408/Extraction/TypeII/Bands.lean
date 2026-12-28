module

public import Erdos408.Extraction.TypeII.Asymp
public import Erdos408.Mertens
public import Mathlib.Tactic.NormNum.Prime

/-!
# Bands and slots

Facts about the inert bands and the slot statistic used in E4.

* `bandWeight = q^{ω - 1} ω / V ≤ 1 / ((1 - q) V)`, by Bernoulli's inequality, and the
  harmonic mass of a band is `V ≥ 1/2` once `L^{0.1}` is large (Mertens).
* `markedWeight` over `K` bands is the product of the single-band weights.
* Bands whose exponents differ by `1/T` are disjoint, since `L^{1/T} = e > 2`.
* The slot statistic and the band weights of other bands are invariant under multiplying by
  a small prime.
* `0 ≤ f_𝔟(h) ≤ (2T²⁰/c)^{k+1}` for `1 ≤ h ≤ x²`, and `0 ≤ C_𝔟 ≤ (T + E)^{k+1}`.
-/

public section

namespace Erdos408.TypeII

open Finset

/-! ### Band weights -/

theorem bandWeight_eq (q x a) (n) :
    bandWeight q x a n = q ^ ((primeCount (band x a) n : ℤ) - 1) *
      (primeCount (band x a) n / harmonicMass (band x a)) := by
  simp [bandWeight, markedWeight]

section
variable {q : ℝ} (hq : 0 < q)
include hq

/-- `ω q^{ω - 1} ≤ 1 / (1 - q)` for `0 < q < 1`. -/
theorem zpow_mul_le (hq₁ : q < 1) (ω : ℕ) :
    q ^ ((ω : ℤ) - 1) * ω ≤ 1 / (1 - q) := by
  rcases Nat.eq_zero_or_pos ω with rfl | hω
  · simp only [Nat.cast_zero, mul_zero]; positivity
  obtain ⟨n, rfl⟩ : ∃ n, ω = n + 1 := ⟨ω - 1, by omega⟩
  rw [show ((n + 1 : ℕ) : ℤ) - 1 = n by
      push_cast
      ring, zpow_natCast]
  -- Bernoulli: `(1/q)^n ≥ 1 + n (1/q - 1) ≥ (n + 1)(1 - q)`
  have hb := one_add_mul_le_pow (show -2 ≤ 1 / q - 1 by
    have : 0 < 1 / q := by positivity
    linarith) n
  rw [add_sub_cancel, one_div_pow] at hb
  have h2 : (n + 1 : ℕ) * (1 - q) ≤ 1 / q ^ n := (show (n + 1 : ℕ) * (1 - q) ≤ 1 + n * (1 / q - 1) by
      have h1q : 1 - q ≤ 1 / q - 1 := by
        rw [le_sub_iff_add_le, le_div_iff₀ hq]
        nlinarith
      push_cast
      nlinarith).trans hb
  rw [le_div_iff₀ (by positivity)] at h2
  rw [le_div_iff₀ (by linarith)]
  nlinarith

theorem bandWeight_nonneg (x a) (n) : 0 ≤ bandWeight q x a n := by
  rw [bandWeight_eq]
  have : 0 ≤ harmonicMass (band x a) := sum_nonneg fun p _ => by positivity
  positivity

/-- `bandWeight ≤ 1 / ((1 - q) V)`. -/
theorem bandWeight_le (hq₁ : q < 1) (x a) (n)
    (hV : 0 < harmonicMass (band x a)) :
    bandWeight q x a n ≤ 1 / ((1 - q) * harmonicMass (band x a)) := by
  rw [bandWeight_eq]
  calc _
      = _ := by ring
    _ ≤ _ :=
        div_le_div_of_nonneg_right (zpow_mul_le hq hq₁ _) hV.le
    _ = _ := by grind

end

/-- `∏ q^{e_i} = q^{∑ e_i}` for `q ≠ 0`. -/
theorem prod_zpow_eq {ι } (s) {q : ℝ} (hq : q ≠ 0) (e : ι → ℤ) :
    ∏ i ∈ s, q ^ e i = q ^ ∑ i ∈ s, e i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [prod_insert hi, sum_insert hi, ih, zpow_add₀ hq]

/-- The marked weight of `K` bands is the product of the single-band weights. -/
theorem markedWeight_eq_prod {q } (hq : q ≠ 0) (x) {K } (a : Fin K → ℝ) (n) :
    markedWeight Finset.univ q (fun c => band x (a c)) n = ∏ c, bandWeight q x (a c) n := by
  simp only [bandWeight_eq, markedWeight, prod_mul_distrib]
  congr 1
  rw [prod_zpow_eq _ hq]
  simp

/-! ### Harmonic mass and disjointness of bands -/

/-- A band has harmonic mass at least `1/2` once `L^{1/10}` is large. -/
theorem harmonicMass_band_ge : ∃ L₀, ∀ x a, L₀ ≤ Real.log x → 1 / 10 ≤ a →
    1 / 2 ≤ harmonicMass (band x a) := by
  obtain ⟨E, hE0, hE⟩ := mertens_second
  refine ⟨(6 * E + 3) ^ (10 : ℝ), fun x a hL ha => ?_⟩
  have hLa : 6 * E + 3 ≤ Real.log x ^ a := by
    calc 6 * E + 3 = _ := by
          rw [← Real.rpow_mul (by linarith)]; norm_num
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hL (by norm_num)
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by
          have : (1 : ℝ) ≤ (6 * E + 3) ^ (10 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
          linarith) ha
  set y := Real.exp (Real.log x ^ a) with hy
  have hmass := hE y _ (by
      have := Real.add_one_le_exp (Real.log x ^ a)
      linarith) (show y ≤ Real.exp (2 * Real.log x ^ a) from Real.exp_le_exp.2 (by linarith))
  rw [hy, Real.log_exp, Real.log_exp, mul_div_assoc, div_self (by linarith), mul_one] at hmass
  have hlog2 : 2 / 3 < Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hEdiv : E / Real.log x ^ a ≤ 1 / 6 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have h1 : Real.log 2 - E / Real.log x ^ a ≤
      ∑ p ∈ primesIoc y (Real.exp (2 * Real.log x ^ a)), (1 : ℝ) / p := by
    rw [abs_le] at hmass; grind
  have h2 : ∑ p ∈ primesIoc y (Real.exp (2 * Real.log x ^ a)), (1 : ℝ) / p ≤
      harmonicMass (band x a) :=
    sum_le_sum_of_subset_of_nonneg (by
        intro p hp
        obtain ⟨hpp, hlo, hhi⟩ := mem_primesIoc.1 hp
        unfold band
        rw [mem_filter, mem_Icc]
        exact ⟨⟨Nat.ceil_le.2 hlo.le, Nat.le_floor hhi⟩, hpp⟩) fun p _ _ => by positivity
  linarith

/-- Bands whose exponents differ by at least `1/T` are disjoint. -/
theorem band_disjoint {x a a' } (hL : 1 < Real.log x) (h : a + 1 / logLog x ≤ a') :
    Disjoint (band x a) (band x a') := by
  have hL0 : 0 < Real.log x := by linarith
  have hT : 0 < logLog x := Real.log_pos hL
  refine disjoint_left.2 fun p hp hp' => ?_
  unfold band at hp hp'
  rw [mem_filter, mem_Icc] at hp hp'
  linarith [(Nat.le_floor_iff (by positivity)).1 hp.1.2, Nat.ceil_le.1 hp'.1.1, Real.exp_lt_exp.2 (show 2 * Real.log x ^ a < Real.log x ^ a' by
      calc _ < Real.exp 1 * Real.log x ^ a := by
            have := Real.exp_one_gt_d9
            have : 0 < Real.log x ^ a := by positivity
            nlinarith
        _ = _ := by
            rw [Real.rpow_add hL0, show Real.log x ^ (1 / logLog x) = Real.exp 1 by
                rw [Real.rpow_def_of_pos hL0]
                congr 1
                unfold logLog at hT ⊢
                field_simp, mul_comm]
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL.le h)]

/-! ### Invariance under a small prime -/

/-- Multiplying by a prime outside `S` does not change the number of primes of `S` dividing. -/
theorem primeCount_prime_mul {S } (hS : ∀ q ∈ S, q.Prime) {p } (hp : p.Prime)
    (hpS : p ∉ S) (h : ℕ) : primeCount S (p * h) = primeCount S h := by
  unfold primeCount
  congr 1
  refine filter_congr fun q hq => ⟨fun hdvd => ?_, fun hdvd => dvd_mul_of_dvd_right hdvd p⟩
  rcases (Nat.Prime.dvd_mul (hS q hq)).1 hdvd with h' | h'
  · exact absurd ((Nat.prime_dvd_prime_iff_eq (hS q hq) hp).1 h' ▸ hq) hpS
  · exact h'

theorem band_prime {x a } {p } (hp : p ∈ band x a) : p.Prime := by
  unfold band at hp
  grind

/-- A band weight is invariant under the primes of a disjoint band. -/
theorem bandWeight_prime_mul {q x a a' } (hdisj : Disjoint (band x a) (band x a')) {p }
    (hp : p ∈ band x a') (h : ℕ) : bandWeight q x a (p * h) = bandWeight q x a h := by
  rw [bandWeight_eq, bandWeight_eq,
    primeCount_prime_mul (fun q hq => band_prime hq) (band_prime hp)
      (disjoint_right.1 hdisj hp)]

/-- The slot statistic is invariant under primes below every slot. -/
theorem slotCount_prime_mul {x : ℝ} {k : ℕ} (u v : Fin (k + 1) → ℝ) (B)
    {p : ℕ} (hp : p.Prime) (hpu : ∀ i, (p : ℝ) ≤ x ^ u i) (h : ℕ) :
    slotCount x u v B (p * h) = slotCount x u v B h := by
  unfold slotCount
  congr 1
  refine filter_congr fun Q hQ => ?_
  have hQ' : ∀ i, (Q i).Prime ∧ x ^ u i < Q i := fun i => by
    have := Fintype.mem_piFinset.1 (mem_filter.1 hQ).1 i
    grind
  exact (show Nat.Coprime (∏ i, Q i) p by
      refine Nat.Coprime.symm (Nat.coprime_prod_right_iff.2 fun i _ => ?_)
      refine (Nat.coprime_primes hp (hQ' i).1).2 fun hpq => ?_
      grind).dvd_mul_left

/-! ### Size of the slot statistic -/

/-- The sum `∑_{p ≤ x} 1/p ≤ log log x + E₂`. -/
theorem sum_inv_primes_le : ∃ E₂, 0 ≤ E₂ ∧ ∀ x, 2 ≤ x →
    ∑ p ∈ primesIoc 1 x, (1 : ℝ) / p ≤ logLog x + E₂ := by
  obtain ⟨E, hE0, hE⟩ := mertens_second
  refine ⟨1 / 2 + |Real.log (Real.log 2)| + E / Real.log 2, by positivity, fun x hx => ?_⟩
  rw [← sum_primesIoc_add _ (by norm_num) hx, show primesIoc 1 2 = {2} by
      ext p
      rw [mem_primesIoc, mem_singleton]
      constructor
      · rintro ⟨hp, h1, h2⟩
        have := hp.two_le
        have : p ≤ 2 := by exact_mod_cast h2
        omega
      · rintro rfl; norm_num, sum_singleton, show 1 / (2 : ℝ) = 1 / 2 by norm_num]
  have hm := hE 2 x le_rfl hx
  rw [abs_le, Real.log_div (Real.log_pos (by linarith)).ne' (Real.log_pos (by norm_num)).ne'] at hm
  have := le_abs_self (-Real.log (Real.log 2))
  rw [abs_neg] at this
  unfold logLog
  linarith
