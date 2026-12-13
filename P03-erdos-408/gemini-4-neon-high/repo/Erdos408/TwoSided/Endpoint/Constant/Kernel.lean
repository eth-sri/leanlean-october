module

public import Erdos408.Analytic.IntegerKernel

/-!
# The model progression bound

E10.2 of `blueprint/two_sided_correlation.md` §6.6, on an arbitrary integer interval
`(lo, hi]` with `R ≤ lo + 1` and `hi ≤ 2R`: for a model `A` supported on
`d ≤ exp(2L^{0.47})` coprime to `k` with `∑ |A_d|/d ≤ L^{C₈}`,
`|R⁻¹ ∑_{n ∈ (lo, hi], n ≡ β} (∑_{d ∣ n} A_d) n^{it}| ≤ L^{C₈} (12/|t| + x^{-1/150})`.
Write the sum as `∑_d A_d d^{it} ∑_{v ≡ β d⁻¹} v^{it}` over `v ∈ (lo/d, hi/d]` and apply
`IntegerKernel.norm_sum_filter_modEq_le` at the scale `H = R/d ≥ x^{0.99} e^{-2L^{0.47}}`,
which has no upper scale bound.
-/

@[expose] public section

namespace Erdos408.TwoSided.ConstHigh

open Filter Finset IntegerKernel

/-- The divisor sum of a model supported in `D`, exchanged with a sum over `n`:
`∑_{n ∈ F} (∑_{d ∣ n} A_d) f(n) = ∑_{d ∈ D} A_d ∑_{n ∈ F, d ∣ n} f(n)`. -/
theorem sum_divisors_mul_eq (A : ℕ → ℂ) (D F : Finset ℕ) (f : ℕ → ℂ)
    (hA : ∀ d, A d ≠ 0 → d ∈ D) (hF : ∀ n ∈ F, n ≠ 0) :
    ∑ n ∈ F, (∑ d ∈ n.divisors, A d) * f n = ∑ d ∈ D, A d * ∑ n ∈ F.filter (d ∣ ·), f n := by
  have h1 : ∀ n ∈ F, (∑ d ∈ n.divisors, A d) = ∑ d ∈ D, if d ∣ n then A d else 0 := by
    intro n hn
    rw [← Finset.sum_filter]
    refine (Finset.sum_subset (fun d hd => ?_) fun d hdn hdD => ?_).symm
    · exact Nat.mem_divisors.2 ⟨(Finset.mem_filter.1 hd).2, hF n hn⟩
    · by_contra hAd
      exact hdD (Finset.mem_filter.2 ⟨hA d hAd, Nat.dvd_of_mem_divisors hdn⟩)
  rw [Finset.sum_congr rfl fun n hn => by rw [h1 n hn]]
  simp_rw [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.mul_sum, Finset.sum_filter]

/-- The multiples of `d` in a progression `(lo, hi]`, `n ≡ β`, are `d v` with
`v ∈ (lo/d, hi/d]`, `v ≡ e β`, for `d e ≡ 1`. -/
theorem filter_dvd_eq_image {d k e β lo hi : ℕ} (hd : 0 < d) (hde : d * e ≡ 1 [MOD k]) :
    ((Finset.Ioc lo hi).filter (· ≡ β [MOD k])).filter (d ∣ ·) =
      ((Finset.Ioc (lo / d) (hi / d)).filter (· ≡ e * β [MOD k])).image (d * ·) := by
  ext n
  simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_image]
  constructor
  · rintro ⟨⟨⟨hlo, hhi⟩, hβ⟩, v, rfl⟩
    refine ⟨v, ⟨⟨?_, ?_⟩, ?_⟩, rfl⟩
    · rw [Nat.div_lt_iff_lt_mul hd, mul_comm]
      exact hlo
    · rw [Nat.le_div_iff_mul_le hd, mul_comm]
      exact hhi
    · have h1 : d * e * v ≡ 1 * v [MOD k] := hde.mul_right v
      have h2 : e * (d * v) ≡ e * β [MOD k] := hβ.mul_left e
      rw [one_mul] at h1
      exact h1.symm.trans (by rw [show d * e * v = e * (d * v) by ring]; exact h2)
  · rintro ⟨v, ⟨⟨hlo, hhi⟩, hv⟩, rfl⟩
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, v, rfl⟩
    · rw [Nat.div_lt_iff_lt_mul hd, mul_comm] at hlo
      exact hlo
    · rw [Nat.le_div_iff_mul_le hd, mul_comm] at hhi
      exact hhi
    · have h1 : d * v ≡ d * (e * β) [MOD k] := hv.mul_left d
      have h2 : d * e * β ≡ 1 * β [MOD k] := hde.mul_right β
      rw [one_mul] at h2
      exact h1.trans (by rw [show d * (e * β) = d * e * β by ring]; exact h2)

/-- An inverse of `d` modulo `k` for `d` coprime to `k`. -/
theorem exists_mul_modEq_one {d k : ℕ} (h : Nat.Coprime d k) : ∃ e, d * e ≡ 1 [MOD k] := by
  rcases Nat.lt_or_ge 1 k with hk | hk
  · obtain ⟨e, -, he⟩ := Nat.exists_mul_mod_eq_one_of_coprime h hk
    exact ⟨e, by rw [Nat.ModEq, he, Nat.mod_eq_of_lt hk]⟩
  · interval_cases k
    · exact ⟨1, by
        rw [Nat.coprime_zero_right] at h
        subst h
        rfl⟩
    · exact ⟨0, Nat.modEq_one⟩

/-- **E10.2 on an interval.** For `C_m, C₈`, eventually: for a model `A` supported on
`d ≤ exp(2L^{0.47})` coprime to `k` with `∑ |A_d|/d ≤ L^{C₈}`, a scale `R ≥ x^{0.99}`, an
integer interval `(lo, hi]` with `R ≤ lo + 1` and `hi ≤ 2R`, a class `β` mod `k ≤ L^{C_m}` and
`1 ≤ |t| ≤ x³`,
`|R⁻¹ ∑_{n ∈ (lo, hi], n ≡ β} (∑_{d ∣ n} A_d) n^{it}| ≤ L^{C₈} (12/|t| + x^{-1/150})`. -/
theorem eventually_norm_modelProgression_Ioc_le (Cm C₈ : ℝ) :
    ∀ᶠ x : ℝ in atTop, ∀ (A : ℕ → ℂ) (R : ℝ) (k β lo hi : ℕ) (t : ℝ),
      (∀ d, A d ≠ 0 →
        1 ≤ d ∧ (d : ℝ) ≤ Real.exp (2 * Real.log x ^ (0.47 : ℝ)) ∧ Nat.Coprime d k) →
      ∑ d ∈ Finset.Icc 1 ⌊Real.exp (2 * Real.log x ^ (0.47 : ℝ))⌋₊, ‖A d‖ / d ≤
        Real.log x ^ C₈ →
      x ^ (99 / 100 : ℝ) ≤ R → R ≤ lo + 1 → (hi : ℝ) ≤ 2 * R → 1 ≤ k →
      (k : ℝ) ≤ Real.log x ^ Cm → 1 ≤ |t| → |t| ≤ x ^ 3 →
      ‖(R : ℂ)⁻¹ * ∑ n ∈ (Finset.Ioc lo hi).filter (· ≡ β [MOD k]),
          (∑ d ∈ n.divisors, A d) * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ≤
        Real.log x ^ C₈ * (12 / |t| + Real.exp (-Real.log x ^ (0.94 : ℝ))) := by
  filter_upwards [eventually_norm_sum_filter_modEq_le Cm, eventually_gt_atTop 1,
    Real.tendsto_log_atTop.eventually (eventually_rpow_le_mul_rpow (a := 0.985) (b := 1)
      (by norm_num) (ε := 1 / 2) (by norm_num)),
    Real.tendsto_log_atTop.eventually (eventually_rpow_le_mul_rpow (a := 0.47) (b := 1)
      (by norm_num) (ε := 1 / 10) (by norm_num)),
    Real.tendsto_log_atTop.eventually (eventually_rpow_le_mul_rpow (a := 0.94) (b := 0.95)
      (by norm_num) (ε := 1 / 2) (by norm_num)),
    Real.tendsto_log_atTop.eventually (eventually_const_le_mul_rpow (Real.log 12) (b := 0.95)
      (by norm_num) (ε := 1 / 2) (by norm_num))]
    with x hbound hx1 h985 h47 h94 h12
  rw [Real.rpow_one] at h985 h47
  have hx0 : 0 < x := by linarith
  intro A R k β lo hi t hA hmass hR hRlo hhi hk hkl ht1 htx
  set E := Real.exp (2 * Real.log x ^ (0.47 : ℝ)) with hEdef
  set D := Finset.Icc 1 ⌊E⌋₊ with hD
  set F := (Finset.Ioc lo hi).filter (· ≡ β [MOD k]) with hF
  set ε := Real.exp (-Real.log x ^ (0.94 : ℝ)) with hε
  have hR0 : 0 < R := lt_of_lt_of_le (by positivity) hR
  have hε0 : 0 ≤ ε := by positivity
  have hAD : ∀ d, A d ≠ 0 → d ∈ D := fun d hd =>
    Finset.mem_Icc.2 ⟨(hA d hd).1, Nat.le_floor (hA d hd).2.1⟩
  have hF0 : ∀ n ∈ F, n ≠ 0 := fun n hn => by
    have := (Finset.mem_Ioc.1 (Finset.mem_filter.1 hn).1).1
    omega
  rw [sum_divisors_mul_eq A D F _ hAD hF0]
  have h12ε : 12 * Real.exp (-Real.log x ^ (0.95 : ℝ)) ≤ ε := by
    rw [show (12 : ℝ) * Real.exp (-Real.log x ^ (0.95 : ℝ)) =
        Real.exp (Real.log 12 + -Real.log x ^ (0.95 : ℝ)) by
      rw [Real.exp_add, Real.exp_log (by norm_num)]]
    exact Real.exp_le_exp.2 (by linarith)
  have hterm : ∀ d ∈ D, ‖A d * ∑ n ∈ F.filter (d ∣ ·), (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ≤
      ‖A d‖ / d * (R * (12 / |t| + ε)) := by
    intro d hdD
    by_cases hAd : A d = 0
    · rw [hAd, zero_mul, norm_zero, zero_div, zero_mul]
    obtain ⟨hd1, hdE, hcop⟩ := hA d hAd
    have hd0 : 0 < d := hd1
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd0
    obtain ⟨e, he⟩ := exists_mul_modEq_one hcop
    rw [hF, filter_dvd_eq_image hd0 he, Finset.sum_image fun v _ w _ h =>
      Nat.eq_of_mul_eq_mul_left hd0 h]
    simp_rw [Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
    rw [← Finset.mul_sum, norm_mul, norm_mul]
    set H := R / d with hH
    have hH0 : 0 < H := by positivity
    have hHscale : Real.exp (Real.log x ^ (0.985 : ℝ)) ≤ H := by
      rw [hH, le_div_iff₀ hd']
      calc Real.exp (Real.log x ^ (0.985 : ℝ)) * d
          ≤ Real.exp (Real.log x ^ (0.985 : ℝ)) * Real.exp (2 * Real.log x ^ (0.47 : ℝ)) := by gcongr
        _ = Real.exp (Real.log x ^ (0.985 : ℝ) + 2 * Real.log x ^ (0.47 : ℝ)) := (Real.exp_add _ _).symm
        _ ≤ Real.exp (99 / 100 * Real.log x) := Real.exp_le_exp.2 (by linarith [Real.log_pos hx1])
        _ = x ^ (99 / 100 : ℝ) := by rw [Real.rpow_def_of_pos hx0]; congr 1; ring
        _ ≤ R := hR
    have hHA : H ≤ ((lo / d : ℕ) : ℝ) + 1 := by
      rw [hH, div_le_iff₀ hd']
      have : lo + 1 ≤ d * (lo / d + 1) := by have := Nat.lt_mul_div_succ lo hd0; omega
      have h' : ((lo : ℝ) + 1) ≤ d * ((lo / d : ℕ) + 1) := by exact_mod_cast this
      linarith
    have hBH : ((hi / d : ℕ) : ℝ) ≤ 2 * H := by
      rw [hH, mul_div_assoc']
      exact (Nat.cast_div_le).trans (div_le_div_of_nonneg_right hhi hd'.le)
    have hb := hbound H (lo / d) (hi / d) k (e * β) t hHscale hHA hBH hk hkl ht1 htx
    rw [inv_mul_le_iff₀ hH0] at hb
    have hdI : ‖(d : ℂ) ^ ((t : ℂ) * Complex.I)‖ ≤ 1 := norm_natCast_cpow_I_mul_le t d
    have h12t : 12 * (1 + |t|)⁻¹ ≤ 12 / |t| := by
      rw [← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
    have hnorm : ‖∑ v ∈ (Finset.Ioc (lo / d) (hi / d)).filter (· ≡ e * β [MOD k]),
        (v : ℂ) ^ ((t : ℂ) * Complex.I)‖ ≤ H * (12 / |t| + ε) :=
      hb.trans (mul_le_mul_of_nonneg_left (by linarith) hH0.le)
    calc ‖A d‖ * (‖(d : ℂ) ^ ((t : ℂ) * Complex.I)‖ *
          ‖∑ v ∈ (Finset.Ioc (lo / d) (hi / d)).filter (· ≡ e * β [MOD k]),
            (v : ℂ) ^ ((t : ℂ) * Complex.I)‖)
        ≤ ‖A d‖ * (1 * (H * (12 / |t| + ε))) := by gcongr
      _ = ‖A d‖ / d * (R * (12 / |t| + ε)) := by rw [hH]; field_simp
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hR0.le]
  have hsum := norm_sum_le_of_le D hterm
  rw [← Finset.sum_mul] at hsum
  calc R⁻¹ * ‖∑ d ∈ D, A d * ∑ n ∈ F.filter (d ∣ ·), (n : ℂ) ^ ((t : ℂ) * Complex.I)‖
      ≤ R⁻¹ * ((∑ d ∈ D, ‖A d‖ / d) * (R * (12 / |t| + ε))) := by gcongr
    _ = (∑ d ∈ D, ‖A d‖ / d) * (12 / |t| + ε) := by field_simp
    _ ≤ Real.log x ^ C₈ * (12 / |t| + ε) := by gcongr

end Erdos408.TwoSided.ConstHigh
