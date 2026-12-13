module

public import Erdos408.OneSided.Analysis.Divisor
public import Erdos408.TwoSided.Setup

/-!
# Elementary facts for the constant part at high times

Elementary facts used in S19 of `blueprint/two_sided_correlation.md` §6.6.

* The mean value theorem `OneSided.integral_norm_dirichlet_sq_le` holds for any `S ⊆ [1, N]`.
* `∫ |f + g|² ≤ 2 ∫ |f|² + 2 ∫ |g|²`, from Cauchy–Schwarz under the integral (`Setup.lean`).
* The twist `e(hm/k)` depends only on `m mod k`.
* A sum over `(E 0, E I]` is the sum over the consecutive grid intervals `(E i, E (i + 1)]`.
* A smooth `ψ` with `|ψ'| ≤ M` is `M`-Lipschitz; `∫_a^b t^{-2} ≤ 2/c` when `|t| ≥ c`.
-/

@[expose] public section

namespace Erdos408.TwoSided.ConstHigh

section
open Finset

section
variable (N : ℕ) (S : Finset ℕ) (hS : S ⊆ Icc 1 N) (c : ℕ → ℂ)
include hS

/-- A Dirichlet polynomial supported on `S ⊆ [1, N]` as one over `[1, N]`. -/
theorem sum_cpow_eq_sum_Icc_ite
    (t : ℝ) : ∑ n ∈ S, c n * (n : ℂ) ^ ((t : ℂ) * Complex.I) =
      ∑ n ∈ Icc 1 N, (if n ∈ S then c n else 0) * (n : ℂ) ^ ((t : ℂ) * Complex.I) := by
  classical
  simp_rw [ite_mul, zero_mul]
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hS]

/-- The coefficient norm of a Dirichlet polynomial supported on `S ⊆ [1, N]`. -/
theorem sum_norm_ite_sq :
    ∑ n ∈ Icc 1 N, ‖if n ∈ S then c n else 0‖ ^ 2 = ∑ n ∈ S, ‖c n‖ ^ 2 := by
  classical
  simp_rw [show ∀ n, ‖if n ∈ S then c n else 0‖ ^ 2 = if n ∈ S then ‖c n‖ ^ 2 else 0 by
    intro n
    split_ifs <;> simp]
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hS]

/-- PD (2.4) for a Dirichlet polynomial supported on `S ⊆ [1, N]`. -/
theorem integral_norm_sum_cpow_sq_le (a b : ℝ) :
    ∫ t in a..b, ‖∑ n ∈ S, c n * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2 ≤
      (b - a + 8 * N * (1 + Real.log N)) * ∑ n ∈ S, ‖c n‖ ^ 2 := by
  classical
  simp_rw [sum_cpow_eq_sum_Icc_ite N S hS c]
  rw [← sum_norm_ite_sq N S hS c]
  apply OneSided.integral_norm_dirichlet_sq_le

end

/-- `∫_a^b |f + g|² ≤ 2 ∫_a^b |f|² + 2 ∫_a^b |g|²`. -/
theorem integral_norm_add_sq_le {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g)
    {a b : ℝ} (hab : a ≤ b) :
    ∫ t in a..b, ‖f t + g t‖ ^ 2 ≤
      2 * (∫ t in a..b, ‖f t‖ ^ 2) + 2 * ∫ t in a..b, ‖g t‖ ^ 2 := by
  simpa [Fin.sum_univ_two, mul_add] using (integral_norm_sum_sq_le (Finset.univ : Finset (Fin 2)) (fun _ => 1)
    (fun _ _ => norm_one.le) ![f, g] (fun i _ => by fin_cases i <;> simpa) hab)

section
variable (h : ℤ) {k : ℕ} (hk : k ≠ 0)
include hk

/-- The twist `e(hm/k)` depends only on `m mod k`. -/
theorem exp_twist_eq_mod (m : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I * (h * m / k : ℝ)) =
      Complex.exp (2 * Real.pi * Complex.I * (h * (m % k : ℕ) / k : ℝ)) := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  obtain ⟨q, hq⟩ : ∃ q, q = m / k := ⟨_, rfl⟩
  have hsplit : (h * m / k : ℝ) = (h * (m % k : ℕ) / k : ℝ) + ((h * q : ℤ) : ℝ) := by
    rw [show (m : ℝ) = (m % k : ℕ) + k * q by
      rw [hq]
      exact_mod_cast Nat.mod_add_div m k |>.symm]
    push_cast
    field_simp
  rw [hsplit, Complex.ofReal_add, mul_add, Complex.exp_add, Complex.ofReal_intCast]
  rw [show Complex.exp (2 * Real.pi * Complex.I * ((h * q : ℤ) : ℂ)) = 1 by
    rw [mul_comm]
    exact Complex.exp_int_mul_two_pi_mul_I _, mul_one]

/-- The twist `e(hm/k)` at congruent `m ≡ m' (mod k)`. -/
theorem exp_twist_eq_of_modEq {m m' : ℕ} (hm : m ≡ m' [MOD k]) :
    Complex.exp (2 * Real.pi * Complex.I * (h * m / k : ℝ)) =
      Complex.exp (2 * Real.pi * Complex.I * (h * m' / k : ℝ)) := by
  rw [exp_twist_eq_mod h hk m, exp_twist_eq_mod h hk m', hm]

end

/-- A sum over `(E 0, E I]` is the sum over the grid intervals `(E i, E (i + 1)]`. -/
theorem sum_Ioc_eq_sum_range {M : Type*} [AddCommMonoid M] (E : ℕ → ℕ) (hE : Monotone E)
    (f : ℕ → M) (I : ℕ) :
    ∑ m ∈ Ioc (E 0) <| E I, f m = ∑ i ∈ range I, ∑ m ∈ Ioc (E i) <| E <| i + 1, f m := by
  induction I with
  | zero => simp
  | succ I ih =>
      rw [Finset.sum_range_succ, ← ih,
        Finset.sum_Ioc_consecutive f (hE <| Nat.zero_le I) <| hE <| Nat.le_succ I]

/-- A smooth `ψ` with `|ψ'| ≤ M` is `M`-Lipschitz. -/
theorem norm_sub_le_of_iteratedDeriv_one {ψ : ℝ → ℂ}
    (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ) {M : ℝ}
    (hM : ∀ y, ‖iteratedDeriv 1 ψ y‖ ≤ M) (y z : ℝ) : ‖ψ y - ψ z‖ ≤ M * |y - z| := by
  have h := convex_univ.norm_image_sub_le_of_norm_deriv_le (fun w _ => (hψ.differentiable <| by simp) w)
    (fun w _ => by rw [← iteratedDeriv_one]; exact hM w) (Set.mem_univ z) <| Set.mem_univ y
  exact h

/-- `∫_a^b t^{-2} ≤ 2/c` when `|t| ≥ c > 0` on `[a, b]`. -/
theorem integral_inv_sq_le {a b c : ℝ} (hab : a ≤ b) (hc : 0 < c)
    (h : ∀ t ∈ Set.Icc a b, c ≤ |t|) : ∫ t in a..b, (t ^ 2)⁻¹ ≤ 2 / c := by
  have hne : ∀ t ∈ Set.uIcc a b, t ≠ 0 := by
    intro t ht h0
    rw [Set.uIcc_of_le hab] at ht
    have := h t ht
    rw [h0, abs_zero] at this
    linarith
  have hderiv : ∀ t ∈ Set.uIcc a b, HasDerivAt (-·⁻¹) ((t ^ 2)⁻¹) t := by
    intro t ht
    have h1 := hasDerivAt_inv (hne t ht) |>.neg
    rw [neg_neg] at h1
    exact h1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv <| ContinuousOn.intervalIntegrable fun t ht =>
      continuous_pow 2 |>.continuousAt.inv₀ (pow_ne_zero 2 <| hne t ht) |>.continuousWithinAt]
  have ha := h a ⟨le_rfl, hab⟩
  have hb := h b ⟨hab, le_rfl⟩
  have hia : |a⁻¹| ≤ 1 / c := by
    rw [abs_inv, ← one_div]
    exact one_div_le_one_div_of_le hc ha
  have hib : |b⁻¹| ≤ 1 / c := by
    rw [abs_inv, ← one_div]
    exact one_div_le_one_div_of_le hc hb
  grind

end

/-!
# One box of the constant part

The time integral of one box `A(t) (B₀(t) + B₁(t))` of S19
(`blueprint/two_sided_correlation.md` §6.6, E10): `A` is the small-prime polynomial, `B₀` the
model part and `B₁` the model error of the constant residual. On the ordinary times
`|A| ≤ θ` the bound is the hypothesis `hord` (E7); elsewhere `|A| ≤ A_max`, the model error
is bounded in mean square (E10.1), and the model part pointwise,
`|B₀(t)| ≤ Λ (24/|t| + ε)` (E10.2): integrated as `t^{-2}` on the medium range `|t| ≤ X`
(E10.3), and on the high range only over the exceptional unit intervals `𝒥` (E10.4).
-/

open MeasureTheory

/-- **One box of E10.** For `a ≤ b` with `|t| ≥ c > 0` on `[a, b]`, continuous `A, B₀, B₁` with
`|A| ≤ A_max` and `|B₀(t)| ≤ Λ (24/|t| + ε)` on `[a, b]`, if the ordinary part is at most `Ord`,
the times `|t| > X` with `|A(t)| > θ` lie in the unit intervals `[j, j + 1]`, `j ∈ 𝒥`, and
`∫_a^b |B₁|² ≤ M_E`, then
`∫_a^b |A (B₀ + B₁)|² ≤ Ord + 2 A_max² (Λ² (2304/c + 4ε²X) + #𝒥 (Λ (24/X + ε))² + M_E)`. -/
theorem integral_piece_le {a b c θ X Λ ε Amax Ord ME : ℝ} (hab : a ≤ b) (hc : 0 < c)
    (hca : ∀ t ∈ Set.Icc a b, c ≤ |t|) (hX : 0 < X) (hΛ : 0 ≤ Λ)
    {A B₀ B₁ : ℝ → ℂ} (hA : Continuous A) (hB₀ : Continuous B₀) (hB₁ : Continuous B₁)
    (hAmax : ∀ t, ‖A t‖ ≤ Amax) (hB₀pt : ∀ t ∈ Set.Icc a b, ‖B₀ t‖ ≤ Λ * (24 / |t| + ε))
    (hord : ∫ t in {t ∈ Set.Ioc a b | ‖A t‖ ≤ θ}, ‖A t * (B₀ t + B₁ t)‖ ^ 2 ≤ Ord)
    (𝒥 : Finset ℤ)
    (hbad : ∀ t ∈ Set.Ioc a b, θ < ‖A t‖ → X < |t| → ∃ j ∈ 𝒥, (j : ℝ) ≤ t ∧ t ≤ j + 1)
    (hME : ∫ t in a..b, ‖B₁ t‖ ^ 2 ≤ ME) :
    ∫ t in a..b, ‖A t * (B₀ t + B₁ t)‖ ^ 2 ≤
      Ord + 2 * Amax ^ 2 * (Λ ^ 2 * (2304 / c + 4 * ε ^ 2 * X) +
        𝒥.card * (Λ * (24 / X + ε)) ^ 2 + ME) := by
  set f : ℝ → ℝ := fun t => ‖A t * (B₀ t + B₁ t)‖ ^ 2 with hfdef
  set O : Set ℝ := {t | ‖A t‖ ≤ θ} with hOdef
  set Ms : Set ℝ := {t | |t| ≤ X} with hMsdef
  set BH : Set ℝ := {t | θ < ‖A t‖} ∩ {t | X < |t|} with hBHdef
  set G : ℝ := (Λ * (24 / X + ε)) ^ 2 with hGdef
  have hfc : Continuous f := (hA.mul (hB₀.add hB₁)).norm.pow 2
  have hOm : MeasurableSet O := measurableSet_le hA.norm.measurable measurable_const
  have hMm : MeasurableSet Ms := measurableSet_le continuous_abs.measurable measurable_const
  have hBHm : MeasurableSet BH := (measurableSet_lt measurable_const hA.norm.measurable).inter
    <| measurableSet_lt measurable_const continuous_abs.measurable
  have hAm0 : 0 ≤ Amax := (norm_nonneg _).trans <| hAmax 0
  have hne : ∀ t ∈ Set.Icc a b, t ≠ 0 := fun t ht h0 => by
    have := hca t ht
    rw [h0, abs_zero] at this
    linarith
  -- the pointwise bound
  have hpt : ∀ t ∈ Set.Ioc a b, f t ≤ O.indicator f t + 2 * Amax ^ 2 *
      (1152 * Λ ^ 2 * (t ^ 2)⁻¹ + Ms.indicator (fun _ => 2 * Λ ^ 2 * ε ^ 2) t +
        BH.indicator (fun _ => G) t + ‖B₁ t‖ ^ 2) := by
    intro t ht
    have htI : t ∈ Set.Icc a b := Set.Ioc_subset_Icc_self ht
    have ht0 := hne t htI
    have hct := hca t htI
    have hat : 0 < |t| := abs_pos.2 ht0
    have hsq : (t ^ 2)⁻¹ = (|t|⁻¹) ^ 2 := by rw [inv_pow, sq_abs]
    have hi1 : 0 ≤ Ms.indicator (fun _ => 2 * Λ ^ 2 * ε ^ 2) t :=
      Set.indicator_nonneg (fun _ _ => by positivity) t
    have hi2 : 0 ≤ BH.indicator (fun _ => G) t := Set.indicator_nonneg (fun _ _ => by positivity) t
    have hB1 : 0 ≤ ‖B₁ t‖ ^ 2 := by positivity
    have ht2 : 0 ≤ (t ^ 2)⁻¹ := by positivity
    by_cases hO : t ∈ O
    · rw [Set.indicator_of_mem hO]
      have : 0 ≤ 2 * Amax ^ 2 * (1152 * Λ ^ 2 * (t ^ 2)⁻¹ +
          Ms.indicator (fun _ => 2 * Λ ^ 2 * ε ^ 2) t + BH.indicator (fun _ => G) t +
          ‖B₁ t‖ ^ 2) := by positivity
      linarith
    rw [Set.indicator_of_notMem hO, zero_add]
    have hAθ : θ < ‖A t‖ := lt_of_not_ge hO
    -- `|B₀|² ≤ 1152 Λ² t^{-2} + 1_{|t| ≤ X} 2Λ²ε² + 1_{BH} G`
    have hB0 : ‖B₀ t‖ ^ 2 ≤ 1152 * Λ ^ 2 * (t ^ 2)⁻¹ +
        Ms.indicator (fun _ => 2 * Λ ^ 2 * ε ^ 2) t + BH.indicator (fun _ => G) t := by
      have hb := hB₀pt t htI
      by_cases hM : t ∈ Ms
      · rw [Set.indicator_of_mem hM]
        have hsq' : ‖B₀ t‖ ^ 2 ≤ (Λ * (24 / |t| + ε)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hb 2
        have h24 : (Λ * (24 / |t| + ε)) ^ 2 ≤ 1152 * Λ ^ 2 * (t ^ 2)⁻¹ + 2 * Λ ^ 2 * ε ^ 2 := by
          rw [hsq, div_eq_mul_inv]
          nlinarith [sq_nonneg (24 * |t|⁻¹ - ε), sq_nonneg Λ]
        linarith
      · have hXt : X < |t| := lt_of_not_ge hM
        rw [Set.indicator_of_mem <| show t ∈ BH from ⟨hAθ, hXt⟩]
        have h1 : Λ * (24 / |t| + ε) ≤ Λ * (24 / X + ε) := by
          gcongr
        have hsq' : ‖B₀ t‖ ^ 2 ≤ G := pow_le_pow_left₀ (norm_nonneg _) (hb.trans h1) 2
        have : 0 ≤ 1152 * Λ ^ 2 * (t ^ 2)⁻¹ := by positivity
        linarith
    have hA2 : ‖A t‖ ^ 2 ≤ Amax ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hAmax t) 2
    have hadd : ‖B₀ t + B₁ t‖ ^ 2 ≤ 2 * (‖B₀ t‖ ^ 2 + ‖B₁ t‖ ^ 2) := by
      have := norm_add_le (B₀ t) <| B₁ t
      nlinarith [sq_nonneg (‖B₀ t‖ - ‖B₁ t‖), norm_nonneg (B₀ t + B₁ t),
        pow_le_pow_left₀ (norm_nonneg _) this 2]
    calc f t = ‖A t‖ ^ 2 * ‖B₀ t + B₁ t‖ ^ 2 := by rw [hfdef]; simp only; rw [norm_mul, mul_pow]
      _ ≤ Amax ^ 2 * (2 * (‖B₀ t‖ ^ 2 + ‖B₁ t‖ ^ 2)) :=
          mul_le_mul hA2 hadd (by positivity) <| by positivity
      _ ≤ 2 * Amax ^ 2 * (1152 * Λ ^ 2 * (t ^ 2)⁻¹ +
          Ms.indicator (fun _ => 2 * Λ ^ 2 * ε ^ 2) t + BH.indicator (fun _ => G) t +
          ‖B₁ t‖ ^ 2) := by nlinarith [sq_nonneg Amax]
  -- integrability on `(a, b]`
  have hIoc : MeasurableSet <| Set.Ioc a b := measurableSet_Ioc
  have hint : ∀ g : ℝ → ℝ, Continuous g → IntegrableOn g (Set.Ioc a b) :=
    fun g hg => (hg.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have h1 : IntegrableOn (O.indicator f) <| Set.Ioc a b := (hint f hfc).indicator hOm
  have h2 : IntegrableOn (fun t : ℝ => 1152 * Λ ^ 2 * (t ^ 2)⁻¹) <| Set.Ioc a b := by
    refine (ContinuousOn.integrableOn_Icc fun t ht => ?_).mono_set Set.Ioc_subset_Icc_self
    exact (continuousAt_const.mul ((continuous_pow 2).continuousAt.inv₀
      <| pow_ne_zero 2 <| hne t ht)).continuousWithinAt
  have h3 : IntegrableOn (Ms.indicator fun _ => 2 * Λ ^ 2 * ε ^ 2) <| Set.Ioc a b :=
    (hint _ continuous_const).indicator hMm
  have h4 : IntegrableOn (BH.indicator fun _ => G) <| Set.Ioc a b :=
    (hint _ continuous_const).indicator hBHm
  have h5 : IntegrableOn (fun t => ‖B₁ t‖ ^ 2) <| Set.Ioc a b := hint _ <| hB₁.norm.pow 2
  have h23 : IntegrableOn (fun t : ℝ => 1152 * Λ ^ 2 * (t ^ 2)⁻¹ +
      Ms.indicator (fun _ => 2 * Λ ^ 2 * ε ^ 2) t) <| Set.Ioc a b := h2.add h3
  have h234 : IntegrableOn (fun t : ℝ => 1152 * Λ ^ 2 * (t ^ 2)⁻¹ +
      Ms.indicator (fun _ => 2 * Λ ^ 2 * ε ^ 2) t + BH.indicator (fun _ => G) t)
      <| Set.Ioc a b := h23.add h4
  have h2345 : IntegrableOn (fun t : ℝ => 1152 * Λ ^ 2 * (t ^ 2)⁻¹ +
      Ms.indicator (fun _ => 2 * Λ ^ 2 * ε ^ 2) t + BH.indicator (fun _ => G) t +
      ‖B₁ t‖ ^ 2) <| Set.Ioc a b := h234.add h5
  have hg : IntegrableOn (fun t : ℝ => 2 * Amax ^ 2 * (1152 * Λ ^ 2 * (t ^ 2)⁻¹ +
      Ms.indicator (fun _ => 2 * Λ ^ 2 * ε ^ 2) t + BH.indicator (fun _ => G) t +
      ‖B₁ t‖ ^ 2)) <| Set.Ioc a b := h2345.const_mul _
  have hmono : ∫ t in Set.Ioc a b, f t ≤ ∫ t in Set.Ioc a b, (O.indicator f t + 2 * Amax ^ 2 *
      (1152 * Λ ^ 2 * (t ^ 2)⁻¹ + Ms.indicator (fun _ => 2 * Λ ^ 2 * ε ^ 2) t +
        BH.indicator (fun _ => G) t + ‖B₁ t‖ ^ 2)) :=
    setIntegral_mono_on (hint f hfc) (h1.add hg) hIoc hpt
  rw [integral_add h1 hg, integral_const_mul, integral_add h234 h5, integral_add h23 h4,
    integral_add h2 h3, setIntegral_indicator hOm, setIntegral_indicator hMm,
    setIntegral_indicator hBHm, setIntegral_const, setIntegral_const, integral_const_mul]
    at hmono
  rw [intervalIntegral.integral_of_le hab]
  -- the four parts
  have hO' : ∫ t in Set.Ioc a b ∩ O, f t ≤ Ord := hord
  have hinv : ∫ t in Set.Ioc a b, (t ^ 2)⁻¹ ≤ 2 / c := by
    rw [← intervalIntegral.integral_of_le hab]
    exact integral_inv_sq_le hab hc hca
  have hMvol : volume.real (Set.Ioc a b ∩ Ms) ≤ 2 * X := by
    calc volume.real (Set.Ioc a b ∩ Ms) ≤ volume.real (Set.Icc (-X) X) :=
          measureReal_mono (fun t ht => abs_le.1 ht.2)
            <| by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
      _ = 2 * X := by rw [Real.volume_real_Icc_of_le <| by linarith]; ring
  have hBHvol : volume.real (Set.Ioc a b ∩ BH) ≤ 𝒥.card := by
    have hsub : Set.Ioc a b ∩ BH ⊆ ⋃ j ∈ 𝒥, Set.Icc (j : ℝ) (j + 1) := by
      intro t ⟨ht, hθ, hXt⟩
      obtain ⟨j, hj, h1, h2⟩ := hbad t ht hθ hXt
      exact Set.mem_biUnion hj ⟨h1, h2⟩
    have hle : volume (Set.Ioc a b ∩ BH) ≤ 𝒥.card := by
      calc volume (Set.Ioc a b ∩ BH) ≤ volume (⋃ j ∈ 𝒥, Set.Icc (j : ℝ) (j + 1)) :=
            measure_mono hsub
        _ ≤ ∑ j ∈ 𝒥, volume (Set.Icc (j : ℝ) <| j + 1) := measure_biUnion_finset_le _ _
        _ = 𝒥.card := by simp [Real.volume_Icc]
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) <| by simpa using hle
  have hB1' : ∫ t in Set.Ioc a b, ‖B₁ t‖ ^ 2 ≤ ME := by
    rw [← intervalIntegral.integral_of_le hab]
    exact hME
  have hG0 : 0 ≤ G := by positivity
  have hm1 : 0 ≤ 2 * Λ ^ 2 * ε ^ 2 := by positivity
  have hm2 : 0 ≤ 1152 * Λ ^ 2 := by positivity
  have hA2 : 0 ≤ 2 * Amax ^ 2 := by positivity
  simp only [smul_eq_mul] at hmono
  refine hmono.trans ?_
  have key : 1152 * Λ ^ 2 * (∫ t in Set.Ioc a b, (t ^ 2)⁻¹) +
      volume.real (Set.Ioc a b ∩ Ms) * (2 * Λ ^ 2 * ε ^ 2) +
      volume.real (Set.Ioc a b ∩ BH) * G + ∫ t in Set.Ioc a b, ‖B₁ t‖ ^ 2 ≤
      Λ ^ 2 * (2304 / c + 4 * ε ^ 2 * X) + 𝒥.card * G + ME := by
    have e1 : 1152 * Λ ^ 2 * (∫ t in Set.Ioc a b, (t ^ 2)⁻¹) ≤ 1152 * Λ ^ 2 * (2 / c) :=
      mul_le_mul_of_nonneg_left hinv hm2
    have e2 : volume.real (Set.Ioc a b ∩ Ms) * (2 * Λ ^ 2 * ε ^ 2) ≤
        2 * X * (2 * Λ ^ 2 * ε ^ 2) := mul_le_mul_of_nonneg_right hMvol hm1
    have e3 : volume.real (Set.Ioc a b ∩ BH) * G ≤ 𝒥.card * G :=
      mul_le_mul_of_nonneg_right hBHvol hG0
    have e4 : 1152 * Λ ^ 2 * (2 / c) + 2 * X * (2 * Λ ^ 2 * ε ^ 2) =
        Λ ^ 2 * (2304 / c + 4 * ε ^ 2 * X) := by ring
    linarith
  have := mul_le_mul_of_nonneg_left key hA2
  linarith

end Erdos408.TwoSided.ConstHigh
