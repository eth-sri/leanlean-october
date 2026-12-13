module

public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.MeasureTheory.Integral.Prod
public import Erdos408.OneSided.Major.Sparse

/-!
# The energy of an average

`blueprint/one_sided_type_ii.md` §6.3 step 6. After Mellin inversion, the polynomial of one
dyad is bounded by an average `c ∫ w(ξ) h(ξ, τ) dξ` of isolated polynomials `h(ξ, ·)`, with
`w = |g|` the Mellin transform. PD passes to the energy by Minkowski's integral inequality.
Here Cauchy–Schwarz in `ξ` with the weight `w` gives `(∫ w h)² ≤ (∫ w) ∫ w h²`, and Fubini
gives `∫_a^b F² ≤ c² (∫ w)² sup_ξ ∫_a^b h(ξ, ·)²`.
-/

@[expose] public section

namespace Erdos408.OneSided

section
open MeasureTheory

/-- Cauchy–Schwarz with a weight: `(∫ w h)² ≤ (∫ w) ∫ w h²` for `w ≥ 0` integrable and `h`
bounded. The quadratic `s ↦ ∫ w (h - s)²` is nonnegative, so its discriminant is not
positive. -/
theorem sq_integral_mul_le {w h : ℝ → ℝ} (hw : Integrable w) (hw0 : ∀ ξ, 0 ≤ w ξ)
    (hh : AEStronglyMeasurable h) {M : ℝ} (hM : ∀ ξ, |h ξ| ≤ M) :
    (∫ ξ, w ξ * h ξ) ^ 2 ≤ (∫ ξ, w ξ) * ∫ ξ, w ξ * h ξ ^ 2 := by
  have h₁ :=
    hw.mul_bdd hh <| Filter.Eventually.of_forall fun ξ => by rw [Real.norm_eq_abs]; exact hM ξ
  have h₂ : Integrable fun ξ => w ξ * h ξ ^ 2 :=
    hw.mul_bdd (hh.pow 2) <| Filter.Eventually.of_forall fun ξ => by
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hM ξ) 2
  -- `s ↦ ∫ w (h - s)²` is a nonnegative quadratic
  have hq : ∀ s : ℝ, 0 ≤ (∫ ξ, w ξ) * (s * s) + (-2 * ∫ ξ, w ξ * h ξ) * s +
      ∫ ξ, w ξ * h ξ ^ 2 := by
    intro s
    have e : ∀ ξ, w ξ * (h ξ - s) ^ 2 =
        (w ξ * h ξ ^ 2 - (2 * s) * (w ξ * h ξ)) + (s * s) * w ξ := fun ξ => by ring
    have hint : ∫ ξ, w ξ * (h ξ - s) ^ 2 = (∫ ξ, w ξ) * (s * s) +
        (-2 * ∫ ξ, w ξ * h ξ) * s + ∫ ξ, w ξ * h ξ ^ 2 := by
      simp_rw [e]
      rw [integral_add (f := fun ξ => w ξ * h ξ ^ 2 - (2 * s) * (w ξ * h ξ))
          (h₂.sub <| h₁.const_mul _) <| hw.const_mul _,
        integral_sub (f := fun ξ => w ξ * h ξ ^ 2) h₂ <| h₁.const_mul _, integral_const_mul,
        integral_const_mul]
      ring
    rw [← hint]
    exact integral_nonneg fun ξ => mul_nonneg (hw0 ξ) <| sq_nonneg _
  have hd := discrim_le_zero hq
  rw [discrim] at hd
  linarith

/-- The energy of an average: if `0 ≤ F(τ) ≤ c ∫ w(ξ) h(ξ, τ) dξ` with `w ≥ 0` integrable and
`0 ≤ h ≤ M` continuous, and `∫_a^b h(ξ, ·)² ≤ E` for every `ξ`, then
`∫_a^b F² ≤ c² (∫ w)² E`. -/
theorem integral_sq_le_of_le_integral {a b c M E : ℝ} (hab : a ≤ b) {w : ℝ → ℝ}
    (hw : Integrable w) (hw0 : ∀ ξ, 0 ≤ w ξ) {h : ℝ → ℝ → ℝ}
    (hh : Continuous <| Function.uncurry h) (hh0 : ∀ ξ τ, 0 ≤ h ξ τ)
    (hhM : ∀ ξ τ, h ξ τ ≤ M) (hE : ∀ ξ, ∫ τ in a..b, h ξ τ ^ 2 ≤ E) {F : ℝ → ℝ}
    (hF0 : ∀ τ, 0 ≤ F τ) (hF : ∀ τ, F τ ≤ c * ∫ ξ, w ξ * h ξ τ) :
    ∫ τ in a..b, F τ ^ 2 ≤ c ^ 2 * (∫ ξ, w ξ) ^ 2 * E := by
  set μ := volume.restrict <| Set.Ioc a b
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  set W := ∫ ξ, w ξ
  have hW : 0 ≤ W := integral_nonneg hw0
  -- the integrand `w(ξ) h(ξ, τ)²` is integrable on `(a, b] × ℝ`
  set f : ℝ → ℝ → ℝ := fun τ ξ => w ξ * h ξ τ ^ 2
  have hf : Integrable (Function.uncurry f) <| μ.prod volume := by
    refine Integrable.mono' (integrable_const (M ^ 2) |>.mul_prod hw) ?_
      <| Filter.Eventually.of_forall fun p => ?_
    · exact hw.aestronglyMeasurable.comp_snd.mul
        (hh.comp continuous_swap |>.pow 2).aestronglyMeasurable
    · simp only [Function.uncurry, f, Real.norm_eq_abs]
      rw [abs_of_nonneg <| mul_nonneg (hw0 _) <| sq_nonneg _, mul_comm <| M ^ 2]
      gcongr
      · exact hw0 _
      · exact hh0 _ _
      · exact hhM _ _
  -- pointwise Cauchy–Schwarz in `ξ`
  have hCS : ∀ τ, F τ ^ 2 ≤ c ^ 2 * W * ∫ ξ, f τ ξ := by
    intro τ
    have hM : ∀ ξ, |h ξ τ| ≤ M := fun ξ => by
      grind
    have h₁ := sq_integral_mul_le hw hw0
      (hh.comp <| continuous_id.prodMk continuous_const).aestronglyMeasurable hM
    calc _ ≤ (c * ∫ ξ, w ξ * h ξ τ) ^ 2 := pow_le_pow_left₀ (hF0 τ) (hF τ) 2
      _ = c ^ 2 * (∫ ξ, w ξ * h ξ τ) ^ 2 := by ring
      _ ≤ c ^ 2 * (W * ∫ ξ, w ξ * h ξ τ ^ 2) := by gcongr; exact h₁
      _ = _ := by ring
  -- the inner energies are at most `w(ξ) E`
  have hin : ∀ ξ, ∫ τ in Set.Ioc a b, f τ ξ ≤ w ξ * E := by
    intro ξ
    simp only [f]
    rw [integral_const_mul, ← intervalIntegral.integral_of_le hab]
    exact mul_le_mul_of_nonneg_left (hE ξ) <| hw0 ξ
  rw [intervalIntegral.integral_of_le hab]
  calc _ ≤ ∫ τ in Set.Ioc a b, c ^ 2 * W * ∫ ξ, f τ ξ :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun τ => sq_nonneg _)
          (hf.integral_prod_left.const_mul _) <| Filter.Eventually.of_forall hCS
    _ = c ^ 2 * W * ∫ ξ, ∫ τ in Set.Ioc a b, f τ ξ := by
        rw [integral_const_mul, integral_integral_swap hf]
    _ ≤ c ^ 2 * W * ∫ ξ, w ξ * E :=
        mul_le_mul_of_nonneg_left (integral_mono_of_nonneg (Filter.Eventually.of_forall fun ξ =>
          integral_nonneg fun τ => mul_nonneg (hw0 ξ) <| sq_nonneg _) (hw.mul_const E)
          <| Filter.Eventually.of_forall hin) <| by positivity
    _ = _ := by
        rw [integral_mul_const]
        ring

end

/-!
# The mean value of a product of two Dirichlet polynomials

PD `maj:product-mean` (`blueprint/one_sided_type_ii.md` §6.3 step 3). The product of
`∑_{m ∈ I₁} u_m m^{it}` and `∑_{n ∈ I₂} v_n n^{it}`, with `I₁ ⊆ [1, N₁]` and `I₂ ⊆ [1, N₂]`,
is the Dirichlet polynomial of length `N = N₁ N₂` with coefficients
`c_l = ∑_{mn = l} u_m v_n`. If `|u_m| ≤ U` and `|v_n| ≤ V`, then `|c_l| ≤ U V τ(l)`, and PD
Lemma 2.2 gives `∫_a^b |·|² ≤ (b - a + 8N(1 + log N)) U² V² N (1 + log N)³`.
-/

section
open Finset

/-- The coefficient `c_l = ∑_{mn = l} u_m v_n` of a product of Dirichlet polynomials. -/
noncomputable def mulCoeff (I₁ I₂ : Finset ℕ) (u v : ℕ → ℂ) (l : ℕ) : ℂ :=
  ∑ mn ∈ I₁ ×ˢ I₂ with mn.1 * mn.2 = l, u mn.1 * v mn.2

variable {I₁ I₂ : Finset ℕ}

/-- The product of two Dirichlet polynomials supported in `[1, N₁]` and `[1, N₂]` is the
Dirichlet polynomial of length `N₁ N₂` with coefficients `mulCoeff`. -/
theorem sum_mul_sum_eq {N₁ N₂ : ℕ} (hI₁ : ∀ m ∈ I₁, 1 ≤ m ∧ m ≤ N₁)
    (hI₂ : ∀ n ∈ I₂, 1 ≤ n ∧ n ≤ N₂) (u v : ℕ → ℂ) (t : ℝ) :
    (∑ m ∈ I₁, u m * (m : ℂ) ^ ((t : ℂ) * Complex.I)) *
        (∑ n ∈ I₂, v n * (n : ℂ) ^ ((t : ℂ) * Complex.I)) =
      ∑ l ∈ Icc 1 <| N₁ * N₂, mulCoeff I₁ I₂ u v l * (l : ℂ) ^ ((t : ℂ) * Complex.I) := by
  rw [sum_mul_sum, ← sum_product', ← sum_fiberwise_of_maps_to
    (g := fun mn : ℕ × ℕ => mn.1 * mn.2) (t := Icc 1 <| N₁ * N₂) fun mn hmn => ?_]
  · refine sum_congr rfl fun l _ => ?_
    rw [mulCoeff, sum_mul]
    refine sum_congr rfl fun mn hmn => ?_
    rw [mem_filter] at hmn
    -- `m^{it} n^{it} = (mn)^{it}`
    rw [← hmn.2, Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
    ring
  · rw [mem_product] at hmn
    obtain ⟨hm₁, hm₂⟩ := hI₁ _ hmn.1
    obtain ⟨hn₁, hn₂⟩ := hI₂ _ hmn.2
    exact mem_Icc.2 ⟨Nat.one_le_iff_ne_zero.2 <| Nat.mul_ne_zero (by omega) <| by omega,
      Nat.mul_le_mul hm₂ hn₂⟩

section
variable (hI₁ : ∀ m ∈ I₁, 1 ≤ m)
include hI₁

/-- At most `τ(l)` pairs `(m, n)` with `m ≥ 1` have `mn = l ≠ 0`: `m` is a divisor of `l`,
and it determines `n`. -/
theorem card_filter_mul_eq_le {l : ℕ} (hl : l ≠ 0) :
    #{mn ∈ I₁ ×ˢ I₂ | mn.1 * mn.2 = l} ≤ #l.divisors := by
  refine card_le_card_of_injOn Prod.fst (fun mn hmn => ?_) fun mn hmn mn' hmn' h => ?_
  · rw [mem_coe, mem_filter] at hmn
    exact Nat.mem_divisors.2 ⟨⟨mn.2, hmn.2.symm⟩, hl⟩
  · rw [mem_coe, mem_filter, mem_product] at hmn hmn'
    exact Prod.ext h <| Nat.eq_of_mul_eq_mul_left (hI₁ _ hmn.1.1) <| by rw [hmn.2, h, hmn'.2]

/-- `|c_l| ≤ U V τ(l)` for `l ≠ 0`. -/
theorem norm_mulCoeff_le {u v : ℕ → ℂ} {U V : ℝ}
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hu : ∀ m ∈ I₁, ‖u m‖ ≤ U) (hv : ∀ n ∈ I₂, ‖v n‖ ≤ V) {l : ℕ}
    (hl : l ≠ 0) :
    ‖mulCoeff I₁ I₂ u v l‖ ≤ U * V * #l.divisors := by
  unfold mulCoeff
  refine norm_sum_le _ _ |>.trans ?_
  calc _
      ≤ ∑ mn ∈ I₁ ×ˢ I₂ with mn.1 * mn.2 = l, U * V := by
        refine sum_le_sum fun mn hmn => ?_
        rw [mem_filter, mem_product] at hmn
        rw [norm_mul]
        bound
    _ = #{mn ∈ I₁ ×ˢ I₂ | mn.1 * mn.2 = l} * (U * V) := by simp
    _ ≤ #l.divisors * (U * V) := by
        gcongr
        exact card_filter_mul_eq_le hI₁ hl
    _ = _ := by ring

end

/-- PD `maj:product-mean`: for Dirichlet polynomials supported in `[1, N₁]` and `[1, N₂]` with
coefficients at most `U` and `V`, and `N = N₁ N₂`,
`∫_a^b |∑ u_m m^{it}|² |∑ v_n n^{it}|² ≤ (b - a + 8N(1 + log N)) U² V² N (1 + log N)³`. -/
theorem integral_norm_sum_mul_sum_sq_le {N₁ N₂ : ℕ}
    (hI₁ : ∀ m ∈ I₁, 1 ≤ m ∧ m ≤ N₁) (hI₂ : ∀ n ∈ I₂, 1 ≤ n ∧ n ≤ N₂) {u v : ℕ → ℂ} {U V : ℝ}
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hu : ∀ m ∈ I₁, ‖u m‖ ≤ U) (hv : ∀ n ∈ I₂, ‖v n‖ ≤ V) {a b : ℝ}
    (hab : a ≤ b) :
    ∫ t in a..b, ‖(∑ m ∈ I₁, u m * (m : ℂ) ^ ((t : ℂ) * Complex.I)) *
        (∑ n ∈ I₂, v n * (n : ℂ) ^ ((t : ℂ) * Complex.I))‖ ^ 2 ≤
      (b - a + 8 * (N₁ * N₂ : ℕ) * (1 + Real.log (N₁ * N₂ : ℕ))) *
        (U ^ 2 * V ^ 2 * ((N₁ * N₂ : ℕ) * (1 + Real.log (N₁ * N₂ : ℕ)) ^ 3)) := by
  simp_rw [sum_mul_sum_eq hI₁ hI₂ u v]
  refine integral_norm_dirichlet_sq_le _ _ a b |>.trans ?_
  gcongr
  -- `∑ |c_l|² ≤ U² V² ∑ τ(l)²`
  calc _
      ≤ ∑ l ∈ Icc 1 <| N₁ * N₂, (U * V * #l.divisors) ^ 2 := by
        refine sum_le_sum fun l hl => ?_
        exact pow_le_pow_left₀ (norm_nonneg _)
          (norm_mulCoeff_le (fun m hm => hI₁ m hm |>.1) hU hV hu hv <| by rw [mem_Icc] at hl; omega) 2
    _ = U ^ 2 * V ^ 2 * ∑ l ∈ Icc 1 <| N₁ * N₂, ((#l.divisors : ℕ) : ℝ) ^ 2 := by
        rw [mul_sum]
        exact sum_congr rfl fun l _ => by ring
    _ ≤ _ := by
        gcongr
        exact sum_card_divisors_sq_le _

end

/-!
# The isolated energy

`blueprint/one_sided_type_ii.md` §6.3 step 7, PD `maj:isolated-energy`. Let
`P_s(t) = P⁻¹ ∑_{p ∈ PS} χ(p) p^{i(t + ξ)}` be the polynomial of one dyad `[P, 2P)` of
primes, and let `M` be continuous with `|M| ≤ ε` on `[-T, T]`, `T ≤ 2 X L^B`. Then
`∫_{-T}^T |P_s M N_β|² ≤ L^{-2A_s} ∫_{-T}^T |M N_β|² + 4 ε² C₀ L^{2C + 1}`:

* where `|P_s(t)| ≤ L^{-A_s}`, bound `|P_s|² ≤ L^{-2A_s}`;
* elsewhere `t` lies in a unit interval `[m, m + 1]` of the sparse family `𝓘`, and there
  `|P_s M N_β|² ≤ 4 ε² sup_{[m, m + 1]} |N_β|²`. By (G) these suprema sum to at most
  `C₀ L^{2C + 1}` (`sum_norm_sq_le_of_sparse`).

The function `M` is generic. In `Major/Energy.lean` it is `M_α`, with `ε = c₄ L^{-A}` from P4,
and the mean square of `M_α N_β` comes from `maj:product-mean`.
-/

/-! ### Continuity and size of the polynomials -/

open Filter Finset MeasureTheory
variable {K : ℕ}

/-- `t ↦ n^{it}` is continuous for `n ≠ 0`. -/
theorem continuous_natCast_cpow_mul_I {n : ℕ} (hn : n ≠ 0) :
    Continuous fun t : ℝ => (n : ℂ) ^ ((t : ℂ) * Complex.I) := by
  simp_rw [natCast_cpow_mul_I hn]
  fun_prop

/-- `N_β` is continuous. -/
theorem continuous_unmarkedPoly {d : Data K} (hHn : 0 < d.Hn) {k : ℕ}
    (ψ : DirichletCharacter ℂ k) : Continuous <| unmarkedPoly d ψ := by
  unfold unmarkedPoly
  refine continuous_const.mul <| continuous_finsetSum _ fun n hn => ?_
  exact continuous_const.mul <| continuous_natCast_cpow_mul_I (lt_of_lt_of_le (Nat.ceil_pos.2 hHn) (mem_Icc.1 hn).1).ne'

/-- `(ξ, t) ↦ P_s(t)` with shift `ξ` is continuous. -/
theorem continuous_primePoly {P : ℝ} {PS : Finset ℕ} (hPS : ∀ p ∈ PS, p ≠ 0) {k : ℕ}
    (χ : DirichletCharacter ℂ k) :
    Continuous fun z : ℝ × ℝ => primePoly P PS χ z.1 z.2 := by
  unfold primePoly
  refine continuous_const.mul <| continuous_finsetSum _ fun p hp => ?_
  exact continuous_const.mul
    <| continuous_natCast_cpow_mul_I (hPS p hp) |>.comp <| continuous_snd.add continuous_fst

/-- `|P_s(t)| ≤ 2` for a set of primes in `[P, 2P)` with `P ≥ 1`: there are at most `P + 1`
integers in `[P, 2P)`. -/
theorem norm_primePoly_le_two {P : ℝ} (hP : 1 ≤ P) {PS : Finset ℕ}
    (hPS : ∀ p ∈ PS, p.Prime ∧ P ≤ p ∧ (p : ℝ) < 2 * P) {k : ℕ} (χ : DirichletCharacter ℂ k)
    (ξ t : ℝ) : ‖primePoly P PS χ ξ t‖ ≤ 2 := by
  have hP0 : 0 < P := by linarith
  -- `|PS| ≤ P + 1`
  have hcard : (#PS : ℝ) ≤ P + 1 := by
    have h := card_le_card fun p hp => by
      obtain ⟨-, h₁, h₂⟩ := hPS p hp
      exact mem_Ico.2 ⟨Nat.ceil_le.2 h₁, Nat.lt_ceil.2 h₂⟩
    rw [Nat.card_Ico] at h
    have h₁ : (⌈2 * P⌉₊ : ℝ) < 2 * P + 1 := Nat.ceil_lt_add_one <| by linarith
    have h₂ : P ≤ (⌈P⌉₊ : ℝ) := Nat.le_ceil P
    have h₃ : ((⌈2 * P⌉₊ - ⌈P⌉₊ : ℕ) : ℝ) = ⌈2 * P⌉₊ - ⌈P⌉₊ :=
      Nat.cast_sub <| Nat.ceil_mono <| by linarith
    have h₄ : (#PS : ℝ) ≤ ((⌈2 * P⌉₊ - ⌈P⌉₊ : ℕ) : ℝ) := by exact_mod_cast h
    linarith
  unfold primePoly
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hP0.le]
  calc _
      ≤ P⁻¹ * ∑ p ∈ PS, (1 : ℝ) := by
        gcongr
        refine norm_sum_le _ _ |>.trans <| sum_le_sum fun p hp => ?_
        rw [norm_mul, Complex.norm_natCast_cpow_of_pos (hPS p hp).1.pos]
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_self, Real.rpow_zero, mul_one]
        exact DirichletCharacter.norm_le_one χ _
    _ ≤ P⁻¹ * (P + 1) := by
        rw [sum_const, nsmul_eq_mul, mul_one]
        gcongr
    _ ≤ 2 := by
        rw [mul_add, inv_mul_cancel₀ hP0.ne']
        have := inv_le_one_of_one_le₀ hP
        linarith

/-- `∫_{-T}^T 1_{[m, m + 1]} c ≤ c` for `c ≥ 0`. -/
theorem integral_indicator_Icc_le {T c : ℝ} (hT : 0 ≤ T) (hc : 0 ≤ c) (m : ℝ) :
    ∫ τ in (-T)..T, Set.indicator (Set.Icc m <| m + 1) (fun _ => c) τ ≤ c := by
  rw [intervalIntegral.integral_of_le <| by linarith, integral_indicator_const _ measurableSet_Icc,
    measureReal_restrict_apply measurableSet_Icc, smul_eq_mul]
  have h : volume.real (Set.Icc m (m + 1) ∩ Set.Ioc (-T) T) ≤ 1 := le_of_le_of_eq (measureReal_mono Set.inter_subset_left measure_Icc_lt_top.ne) <| by simp
  exact mul_le_of_le_one_left hc h

/-! ### The isolated energy -/

/-- PD `maj:isolated-energy`, for a generic continuous `M` with `|M| ≤ ε` on `[-T, T]`:
`∫_{-T}^T |P_s M N_β|² ≤ L^{-2A_s} E + 4 ε² C₀ L^{2C + 1}` whenever
`∫_{-T}^T |M N_β|² ≤ E`. The constant `C₀` is that of `sum_norm_sq_le_of_sparse`. -/
theorem eventually_integral_isolated_le {C CX alo ahi g B As cG : ℝ} (halo : 1 / 10 < alo)
    (hahi : ahi < 1 / 5) :
    ∃ C₀ : ℝ, ∀ᶠ x : ℝ in atTop, ∀ d : Data K, Admissible C CX alo ahi g x d →
      KernelBound B cG x d →
      ∀ P : ℝ, Real.exp (Real.log x ^ alo) ≤ P → P ≤ Real.exp (2 * Real.log x ^ ahi) →
      ∀ PS : Finset ℕ, (∀ p ∈ PS, p.Prime ∧ P ≤ p ∧ (p : ℝ) < 2 * P) →
      ∀ (k : ℕ) (χ ψ : DirichletCharacter ℂ k) (ξ : ℝ) (M : ℝ → ℂ), Continuous M →
      ∀ T ε E : ℝ, 0 ≤ T → T ≤ 2 * d.X * Real.log x ^ B → (∀ τ, |τ| ≤ T → ‖M τ‖ ≤ ε) →
        ∫ τ in (-T)..T, ‖M τ * unmarkedPoly d ψ τ‖ ^ 2 ≤ E →
        ∫ τ in (-T)..T, (‖primePoly P PS χ ξ τ‖ * ‖M τ * unmarkedPoly d ψ τ‖) ^ 2 ≤
          Real.log x ^ (-(2 * As)) * E + 4 * ε ^ 2 * (C₀ * Real.log x ^ (2 * C + 1)) := by
  obtain ⟨C₀, hC₀⟩ := sum_norm_sq_le_of_sparse (K := K) (C := C) (CX := CX) (g := g) (B := B)
    (As := As) (cG := cG) halo hahi
  refine ⟨C₀, ?_⟩
  filter_upwards [hC₀, eventually_ge_atTop 1] with x hC₀ hx d hd hKB P hP1 hP2 PS hPS k χ ψ ξ M
    hM T ε E hT0 hTZ hMε hE
  set L := Real.log x
  set N := unmarkedPoly d ψ
  set Z := 2 * d.X * L ^ B
  set S := sparseSet x Z As P PS χ ξ
  have hL0 : 0 ≤ L := Real.log_nonneg hx
  have hHn : 0 < d.Hn := Real.rpow_pos_of_pos (by linarith) _ |>.trans_le hd.Hn_ge
  have hN : Continuous N := continuous_unmarkedPoly hHn ψ
  have hP : 1 ≤ P := Real.one_le_exp (Real.rpow_nonneg hL0 _) |>.trans hP1
  have hPS0 : ∀ p ∈ PS, p ≠ 0 := fun p hp => hPS p hp |>.1.ne_zero
  have hPc : Continuous fun τ => primePoly P PS χ ξ τ := by
    have h := continuous_primePoly (P := P) hPS0 χ |>.comp <| Continuous.prodMk_right ξ
    exact h
  -- a maximizer `τ_m` of `|N_β|` on each unit interval `[m, m + 1]`
  have hmax : ∀ m : ℤ, ∃ t : ℝ, (m : ℝ) ≤ t ∧ t ≤ m + 1 ∧
      ∀ s, (m : ℝ) ≤ s → s ≤ m + 1 → ‖N s‖ ≤ ‖N t‖ := by
    intro m
    obtain ⟨t, ht, htmax⟩ := isCompact_Icc.exists_isMaxOn
      (Set.nonempty_Icc.2 (by linarith : (m : ℝ) ≤ m + 1)) hN.norm.continuousOn
    exact ⟨t, ht.1, ht.2, fun s hs₁ hs₂ => htmax ⟨hs₁, hs₂⟩⟩
  choose τm hτm₁ hτm₂ hτmax using hmax
  have hsp := hC₀ d hd hKB P hP1 hP2 PS hPS k χ ψ ξ τm fun m => ⟨hτm₁ m, hτm₂ m⟩
  -- the pointwise bound
  set G : ℝ → ℝ := fun τ => L ^ (-(2 * As)) * ‖M τ * N τ‖ ^ 2 +
    ∑ m ∈ S, Set.indicator (Set.Icc (m : ℝ) <| m + 1) (fun _ => 4 * ε ^ 2 * ‖N <| τm m‖ ^ 2) τ
  have hpt : ∀ τ ∈ Set.Icc (-T) T,
      (‖primePoly P PS χ ξ τ‖ * ‖M τ * N τ‖) ^ 2 ≤ G τ := by
    intro τ hτ
    have hτT : |τ| ≤ T := abs_le.2 hτ
    have hind : 0 ≤ ∑ m ∈ S, Set.indicator (Set.Icc (m : ℝ) <| m + 1)
        (fun _ => 4 * ε ^ 2 * ‖N <| τm m‖ ^ 2) τ :=
      sum_nonneg fun m _ => Set.indicator_nonneg (fun _ _ => by positivity) _
    rcases le_or_gt ‖primePoly P PS χ ξ τ‖ <| L ^ (-As) with hsmall | hlarge
    -- where `P_s` is small
    · have h₁ : (L ^ (-As)) ^ 2 = L ^ (-(2 * As)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hL0]
        norm_num
        ring_nf
      calc (‖primePoly P PS χ ξ τ‖ * ‖M τ * N τ‖) ^ 2
          = ‖primePoly P PS χ ξ τ‖ ^ 2 * ‖M τ * N τ‖ ^ 2 := by ring
        _ ≤ (L ^ (-As)) ^ 2 * ‖M τ * N τ‖ ^ 2 := by gcongr
        _ = L ^ (-(2 * As)) * ‖M τ * N τ‖ ^ 2 := by rw [h₁]
        _ ≤ G τ := le_add_of_nonneg_right hind
    -- where `P_s` is large, `⌊τ⌋` is in the sparse family
    · set m₀ := ⌊τ⌋
      have hm₀ : (m₀ : ℝ) ≤ τ := Int.floor_le τ
      have hm₀' : τ ≤ m₀ + 1 := Int.lt_floor_add_one τ |>.le
      have hTZ' : |τ| ≤ Z := hτT.trans hTZ
      have hmS : m₀ ∈ S := by
        simp only [S, sparseSet, mem_filter, mem_Icc]
        refine ⟨⟨?_, ?_⟩, τ, hm₀, hm₀', hTZ', hlarge⟩
        · have h₁ : -(⌈Z⌉ : ℝ) ≤ τ := by
            linarith [Int.le_ceil Z, (abs_le.1 hTZ').1]
          have h₂ : -⌈Z⌉ ≤ m₀ := Int.le_floor.2 <| by exact_mod_cast h₁
          linarith
        · have h₁ : τ ≤ (⌈Z⌉ : ℝ) := by linarith [Int.le_ceil Z, (abs_le.1 hTZ').2]
          exact Int.floor_le_iff.2 <| by linarith
      have hε : ‖M τ‖ ≤ ε := hMε τ hτT
      have hε0 : 0 ≤ ε := norm_nonneg _ |>.trans hε
      have hNτ : ‖N τ‖ ≤ ‖N <| τm m₀‖ := hτmax m₀ τ hm₀ hm₀'
      have hPs := norm_primePoly_le_two hP hPS χ ξ τ
      calc (‖primePoly P PS χ ξ τ‖ * ‖M τ * N τ‖) ^ 2
          ≤ (2 * (ε * ‖N <| τm m₀‖)) ^ 2 := by
            rw [norm_mul]
            gcongr
        _ = Set.indicator (Set.Icc (m₀ : ℝ) <| m₀ + 1)
              (fun _ => 4 * ε ^ 2 * ‖N <| τm m₀‖ ^ 2) τ := by
            rw [Set.indicator_of_mem <| Set.mem_Icc.2 ⟨hm₀, hm₀'⟩]
            ring
        _ ≤ ∑ m ∈ S, Set.indicator (Set.Icc (m : ℝ) <| m + 1)
              (fun _ => 4 * ε ^ 2 * ‖N <| τm m‖ ^ 2) τ :=
            single_le_sum (f := fun m : ℤ => Set.indicator (Set.Icc (m : ℝ) <| m + 1)
              (fun _ => 4 * ε ^ 2 * ‖N <| τm m‖ ^ 2) τ)
              (fun m _ => Set.indicator_nonneg (fun _ _ => by positivity) _) hmS
        _ ≤ G τ := le_add_of_nonneg_left <| by positivity
  -- integrate
  have hMN : Continuous fun τ => ‖M τ * N τ‖ ^ 2 := by fun_prop
  have hind : ∀ m : ℤ, IntervalIntegrable (Set.indicator (Set.Icc (m : ℝ) <| m + 1)
      fun _ => 4 * ε ^ 2 * ‖N <| τm m‖ ^ 2) volume (-T) T := fun m =>
    ⟨intervalIntegrable_const (c := 4 * ε ^ 2 * ‖N <| τm m‖ ^ 2) |>.1.indicator measurableSet_Icc,
      intervalIntegrable_const (c := 4 * ε ^ 2 * ‖N <| τm m‖ ^ 2) |>.2.indicator measurableSet_Icc⟩
  have hsum : IntervalIntegrable (fun τ => ∑ m ∈ S, Set.indicator (Set.Icc (m : ℝ) <| m + 1)
      (fun _ => 4 * ε ^ 2 * ‖N <| τm m‖ ^ 2) τ) volume (-T) T := by
    convert IntervalIntegrable.sum S fun m _ => hind m using 1
    ext τ
    rw [Finset.sum_apply]
  have hGi : IntervalIntegrable G volume (-T) T :=
    hMN.intervalIntegrable _ _ |>.const_mul _ |>.add hsum
  calc ∫ τ in (-T)..T, (‖primePoly P PS χ ξ τ‖ * ‖M τ * N τ‖) ^ 2
      ≤ ∫ τ in (-T)..T, G τ :=
        intervalIntegral.integral_mono_on (by linarith)
          ((by fun_prop : Continuous fun τ =>
            (‖primePoly P PS χ ξ τ‖ * ‖M τ * N τ‖) ^ 2).intervalIntegrable _ _) hGi hpt
    _ = L ^ (-(2 * As)) * (∫ τ in (-T)..T, ‖M τ * N τ‖ ^ 2) +
          ∑ m ∈ S, ∫ τ in (-T)..T, Set.indicator (Set.Icc (m : ℝ) <| m + 1)
            (fun _ => 4 * ε ^ 2 * ‖N <| τm m‖ ^ 2) τ := by
        simp only [G]
        rw [intervalIntegral.integral_add (hMN.intervalIntegrable _ _ |>.const_mul _) hsum,
          intervalIntegral.integral_const_mul,
          intervalIntegral.integral_finsetSum fun m _ => hind m]
    _ ≤ L ^ (-(2 * As)) * E + ∑ m ∈ S, 4 * ε ^ 2 * ‖N <| τm m‖ ^ 2 := by
        gcongr with m
        exact integral_indicator_Icc_le hT0 (by positivity) _
    _ = L ^ (-(2 * As)) * E + 4 * ε ^ 2 * ∑ m ∈ S, ‖N <| τm m‖ ^ 2 := by rw [mul_sum]
    _ ≤ L ^ (-(2 * As)) * E + 4 * ε ^ 2 * (C₀ * L ^ (2 * C + 1)) := by gcongr

end Erdos408.OneSided
