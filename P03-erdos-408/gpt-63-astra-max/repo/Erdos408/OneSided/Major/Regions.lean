module

public import Mathlib.MeasureTheory.Group.Prod
public import Erdos408.OneSided.Cauchy
public import Erdos408.OneSided.Major.Mellin.Plane

/-!
# The two regions of one arc term

`blueprint/one_sided_type_ii.md` §6.4, "One arc term". After the Mellin separation, one arc
term is at most a multiple of `∫∫ k₁(τ) k₂(τ + σ) g(τ) g(-σ) dτ dσ`, where
`k₁(τ) = (1 + |τ|/X)^{-2}` and `k₂(u) = (1 + |u|)^{-2}` come from the kernel bound and `g` is
the size of the separated polynomial. Here `g²` has mean value at most `M (1 + |I|/X)` on
every interval `I`, and energy at most `E` on `[-T, T]`.

* `integral_compl_Icc_mul_le`: the `τ`-tail `∫_{|τ| > T} k₁ f ≤ 8 M X / T` for `T ≥ X`, by
  the dyadic intervals `[2^j T, 2^{j+1} T)`, on each of which `k₁ ≤ (X / 2^j T)²`.
* `integral_kernel_mul_le`: substitute `s = τ + σ` and integrate in `s` last, against
  `∫ k₂ ≤ π`. For fixed `s`, split `τ` at `±T`. On `[-T, T]` use `k₁ ≤ 1` and
  `2 g g' ≤ ε g² + ε⁻¹ g'²`, then the energy and the mean value on an interval of length
  `2T`. On `|τ| > T` use `2 g g' ≤ g² + g'²` and the `τ`-tail twice.

Only `τ` is split. The bound on `[-T, T]` is uniform in `s`, so no separate `s`-tail is
needed.
-/

@[expose] public section

namespace Erdos408.OneSided

section
open MeasureTheory Real

/-- `(1 + |τ|/X)^{-2}` is integrable for `X > 0`. -/
private theorem integrable_inv_one_add_abs_div_sq {X : ℝ} (hX : 0 < X) :
    Integrable fun τ : ℝ => ((1 + |τ| / X) ^ 2)⁻¹ := by
  refine (integrable_inv_one_add_sq.comp_div hX.ne').mono' ?_
    <| Filter.Eventually.of_forall fun τ => ?_
  · exact (Continuous.inv₀ (by fun_prop) fun τ => by positivity).aestronglyMeasurable
  · have ha : 0 ≤ |τ| / X := by positivity
    have hsq : (τ / X) ^ 2 = (|τ| / X) ^ 2 := by rw [div_pow, div_pow, sq_abs]
    rw [Real.norm_eq_abs, abs_of_pos <| by positivity]
    refine inv_anti₀ (by positivity) ?_
    nlinarith

/-- `(1 + |u|)^{-2}` is integrable. -/
private theorem integrable_inv_one_add_abs_sq :
    Integrable fun u : ℝ => ((1 + |u|) ^ 2)⁻¹ := by
  simpa using integrable_inv_one_add_abs_div_sq one_pos

/-- `∫ (1 + |u|)^{-2} ≤ π`. -/
private theorem integral_inv_one_add_abs_sq_le : ∫ u : ℝ, ((1 + |u|) ^ 2)⁻¹ ≤ π := by
  rw [← integral_univ_inv_one_add_sq]
  refine integral_mono integrable_inv_one_add_abs_sq integrable_inv_one_add_sq fun u => ?_
  refine inv_anti₀ (by positivity) ?_
  rw [← sq_abs u]
  nlinarith [abs_nonneg u]

/-- On `[-T, T]` a continuous set integral is the interval integral. -/
private theorem integral_Icc_eq_intervalIntegral (f : ℝ → ℝ) {T : ℝ} (hT : 0 ≤ T) :
    ∫ τ in Set.Icc (-T) T, f τ = ∫ τ in (-T)..T, f τ := by
  rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le <| by linarith]

/-! ### The `τ`-tail -/

section
variable {f : ℝ → ℝ} (hf : Continuous f) (hf0 : ∀ τ, 0 ≤ f τ) {F₀ : ℝ} (hfF : ∀ τ, f τ ≤ F₀)
  {X T M : ℝ} (hX : 0 < X) (hXT : X ≤ T)
  (hM : ∀ a b, a ≤ b → ∫ τ in a..b, f τ ≤ M * (1 + (b - a) / X))
include hf hf0 hfF hX hXT hM

/-- The right `τ`-tail: if `f ≥ 0` has `∫_a^b f ≤ M (1 + (b - a)/X)` on every interval, then
`∫_{τ > T} (1 + |τ|/X)^{-2} f ≤ 4 M X / T` for `T ≥ X`. -/
theorem integral_Ioi_mul_le :
    ∫ τ in Set.Ioi T, ((1 + |τ| / X) ^ 2)⁻¹ * f τ ≤ 4 * M * X / T := by
  have hT := hX.trans_le hXT
  have hM0 : 0 ≤ M := by
    have h := hM T T le_rfl
    rw [intervalIntegral.integral_same, sub_self, zero_div, add_zero, mul_one] at h
    exact h
  set g : ℝ → ℝ := fun τ => ((1 + |τ| / X) ^ 2)⁻¹ * f τ with hg
  have hgi : Integrable g := by
    refine ((integrable_inv_one_add_abs_div_sq hX).mul_const F₀).mono'
      ((Continuous.inv₀ (by fun_prop) fun τ => by positivity).mul hf).aestronglyMeasurable <| Filter.Eventually.of_forall fun τ => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg <| mul_nonneg (by positivity) <| hf0 τ]
    exact mul_le_mul_of_nonneg_left (hfF τ) <| by positivity
  -- the dyadic intervals `[2^j T, 2^{j+1} T)` partition `[T, ∞)`
  set s : ℕ → Set ℝ := fun j => Set.Ico (2 ^ j * T) <| 2 ^ (j + 1) * T with hs
  have hcover : (⋃ j, s j) = Set.Ici T := by
    ext τ
    simp only [Set.mem_iUnion, Set.mem_Ico, Set.mem_Ici, hs]
    constructor
    · rintro ⟨j, hj, -⟩
      exact (le_mul_of_one_le_left hT.le (one_le_pow₀ one_le_two)).trans hj
    · intro hτ
      obtain ⟨j, hj, hj'⟩ := exists_nat_pow_near ((one_le_div hT).2 hτ) one_lt_two
      exact ⟨j, (le_div_iff₀ hT).1 hj, (div_lt_iff₀ hT).1 hj'⟩
  have hdisj : Pairwise <| Function.onFun Disjoint s := by
    have hle : ∀ i j : ℕ, i < j → (2 : ℝ) ^ (i + 1) * T ≤ 2 ^ j * T := fun i j hij =>
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two <| by omega) hT.le
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro τ hi hj
    rcases lt_or_gt_of_ne hij with h | h
    · linarith [hle i j h, hi.2, hj.1]
    · linarith [hle j i h, hi.1, hj.2]
  have hsum := hasSum_integral_iUnion (fun j => measurableSet_Ico) hdisj
    <| by rw [hcover]; exact hgi.integrableOn
  rw [hcover, integral_Ici_eq_integral_Ioi] at hsum
  refine hasSum_le (fun j => ?_) hsum <| hasSum_geometric_two' <| 4 * M * X / T
  -- on `[P, 2P)`, `P = 2^j T`, `(1 + |τ|/X)^{-2} ≤ (X / P)²`
  set P : ℝ := 2 ^ j * T with hP
  have hP0 : 0 < P := by positivity
  have hXP : X ≤ P := hXT.trans <| le_mul_of_one_le_left hT.le <| one_le_pow₀ one_le_two
  have hlen : 2 ^ (j + 1) * T - P = P := by rw [hP, pow_succ]; ring
  have hpt : ∀ τ ∈ s j, g τ ≤ (X / P) ^ 2 * f τ := by
    intro τ hτ
    have h1 : P / X ≤ 1 + |τ| / X := by
      rw [abs_of_pos <| hP0.trans_le hτ.1]
      have := div_le_div_of_nonneg_right hτ.1 hX.le
      linarith
    refine mul_le_mul_of_nonneg_right ?_ <| hf0 τ
    exact le_of_le_of_eq (inv_anti₀ (by positivity) <| pow_le_pow_left₀ (by positivity) h1 2) <| by rw [← inv_pow, inv_div]
  calc _ ≤ (X / P) ^ 2 * ∫ τ in P..(2 ^ (j + 1) * T), f τ :=
      le_of_le_of_eq (setIntegral_mono_on hgi.integrableOn
          ((hf.const_mul _).integrableOn_Icc.mono_set Set.Ico_subset_Icc_self) measurableSet_Ico
          hpt) <| by
        rw [integral_const_mul, integral_Ico_eq_integral_Ioc,
          intervalIntegral.integral_of_le <| by linarith]
    _ ≤ (X / P) ^ 2 * (M * (1 + P / X)) := by
        gcongr
        grind
    _ ≤ (X / P) ^ 2 * (M * (2 * P / X)) := by
        gcongr
        have h1 := (one_le_div hX).2 hXP
        grind
    _ = _ := by
        rw [hP]
        field_simp
        ring

/-- The two-sided `τ`-tail: `∫_{|τ| > T} (1 + |τ|/X)^{-2} f ≤ 8 M X / T` for `T ≥ X`. The left
tail is the right tail of `τ ↦ f(-τ)`. -/
theorem integral_compl_Icc_mul_le :
    ∫ τ in (Set.Icc (-T) T)ᶜ, ((1 + |τ| / X) ^ 2)⁻¹ * f τ ≤ 8 * M * X / T := by
  have hgi : Integrable fun τ => ((1 + |τ| / X) ^ 2)⁻¹ * f τ := by
    refine ((integrable_inv_one_add_abs_div_sq hX).mul_const F₀).mono'
      ((Continuous.inv₀ (by fun_prop) fun τ => by positivity).mul hf).aestronglyMeasurable
      <| Filter.Eventually.of_forall fun τ => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg <| mul_nonneg (by positivity) <| hf0 τ]
    exact mul_le_mul_of_nonneg_left (hfF τ) <| by positivity
  have hcompl : (Set.Icc (-T) T)ᶜ = Set.Iio (-T) ∪ Set.Ioi T := by
    ext τ
    simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Iio, Set.mem_Ioi,
      not_and_or, not_le]
  rw [hcompl, setIntegral_union (by
    rw [Set.disjoint_left]
    intro τ h₁ h₂
    rw [Set.mem_Iio] at h₁
    rw [Set.mem_Ioi] at h₂
    linarith [hX.trans_le hXT]) measurableSet_Ioi hgi.integrableOn hgi.integrableOn]
  -- reflect the left tail
  have hl : ∫ τ in Set.Iio (-T), ((1 + |τ| / X) ^ 2)⁻¹ * f τ =
      ∫ τ in Set.Ioi T, ((1 + |τ| / X) ^ 2)⁻¹ * f (-τ) := by
    rw [← integral_Iic_eq_integral_Iio, ← integral_comp_neg_Ioi]
    simp only [abs_neg]
  have hM' : ∀ a b, a ≤ b → ∫ τ in a..b, f (-τ) ≤ M * (1 + (b - a) / X) := by
    intro a b hab
    rw [intervalIntegral.integral_comp_neg]
    exact le_of_le_of_eq (hM _ _ <| by linarith) <| by ring
  rw [hl]
  have h₁ := integral_Ioi_mul_le (f := fun τ => f <| -τ) (hf.comp continuous_neg)
    (fun τ => hf0 _) (fun τ => hfF _) hX hXT hM'
  refine (add_le_add h₁ (integral_Ioi_mul_le hf hf0 hfF hX hXT hM)).trans <| le_of_eq ?_
  ring

end

/-! ### The two regions -/

variable {g : ℝ → ℝ} (hg : Continuous g) (hg0 : ∀ τ, 0 ≤ g τ) {B₀ : ℝ} (hgB : ∀ τ, g τ ≤ B₀)
  {X T M E ε : ℝ} (hX : 0 < X) (hXT : X ≤ T) (hε : 0 < ε) (hE : ∫ τ in (-T)..T, g τ ^ 2 ≤ E)
  (hM : ∀ a b, a ≤ b → ∫ τ in a..b, g τ ^ 2 ≤ M * (1 + (b - a) / X))
include hg hg0 hgB hX hXT hε hE hM

/-- For fixed `s`:
`∫ (1 + |τ|/X)^{-2} g(τ) g(τ - s) dτ ≤ (ε E + ε⁻¹ M (1 + 2T/X))/2 + 8 M X / T`. -/
theorem integral_mul_shift_le (s : ℝ) :
    ∫ τ, ((1 + |τ| / X) ^ 2)⁻¹ * (g τ * g (τ - s)) ≤
      (ε * E + ε⁻¹ * (M * (1 + 2 * T / X))) / 2 + 8 * M * X / T := by
  have hT : 0 ≤ T := hX.le.trans hXT
  have hB₀ : 0 ≤ B₀ := (hg0 0).trans (hgB 0)
  set k : ℝ → ℝ := fun τ => ((1 + |τ| / X) ^ 2)⁻¹ with hk
  have hkc : Continuous k := Continuous.inv₀ (by fun_prop) fun τ => by positivity
  have hk0 : ∀ τ, 0 ≤ k τ := fun τ => by positivity
  have hk1 : ∀ τ, k τ ≤ 1 := fun τ =>
    inv_le_one_of_one_le₀ (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))
  have hki := integrable_inv_one_add_abs_div_sq hX
  -- the shifted function `g(τ - s)` has the same mean values
  set gs : ℝ → ℝ := fun τ => g (τ - s) with hgs
  have hgsc : Continuous gs := hg.comp (continuous_id.sub continuous_const)
  have hMs : ∀ a b, a ≤ b → ∫ τ in a..b, gs τ ^ 2 ≤ M * (1 + (b - a) / X) := by
    intro a b hab
    rw [intervalIntegral.integral_comp_sub_right (fun τ => g τ ^ 2)]
    calc ∫ τ in (a - s)..(b - s), g τ ^ 2 ≤ M * (1 + (b - s - (a - s)) / X) :=
          hM _ _ (by linarith)
      _ = M * (1 + (b - a) / X) := by ring
  -- integrability of everything in sight
  have hdom : ∀ φ : ℝ → ℝ, Continuous φ → (∀ τ, 0 ≤ φ τ) → (∀ τ, φ τ ≤ B₀ ^ 2) →
      Integrable fun τ => k τ * φ τ := by
    intro φ hφ hφ0 hφB
    refine (hki.mul_const (B₀ ^ 2)).mono' (hkc.mul hφ).aestronglyMeasurable
      (Filter.Eventually.of_forall fun τ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hk0 τ) (hφ0 τ))]
    exact mul_le_mul_of_nonneg_left (hφB τ) (hk0 τ)
  have hsqB : ∀ τ, g τ ^ 2 ≤ B₀ ^ 2 := fun τ => pow_le_pow_left₀ (hg0 τ) (hgB τ) 2
  have hhi : Integrable fun τ => k τ * (g τ * gs τ) :=
    hdom _ (hg.mul hgsc) (fun τ => mul_nonneg (hg0 _) (hg0 _)) fun τ => by
      rw [sq]; exact mul_le_mul (hgB _) (hgB _) (hg0 _) hB₀
  have hi₁ : Integrable fun τ => k τ * g τ ^ 2 :=
    hdom _ (hg.pow 2) (fun τ => sq_nonneg _) hsqB
  have hi₂ : Integrable fun τ => k τ * gs τ ^ 2 :=
    hdom _ (hgsc.pow 2) (fun τ => sq_nonneg _) fun τ => hsqB _
  rw [← integral_add_compl measurableSet_Icc hhi]
  -- on `[-T, T]`: `k ≤ 1` and `2 g g' ≤ ε g² + ε⁻¹ g'²`
  have hmain : ∫ τ in Set.Icc (-T) T, k τ * (g τ * gs τ) ≤
      (ε * E + ε⁻¹ * (M * (1 + 2 * T / X))) / 2 := by
    have hpt : ∀ τ ∈ Set.Icc (-T) T, k τ * (g τ * gs τ) ≤
        ε / 2 * g τ ^ 2 + ε⁻¹ / 2 * gs τ ^ 2 := by
      intro τ _
      have hgg := mul_nonneg (hg0 τ) (hg0 (τ - s))
      have key : ε * g τ ^ 2 + ε⁻¹ * gs τ ^ 2 - 2 * (g τ * gs τ) =
          ε⁻¹ * (ε * g τ - gs τ) ^ 2 := by
        field_simp
        ring
      have := mul_nonneg (inv_nonneg.2 hε.le) (sq_nonneg (ε * g τ - gs τ))
      calc k τ * (g τ * gs τ) ≤ 1 * (g τ * gs τ) := mul_le_mul_of_nonneg_right (hk1 τ) hgg
        _ ≤ ε / 2 * g τ ^ 2 + ε⁻¹ / 2 * gs τ ^ 2 := by linarith
    have hc₁ : Continuous fun τ => g τ ^ 2 := hg.pow 2
    have hc₂ : Continuous fun τ => gs τ ^ 2 := hgsc.pow 2
    calc ∫ τ in Set.Icc (-T) T, k τ * (g τ * gs τ)
        ≤ ∫ τ in Set.Icc (-T) T, (ε / 2 * g τ ^ 2 + ε⁻¹ / 2 * gs τ ^ 2) :=
          setIntegral_mono_on hhi.integrableOn
            ((hc₁.const_mul _).add (hc₂.const_mul _)).integrableOn_Icc measurableSet_Icc hpt
      _ = ε / 2 * (∫ τ in (-T)..T, g τ ^ 2) + ε⁻¹ / 2 * ∫ τ in (-T)..T, gs τ ^ 2 := by
          rw [integral_add (hc₁.const_mul _).integrableOn_Icc (hc₂.const_mul _).integrableOn_Icc,
            integral_const_mul, integral_const_mul, integral_Icc_eq_intervalIntegral _ hT,
            integral_Icc_eq_intervalIntegral _ hT]
      _ ≤ ε / 2 * E + ε⁻¹ / 2 * (M * (1 + (T - -T) / X)) :=
          add_le_add (mul_le_mul_of_nonneg_left hE (by positivity))
            (mul_le_mul_of_nonneg_left (hMs _ _ (by linarith)) (by positivity))
      _ = (ε * E + ε⁻¹ * (M * (1 + 2 * T / X))) / 2 := by ring
  -- on `|τ| > T`: `2 g g' ≤ g² + g'²` and the tail twice
  have htail : ∫ τ in (Set.Icc (-T) T)ᶜ, k τ * (g τ * gs τ) ≤ 8 * M * X / T := by
    have hpt : ∀ τ ∈ (Set.Icc (-T) T)ᶜ, k τ * (g τ * gs τ) ≤
        k τ * g τ ^ 2 / 2 + k τ * gs τ ^ 2 / 2 := by
      intro τ _
      have h := mul_le_mul_of_nonneg_left (two_mul_le_add_sq (g τ) (gs τ)) (hk0 τ)
      linarith
    have h₁ : ∫ τ in (Set.Icc (-T) T)ᶜ, k τ * g τ ^ 2 ≤ 8 * M * X / T :=
      integral_compl_Icc_mul_le (hg.pow 2) (fun τ => sq_nonneg _) hsqB hX hXT hM
    have h₂ : ∫ τ in (Set.Icc (-T) T)ᶜ, k τ * gs τ ^ 2 ≤ 8 * M * X / T :=
      integral_compl_Icc_mul_le (hgsc.pow 2) (fun τ => sq_nonneg _) (fun τ => hsqB _) hX hXT hMs
    calc ∫ τ in (Set.Icc (-T) T)ᶜ, k τ * (g τ * gs τ)
        ≤ ∫ τ in (Set.Icc (-T) T)ᶜ, (k τ * g τ ^ 2 / 2 + k τ * gs τ ^ 2 / 2) :=
          setIntegral_mono_on hhi.integrableOn
            ((hi₁.div_const 2).add (hi₂.div_const 2)).integrableOn measurableSet_Icc.compl hpt
      _ = (∫ τ in (Set.Icc (-T) T)ᶜ, k τ * g τ ^ 2) / 2 +
          (∫ τ in (Set.Icc (-T) T)ᶜ, k τ * gs τ ^ 2) / 2 := by
          rw [integral_add (hi₁.div_const 2).integrableOn (hi₂.div_const 2).integrableOn,
            integral_div, integral_div]
      _ ≤ 8 * M * X / T / 2 + 8 * M * X / T / 2 := by gcongr
      _ = 8 * M * X / T := by ring
  exact add_le_add hmain htail

/-- The arc-term integral: for `g ≥ 0` with energy `E` on `[-T, T]` and mean values
`M (1 + |I|/X)`,
`∫∫ (1 + |τ|/X)^{-2} (1 + |τ + σ|)^{-2} g(τ) g(-σ) ≤ π ((ε E + ε⁻¹ M (1 + 2T/X))/2 + 8MX/T)`,
and the integrand is integrable. -/
theorem integral_kernel_mul_le :
    Integrable (fun q : ℝ × ℝ =>
        ((1 + |q.1| / X) ^ 2)⁻¹ * ((1 + |q.1 + q.2|) ^ 2)⁻¹ * (g q.1 * g (-q.2))) ∧
      ∫ q : ℝ × ℝ, ((1 + |q.1| / X) ^ 2)⁻¹ * ((1 + |q.1 + q.2|) ^ 2)⁻¹ * (g q.1 * g (-q.2)) ≤
        π * ((ε * E + ε⁻¹ * (M * (1 + 2 * T / X))) / 2 + 8 * M * X / T) := by
  have hT := hX.le.trans hXT
  have hB₀ := (hg0 0).trans <| hgB 0
  have hM0 : 0 ≤ M := by
    have h := hM T T le_rfl
    rw [intervalIntegral.integral_same, sub_self, zero_div, add_zero, mul_one] at h
    exact h
  have hE0 :=
    (intervalIntegral.integral_nonneg (by linarith) fun τ _ => sq_nonneg <| g τ).trans hE
  set k₁ : ℝ → ℝ := fun τ => ((1 + |τ| / X) ^ 2)⁻¹ with hk₁
  set k₂ : ℝ → ℝ := fun u => ((1 + |u|) ^ 2)⁻¹ with hk₂
  have hk₁c : Continuous k₁ := Continuous.inv₀ (by fun_prop) fun τ => by positivity
  have hk₂c : Continuous k₂ := Continuous.inv₀ (by fun_prop) fun u => by positivity
  have hk₁i := integrable_inv_one_add_abs_div_sq hX
  have hk₂i := integrable_inv_one_add_abs_sq
  have hgg : ∀ a b, g a * g b ≤ B₀ ^ 2 := fun a b => by
    rw [sq]; bound
  -- the integrand is dominated by `B₀² k₁(τ) k₂(τ + σ)`, integrable after the shear
  set F : ℝ × ℝ → ℝ := fun q => k₁ q.1 * k₂ (q.1 + q.2) * (g q.1 * g (-q.2)) with hF
  have hFc : Continuous F := by
    refine (hk₁c.comp continuous_fst).mul (hk₂c.comp <| continuous_fst.add continuous_snd) |>.mul
      ((hg.comp continuous_fst).mul <| hg.comp (continuous_snd.neg))
  have hDi : Integrable (fun q : ℝ × ℝ => k₁ q.1 * k₂ (q.1 + q.2)) <| volume.prod volume := by
    exact ((measurePreserving_prod_add volume volume).integrable_comp
      ((hk₁c.comp continuous_fst).mul <| hk₂c.comp continuous_snd).aestronglyMeasurable).2 <| hk₁i.mul_prod hk₂i
  have hFi : Integrable F <| volume.prod volume := by
    refine (hDi.mul_const (B₀ ^ 2)).mono' hFc.aestronglyMeasurable
      <| Filter.Eventually.of_forall fun q => ?_
    have h0 : 0 ≤ k₁ q.1 * k₂ (q.1 + q.2) := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg <| mul_nonneg h0 <| mul_nonneg (hg0 _) <| hg0 _]
    exact mul_le_mul_of_nonneg_left (hgg _ _) h0
  rw [Measure.volume_eq_prod]
  refine ⟨hFi, ?_⟩
  -- substitute `σ = s - τ`, then integrate in `τ` first
  set H : ℝ → ℝ → ℝ := fun τ s => k₂ s * (k₁ τ * (g τ * g (τ - s))) with hH
  have hinner : ∀ τ, ∫ σ, F (τ, σ) = ∫ s, H τ s := fun τ => by
    rw [← integral_sub_right_eq_self (fun σ => F (τ, σ)) τ]
    congr 1 with s
    simp only [hF, hH, add_sub_cancel, neg_sub]
    ring
  have hHi : Integrable (Function.uncurry H) <| volume.prod volume := by
    refine ((hk₁i.mul_prod hk₂i).mul_const (B₀ ^ 2)).mono' ((hk₂c.comp continuous_snd).mul <| (hk₁c.comp continuous_fst).mul
        <| (hg.comp continuous_fst).mul <| hg.comp <| continuous_fst.sub continuous_snd).aestronglyMeasurable
      <| Filter.Eventually.of_forall fun q => ?_
    simp only [Function.uncurry, hH]
    rw [Real.norm_eq_abs, abs_of_nonneg <| by positivity [hg0 q.1, hg0 (q.1 - q.2)]]
    calc _ =
        (k₁ q.1 * k₂ q.2) * (g q.1 * g (q.1 - q.2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hgg _ _) <| by positivity
  rw [integral_prod F hFi]
  simp only [hinner]
  rw [integral_integral_swap hHi]
  -- the inner integral is bounded uniformly in `s`
  set Bnd : ℝ := (ε * E + ε⁻¹ * (M * (1 + 2 * T / X))) / 2 + 8 * M * X / T with hBnd
  have hBnd0 : 0 ≤ Bnd := by positivity
  have hJ : ∀ s, ∫ τ, H τ s = k₂ s * ∫ τ, k₁ τ * (g τ * g (τ - s)) := fun s =>
    integral_const_mul _ _
  simp only [hJ]
  calc _ ≤ _ := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun s => ?_)
          (hk₂i.mul_const Bnd) <| Filter.Eventually.of_forall fun s => ?_
        · exact mul_nonneg (by positivity) <| integral_nonneg fun τ => by
            positivity [hg0 τ, hg0 (τ - s)]
        · exact mul_le_mul_of_nonneg_left
            (integral_mul_shift_le hg hg0 hgB hX hXT hε hE hM s) <| by positivity
    _ ≤ π * Bnd := le_of_eq_of_le (integral_mul_const _ _) <| mul_le_mul_of_nonneg_right integral_inv_one_add_abs_sq_le hBnd0

end

/-!
# Mellin separation of the major-arc kernel

The analytic inputs of `blueprint/one_sided_type_ii.md` §6.4.

* `exists_plateauTwist_separation`: for `|λ| ≤ Λ` and `X ≥ 2`, the kernel
  `ψ_λ(X(w - w'))`, `ψ_λ(y) = ψ(y) e(λy)`, separates as
  `∫∫ K(τ, σ) w^{iτ} w'^{iσ}` for `w, w' ∈ [1, 16]`, with
  `|K(τ, σ)| ≤ C₀ Λ⁴ X⁻¹ (1 + |τ|/X)^{-2} (1 + |τ + σ|)^{-2}`. This is 2-D Fourier inversion
  of `Φ(ζ, z) = ψ_λ(X e^z (e^{ζ/X} - 1)) ρ(z) χ(ζ)` with fixed cutoffs: `ρ = 1` on
  `[0, log 16]` and `χ = 1` on `[-5, 5]`. Where `ψ_λ ≠ 0` and `w, w' ∈ [1, 16]`,
  `|ζ| = X |log(w/w')| ≤ 5`. With `y = X e^z (e^{ζ/X} - 1)`, `∂_z y = y` and
  `∂_ζ y = e^z e^{ζ/X}`, so the mixed partials `∂_ζ^a ∂_z^b Φ` with `a, b ≤ 2` are
  `O(Λ⁴)` uniformly in `X ≥ 2`. Integration by parts gives
  `|Φ̂(v, s)| ≪ Λ⁴ (1 + |v|)^{-2} (1 + |s|)^{-2}`. Then substitute `ζ = X log(w/w')`,
  `z = log w'`, `τ = 2πXv`, `σ = 2πs - τ`.
* `exists_bumpTwist_mellin`: `η(y) e(-λy) = ∫ g(ξ) y^{iξ} dξ` for `y > 0`, with
  `∫ |g| ≤ C₀ (1 + |λ|)²`. This is `ft_inversion` applied to `z ↦ η(e^z) e(-λ e^z)`.
-/

open MeasureTheory Real ContDiff Mellin

/-- `ψ_λ(y) = ψ(y) e(λ y)`. -/
noncomputable def plateauTwist (lam y : ℝ) : ℂ :=
  (plateau y : ℂ) * Complex.exp (2 * π * Complex.I * ((lam * y : ℝ) : ℂ))

/-! ### The twisted plateau -/

private theorem contDiff_plateauTwist (lam : ℝ) : ContDiff ℝ ∞ <| plateauTwist lam :=
  Complex.ofRealCLM.contDiff.comp contDiff_plateau |>.mul
    <| Complex.contDiff_exp.comp <| contDiff_const.mul <| Complex.ofRealCLM.contDiff.comp
      <| contDiff_const.mul contDiff_id

/-- `‖D^i ψ_λ‖ ≪ Λ⁴` for `i ≤ 4` and `|λ| ≤ Λ`, `1 ≤ Λ`. -/
private theorem exists_norm_iteratedFDeriv_plateauTwist_le : ∃ C : ℝ, 0 ≤ C ∧
    ∀ Λ lam : ℝ, 1 ≤ Λ → |lam| ≤ Λ → ∀ i ≤ 4, ∀ y,
      ‖iteratedFDeriv ℝ i (plateauTwist lam) y‖ ≤ C * Λ ^ 4 := by
  -- the derivatives of `ψ` are bounded
  have hc : HasCompactSupport fun t => (plateau t : ℂ) := by
    refine hasCompactSupport_of_lt_abs (R := 5) fun t ht => ?_
    rw [plateau_eq_zero ht.le, Complex.ofReal_zero]
  obtain ⟨P, hP⟩ := exists_norm_iteratedFDeriv_le
    (Complex.ofRealCLM.contDiff.comp contDiff_plateau) hc 4
  have hP0 := norm_nonneg _ |>.trans <| hP 0 (Nat.zero_le _) 0
  refine ⟨16 * P * (4 * π) ^ 4, by positivity, fun Λ lam hΛ hlam i hi y => ?_⟩
  refine norm_iteratedFDeriv_twist_le (Complex.ofRealCLM.contDiff.comp contDiff_plateau)
    (fun j hj => hP j <| hj.trans hi) lam y |>.trans ?_
  -- `2π(1 + |λ|) ≤ 4πΛ`
  have h1 : 1 ≤ 2 * π * (1 + |lam|) := by nlinarith [two_le_pi, abs_nonneg lam]
  have h2 : 2 * π * (1 + |lam|) ≤ 4 * π * Λ := by nlinarith [pi_pos]
  calc _ ≤ 2 ^ 4 * P * (2 * π * (1 + |lam|)) ^ 4 := by
        gcongr
        norm_num
    _ ≤ 2 ^ 4 * P * (4 * π * Λ) ^ 4 := by gcongr
    _ = _ := by ring

/-- The substitution `y = a x`: `∫ g(y) dy = a ∫ g(a x) dx` for `a > 0`. -/
private theorem integral_eq_mul_integral_comp_mul (g : ℝ → ℂ) {a : ℝ} (ha : 0 < a) :
    ∫ y, g y = a * ∫ x, g (a * x) := by
  rw [Measure.integral_comp_mul_left, abs_of_pos <| inv_pos.2 ha, Complex.real_smul, ← mul_assoc,
    ← Complex.ofReal_mul, mul_inv_cancel₀ ha.ne', Complex.ofReal_one, one_mul]

/-- `((1 + a/(2π))²)⁻¹ ≤ (2π)² ((1 + a)²)⁻¹` for `a ≥ 0`. -/
private theorem inv_one_add_div_two_pi_sq_le {a : ℝ} (ha : 0 ≤ a) :
    ((1 + a / (2 * π)) ^ 2)⁻¹ ≤ (2 * π) ^ 2 * ((1 + a) ^ 2)⁻¹ := by
  have hpi : 1 ≤ 2 * π := by linarith [two_le_pi]
  have h : 1 + a ≤ 2 * π * (1 + a / (2 * π)) := by
    rw [mul_add, mul_div_cancel₀ _ <| by positivity, mul_one]
    linarith
  rw [← div_eq_mul_inv, le_div_iff₀ <| by positivity, inv_mul_eq_div, div_le_iff₀ <| by positivity,
    ← mul_pow]
  gcongr

/-- The separation of `ψ_λ(X(w - w'))` into `w^{iτ} w'^{iσ}`, with order-2 decay. -/
theorem exists_plateauTwist_separation : ∃ C₀ : ℝ, ∀ Λ X lam : ℝ, 1 ≤ Λ → 2 ≤ X → |lam| ≤ Λ →
    ∃ Kf : ℝ × ℝ → ℂ, Integrable Kf ∧
      (∀ τ σ : ℝ, ‖Kf (τ, σ)‖ ≤
        C₀ * Λ ^ 4 / X * ((1 + |τ| / X) ^ 2)⁻¹ * ((1 + |τ + σ|) ^ 2)⁻¹) ∧
      ∀ w w' : ℝ, 1 ≤ w → w ≤ 16 → 1 ≤ w' → w' ≤ 16 →
        plateauTwist lam (X * (w - w')) =
          ∫ q : ℝ × ℝ, Kf q * (w : ℂ) ^ ((q.1 : ℂ) * Complex.I) *
            (w' : ℂ) ^ ((q.2 : ℂ) * Complex.I) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_iteratedFDeriv_plateauTwist_le
  obtain ⟨B, hB0, hB⟩ := exists_norm_iteratedFDeriv_gapKernel_le
  refine ⟨64 * 20 ^ 2 * (B * C) * (2 * π) ^ 2, fun Λ X lam hΛ hX hlam => ?_⟩
  have hX0 : 0 < X := by linarith
  have hpi : (0 : ℝ) < 2 * π := by positivity
  -- the cut-off kernel `Φ` and its transform
  set Φ := gapKernel (plateauTwist lam) X with hΦ
  have hΦc : ContDiff ℝ ∞ Φ := contDiff_gapKernel (contDiff_plateauTwist lam) X
  have hΦs : ∀ p : ℝ × ℝ, 20 < ‖p‖ → Φ p = 0 := fun p hp => gapKernel_eq_zero _ X hp
  have hΦM : ∀ n ≤ 4, ∀ p, ‖iteratedFDeriv ℝ n Φ p‖ ≤ B * C * Λ ^ 4 := fun n hn p => by
    rw [mul_assoc]
    exact hB _ X _ (contDiff_plateauTwist lam) hX (hC Λ lam hΛ hlam) n hn p
  set M : ℝ := 64 * 20 ^ 2 * (B * C * Λ ^ 4) with hM
  have hdec : ∀ v s, ‖ft2 Φ v s‖ ≤ M * ((1 + |v|) ^ 2)⁻¹ * ((1 + |s|) ^ 2)⁻¹ := fun v s => by
    have h := norm_ft2_mul_le hΦc (by norm_num) hΦs hΦM v s
    rw [mul_assoc, ← mul_inv, ← div_eq_mul_inv, le_div_iff₀ <| by positivity, mul_comm]
    exact h
  -- `K(τ, σ) = ft2 Φ (τ/(2πX), (τ + σ)/(2π)) / ((2π)² X)`
  set c : ℝ := (2 * π) ^ 2 * X with hc
  have hc0 : 0 < c := by positivity
  set Kf : ℝ × ℝ → ℂ := fun q =>
    ft2 Φ (q.1 / (2 * π * X)) ((q.1 + q.2) / (2 * π)) / (c : ℂ) with hKf
  set D : ℝ × ℝ → ℝ := fun q => 64 * 20 ^ 2 * (B * C) * (2 * π) ^ 2 * Λ ^ 4 / X *
    ((1 + |q.1| / X) ^ 2)⁻¹ * ((1 + |q.1 + q.2|) ^ 2)⁻¹ with hD
  have hbound : ∀ τ σ : ℝ, ‖Kf (τ, σ)‖ ≤ D (τ, σ) := by
    intro τ σ
    have h1 : |τ / (2 * π * X)| = |τ| / X / (2 * π) := by
      rw [abs_div, abs_of_pos <| mul_pos hpi hX0]
      ring
    have h2 : |(τ + σ) / (2 * π)| = |τ + σ| / (2 * π) := by
      rw [abs_div, abs_of_pos hpi]
    have hb1 := inv_one_add_div_two_pi_sq_le (by positivity : 0 ≤ |τ| / X)
    have hb2 := inv_one_add_div_two_pi_sq_le <| abs_nonneg <| τ + σ
    have hM0 : 0 ≤ M := by positivity
    simp only [hKf, hD, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc0]
    have h : ‖ft2 Φ (τ / (2 * π * X)) <| (τ + σ) / (2 * π)‖ ≤
        M * ((2 * π) ^ 2 * ((1 + |τ| / X) ^ 2)⁻¹) * ((2 * π) ^ 2 * ((1 + |τ + σ|) ^ 2)⁻¹) := by
      refine (hdec _ _).trans ?_
      rw [h1, h2]
      gcongr
    refine (div_le_div_of_nonneg_right h hc0.le).trans <| le_of_eq ?_
    rw [hM, hc]
    field_simp
  -- continuity and integrability of `K`
  have hKc : Continuous Kf :=
    ((continuous_ft2 hΦc.continuous hΦs).comp ((continuous_fst.div_const _).prodMk
      <| (continuous_fst.add continuous_snd).div_const _)).div_const _
  have hDi : Integrable D <| volume.prod volume := by
    have hf : Integrable fun τ : ℝ => 64 * 20 ^ 2 * (B * C) * (2 * π) ^ 2 * Λ ^ 4 / X *
        ((1 + |τ| / X) ^ 2)⁻¹ := by
      refine Integrable.const_mul ?_ _
      refine (integrable_inv_one_add_sq.comp_div hX0.ne').mono' ?_
        <| Filter.Eventually.of_forall fun τ => ?_
      · exact (Continuous.inv₀ (by fun_prop) fun τ => by positivity).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_of_pos <| by positivity]
        refine inv_anti₀ (by positivity) ?_
        rw [div_pow, ← sq_abs τ]
        nlinarith [abs_nonneg τ, div_nonneg (abs_nonneg τ) hX0.le, sq_nonneg (|τ| / X),
          show (|τ| / X) ^ 2 = |τ| ^ 2 / X ^ 2 from div_pow _ _ _]
    have hP := hf.mul_prod integrable_inv_one_add_abs_sq
    have hPc : Continuous fun q : ℝ × ℝ => 64 * 20 ^ 2 * (B * C) * (2 * π) ^ 2 * Λ ^ 4 / X *
        ((1 + |q.1| / X) ^ 2)⁻¹ * ((1 + |q.2|) ^ 2)⁻¹ :=
      ((continuous_const.mul (Continuous.inv₀ (by fun_prop) fun q => by positivity)).mul
        <| Continuous.inv₀ (by fun_prop) fun q => by positivity)
    exact ((measurePreserving_prod_add volume volume).integrable_comp
      hPc.aestronglyMeasurable).2 hP
  have hKi : Integrable Kf :=
    hDi.mono' hKc.aestronglyMeasurable <| Filter.Eventually.of_forall fun q => hbound q.1 q.2
  refine ⟨Kf, hKi, hbound, fun w w' hw hw16 hw' hw'16 => ?_⟩
  -- the kernel is `Φ` at `ζ = X log(w/w')`, `z = log w'`; invert there
  have hψ : ∀ y, 5 ≤ |y| → plateauTwist lam y = 0 := fun y hy => by
    simp [plateauTwist, plateau_eq_zero hy]
  rw [← gapKernel_log hψ hX0 hw hw' hw'16, ← hΦ, ← ft2_inversion hΦc (by norm_num) hΦs hΦM]
  set a := log w
  set b := log w'
  -- write `w^{iτ} w'^{iσ} = e^{i(τ a + σ b)}`
  set E : ℝ × ℝ → ℂ := fun q => Complex.exp <| ((q.1 * a + q.2 * b : ℝ) : ℂ) * Complex.I
    with hE
  have hwE : ∀ q : ℝ × ℝ, Kf q * (w : ℂ) ^ ((q.1 : ℂ) * Complex.I) *
      (w' : ℂ) ^ ((q.2 : ℂ) * Complex.I) = Kf q * E q := fun q => by
    have hw0 : (w : ℂ) ≠ 0 := by exact_mod_cast (by linarith : w ≠ 0)
    have hw0' : (w' : ℂ) ≠ 0 := by exact_mod_cast (by linarith : w' ≠ 0)
    rw [Complex.cpow_def_of_ne_zero hw0, Complex.cpow_def_of_ne_zero hw0',
      ← Complex.ofReal_log <| by linarith, ← Complex.ofReal_log <| by linarith, mul_assoc,
      ← Complex.exp_add]
    congr 2
    push_cast
    ring
  simp only [hwE]
  have hEc : Continuous E := Complex.continuous_exp.comp <| by fun_prop
  have hKE : Integrable (fun q => Kf q * E q) <| volume.prod volume := by
    refine hKi.norm.mono' (hKc.mul hEc).aestronglyMeasurable
      <| Filter.Eventually.of_forall fun q => ?_
    rw [norm_mul, hE]
    simp only [Complex.norm_exp_ofReal_mul_I, mul_one, le_refl]
  rw [Measure.volume_eq_prod, integral_prod _ hKE]
  -- substitute `σ = 2πs - τ`, then `τ = 2πXv`
  have hinner : ∀ τ : ℝ, ∫ σ, Kf (τ, σ) * E (τ, σ) =
      (2 * π : ℝ) * ∫ s, Kf (τ, 2 * π * s - τ) * E (τ, 2 * π * s - τ) := fun τ => by
    rw [← integral_sub_right_eq_self (fun σ => Kf (τ, σ) * E (τ, σ)) τ,
      integral_eq_mul_integral_comp_mul _ hpi]
  simp only [hinner]
  conv_rhs => rw [integral_eq_mul_integral_comp_mul _ <| mul_pos hpi hX0]
  rw [← integral_const_mul]
  congr 1 with v
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
  congr 1 with s
  have h1 : 2 * π * X * v / (2 * π * X) = v := by field_simp
  have h2 : (2 * π * X * v + (2 * π * s - 2 * π * X * v)) / (2 * π) = s := by field_simp; ring
  have he : Complex.exp (((2 * π * X * v * a + (2 * π * s - 2 * π * X * v) * b : ℝ) : ℂ) *
      Complex.I) = Complex.exp (2 * π * Complex.I * ((X * (a - b) : ℝ) : ℂ) * (v : ℂ)) *
        Complex.exp (2 * π * Complex.I * (b : ℂ) * (s : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp only [hKf, hE, h1, h2, he]
  have hpi' : (π : ℂ) ≠ 0 := by exact_mod_cast pi_pos.ne'
  have hX' : (X : ℂ) ≠ 0 := by exact_mod_cast hX0.ne'
  rw [hc]
  push_cast
  field_simp

/-- The Mellin form of `η(y) e(-λ y)`. -/
theorem exists_bumpTwist_mellin : ∃ C₀ : ℝ, ∀ lam : ℝ, ∃ g : ℝ → ℂ, Integrable g ∧
    ∫ ξ, ‖g ξ‖ ≤ C₀ * (1 + |lam|) ^ 2 ∧
    ∀ y : ℝ, 0 < y →
      (dyadicBump y : ℂ) * Complex.exp (-(2 * π * Complex.I * ((lam * y : ℝ) : ℂ))) =
        ∫ ξ, g ξ * (y : ℂ) ^ ((ξ : ℂ) * Complex.I) := by
  -- the derivatives of `η` are bounded
  have hηd : ContDiff ℝ ∞ dyadicBump :=
    smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const) |>.sub
      <| smoothTransition.contDiff.comp <| contDiff_id.div_const 2 |>.sub contDiff_const
  have hc : HasCompactSupport fun u => (dyadicBump u : ℂ) := by
    refine hasCompactSupport_of_lt_abs (R := 4) fun u hu => ?_
    by_contra h
    have h' := lt_of_dyadicBump_ne_zero fun h0 => h <| by rw [h0, Complex.ofReal_zero]
    exact absurd hu <| not_lt.2 <| abs_le.2 ⟨by linarith, h'.2.le⟩
  obtain ⟨P, hP⟩ := exists_norm_iteratedFDeriv_le (Complex.ofRealCLM.contDiff.comp hηd) hc 2
  have hP0 : 0 ≤ P := norm_nonneg _ |>.trans <| hP 0 (Nat.zero_le _) 0
  refine ⟨16 * (1 + 2 * (4 * P * (2 * π) ^ 2) * exp 4 ^ 2), fun lam => ?_⟩
  -- `φ(u) = η(u) e(-λu)` has `‖D^i φ‖ ≤ K = 4 P (2π)² (1 + |λ|)²` for `i ≤ 2`
  set K : ℝ := 4 * P * (2 * π) ^ 2 * (1 + |lam|) ^ 2 with hK
  set φ : ℝ → ℂ := fun u => (dyadicBump u : ℂ) *
    Complex.exp (2 * π * Complex.I * ((-lam * u : ℝ) : ℂ)) with hφ
  have hφd : ContDiff ℝ ∞ φ :=
    Complex.ofRealCLM.contDiff.comp hηd |>.mul <| Complex.contDiff_exp.comp <| contDiff_const.mul
      <| Complex.ofRealCLM.contDiff.comp <| contDiff_const.mul contDiff_id
  have hφM : ∀ i ≤ 2, ∀ u, ‖iteratedFDeriv ℝ i φ u‖ ≤ K := by
    intro i hi u
    refine norm_iteratedFDeriv_twist_le (Complex.ofRealCLM.contDiff.comp hηd)
      (fun j hj => hP j <| hj.trans hi) (-lam) u |>.trans ?_
    have h1 : 1 ≤ 2 * π * (1 + |lam|) := by nlinarith [two_le_pi, abs_nonneg lam]
    rw [abs_neg]
    calc 2 ^ i * P * (2 * π * (1 + |lam|)) ^ i ≤ 2 ^ 2 * P * (2 * π * (1 + |lam|)) ^ 2 := by
          gcongr
          norm_num
      _ = K := by ring
  have hK0 : 0 ≤ K := norm_nonneg _ |>.trans <| hφM 0 (Nat.zero_le _) 0
  -- `F(z) = φ(e^z)` is supported in `[-4, 4]` with `|F| ≤ 1` and `|F''| ≤ 2 K e^8`
  set F : ℝ → ℂ := φ ∘ exp with hF
  have hFd : ContDiff ℝ ∞ F := hφd.comp contDiff_exp
  have hFs : ∀ z, 4 < |z| → F z = 0 := by
    intro z hz
    have hη : dyadicBump (exp z) = 0 := by
      by_contra h
      have h' := lt_of_dyadicBump_ne_zero h
      rcases lt_abs.1 hz with hz | hz
      · linarith [add_one_le_exp z]
      · have : exp z < 1 := Real.exp_lt_one_iff.2 <| by linarith
        linarith [h'.1]
    simp [hF, hφ, hη]
  have hF0 : ∀ z, ‖F z‖ ≤ 1 := by
    intro z
    simp only [hF, hφ, Function.comp_apply, norm_mul, Complex.norm_exp, Complex.norm_real,
      Real.norm_eq_abs]
    rw [abs_of_nonneg <| dyadicBump_nonneg _]
    simpa using dyadicBump_le_one <| exp z
  have hF2 : ∀ z, ‖iteratedDeriv 2 F z‖ ≤ 2 * K * exp 4 ^ 2 := by
    intro z
    rcases lt_or_ge 4 |z| with hz | hz
    · rw [iteratedDeriv_eq_zero_of_lt_abs hFs 2 z hz, norm_zero]
      positivity
    · rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      have hD : ∀ i, 1 ≤ i → i ≤ 2 → ‖iteratedFDeriv ℝ i exp z‖ ≤ exp 4 ^ i := by
        intro i hi1 _
        rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, iter_deriv_exp,
          Real.norm_eq_abs, abs_of_pos <| exp_pos _]
        exact exp_le_exp.2 (le_abs_self z |>.trans hz) |>.trans
          <| le_self_pow₀ (one_le_exp <| by norm_num) <| by omega
      have h := norm_iteratedFDeriv_comp_le hφd contDiff_exp (by simp) z
        (fun i hi => hφM i hi _) hD
      rwa [Nat.factorial_two, Nat.cast_ofNat] at h
  obtain ⟨hint, hI⟩ := integral_norm_ft_le (hFd.of_le <| by simp) (by norm_num) hFs hF0 hF2
  -- rescale: `g(ξ) = ft F (ξ/(2π)) / (2π)`
  have hpi : (0 : ℝ) < 2 * π := by positivity
  refine ⟨fun ξ => ft F (ξ / (2 * π)) / ((2 * π : ℝ) : ℂ), hint.comp_div hpi.ne' |>.div_const _,
    ?_, fun y hy => ?_⟩
  · have hg : ∫ ξ, ‖ft F (ξ / (2 * π)) / ((2 * π : ℝ) : ℂ)‖ = ∫ ξ, ‖ft F ξ‖ := by
      simp only [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpi]
      rw [integral_div, Measure.integral_comp_div fun ξ => ‖ft F ξ‖, smul_eq_mul, abs_of_pos hpi,
        mul_div_cancel_left₀ _ hpi.ne']
    rw [hg]
    refine hI.trans ?_
    have h1 : 1 ≤ (1 + |lam|) ^ 2 := by nlinarith [abs_nonneg lam]
    have h8 : 0 ≤ 2 * (4 * P * (2 * π) ^ 2) * exp 4 ^ 2 := by positivity
    calc 4 * 4 * (1 + 2 * K * exp 4 ^ 2) =
        16 * (1 + 2 * (4 * P * (2 * π) ^ 2) * exp 4 ^ 2 * (1 + |lam|) ^ 2) := by
          rw [hK]
          ring
      _ ≤ 16 * ((1 + 2 * (4 * P * (2 * π) ^ 2) * exp 4 ^ 2) * (1 + |lam|) ^ 2) := by
          nlinarith
      _ = _ := by ring
  · -- `η(y) e(-λy) = F(log y)`, then invert and substitute `ξ = 2π t`
    have hF' : (dyadicBump y : ℂ) * Complex.exp (-(2 * π * Complex.I * ((lam * y : ℝ) : ℂ))) =
        F (log y) := by
      simp only [hF, hφ, Function.comp_apply, exp_log hy]
      congr 2
      push_cast
      ring
    rw [hF', ← ft_inversion (hFd.of_le <| by simp) hFs <| log y]
    conv_rhs => rw [integral_eq_mul_integral_comp_mul _ hpi]
    rw [← integral_const_mul]
    congr 1 with t
    have hy0 : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
    have hpi' : ((2 * π : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
    dsimp only
    rw [Complex.cpow_def_of_ne_zero hy0, ← Complex.ofReal_log hy.le,
      mul_div_cancel_left₀ _ hpi.ne']
    field_simp
    push_cast
    ring_nf

end Erdos408.OneSided
