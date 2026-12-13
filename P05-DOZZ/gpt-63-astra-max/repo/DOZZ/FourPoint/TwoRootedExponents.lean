/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GMC.BallAnnulus.Ball
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.MeasureTheory.Group.Measure

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set Topology
open scoped Distributions _root_.ENNReal _root_.NNReal

/-! Exact common Gaussian factors for products of retained masses. -/

/-- Integration of an affine exponential against one independent standard Gaussian. -/
theorem lintegral_gaussian_exp (a b : ℝ) :
    (∫⁻ z : ℝ, ENNReal.ofReal (Real.exp (a * z - b)) ∂gaussianReal 0 1) =
      ENNReal.ofReal (Real.exp (a ^ 2 / 2 - b)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (by
    simp_rw [sub_eq_add_neg, Real.exp_add]
    exact (integrable_exp_mul_gaussianReal a).mul_const _)
    (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
  conv_lhs => rhs; rhs; equals fun z => Real.exp (-b) * Real.exp (a * z) =>
    funext z
    rw [← Real.exp_add]
    congr 1
    ring
  rw [integral_const_mul]
  conv_lhs => rhs; rhs; equals Real.exp (a ^ 2 / 2) =>
    change mgf id (gaussianReal 0 1) a = _
    simp [mgf_id_gaussianReal, zero_mul, NNReal.coe_one, one_mul, zero_add]
  rw [← Real.exp_add]
  congr 2
  ring

/-- Pointwise product of Wick factors with possibly different scalar loadings. -/
theorem wick_scalar_product {κ : Type*} [Fintype κ]
    (γ z : ℝ) (c p : κ → ℝ) :
    (∏ k, (ENNReal.ofReal (Real.exp (γ * c k * z - γ ^ 2 * c k ^ 2 / 2))) ^ p k) =
      ENNReal.ofReal (Real.exp
        (γ * (∑ k, p k * c k) * z - γ ^ 2 / 2 * ∑ k, p k * c k ^ 2)) := by
  classical
  simp_rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), Real.rpow_def_of_pos (Real.exp_pos _),
    Real.log_exp]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le), ← Real.exp_sum]
  congr 2
  trans ∑ k, ((γ * z) * (p k * c k) - (γ ^ 2 / 2) * (p k * c k ^ 2))
  · apply Finset.sum_congr rfl
    intro k _
    ring
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

/-- A common independent Gaussian factors a product of arbitrary retained masses. This
identity preserves all cross terms between the scalar loadings. -/
theorem retained_masses_common_scalar_factor
    {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (F : κ → Ω → ℝ≥0∞) (hF : ∀ k, AEMeasurable (F k) P)
    (hfin : ∀ k, ∀ᵐ ω ∂P, F k ω ≠ ⊤) (γ : ℝ) (c p : κ → ℝ) :
    (∫⁻ w : Ω × ℝ, ∏ k,
      (ENNReal.ofReal (Real.exp (γ * c k * w.2 - γ ^ 2 * c k ^ 2 / 2)) * F k w.1) ^ p k
      ∂P.prod (gaussianReal 0 1)) =
      ENNReal.ofReal (Real.exp (γ ^ 2 / 2 *
        ((∑ k, p k * c k) ^ 2 - ∑ k, p k * c k ^ 2))) *
          ∫⁻ ω, ∏ k, F k ω ^ p k ∂P := by
  classical
  let A : Ω → ℝ≥0∞ := fun ω => ∏ k, F k ω ^ p k
  let W : ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (Real.exp
    (γ * (∑ k, p k * c k) * z - γ ^ 2 / 2 * ∑ k, p k * c k ^ 2))
  have hW : Measurable W := by fun_prop
  have he : ∀ᵐ w ∂P.prod (gaussianReal 0 1),
      (∏ k, (ENNReal.ofReal (Real.exp (γ * c k * w.2 - γ ^ 2 * c k ^ 2 / 2)) *
        F k w.1) ^ p k) = A w.1 * W w.2 := by
    filter_upwards [((measurePreserving_fst (μ := P) (ν := gaussianReal 0 1)).quasiMeasurePreserving.ae
      (ae_all_iff.mpr hfin))] with w hw
    simp_rw [ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top (hw _)]
    rw [Finset.prod_mul_distrib, wick_scalar_product]
    exact mul_comm _ _
  rw [lintegral_congr_ae he, lintegral_prod_mul (by fun_prop) hW.aemeasurable]
  rw [lintegral_gaussian_exp]
  conv_lhs => rhs; rhs; rhs; equals γ ^ 2 / 2 * ((∑ k, p k * c k) ^ 2 - ∑ k, p k * c k ^ 2) => ring
  ac_rfl

/-! Multivariate Gaussian comparison with an explicit common-scalar factor. -/

/-- One common Gaussian constant compares products of negative moments. Its factor involves
the square of the sum of all orders, rather than separate squares for independent blocks. -/
theorem retained_fields_multi_negative_compare
    {ΩX ΩY S κ : Type*} [MeasurableSpace ΩX] [MeasurableSpace ΩY]
    [MeasurableSpace S] [Fintype κ]
    (PX : Measure ΩX) (PY : Measure ΩY) (Φ : ΩX → S → ℝ) (Ψ : ΩY → S → ℝ)
    (hΦ : IsCenteredGaussianField PX Φ) (hΨ : IsCenteredGaussianField PY Ψ)
    (ν : Measure S) [IsFiniteMeasure ν]
    (h : κ → S → ℝ≥0) (hh : ∀ k, Measurable (h k))
    (hhb : ∀ k, ∃ c : ℝ≥0, ∀ x, h k x ≤ c)
    (γ C : ℝ) (hC : 0 ≤ C) (q : κ → ℝ) (hq : ∀ k, 0 ≤ q k)
    (hcov : ∀ᵐ xy ∂ν.prod ν,
      ∫ ω, Φ ω xy.1 * Φ ω xy.2 ∂PX ≤
        (∫ ω, Ψ ω xy.1 * Ψ ω xy.2 ∂PY) + C)
    (hdiag : ∀ᵐ x ∂ν, ∫ ω, Φ ω x ^ 2 ∂PX ≤ (∫ ω, Ψ ω x ^ 2 ∂PY) + C) :
    (∫⁻ ω, ∏ k, (fieldChaosMass PX Φ ν (h k) γ ω) ^ (-q k) ∂PX) ≤
      ENNReal.ofReal (Real.exp (γ ^ 2 * C / 2 * ((∑ k, q k) ^ 2 + ∑ k, q k))) *
        ∫⁻ ω, ∏ k, (fieldChaosMass PY Ψ ν (h k) γ ω) ^ (-q k) ∂PY := by
  classical
  /- The finite-measure zero case does not require a nonempty spatial carrier. -/
  have fieldChaosMass_finite_ae (h : S → ℝ≥0) (hh : Measurable h)
      (hhb : ∃ c : ℝ≥0, ∀ x, h x ≤ c) (γ : ℝ) : ∀ᵐ ω ∂PY, fieldChaosMass PY Ψ ν h γ ω ≠ ⊤ := by
    by_cases hν : ν = 0
    · filter_upwards [] with ω
      rw [hν, fieldChaosMass, lintegral_zero_measure]
      exact ENNReal.zero_ne_top
    · have : Nonempty S := by
        obtain ⟨x, _⟩ := nonempty_of_measure_ne_zero (Measure.measure_univ_ne_zero.mpr hν)
        exact ⟨x⟩
      exact centeredGaussianField_fieldChaosMass_ne_top_ae PY Ψ hΨ ⟨ν, inferInstance⟩ h hh hhb γ
  let c := Real.sqrt C
  let Ψc : ΩY × ℝ → S → ℝ := fun w x => Ψ w.1 x + c * w.2
  have hc : c ^ 2 = C := Real.sq_sqrt hC
  have hΨc := independent_common_scalar_add_isCenteredGaussianField PY Ψ hΨ c
  have hcovc (x y : S) :
      (∫ w, Ψc w x * Ψc w y ∂PY.prod (gaussianReal 0 1)) =
        (∫ ω, Ψ ω x * Ψ ω y ∂PY) + C := by
    simpa only [gaussianCovariance, Ψc, hc] using
      gaussianCovariance_field_independent_common_scalar_add PY Ψ hΨ c x y
  have hk := kahane_field_multi_negative_power PX (PY.prod (gaussianReal 0 1)) Φ Ψc
    hΦ hΨc ν h hh hhb γ q hq (by
      filter_upwards [hcov] with xy hxy
      rw [hcovc]
      exact hxy) (by
      filter_upwards [hdiag] with x hx
      simp only [pow_two] at hx ⊢
      rw [hcovc]
      exact hx)
  change (∫⁻ ω, ∏ k, (fieldChaosMass PX Φ ν (h k) γ ω) ^ (-q k) ∂PX) ≤
    ∫⁻ w, ∏ k, (fieldChaosMass (PY.prod (gaussianReal 0 1)) Ψc ν (h k) γ w) ^ (-q k)
      ∂PY.prod (gaussianReal 0 1) at hk
  have : IsProbabilityMeasure PY := (hΨ.2 0 Fin.elim0).1
  let F : κ → ΩY → ℝ≥0∞ := fun k ω => fieldChaosMass PY Ψ ν (h k) γ ω
  have hident (w : ΩY × ℝ) :
      (∏ k, (fieldChaosMass (PY.prod (gaussianReal 0 1)) Ψc ν (h k) γ w) ^ (-q k)) =
        ∏ k, (ENNReal.ofReal (Real.exp (γ * c * w.2 - γ ^ 2 * c ^ 2 / 2)) * F k w.1) ^ (-q k) := by
    apply Finset.prod_congr rfl
    intro k _
    rw [fieldChaosMass_independent_common_scalar_factor PY Ψ hΨ ν (h k) γ c w.1 w.2,
      show γ ^ 2 / 2 * c ^ 2 = γ ^ 2 * c ^ 2 / 2 by ring]
  rw [lintegral_congr hident, retained_masses_common_scalar_factor PY F (fun k =>
    (centeredGaussianField_fieldChaosMass_measurable PY Ψ hΨ ν (h k) (hh k) γ).aemeasurable) (fun k =>
    fieldChaosMass_finite_ae (h k) (hh k) (hhb k) γ) γ
    (fun _ => c) (fun k => -q k)] at hk
  have hsum : (∑ k, -q k * c) = -(∑ k, q k) * c := by
    rw [← Finset.sum_mul, Finset.sum_neg_distrib]
  have hsum2 : (∑ k, -q k * c ^ 2) = -(∑ k, q k) * C := by
    rw [hc, ← Finset.sum_mul, Finset.sum_neg_distrib]
  grind

/-! Independent reference pieces for spatially separated retained masses. -/

/-- Two independent versions of a field, chosen according to a spatial partition. -/
def independent_piece_field {Ω S : Type*}
    (Φ : Ω → S → ℝ) (A : Set S) (w : Ω × Ω) (x : S) : ℝ :=
  A.indicator (Φ w.1) x + Aᶜ.indicator (Φ w.2) x

/-- Independent copies on the two pieces preserve the centered Gaussian field predicate. -/
theorem independent_piece_field_gaussian
    {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (P : Measure Ω) (Φ : Ω → S → ℝ) (hΦ : IsCenteredGaussianField P Φ)
    (A : Set S) (hA : MeasurableSet A) :
    IsCenteredGaussianField (P.prod P) (independent_piece_field Φ A) := by
  refine ⟨?_, ?_⟩
  · have h1 : Measurable (fun w : (Ω × Ω) × S => Φ w.1.1 w.2) :=
      hΦ.1.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    have h2 : Measurable (fun w : (Ω × Ω) × S => Φ w.1.2 w.2) :=
      hΦ.1.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    exact (h1.indicator (measurable_snd hA)).add (h2.indicator (measurable_snd hA.compl))
  · intro n x
    have he : (fun w i => independent_piece_field Φ A w (x i)) =
        fun w i => A.indicator (fun _ => 1) (x i) * Φ w.1 (x i) +
          Aᶜ.indicator (fun _ => 1) (x i) * Φ w.2 (x i) := by
      funext w i
      rw [independent_piece_field, gluedField_indicator_eq_mul,
        gluedField_indicator_eq_mul Aᶜ]
    exact he ▸ isCenteredJointlyGaussian_prod_add P P _ _ (isCenteredJointlyGaussian_coord_mul P _ (hΦ.2 n x)
      (fun i => A.indicator (fun _ => (1 : ℝ)) (x i))) (isCenteredJointlyGaussian_coord_mul P _ (hΦ.2 n x)
      (fun i => Aᶜ.indicator (fun _ => (1 : ℝ)) (x i)))

/-- The within-piece covariance is unchanged and the cross-piece covariance is zero. -/
theorem independent_piece_field_covariance
    {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (P : Measure Ω) (Φ : Ω → S → ℝ) (hΦ : IsCenteredGaussianField P Φ)
    (A : Set S) (x y : S) :
    (∫ w, independent_piece_field Φ A w x * independent_piece_field Φ A w y
      ∂P.prod P) =
      (∫ ω, A.indicator (Φ ω) x * A.indicator (Φ ω) y ∂P) +
        (∫ ω, Aᶜ.indicator (Φ ω) x * Aᶜ.indicator (Φ ω) y ∂P) := by
  have : IsProbabilityMeasure P := (hΦ.2 0 Fin.elim0).1
  exact gaussianCovariance_prod_add P P _ _ _ _
    (gluedField_memLp_indicator hΦ A x) (gluedField_memLp_indicator hΦ A y)
    (gluedField_memLp_indicator hΦ Aᶜ x) (gluedField_memLp_indicator hΦ Aᶜ y)
    (gluedField_integral_indicator hΦ A x) (gluedField_integral_indicator hΦ A y)

/-- Splitting copies across a partition keeps every diagonal variance. -/
theorem independent_piece_field_variance
    {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (P : Measure Ω) (Φ : Ω → S → ℝ) (hΦ : IsCenteredGaussianField P Φ)
    (A : Set S) (x : S) :
    (∫ w, independent_piece_field Φ A w x ^ 2 ∂P.prod P) =
      ∫ ω, Φ ω x ^ 2 ∂P := by
  simp [pow_two, independent_piece_field_covariance P Φ hΦ A x x]
  by_cases hx : x ∈ A
  · simp only [Set.indicator_of_mem hx,
      Set.indicator_of_notMem (show x ∉ Aᶜ from (· hx)), zero_mul, integral_zero, add_zero]
  · simp only [Set.indicator_of_notMem hx,
      Set.indicator_of_mem (show x ∈ Aᶜ from hx), zero_mul, integral_zero, zero_add]

/-- A retained weight supported in the first piece uses precisely the first independent copy. -/
theorem piece_field_mass_first
    {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (P : Measure Ω) (Φ : Ω → S → ℝ) (hΦ : IsCenteredGaussianField P Φ)
    (A : Set S) (ν : Measure S) (h : S → ℝ≥0) (hs : ∀ x, x ∉ A → h x = 0)
    (γ : ℝ) (w : Ω × Ω) :
    fieldChaosMass (P.prod P) (independent_piece_field Φ A) ν h γ w =
      fieldChaosMass P Φ ν h γ w.1 := by
  apply lintegral_congr
  intro x
  rw [independent_piece_field_variance P Φ hΦ A x]
  by_cases hx : x ∈ A
  · simp only [independent_piece_field, Set.indicator_of_mem hx,
      Set.indicator_of_notMem (show x ∉ Aᶜ from (· hx)), add_zero]
  · simp [hs x hx, ENNReal.coe_zero, zero_mul]

/-- A bounded cross-piece covariance gives an upper product bound by independent masses.
The within-piece laws and the common scalar factor appear explicitly. -/
theorem two_retained_blocks_inverse_compare
    {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (P : Measure Ω) (Φ : Ω → S → ℝ) (hΦ : IsCenteredGaussianField P Φ)
    (A : Set S) (hA : MeasurableSet A) (ν : Measure S) [IsFiniteMeasure ν]
    (h₀ h₁ : S → ℝ≥0) (hm₀ : Measurable h₀) (hm₁ : Measurable h₁)
    (hb₀ : ∃ c : ℝ≥0, ∀ x, h₀ x ≤ c) (hb₁ : ∃ c : ℝ≥0, ∀ x, h₁ x ≤ c)
    (hs₀ : ∀ x, x ∉ A → h₀ x = 0) (hs₁ : ∀ x, x ∈ A → h₁ x = 0)
    (γ C a b : ℝ) (hC : 0 ≤ C) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hcross : ∀ᵐ xy ∂ν.prod ν,
      (xy.1 ∈ A ↔ xy.2 ∉ A) → (∫ ω, Φ ω xy.1 * Φ ω xy.2 ∂P) ≤ C) :
    (∫⁻ ω, (fieldChaosMass P Φ ν h₀ γ ω) ^ (-a) *
      (fieldChaosMass P Φ ν h₁ γ ω) ^ (-b) ∂P) ≤
      ENNReal.ofReal (Real.exp (γ ^ 2 * C / 2 * ((a + b) ^ 2 + a + b))) *
        (∫⁻ ω, (fieldChaosMass P Φ ν h₀ γ ω) ^ (-a) ∂P) *
          (∫⁻ ω, (fieldChaosMass P Φ ν h₁ γ ω) ^ (-b) ∂P) := by
  classical
  have : IsProbabilityMeasure P := (hΦ.2 0 Fin.elim0).1
  let Ψ := independent_piece_field Φ A
  have hcov : ∀ᵐ xy ∂ν.prod ν,
      (∫ ω, Φ ω xy.1 * Φ ω xy.2 ∂P) ≤
        (∫ w, Ψ w xy.1 * Ψ w xy.2 ∂P.prod P) + C := by
    filter_upwards [hcross] with xy hxy
    rw [independent_piece_field_covariance P Φ hΦ A xy.1 xy.2]
    by_cases hx : xy.1 ∈ A <;> by_cases hy : xy.2 ∈ A
    · simp only [Set.indicator_of_mem hx, Set.indicator_of_mem hy,
        Set.indicator_of_notMem (show xy.1 ∉ Aᶜ from fun h => h hx),
        Set.indicator_of_notMem (show xy.2 ∉ Aᶜ from fun h => h hy), zero_mul, integral_zero,
        add_zero]
      exact le_add_of_nonneg_right hC
    · simpa only [Set.indicator_of_mem hx, Set.indicator_of_notMem hy,
        Set.indicator_of_notMem (show xy.1 ∉ Aᶜ from fun h => h hx),
        mul_zero, zero_mul, integral_zero, zero_add] using hxy ⟨fun _ => hy, fun _ => hx⟩
    · simpa only [Set.indicator_of_notMem hx, Set.indicator_of_mem,
        Set.indicator_of_notMem (show xy.2 ∉ Aᶜ from (· hy)),
        zero_mul, mul_zero, integral_zero, zero_add] using hxy ⟨fun h => False.elim (hx h), fun h => False.elim (h hy)⟩
    · simp only [Set.indicator_of_notMem hx, Set.indicator_of_notMem hy,
        Set.indicator_of_mem (show xy.1 ∈ Aᶜ from hx),
        Set.indicator_of_mem (show xy.2 ∈ Aᶜ from hy), zero_mul, integral_zero, zero_add]
      exact le_add_of_nonneg_right hC
  have hk := retained_fields_multi_negative_compare P (P.prod P) Φ Ψ hΦ (independent_piece_field_gaussian P Φ hΦ A hA) ν
    ![h₀, h₁] (by intro k; fin_cases k <;> assumption)
    (by intro k; fin_cases k <;> assumption) γ C hC ![a, b]
    (by intro k; fin_cases k <;> assumption) hcov (by
      filter_upwards [] with x
      exact independent_piece_field_variance P Φ hΦ A x ▸ le_add_of_nonneg_right hC)
  simp only [Fin.prod_univ_two, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one] at hk
  have hrhs : (∫⁻ w : Ω × Ω, (fieldChaosMass (P.prod P) Ψ ν h₀ γ w) ^ (-a) *
      (fieldChaosMass (P.prod P) Ψ ν h₁ γ w) ^ (-b) ∂P.prod P) =
        (∫⁻ ω, (fieldChaosMass P Φ ν h₀ γ ω) ^ (-a) ∂P) *
          (∫⁻ ω, (fieldChaosMass P Φ ν h₁ γ ω) ^ (-b) ∂P) := by
    /- A retained weight supported in the second piece uses precisely the second independent copy. -/
    have piece_field_mass_second (γ : ℝ) (w : Ω × Ω) :
        fieldChaosMass (P.prod P) (independent_piece_field Φ A) ν h₁ γ w =
          fieldChaosMass P Φ ν h₁ γ w.2 := by
      apply lintegral_congr
      intro x
      rw [independent_piece_field_variance P Φ hΦ A x]
      by_cases hx : x ∈ A
      · simp [hs₁ x hx, ENNReal.coe_zero, zero_mul]
      · simp only [independent_piece_field, Set.indicator_of_notMem hx,
          Set.indicator_of_mem (show x ∈ Aᶜ from hx), zero_add]
    dsimp only [Ψ]
    simp_rw [piece_field_mass_first P Φ hΦ A ν h₀ hs₀,
      piece_field_mass_second]
    exact lintegral_prod_mul ((centeredGaussianField_fieldChaosMass_measurable P Φ hΦ ν h₀ hm₀ γ).aemeasurable.pow_const _) ((centeredGaussianField_fieldChaosMass_measurable P Φ hΦ ν h₁ hm₁ γ).aemeasurable.pow_const _)
  rw [hrhs] at hk
  simpa [mul_assoc, add_assoc] using hk

end DOZZ.Proofs

namespace DOZZ.Proofs

open MeasureTheory _root_.Metric _root_.Set
open scoped _root_.ENNReal _root_.NNReal

/-! Positive planar kernels controlling the two near-diagonal fusion sectors. -/

/-- Translation preserves the radial positive integral on a disk. -/
theorem translated_ball_rpow_integral (u : ℂ) (R b : ℝ) :
    (∫⁻ v in Metric.ball u R, ENNReal.ofReal (‖u - v‖ ^ b)) =
      ∫⁻ v in Metric.ball (0 : ℂ) R, ENNReal.ofReal (‖v‖ ^ b) := by
  let f : ℂ → ℝ≥0∞ := (Metric.ball u R).indicator (fun v => ENNReal.ofReal (‖u - v‖ ^ b))
  have hf : Measurable f := (ENNReal.measurable_ofReal.comp
    ((measurable_const.sub measurable_id).norm.pow_const b)).indicator measurableSet_ball
  have hcomp : (fun x => f (x + u)) =
      (Metric.ball 0 R).indicator (fun x => ENNReal.ofReal (‖x‖ ^ b)) := by
    funext x
    have hsub : u - (x + u) = -x := by abel
    have hmem : x + u ∈ Metric.ball u R ↔ x ∈ Metric.ball 0 R := by
      simp
    by_cases hx : x ∈ Metric.ball 0 R
    · simp [f, Set.indicator_of_mem (hmem.mpr hx), Set.indicator_of_mem hx, hsub, norm_neg]
    · simp [f, Set.indicator_of_notMem (hmem.not.mpr hx), Set.indicator_of_notMem hx]
  have h := (measurePreserving_add_right volume u).lintegral_comp hf
  rw [show (fun x : ℂ => f (x + u)) = _ from hcomp] at h
  dsimp only [f] at h
  rw [lintegral_indicator measurableSet_ball, lintegral_indicator measurableSet_ball] at h
  exact h.symm

end DOZZ.Proofs

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set TopologicalSpace Topology
open scoped Distributions _root_.ENNReal _root_.NNReal

/-! The sharp planar tail power, obtained by Haar dilation. -/

/-- Exact dilation of a radial tail. The factor is the planar Jacobian times the radial power. -/
theorem planar_radial_tail_scale (a ρ : ℝ) (hρ : 0 < ρ) :
    (∫⁻ x : ℂ in (Metric.ball 0 ρ)ᶜ, ENNReal.ofReal (‖x‖ ^ a)) =
      ENNReal.ofReal (ρ ^ (a + 2)) *
        ∫⁻ x : ℂ in (Metric.ball 0 1)ᶜ, ENNReal.ofReal (‖x‖ ^ a) := by
  let F : ℂ → ℝ≥0∞ := ((Metric.ball 0 ρ)ᶜ).indicator (fun x => ENNReal.ofReal (‖x‖ ^ a))
  have hf : Measurable F := (ENNReal.measurable_ofReal.comp (measurable_norm.pow_const a)).indicator measurableSet_ball.compl
  have hcomp : (fun x : ℂ => F (ρ • x)) =
      fun x => ENNReal.ofReal (ρ ^ a) * ((Metric.ball 0 1)ᶜ).indicator (fun y => ENNReal.ofReal (‖y‖ ^ a)) x := by
    funext x
    have hn : ‖ρ • x‖ = ρ * ‖x‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ]
    have hm : ρ • x ∈ (Metric.ball 0 ρ)ᶜ ↔ x ∈ (Metric.ball 0 1)ᶜ := by
      simp only [mem_compl_iff, Metric.mem_ball, dist_zero_right, hn]
      apply not_congr
      constructor
      · intro hh
        nlinarith
      · intro hh
        nlinarith
    by_cases hx : x ∈ (Metric.ball 0 1)ᶜ
    · simp only [F, Set.indicator_of_mem (hm.mpr hx), Set.indicator_of_mem hx, hn,
        Real.mul_rpow hρ.le (norm_nonneg _), ENNReal.ofReal_mul (Real.rpow_nonneg hρ.le _)]
    · simp only [F, Set.indicator_of_notMem (hm.not.mpr hx), Set.indicator_of_notMem hx, mul_zero]
  have hchange := lintegral_map (μ := (volume : Measure ℂ)) hf (measurable_const_smul ρ)
  rw [Measure.map_addHaar_smul volume hρ.ne', lintegral_smul_measure, Complex.finrank_real_complex, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hρ))] at hchange
  change ENNReal.ofReal ((ρ ^ 2)⁻¹) * (∫⁻ x, F x) = _ at hchange
  rw [hcomp, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_indicator measurableSet_ball.compl] at hchange
  calc
    _ = ENNReal.ofReal (ρ ^ 2) * (ENNReal.ofReal ((ρ ^ 2)⁻¹) * ∫⁻ x, F x) := by rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg ρ),
                                                                                  mul_inv_cancel₀ (pow_ne_zero _ hρ.ne'), ENNReal.ofReal_one, one_mul,
                                                                                  lintegral_indicator measurableSet_ball.compl]
    _ = ENNReal.ofReal (ρ ^ 2) * (ENNReal.ofReal (ρ ^ a) * ∫⁻ x in (Metric.ball (0 : ℂ) 1)ᶜ, ENNReal.ofReal (‖x‖ ^ a)) := by
      simp [F, lintegral_indicator measurableSet_ball.compl, hchange]
  rw [← mul_assoc, show ENNReal.ofReal (ρ ^ 2) * ENNReal.ofReal (ρ ^ a) = ENNReal.ofReal (ρ ^ (a + 2)) by
    rw [← ENNReal.ofReal_mul (sq_nonneg ρ), ← Real.rpow_natCast, ← Real.rpow_add hρ]
    congr 2
    ring]

/-- A finite constant before every positive radius, with the literal tail exponent a+2. -/
theorem planar_radial_tail_bound (a : ℝ) (ha : a < -2) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : ℝ, 0 < ρ →
      (∫⁻ x : ℂ in (Metric.ball 0 ρ)ᶜ, ENNReal.ofReal (‖x‖ ^ a)) ≤ ENNReal.ofReal (C * ρ ^ (a + 2)) := by
  let J := ∫⁻ x : ℂ in (Metric.ball 0 1)ᶜ, ENNReal.ofReal (‖x‖ ^ a)
  have hJ : J < ⊤ := by
    simpa only [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] using
      (hasFiniteIntegral_iff_norm _).mp ((integrableOn_norm_rpow_ball_compl_iff a 1 zero_lt_one).mpr ha).hasFiniteIntegral
  refine ⟨J.toReal + 1, by positivity, ?_⟩
  intro ρ hρ
  rw [planar_radial_tail_scale a ρ hρ]
  calc
    _ ≤ ENNReal.ofReal (ρ ^ (a + 2)) * ENNReal.ofReal (J.toReal + 1) := mul_le_mul' le_rfl (by
      exact le_of_eq_of_le (ENNReal.ofReal_toReal hJ.ne).symm (ENNReal.ofReal_le_ofReal (by linarith)))
    _ = _ := by rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hρ.le _), mul_comm]

/-! The sharp planar tail power, obtained by Haar dilation. -/

/-- Exact dilation of a radial disk. The factor is the planar Jacobian times the radial power. -/
theorem planar_radial_ball_scale (a ρ : ℝ) (hρ : 0 < ρ) :
    (∫⁻ x : ℂ in Metric.ball 0 ρ, ENNReal.ofReal (‖x‖ ^ a)) =
      ENNReal.ofReal (ρ ^ (a + 2)) *
        ∫⁻ x : ℂ in (Metric.ball 0 1), ENNReal.ofReal (‖x‖ ^ a) := by
  let F : ℂ → ℝ≥0∞ := (Metric.ball 0 ρ).indicator (fun x => ENNReal.ofReal (‖x‖ ^ a))
  have hf : Measurable F := (ENNReal.measurable_ofReal.comp (measurable_norm.pow_const a)).indicator measurableSet_ball
  have hcomp : (fun x => F (ρ • x)) =
      fun x => ENNReal.ofReal (ρ ^ a) * (Metric.ball 0 1).indicator (fun y => ENNReal.ofReal (‖y‖ ^ a)) x := by
    funext x
    have hn : ‖ρ • x‖ = ρ * ‖x‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ]
    have hm : ρ • x ∈ Metric.ball 0 ρ ↔ x ∈ Metric.ball 0 1 := by
      simp only [Metric.mem_ball, dist_zero_right, hn]
      constructor
      · intro hh
        nlinarith
      · intro hh
        nlinarith
    by_cases hx : x ∈ Metric.ball 0 1
    · simp only [F, Set.indicator_of_mem (hm.mpr hx), Set.indicator_of_mem hx, hn,
        Real.mul_rpow hρ.le (norm_nonneg _), ENNReal.ofReal_mul (Real.rpow_nonneg hρ.le _)]
    · simp only [F, Set.indicator_of_notMem (hm.not.mpr hx), Set.indicator_of_notMem hx, mul_zero]
  have hchange := lintegral_map (μ := (volume : Measure ℂ)) hf (measurable_const_smul ρ)
  rw [Measure.map_addHaar_smul volume hρ.ne', lintegral_smul_measure, Complex.finrank_real_complex, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hρ))] at hchange
  change ENNReal.ofReal ((ρ ^ 2)⁻¹) * (∫⁻ x, F x) = _ at hchange
  rw [hcomp, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_indicator measurableSet_ball] at hchange
  calc
    _ = ENNReal.ofReal (ρ ^ 2) * (ENNReal.ofReal ((ρ ^ 2)⁻¹) * ∫⁻ x, F x) := by rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg ρ),
                                                                                  mul_inv_cancel₀ (pow_ne_zero _ hρ.ne'), ENNReal.ofReal_one, one_mul,
                                                                                  lintegral_indicator measurableSet_ball]
    _ = ENNReal.ofReal (ρ ^ 2) * (ENNReal.ofReal (ρ ^ a) * ∫⁻ x in Metric.ball (0 : ℂ) 1, ENNReal.ofReal (‖x‖ ^ a)) := by
      simp [F, lintegral_indicator measurableSet_ball, hchange]
  rw [← mul_assoc, show ENNReal.ofReal (ρ ^ 2) * ENNReal.ofReal (ρ ^ a) = ENNReal.ofReal (ρ ^ (a + 2)) by
    rw [← ENNReal.ofReal_mul (sq_nonneg ρ), ← Real.rpow_natCast, ← Real.rpow_add hρ]
    congr 2
    ring]

/-- The translated radial disk has its exact integrable power, uniformly before the radius. -/
theorem planar_radial_ball_bound (a : ℝ) (ha : -2 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, ∀ ρ : ℝ, 0 < ρ →
      (∫⁻ x : ℂ in Metric.ball z ρ, ENNReal.ofReal (‖x - z‖ ^ a)) ≤ ENNReal.ofReal (C * ρ ^ (a + 2)) := by
  let J := ∫⁻ x : ℂ in Metric.ball 0 1, ENNReal.ofReal (‖x‖ ^ a)
  have hJ : J < ⊤ := by
    simpa only [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] using
      (hasFiniteIntegral_iff_norm _).mp ((integrableOn_norm_rpow_ball_iff a 1 zero_lt_one).mpr ha).hasFiniteIntegral
  refine ⟨J.toReal + 1, by positivity, ?_⟩
  intro z ρ hρ
  simp_rw [norm_sub_rev _ z]
  rw [translated_ball_rpow_integral, planar_radial_ball_scale a ρ hρ]
  calc
    _ ≤ ENNReal.ofReal (ρ ^ (a + 2)) * ENNReal.ofReal (J.toReal + 1) := mul_le_mul' le_rfl (by
      exact le_of_eq_of_le (ENNReal.ofReal_toReal hJ.ne).symm (ENNReal.ofReal_le_ofReal (by linarith)))
    _ = _ := by rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hρ.le _), mul_comm]

/-! Combining coincident insertions at zero, with atoms of the GMC at both roots ruled out. -/

/-- A deterministic positive-base Coulomb weight combines its two finite roots. -/
theorem three_weight_eq (n a b c d e : ℝ)
    (hn : 0 < n) (ha : 0 < a) (hb : 0 < b) :
    (n / a) ^ c * (n / b) ^ d * n ^ e = n ^ (c + d + e) / (a ^ c * b ^ d) := by
  rw [Real.div_rpow hn.le ha.le, Real.div_rpow hn.le hb.le,
    Real.rpow_add hn (c + d) e, Real.rpow_add hn c d]
  field_simp

/-- The literal Coulomb mass at coincident zero insertions equals rho for an atomless measure. -/
theorem coulombMass_at_zero_eq_rho (γ χ α₁ α₂ α₃ : ℝ) (M : Measure ℂ)
    (h0 : M {0} = 0) (h1 : M {1} = 0) :
    coulombMass γ M ![-χ, α₁, α₂] ![0, 0, 1] α₃ = rho γ M (α₁ - χ) α₂ α₃ := by
  have hn0 : ∀ᵐ x ∂M, x ≠ 0 := by apply ae_iff.mpr; simpa using h0
  have hn1 : ∀ᵐ x ∂M, x ≠ 1 := by apply ae_iff.mpr; simpa using h1
  apply lintegral_congr_ae
  filter_upwards [hn0, hn1] with x hx0 hx1
  have hn : 0 < normPlus x := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have ha := norm_pos_iff.mpr hx0
  have hb := norm_pos_iff.mpr (sub_ne_zero.mpr hx1)
  have hbase := div_pos hn ha
  have hbase1 := div_pos hn hb
  simp only [Fin.prod_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Fin.prod_univ_zero, mul_one, sub_zero]
  change ((ENNReal.ofReal (normPlus x / ‖x‖)) ^ (γ * -χ) *
      ((ENNReal.ofReal (normPlus x / ‖x‖)) ^ (γ * α₁) *
      (ENNReal.ofReal (normPlus x / ‖x - 1‖)) ^ (γ * α₂))) *
      (ENNReal.ofReal (normPlus x)) ^ (γ * α₃) = _
  rw [← mul_assoc, ENNReal.ofReal_rpow_of_pos hbase, ENNReal.ofReal_rpow_of_pos hbase,
    ENNReal.ofReal_rpow_of_pos hbase1, ENNReal.ofReal_rpow_of_pos hn,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hbase.le _),
    ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hbase.le _)
      (Real.rpow_nonneg hbase.le _)),
    ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (Real.rpow_nonneg hbase.le _)
      (Real.rpow_nonneg hbase.le _)) (Real.rpow_nonneg hbase1.le _)),
    ← Real.rpow_add hbase]
  conv_lhs => rhs; lhs; lhs; rhs; equals γ * (α₁ - χ) => ring
  congr 1
  rw [three_weight_eq _ _ _ _ _ _ hn ha hb]
  congr 2
  ring

/-- Fusing the degenerate insertion at zero changes the first three-point charge by `-χ`
([KRV, (Fundrelation1)]). -/
theorem _root_.DOZZ.fourPointT_zero_eq_structureConstant {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (M : Ω → Measure ℂ) (γ μ χ α₁ α₂ α₃ : ℝ)
    (hγ : 0 < γ) (hγ₂ : γ < 2) (hμ : 0 < μ)
    (hα₁ : α₁ - χ < Q γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ)
    (hs : 2 * Q γ < α₁ + α₂ + α₃ - χ)
    (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M) :
    fourPointT P M γ μ (-χ) α₁ α₂ α₃ 0 =
      structureConstant P M γ μ (α₁ - χ) α₂ α₃ := by
  have _hDomain : 0 < μ ∧ α₁ - χ < Q γ ∧ α₂ < Q γ ∧ α₃ < Q γ ∧
      2 * Q γ < α₁ + α₂ + α₃ - χ := ⟨hμ, hα₁, hα₂, hα₃, hs⟩
  unfold fourPointT structureConstant
  rw [show fourPointSExp γ (-χ) α₁ α₂ α₃ = sExp γ (α₁ - χ) α₂ α₃ by
    unfold fourPointSExp sExp
    congr 1
    ring]
  congr 2
  apply lintegral_congr_ae
  filter_upwards [(by
    filter_upwards [gmc_atomless_at_root_of_isGMCOf P X hX γ hγ hγ₂ M hM 0,
      gmc_atomless_at_root_of_isGMCOf P X hX γ hγ hγ₂ M hM 1] with ω h0 h1
    exact coulombMass_at_zero_eq_rho γ χ α₁ α₂ α₃ _ h0 h1)] with ω hω
  exact congrArg (ENNReal.rpow · (-sExp γ (α₁ - χ) α₂ α₃)) hω

/-! Fatou passage for a product of retained masses, without assuming independence. -/

/-- Two convergence-in-measure statements share an almost surely convergent subsequence. -/
theorem two_mass_fatou
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (f₀ f₁ : ℕ → Ω → ℝ) (g₀ g₁ : Ω → ℝ) (p q : ℝ)
    (hf₀ : TendstoInMeasure P f₀ atTop g₀) (hf₁ : TendstoInMeasure P f₁ atTop g₁)
    (hmeas : ∀ n, AEMeasurable
      (fun ω => ENNReal.ofReal (f₀ n ω) ^ p * ENNReal.ofReal (f₁ n ω) ^ q) P)
    (hg₀ : ∀ᵐ ω ∂P, 0 < g₀ ω) (hg₁ : ∀ᵐ ω ∂P, 0 < g₁ ω)
    (R : ℕ → ℝ≥0∞) (C : ℝ≥0∞) (hR : Tendsto R atTop (nhds C))
    (hbound : ∀ n,
      (∫⁻ ω, ENNReal.ofReal (f₀ n ω) ^ p * ENNReal.ofReal (f₁ n ω) ^ q ∂P) ≤ R n) :
    (∫⁻ ω, ENNReal.ofReal (g₀ ω) ^ p * ENNReal.ofReal (g₁ ω) ^ q ∂P) ≤ C := by
  obtain ⟨s, hs, hsub₀⟩ := hf₀.exists_seq_tendsto_ae
  obtain ⟨t, ht, hsub₁⟩ := (hf₁.comp hs.tendsto_atTop).exists_seq_tendsto_ae
  let ns : ℕ → ℕ := fun n => s (t n)
  let F : ℕ → Ω → ℝ≥0∞ := fun n ω =>
    ENNReal.ofReal (f₀ (ns n) ω) ^ p * ENNReal.ofReal (f₁ (ns n) ω) ^ q
  have hlim : ∀ᵐ ω ∂P, liminf (F · ω) atTop =
      ENNReal.ofReal (g₀ ω) ^ p * ENNReal.ofReal (g₁ ω) ^ q := by
    filter_upwards [hsub₀, hsub₁, hg₀, hg₁] with ω h₀ h₁ hg₀ hg₁
    exact (ENNReal.Tendsto.mul (ENNReal.continuous_rpow_const.continuousAt.tendsto.comp
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (h₀.comp ht.tendsto_atTop))) (Or.inr (ENNReal.rpow_ne_top_of_ne_zero (ENNReal.ofReal_pos.mpr hg₁).ne' ENNReal.ofReal_ne_top)) (ENNReal.continuous_rpow_const.continuousAt.tendsto.comp
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp h₁)) (Or.inr (ENNReal.rpow_ne_top_of_ne_zero (ENNReal.ofReal_pos.mpr hg₀).ne' ENNReal.ofReal_ne_top))).liminf_eq
  rw [lintegral_congr_ae (hlim.mono fun _ h => h.symm)]
  refine le_trans (lintegral_liminf_le' (fun n => hmeas _)) ?_
  exact le_of_le_of_eq (Filter.liminf_le_liminf (Eventually.of_forall fun n => hbound _)) (hR.comp (hs.tendsto_atTop.comp ht.tendsto_atTop)).liminf_eq

/-- Indicator weights retain exactly the original restricted field mass. -/
theorem fieldChaosMass_indicator
    {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (P : Measure Ω) (Φ : Ω → S → ℝ) (ν : Measure S)
    (A U : Set S) (hA : MeasurableSet A) (hAU : A ⊆ U) (γ : ℝ) (ω : Ω) :
    fieldChaosMass P Φ (ν.restrict U) (A.indicator (fun _ => (1 : ℝ≥0))) γ ω =
      fieldChaosMass P Φ (ν.restrict A) (fun _ => 1) γ ω := by
  unfold fieldChaosMass
  conv_lhs => rhs; equals A.indicator (fun x => ENNReal.ofReal
    (Real.exp (γ * Φ ω x - γ ^ 2 / 2 * ∫ ω', Φ ω' x ^ 2 ∂P))) =>
    funext x
    by_cases hx : x ∈ A
    · simp [Set.indicator_of_mem hx, ENNReal.coe_one, one_mul]
    · simp [Set.indicator_of_notMem hx, ENNReal.coe_zero, zero_mul]
  rw [lintegral_indicator hA, Measure.restrict_restrict hA, inter_eq_left.mpr hAU]
  simp

/-! Covariance and inverse-product bounds for two geometrically separated retained disks. -/

/-- The separation margin of the centers survives throughout the two open disks. -/
theorem retained_disk_separation (u v x y : ℂ) (ρ σ d : ℝ)
    (hsep : ρ + σ + d ≤ ‖u - v‖)
    (hx : x ∈ Metric.ball u ρ) (hy : y ∈ Metric.ball v σ) : d ≤ ‖x - y‖ := by
  have hx' := hx
  simp [Metric.mem_ball, dist_eq_norm] at hx'
  have hy' : ‖y - v‖ < σ := by simpa [Metric.mem_ball, dist_eq_norm] using hy
  have hn := (norm_add_le (u - x + (x - y)) (y - v)).trans
    (add_le_add (norm_add_le _ (x - y)) le_rfl)
  conv at hn => lhs; rhs; equals u - v =>
    symm
    abel
  rw [norm_sub_rev u x] at hn
  linarith

/-- Bounded charts and a positive spatial gap give one covariance constant for every cutoff. -/
theorem circle_cross_covariance_bound
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (L d r : ℝ) (hL : 0 ≤ L) (hd : 0 < d) (hr : 0 ≤ r)
    (x y : ℂ) (hx : ‖x‖ ≤ L) (hy : ‖y‖ ≤ L) (hxy : d ≤ ‖x - y‖) :
    (∫ ω, Xc ω x r * Xc ω y r ∂P) ≤
      max 0 (Real.log (1 / d) + gmcCircleChartRemainder L) := by
  have hb := circleField_covariance_le_log P X hX Xc hXc L r hL hr x y hx hy
  have hmax : d ≤ max ‖x - y‖ (Real.exp (-r)) := hxy.trans (le_max_left _ _)
  have hsum := add_le_add (Real.log_le_log (one_div_pos.mpr (lt_of_lt_of_le hd hmax)) (one_div_le_one_div_of_le hd hmax)) (le_refl (Real.log 3 + 2 * Real.log (1 + L)))
  exact (hb.trans (by assumption)).trans
    (le_max_right _ _)

/-- The retained-annulus comparison on the supplied chaos: two separated retained disks
have joint inverse moments bounded by their marginal moments and one geometric Gaussian factor.
The radii may shrink; the separation and chart constants precede them. -/
theorem joint_retained_annuli_inverse_bound
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (u v : ℂ) (ρ σ L d a b : ℝ) (hρ : 0 < ρ) (hσ : 0 < σ)
    (hρ8 : ρ ≤ 1 / 8) (hσ8 : σ ≤ 1 / 8)
    (hL : 0 ≤ L) (hd : 0 < d) (hu : ‖u‖ + ρ ≤ L) (hv : ‖v‖ + σ ≤ L)
    (hsep : ρ + σ + d ≤ ‖u - v‖) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∫⁻ ω, M ω (Metric.ball u ρ) ^ (-a) * M ω (Metric.ball v σ) ^ (-b) ∂P) ≤
      ENNReal.ofReal (Real.exp (γ ^ 2 *
        max 0 (Real.log (1 / d) + gmcCircleChartRemainder L) / 2 *
          ((a + b) ^ 2 + a + b))) *
        gmcMassMoment P M (Metric.ball u ρ) (-a) *
          gmcMassMoment P M (Metric.ball v σ) (-b) := by
  obtain ⟨Xc, hXc, -⟩ := hM.2
  let A := Metric.ball u ρ
  let B := Metric.ball v σ
  let K : ℝ≥0∞ := ENNReal.ofReal (Real.exp (γ ^ 2 *
    max 0 (Real.log (1 / d) + gmcCircleChartRemainder L) / 2 * ((a + b) ^ 2 + a + b)))
  let f₀ : ℕ → Ω → ℝ := fun n ω => (regularizedGMC P Xc γ n ω A).toReal
  let f₁ : ℕ → Ω → ℝ := fun n ω => (regularizedGMC P Xc γ n ω B).toReal
  let g₀ : Ω → ℝ := fun ω => (M ω A).toReal
  let g₁ : Ω → ℝ := fun ω => (M ω B).toReal
  have hcrit : 0 < 4 / γ ^ 2 := div_pos (by norm_num) (sq_pos_of_pos hγ)
  have hp₀ := lt_of_le_of_lt (neg_nonpos.mpr ha) hcrit
  have hp₁ := lt_of_le_of_lt (neg_nonpos.mpr hb) hcrit
  have hma := gmc_ball_moment_lt_top_any_center P X hX γ hγ hγ2 M hM u ρ hρ hρ8 (-a) hp₀
  have hmb := gmc_ball_moment_lt_top_any_center P X hX γ hγ hγ2 M hM v σ hσ hσ8 (-b) hp₁
  let R : ℕ → ℝ≥0∞ := fun n =>
    K * gmcMassMoment P (regularizedGMC P Xc γ n) A (-a) *
      gmcMassMoment P (regularizedGMC P Xc γ n) B (-b)
  have hmeas (n : ℕ) : AEMeasurable
      (fun ω => ENNReal.ofReal (f₀ n ω) ^ (-a) * ENNReal.ofReal (f₁ n ω) ^ (-b)) P := ((ENNReal.measurable_ofReal.comp (measurable_regularizedGMC_apply_toReal P X hX Xc hXc γ n A
    Metric.isOpen_ball.measurableSet)).pow_const _).aemeasurable.mul
    ((ENNReal.measurable_ofReal.comp (measurable_regularizedGMC_apply_toReal P X hX Xc hXc γ n B
      Metric.isOpen_ball.measurableSet)).pow_const _).aemeasurable
  have hbound (n : ℕ) :
      (∫⁻ ω, ENNReal.ofReal (f₀ n ω) ^ (-a) * ENNReal.ofReal (f₁ n ω) ^ (-b) ∂P) ≤ R n := by
    /- Cutoff joint inverse moments decouple at a cost independent of either retained radius. -/
    have joint_retained_disks_cutoff_inverse_bound :
        (∫⁻ ω, (regularizedGMC P Xc γ n ω (Metric.ball u ρ)) ^ (-a) *
          (regularizedGMC P Xc γ n ω (Metric.ball v σ)) ^ (-b) ∂P) ≤
          ENNReal.ofReal (Real.exp (γ ^ 2 *
            max 0 (Real.log (1 / d) + gmcCircleChartRemainder L) / 2 *
              ((a + b) ^ 2 + a + b))) *
            gmcMassMoment P (regularizedGMC P Xc γ n) (Metric.ball u ρ) (-a) *
              gmcMassMoment P (regularizedGMC P Xc γ n) (Metric.ball v σ) (-b) := by
      classical
      let A := Metric.ball u ρ
      let B := Metric.ball v σ
      let U := A ∪ B
      have hA : MeasurableSet A := Metric.isOpen_ball.measurableSet
      have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
      have hU : MeasurableSet U := hA.union hB
      let ν := gmcReferenceMeasure.restrict U
      have : IsFiniteMeasure gmcReferenceMeasure := ⟨gmcReferenceMeasure_univ_ne_top.lt_top⟩
      have : IsFiniteMeasure ν := inferInstance
      let h₀ : ℂ → ℝ≥0 := A.indicator (fun _ => 1)
      let h₁ : ℂ → ℝ≥0 := B.indicator (fun _ => 1)
      have hm₀ : Measurable h₀ := measurable_const.indicator hA
      have hm₁ : Measurable h₁ := measurable_const.indicator hB
      have hbound (D : Set ℂ) : ∃ c : ℝ≥0, ∀ x, D.indicator (fun _ => 1) x ≤ c := by
        refine ⟨1, ?_⟩
        intro x
        by_cases hx : x ∈ D
        · simp [Set.indicator_of_mem hx]
        · simp [Set.indicator_of_notMem hx, zero_le]
      have hs₀ : ∀ x, x ∉ A → h₀ x = 0 := fun x hx => Set.indicator_of_notMem hx _
      have hs₁ : ∀ x, x ∈ A → h₁ x = 0 := by
        intro x hx
        apply Set.indicator_of_notMem
        intro hxB
        have h := retained_disk_separation u v x x ρ σ d hsep hx hxB
        rw [sub_self, norm_zero] at h
        exact not_le_of_gt hd h
      let Φ : Ω → ℂ → ℝ := fun ω x => Xc ω x n
      have hΦ := circleAverage_isCenteredGaussianField P X hX Xc hXc n
      have hcross : ∀ᵐ xy ∂ν.prod ν, (xy.1 ∈ A ↔ xy.2 ∉ A) →
          (∫ ω, Φ ω xy.1 * Φ ω xy.2 ∂P) ≤
            max 0 (Real.log (1 / d) + gmcCircleChartRemainder L) := by
        conv_rhs => rhs; rw [Measure.prod_restrict]
        filter_upwards [ae_restrict_mem (hU.prod hU)] with xy hxy
        intro hdifferent
        have hn (x : ℂ) (hx : x ∈ U) : ‖x‖ ≤ L := by
          rcases hx with hx | hx
          · have hxr := hx
            simp [A, Metric.mem_ball, dist_eq_norm] at hxr
            have hnorm := norm_add_le (x - u) u
            rw [sub_add_cancel] at hnorm
            linarith
          · have hxr := hx
            simp [B, Metric.mem_ball, dist_eq_norm] at hxr
            have hnorm := norm_add_le (x - v) v
            rw [sub_add_cancel] at hnorm
            linarith
        apply circle_cross_covariance_bound P X hX Xc hXc L d n hL hd (Nat.cast_nonneg n)
          _ _ (hn _ hxy.1) (hn _ hxy.2)
        by_cases hx : xy.1 ∈ A
        · have hy := hxy.2.resolve_left (hdifferent.mp hx)
          exact retained_disk_separation u v _ _ ρ σ d hsep hx hy
        · have hy := by_contra fun h => hx (hdifferent.mpr h)
          rw [norm_sub_rev]
          exact retained_disk_separation u v _ _ ρ σ d hsep hy (hxy.1.resolve_left hx)
      have hk := two_retained_blocks_inverse_compare P Φ hΦ A hA ν h₀ h₁ hm₀ hm₁
        (hbound A) (hbound B) hs₀ hs₁ γ _ a b (le_max_left _ _) ha hb hcross
      have hm0 (ω : Ω) : fieldChaosMass P Φ ν h₀ γ ω =
          regularizedGMC P Xc γ n ω A := by
        rw [fieldChaosMass_indicator P Φ gmcReferenceMeasure A U hA subset_union_left,
          ← regularizedGMC_apply_eq_fieldChaosMass P X hX Xc hXc γ n A hA ω]
      have hm1 (ω : Ω) : fieldChaosMass P Φ ν h₁ γ ω =
          regularizedGMC P Xc γ n ω B := by
        rw [fieldChaosMass_indicator P Φ gmcReferenceMeasure B U hB subset_union_right,
          ← regularizedGMC_apply_eq_fieldChaosMass P X hX Xc hXc γ n B hB ω]
      simp_rw [hm0, hm1] at hk
      exact hk
    have he : (fun ω => (ENNReal.ofReal (f₀ n ω)) ^ (-a) * (ENNReal.ofReal (f₁ n ω)) ^ (-b)) =ᵐ[P]
        fun ω => (regularizedGMC P Xc γ n ω A) ^ (-a) * (regularizedGMC P Xc γ n ω B) ^ (-b) := by
      filter_upwards [regularizedGMC_finite_ae P X hX Xc hXc γ n] with ω hω
      let _ := hω
      simp [f₀, f₁, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact lintegral_congr_ae he ▸ joint_retained_disks_cutoff_inverse_bound
  have hfatou := two_mass_fatou P f₀ f₁ g₀ g₁ (-a) (-b) (regularizedGMC_mass_toReal_tendstoInMeasure P X hX γ hγ hγ2 M hM Xc hXc A
    Metric.isOpen_ball.measurableSet _ (ball_subset_closedBall_norm_add u ρ)) (regularizedGMC_mass_toReal_tendstoInMeasure P X hX γ hγ hγ2 M hM Xc hXc B
    Metric.isOpen_ball.measurableSet _ (ball_subset_closedBall_norm_add v σ)) hmeas (by
    filter_upwards [gmc_ball_mass_pos_ae P X hX γ hγ hγ2 M hM u ρ hρ] with ω hω
    let _ := hM.1 ω
    exact ENNReal.toReal_pos hω.ne' (measure_ne_top _ _)) (by
    filter_upwards [gmc_ball_mass_pos_ae P X hX γ hγ hγ2 M hM v σ hσ] with ω hω
    let _ := hM.1 ω
    exact ENNReal.toReal_pos hω.ne' (measure_ne_top _ _))
    R _ (ENNReal.Tendsto.mul
      (ENNReal.Tendsto.mul tendsto_const_nhds (Or.inr hma.ne) (gmc_ball_moment_tendsto P X hX γ hγ hγ2 M hM Xc hXc u ρ hρ hρ8 (-a) hp₀) (Or.inr ENNReal.ofReal_ne_top))
      (Or.inr hmb.ne) (gmc_ball_moment_tendsto P X hX γ hγ hγ2 M hM Xc hXc v σ hσ hσ8 (-b) hp₁) (Or.inr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hma.ne))) hbound
  conv at hfatou => lhs; rhs; equals fun ω => M ω A ^ (-a) * M ω B ^ (-b) =>
    funext ω
    let _ := hM.1 ω
    simp [g₀, g₁, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  exact hfatou

/-! Allocation of negative moment orders to positive retained lower masses. -/

/-- An extended positive mass can allocate its negative order among two lower masses. -/
theorem negative_order_allocation (I A B : ℝ≥0∞) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : A ≤ I) (hB : B ≤ I) :
    I ^ (-(a + b)) ≤ A ^ (-a) * B ^ (-b) := by
  have hanti (J : ℝ≥0∞) (c : ℝ) (hc : 0 ≤ c) (hJ : J ≤ I) :
      I ^ (-c) ≤ J ^ (-c) := by
    rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
    exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow hJ hc)
  conv_lhs => equals I ^ (-a) * I ^ (-b) =>
    rw [ENNReal.rpow_neg, ENNReal.rpow_add_of_nonneg a b ha hb,
      ENNReal.mul_inv, ← ENNReal.rpow_neg, ← ENNReal.rpow_neg]
    · by_cases hI : I = 0
      · exact Or.inr (hI ▸ ENNReal.rpow_ne_top_of_nonneg hb ENNReal.zero_ne_top)
      · exact Or.inl (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr hI) ha).ne'
    · by_cases hI : I = 0
      · exact Or.inl (hI ▸ ENNReal.rpow_ne_top_of_nonneg ha ENNReal.zero_ne_top)
      · exact Or.inr (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr hI) hb).ne'
  bound

/-- Pulling deterministic lower kernel bounds through a joint inverse-moment estimate. -/
theorem retained_moment_allocation
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (I A B : Ω → ℝ≥0∞) (hAfinite : ∀ ω, A ω ≠ ⊤) (hBfinite : ∀ ω, B ω ≠ ⊤)
    (wA wB a b : ℝ) (hwA : 0 < wA) (hwB : 0 < wB) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : ∀ ω, ENNReal.ofReal wA * A ω ≤ I ω)
    (hB : ∀ ω, ENNReal.ofReal wB * B ω ≤ I ω) :
    (∫⁻ ω, I ω ^ (-(a + b)) ∂P) ≤ ENNReal.ofReal (wA ^ (-a) * wB ^ (-b)) *
      ∫⁻ ω, A ω ^ (-a) * B ω ^ (-b) ∂P := by
  have hpoint (ω : Ω) : I ω ^ (-(a + b)) ≤
      ENNReal.ofReal (wA ^ (-a) * wB ^ (-b)) * (A ω ^ (-a) * B ω ^ (-b)) := by
    have hh := negative_order_allocation _
      _ _ a b ha hb (hA ω) (hB ω)
    rw [ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top (hAfinite ω),
      ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top (hBfinite ω),
      ENNReal.ofReal_rpow_of_pos hwA, ENNReal.ofReal_rpow_of_pos hwB] at hh
    convert hh using 1
    rw [ENNReal.ofReal_mul (Real.rpow_pos_of_pos hwA _).le]
    ac_rfl
  exact (lintegral_mono hpoint).trans_eq
    (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)

/-- A weighted integral over an annulus dominates any retained disk on which the kernel
has a positive lower bound. No finiteness of the weighted mass is required. -/
theorem freezing_retained_lower_bound (γ α ε R w : ℝ) (M : Measure ℂ)
    (z u : ℂ) (ρ : ℝ)
    (hsub : Metric.ball u ρ ⊆ {x | ε < ‖x - z‖ ∧ ‖x - z‖ < R})
    (hw : ∀ x ∈ Metric.ball u ρ, w ≤ ‖x - z‖ ^ (-(γ * α))) :
    ENNReal.ofReal w * M (Metric.ball u ρ) ≤ freezingAnnulusMassLocal γ α M z ε R := by
  refine le_of_eq_of_le (b := ∫⁻ x in Metric.ball u ρ, ENNReal.ofReal w ∂M) ?_ ?_
  · simp
  refine le_trans ?_ (lintegral_mono_set hsub)
  apply setLIntegral_mono' Metric.isOpen_ball.measurableSet
  intro x hx
  bound

/-! Uniform retained disks for the local freezing estimate. -/

/-- Distances to the center on a retained disk vary by less than its radius. -/
theorem retained_disk_radial_bounds (z : ℂ) (s ρ : ℝ) (hs : 0 ≤ s)
    (x : ℂ) (hx : x ∈ Metric.ball (z + (s : ℂ)) ρ) :
    s - ρ < ‖x - z‖ ∧ ‖x - z‖ < s + ρ := by
  have hx' := hx
  simp [Metric.mem_ball, dist_eq_norm] at hx'
  /- A real displacement has its real absolute value as complex norm. -/
  have hu : ‖(z + s) - z‖ = s := by
    rw [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs]
  have hupper := norm_add_le (x - (z + (s : ℂ))) ((z + (s : ℂ)) - z)
  have hlower := norm_add_le ((z + (s : ℂ)) - x) (x - z)
  conv at hupper => lhs; rhs; equals x - z => abel
  rw [hu] at hupper
  conv at hlower => lhs; rhs; equals (z + s) - z => abel
  rw [hu, norm_sub_rev (z + (s : ℂ)) x] at hlower
  exact ⟨by linarith, by linarith⟩

/-- The small freezing disk lies on the scale `ε` and inside the literal outer annulus. -/
theorem freezing_inner_disk (z : ℂ) (ε t R : ℝ)
    (hε : 0 < ε) (hεt : ε < t / 32) (htR : t ≤ R / 2) :
    Metric.ball (z + (3 * ε : ℝ)) (ε / 2) ⊆
      {x | ε < ‖x - z‖ ∧ ‖x - z‖ < R} := by
  intro x hx
  obtain ⟨hl, hu⟩ := retained_disk_radial_bounds z _ _
    (by positivity) x hx
  grind

/-- The fixed freezing disk lies away from the root and inside the same annulus. -/
theorem freezing_outer_disk (z : ℂ) (ε t R : ℝ)
    (hε : 0 < ε) (hεt : ε < t / 32) (htR : t ≤ R / 2) :
    Metric.ball (z + t) (t / 8) ⊆
      {x | ε < ‖x - z‖ ∧ ‖x - z‖ < R} := by
  have ht : 0 < t := by linarith
  intro x hx
  obtain ⟨hl, hu⟩ := retained_disk_radial_bounds z t _ ht.le x hx
  grind

/-- The two retained disks have a fixed positive spatial gap. -/
theorem freezing_disk_separation (z : ℂ) (ε t : ℝ)
    (hε : 0 < ε) (hεt : ε < t / 32) :
    ε / 2 + t / 8 + t / 2 ≤ ‖(z + (3 * ε : ℝ)) - (z + t)‖ := by
  conv_rhs => rhs; equals ((3 * ε - t : ℝ) : ℂ) =>
    push_cast
    abel
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
  linarith

/-! Deterministic kernel comparisons uniform on bounded charge intervals. -/

/-- Two-sided distance comparison controls a power of either sign by a uniform factor. -/
theorem rpow_distance_comparison (x r m p L : ℝ)
    (hr : 0 < r) (hm : 1 ≤ m) (hl : r / m ≤ x) (hu : x ≤ m * r)
    (hpl : -L ≤ p) (hpu : p ≤ L) : x ^ p ≤ m ^ L * r ^ p := by
  have hmpos := zero_lt_one.trans_le hm
  by_cases hp : 0 ≤ p
  · refine le_trans (Real.rpow_le_rpow ((div_pos hr hmpos).trans_le hl).le hu hp) ?_
    exact Real.mul_rpow hmpos.le hr.le ▸ mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hm hpu) (Real.rpow_pos_of_pos hr _).le
  · trans m ^ (-p) * r ^ p
    · refine le_of_le_of_eq (Real.rpow_le_rpow_of_nonpos (div_pos hr hmpos) hl (le_of_not_ge hp)) ?_
      rw [Real.div_rpow hr.le hmpos.le, Real.rpow_neg hmpos.le, div_eq_mul_inv, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hm (by linarith))
      (Real.rpow_pos_of_pos hr _).le

/-! Strict exponent margins for the corrected two-rooted Taylor domain. -/

/-- The time exponent retains alpha_1; it lies strictly between -1 and 0 (erratum K20, see
docs/ERRATA-AND-DEVIATIONS.md). -/
theorem twoRooted_time_exponent (γ α : ℝ) (hγ : 0 < γ) (hγsq : 2 < γ ^ 2)
    (hα : γ / 2 < α) (hα2 : α < 2 / γ) :
    γ * (Q γ - α) - 2 = γ ^ 2 / 2 - γ * α ∧
      1 < γ * (Q γ - α) ∧ γ * (Q γ - α) < 2 := by
  have he : γ * (Q γ - α) = 2 + γ ^ 2 / 2 - γ * α := by
    unfold Q
    field_simp
  have hm1 := (lt_div_iff₀ hγ).mp hα2
  have hm2 := mul_lt_mul_of_pos_left hα hγ
  grind

/-- The middle-region optimized moment leaves the exact positive square margin. -/
theorem twoRooted_intermediate_gain (γ α : ℝ) (_hγ : 0 < γ) (hα2 : α < 2 / γ) :
    (γ / 2 + Q γ - α) ^ 2 / 2 - γ * (Q γ - α) =
      (Q γ - α - γ / 2) ^ 2 / 2 ∧ 0 < (Q γ - α - γ / 2) ^ 2 / 2 := by
  exact ⟨by ring, div_pos (sq_pos_of_pos (by unfold Q; linarith only [hα2])) (by norm_num)⟩

/-! Strict positive-moment and spatial margins in the intermediate Taylor region. -/

/-- The optimized intermediate-region order lies strictly below both GMC thresholds.
The reduced order is below 2, so the interpolation of the square in the proof of
[KRV, (fundest)] is legitimate. -/
theorem twoRooted_optimized_order (γ α q : ℝ)
    (hγ : 0 < γ) (hγ2 : γ < 2) (hγsq : 2 < γ ^ 2)
    (hα : γ / 2 < α) (hα2 : α < 2 / γ) (hq : 1 < q) :
    let r := (γ / 2 + Q γ - α) / (γ * q)
    0 < r ∧ r < 2 ∧
      q * r < min (4 / γ ^ 2) (2 / γ * (Q γ - α)) ∧
        γ * (Q γ - α + γ / 2) * r - γ ^ 2 * q * r ^ 2 / 2 =
          (γ / 2 + Q γ - α) ^ 2 / (2 * q) := by
  have hQmult : γ * Q γ = 2 + γ ^ 2 / 2 := by unfold Q; field_simp
  have hαmult : γ * α > γ ^ 2 / 2 := by
    have hh := mul_lt_mul_of_pos_left hα hγ
    nlinarith only [hh]
  have hαupper := (lt_div_iff₀ hγ).mp hα2
  have ha : 0 < γ / 2 + Q γ - α := by unfold Q; linarith only [hα2, hγ]
  have hrpos := div_pos ha (mul_pos hγ (zero_lt_one.trans hq))
  have horder : q * ((γ / 2 + Q γ - α) / (γ * q)) = (γ / 2 + Q γ - α) / γ := by
    field_simp
  have hbulk : (γ / 2 + Q γ - α) / γ < 4 / γ ^ 2 := by
    apply (div_lt_div_iff₀ hγ (sq_pos_of_pos hγ)).mpr
    nlinarith only [hQmult, hαmult, hγ, hγ2]
  have hsmall : (γ / 2 + Q γ - α) / γ < 2 := by
    apply (div_lt_iff₀ hγ).mpr
    have hh : γ / 2 + Q γ - α < 2 * γ := by
      apply (mul_lt_mul_iff_right₀ hγ).mp
      nlinarith only [hQmult, hαmult, hγsq]
    simpa only [mul_comm] using hh
  refine ⟨hrpos, ?_, ?_, ?_⟩
  · have hh := lt_mul_of_one_lt_left hrpos hq
    linarith
  · refine horder ▸ lt_min hbulk ?_
    rw [div_mul_eq_mul_div]
    apply (div_lt_div_iff_of_pos_right hγ).mpr
    unfold Q
    linarith only [hα2]
  · field_simp
    ring

/-- Choose Holder, radial cutoff and near-root margins together, before any spatial scale. -/
theorem taylor_region_margins (κ W d n : ℝ)
    (hκ : 0 < κ) (hκ2 : κ < 2) (hW : 2 * κ < W) (hd : 0 < d) (hn : 0 < n) :
    ∃ q δ ε η : ℝ, 1 < q ∧ 0 < δ ∧ δ < 1 ∧ 0 < ε ∧ 0 < η ∧ η < 2 - κ ∧
      η ≤ δ * d ∧ η ≤ n ∧
        κ - 2 + η ≤ -2 - 2 * ε + (1 - δ) * W / (2 * q) := by
  let q : ℝ := (W + 2 * κ) / (4 * κ)
  have hq : 1 < q := by
    apply (lt_div_iff₀ (by positivity)).mpr
    linarith only [hW]
  have hqpos : 0 < q := zero_lt_one.trans hq
  let E : ℝ := W / (2 * q)
  have hE : κ < E := by
    apply (lt_div_iff₀ (mul_pos (by norm_num) hqpos)).mpr
    have heq : κ * (2 * q) = (W + 2 * κ) / 2 := by dsimp only [q]; field_simp; ring
    rw [heq]
    linarith only [hW]
  have hEpos : 0 < E := hκ.trans hE
  let g : ℝ := E - κ
  have hg : 0 < g := sub_pos.mpr hE
  let δ : ℝ := min (1 / 2) (g / (4 * E))
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos hg (by positivity))
  have hδ1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hδE : δ * E ≤ g / 4 := by
    have hh := mul_le_mul_of_nonneg_right (min_le_right (1 / 2 : ℝ) (g / (4 * E))) hEpos.le
    have heq : g / (4 * E) * E = g / 4 := by field_simp
    exact hh.trans_eq heq
  let ε : ℝ := g / 8
  have hε : 0 < ε := div_pos hg (by norm_num)
  let η : ℝ := min (g / 4) (min (δ * d / 2) (min (n / 2) ((2 - κ) / 2)))
  have hη : 0 < η := lt_min (div_pos hg (by norm_num))
    (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hηg : η ≤ g / 4 := min_le_left _ _
  have hηd : η ≤ δ * d / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hηn : η ≤ n / 2 := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hηκ : η ≤ (2 - κ) / 2 :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  refine ⟨q, δ, ε, η, hq, hδ, hδ1, hε, hη, ?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith
  · have heq : (1 - δ) * W / (2 * q) = E - δ * E := by ring
    grind

end DOZZ.Proofs

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.Metric _root_.Set Topology
open scoped _root_.ENNReal _root_.NNReal

/-! Source-level parameter choice and convergent near-diagonal kernels in the strict domain. -/

/-- Choose all exponents before the spatial scale, on the literal corrected Taylor domain. -/
theorem twoRooted_region_parameters (γ α : ℝ)
    (hγ : 0 < γ) (hγsq : 2 < γ ^ 2) (hα : γ / 2 < α) (hα2 : α < 2 / γ) :
    ∃ q δ ε η : ℝ, 1 < q ∧ 0 < δ ∧ δ < 1 ∧ 0 < ε ∧ 0 < η ∧
      η < 2 - γ * (Q γ - α) ∧ η ≤ δ * (γ * (α - γ / 2)) ∧
        η ≤ (α - 2 / γ) ^ 2 / 2 ∧
          γ * (Q γ - α) - 2 + η ≤
            -2 - 2 * ε + (1 - δ) * (γ / 2 + Q γ - α) ^ 2 / (2 * q) := by
  /- The near-cluster exponent has a strictly positive extra power. -/
  have twoRooted_near_gain :
      2 - 2 * γ * α + (3 * γ / 2 + α - Q γ) ^ 2 / 2 =
        γ * (Q γ - α) - 2 + (α - 2 / γ) ^ 2 / 2 ∧
        0 < (α - 2 / γ) ^ 2 / 2 := by
    constructor
    · unfold Q
      field_simp
      ring
    · exact div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hα2.ne)) (by norm_num)
  obtain ⟨_, hκ, hκ2⟩ := twoRooted_time_exponent γ α hγ hγsq hα hα2
  obtain ⟨heq, hgain⟩ := twoRooted_intermediate_gain γ α hγ hα2
  obtain ⟨_, hn⟩ := twoRooted_near_gain
  exact taylor_region_margins _ _
    _ _ (zero_lt_one.trans hκ) hκ2 (by
      rw [← heq] at hgain
      linarith only [hgain])
    (mul_pos hγ (sub_pos.mpr hα)) hn

end DOZZ.Proofs
