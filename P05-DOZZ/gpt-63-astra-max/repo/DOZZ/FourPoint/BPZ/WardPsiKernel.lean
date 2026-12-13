/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.FourPoint.BPZ.SoftCalculus
public import DOZZ.GMC.Construction.RootedIdentity
public import DOZZ.GMC.SharpMoments.WeightedLocalRange
public import Mathlib.Probability.Kernel.MeasurableIntegral

@[expose] public noncomputable section

section

/-! # The degenerate four-point mass

`bpzMass ε m z` integrates the softened degenerate weight against a measure `m`. For an
`IsGMCOf` chaos and `z ∉ {0,1}` the case `ε = 0` is almost surely the Coulomb mass of the
reduced four-point function. The mass is bounded below, uniformly for `z` in a ball and
`0 ≤ ε ≤ 1`, by a positive multiple of the chaos mass of a fixed far disk; hence every negative
moment is finite, uniformly. It is also almost surely finite. -/

open MeasureTheory _root_.ProbabilityTheory Filter Topology
open scoped _root_.ENNReal _root_.NNReal

namespace DOZZ.Proofs

/-- The softened degenerate four-point mass of a measure. -/
def bpzMass (γ χ α₁ α₂ α₃ ε : ℝ) (m : Measure ℂ) (z : ℂ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (bpzSoftWeight γ χ α₁ α₂ α₃ ε z x) ∂m

variable {γ χ α₁ α₂ α₃ : ℝ}

/-- The far disk used for lower bounds of the mass, for `z` in the closed ball of radius `R`. -/
def bpzFarBall (R : ℝ) : Set ℂ := Metric.ball (((R + 4 : ℝ)) : ℂ) (1 / 2)

theorem bpzFarBall_isOpen (R : ℝ) : IsOpen (bpzFarBall R) := Metric.isOpen_ball

theorem bpzFarBall_measurableSet (R : ℝ) : MeasurableSet (bpzFarBall R) :=
  (bpzFarBall_isOpen R).measurableSet

theorem bpzFarBall_bounded (R : ℝ) : Bornology.IsBounded (bpzFarBall R) := Metric.isBounded_ball

private theorem bpzFarBall_norm_bounds {R : ℝ} (hR : 0 ≤ R) {x : ℂ} (hx : x ∈ bpzFarBall R) :
    R + 3 ≤ ‖x‖ ∧ ‖x‖ ≤ R + 5 := by
  rw [bpzFarBall, Metric.mem_ball, dist_eq_norm] at hx
  have hc : ‖(((R + 4 : ℝ)) : ℂ)‖ = R + 4 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have h1 := norm_sub_norm_le x (((R + 4 : ℝ)) : ℂ)
  have h2 := norm_sub_norm_le (((R + 4 : ℝ)) : ℂ) x
  rw [norm_sub_rev] at h2
  grind

/-- The softened weight is bounded below on the far disk, uniformly for `‖z‖ ≤ R` and
`0 ≤ ε ≤ 1`. -/
theorem bpzSoftWeight_ge_on_farBall (R : ℝ) (hR : 0 ≤ R) :
    ∃ c : ℝ, 0 < c ∧ ∀ z : ℂ, ‖z‖ ≤ R → ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 →
      ∀ x ∈ bpzFarBall R, c ≤ bpzSoftWeight γ χ α₁ α₂ α₃ ε z x := by
  set L : ℝ := (2 * R + 6) ^ 2 + 1 with hL
  have hL1 : 1 ≤ L := by linarith only [sq_nonneg (2 * R + 6)]
  have hLpos : 0 < L := by linarith
  have hLinv : L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL1
  refine ⟨L ^ (-|γ * χ / 2|) * (L ^ (-|-(γ * α₁)|) * L ^ (-|-(γ * α₂)|) *
      L ^ (-|γ * (α₁ + α₂ + α₃ - χ)|)), by positivity, ?_⟩
  intro z hz ε hε0 hε1 x hx
  obtain ⟨hx1, hx2⟩ := bpzFarBall_norm_bounds hR hx
  have hxz1 : R + 3 - R ≤ ‖x - z‖ := by
    have := norm_sub_norm_le x z
    linarith
  have hxz2 : ‖x - z‖ ≤ 2 * R + 5 := by
    have := norm_sub_le x z
    linarith
  have hxo1 : R + 2 ≤ ‖x - 1‖ := by
    have := norm_sub_norm_le x 1
    rw [norm_one] at this
    linarith
  have hxo2 : ‖x - 1‖ ≤ R + 6 := by
    have := norm_sub_le x 1
    rw [norm_one] at this
    linarith
  have hnp : normPlus x = ‖x‖ := max_eq_right (by linarith)
  have hRL : R + 6 ≤ L := by
    linarith only [hR, mul_le_mul_of_nonneg_left (by linarith : 1 ≤ 2 * R + 6)
      (by linarith : 0 ≤ 2 * R + 6)]
  -- the four bases lie in `[1, L]`
  have hb0a : 1 ≤ Complex.normSq (x - z) + ε ^ 2 := by
    rw [Complex.normSq_eq_norm_sq]
    linarith only [sq_nonneg ε,
      pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ R + 3 - R) hxz1 2]
  have hb0b : Complex.normSq (x - z) + ε ^ 2 ≤ L := by
    rw [Complex.normSq_eq_norm_sq, hL]
    linarith only [pow_le_pow_left₀ (norm_nonneg _) hxz2 2, pow_le_one₀ (n := 2) hε0 hε1, hR]
  have f0 := coulombWeight_le_rpow hL1 (le_trans hLinv hb0a) hb0b (γ * χ / 2)
  have f1 := coulombWeight_le_rpow hL1 (le_trans hLinv (by linarith)) (by linarith : ‖x‖ ≤ L)
    (-(γ * α₁))
  have f2 := coulombWeight_le_rpow hL1 (le_trans hLinv (by linarith))
    (by linarith : ‖x - 1‖ ≤ L) (-(γ * α₂))
  have f3 := coulombWeight_le_rpow hL1 (le_trans hLinv (by linarith))
    (by linarith : normPlus x ≤ L) (γ * (α₁ + α₂ + α₃ - χ))
  unfold bpzSoftWeight bpzBaseWeight
  gcongr

/-- The mass is at least a fixed positive multiple of the chaos mass of the far disk. -/
theorem bpzMass_ge_farBall (R : ℝ) (hR : 0 ≤ R) :
    ∃ c : ℝ, 0 < c ∧ ∀ z : ℂ, ‖z‖ ≤ R → ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 → ∀ m : Measure ℂ,
      ENNReal.ofReal c * m (bpzFarBall R) ≤ bpzMass γ χ α₁ α₂ α₃ ε m z := by
  obtain ⟨c, hc, hcw⟩ := bpzSoftWeight_ge_on_farBall (γ := γ) (χ := χ) (α₁ := α₁)
    (α₂ := α₂) (α₃ := α₃) R hR
  refine ⟨c, hc, fun z hz ε hε0 hε1 m => ?_⟩
  rw [← setLIntegral_const, bpzMass]
  trans ∫⁻ x in bpzFarBall R, ENNReal.ofReal (bpzSoftWeight γ χ α₁ α₂ α₃ ε z x) ∂m
  · apply setLIntegral_mono' (bpzFarBall_measurableSet R)
    intro x hx
    bound
  exact setLIntegral_le_lintegral _ _

/-- Every negative moment of the chaos mass of the far disk is finite. -/
theorem bpz_farBall_negMoment_lt_top
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (R q : ℝ) (hq : 0 ≤ q) :
    ∫⁻ ω, ENNReal.rpow (M ω (bpzFarBall R)) (-q) ∂P < ⊤ := by
  have h := (equatorGFF_GMC_moment_range P X hX γ hγ hγ2 M hM (bpzFarBall R)
    (bpzFarBall_isOpen R) (bpzFarBall_bounded R) (Metric.nonempty_ball.mpr (by norm_num)) (-q)).mpr
    (by have : 0 < 4 / γ ^ 2 := by positivity
        linarith)
  assumption

/-- A lower bound transfers to negative powers. -/
theorem bpz_rpow_neg_le_of_le {a b : ℝ≥0∞} {c : ℝ} (hc : 0 < c) (hb : b ≠ ⊤)
    (hab : ENNReal.ofReal c * b ≤ a) (q : ℝ) (hq : 0 ≤ q) :
    ENNReal.rpow a (-q) ≤ ENNReal.ofReal (c ^ (-q)) * ENNReal.rpow b (-q) := by
  calc ENNReal.rpow a (-q) = a ^ (-q) := rfl
    _ ≤ (ENNReal.ofReal c * b) ^ (-q) := by
      rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
      exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow hab hq)
    _ = ENNReal.ofReal c ^ (-q) * b ^ (-q) := ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top hb _
    _ = ENNReal.ofReal (c ^ (-q)) * ENNReal.rpow b (-q) := by
        rw [ENNReal.ofReal_rpow_of_pos hc]
        rfl

/-- Uniform finiteness of the negative moments of the mass. -/
theorem bpzMass_negMoment_uniform
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (R : ℝ) (hR : 0 ≤ R) (q : ℝ) (hq : 0 ≤ q) :
    ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ z : ℂ, ‖z‖ ≤ R → ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 →
      ∫⁻ ω, ENNReal.rpow (bpzMass γ χ α₁ α₂ α₃ ε (M ω) z) (-q) ∂P ≤ B := by
  obtain ⟨c, hc, hlow⟩ := bpzMass_ge_farBall (γ := γ) (χ := χ) (α₁ := α₁) (α₂ := α₂)
    (α₃ := α₃) R hR
  refine ⟨ENNReal.ofReal (c ^ (-q)) *
      ∫⁻ ω, ENNReal.rpow (M ω (bpzFarBall R)) (-q) ∂P,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (bpz_farBall_negMoment_lt_top P X hX hγ hγ2 M hM R q hq), ?_⟩
  intro z hz ε hε0 hε1
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro ω
  exact bpz_rpow_neg_le_of_le hc (by
    have := hM.1 ω
    exact measure_ne_top _ _) (hlow z hz ε hε0 hε1 _) q hq

/-- The mass is almost surely positive. -/
theorem bpzMass_pos_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (z : ℂ) :
    ∀ᵐ ω ∂P, 0 < bpzMass γ χ α₁ α₂ α₃ ε (M ω) z := by
  set R : ℝ := ‖z‖
  obtain ⟨c, hc, hlow⟩ := bpzMass_ge_farBall (γ := γ) (χ := χ) (α₁ := α₁) (α₂ := α₂)
    (α₃ := α₃) R (norm_nonneg z)
  have hmeas :=
    gmc_set_mass_aemeasurable_of_isGMCOf P X hX γ hγ hγ2 M hM _ (bpzFarBall_measurableSet R)
  have hfin' := (bpz_farBall_negMoment_lt_top P X hX hγ hγ2 M hM R 1 zero_le_one).ne
  have hae : ∀ᵐ ω ∂P, M ω (bpzFarBall R) ^ (-1 : ℝ) < ⊤ :=
    ae_lt_top' (hmeas.pow_const _) hfin'
  filter_upwards [hae] with ω hω
  have hpos : M ω (bpzFarBall R) ≠ 0 := by
    intro h0
    rw [h0] at hω
    simp [ENNReal.zero_rpow_of_neg] at hω
  refine lt_of_lt_of_le ?_ (hlow z le_rfl ε hε0 hε1 _)
  positivity

/-- The power-`2a` subadditivity used to compare softened and unsoftened weights. -/
theorem bpz_add_rpow_le (u v a : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (ha : 0 ≤ a) :
    (u + v) ^ a ≤ 2 ^ a * (u ^ a + v ^ a) := by
  trans (2 * max u v) ^ a
  · exact Real.rpow_le_rpow (add_nonneg hu hv) (by
      rcases le_total u v with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h]; linarith) ha
  refine le_of_eq_of_le (Real.mul_rpow (by norm_num) (le_max_of_le_left hu)) ?_
  gcongr
  rcases le_total u v with h | h
  · rw [max_eq_right h]
    bound
  · rw [max_eq_left h]
    bound

/-- The softened weight is bounded by the unsoftened weight plus a multiple of the base. -/
theorem bpzSoftWeight_le (hγχ : 0 ≤ γ * χ) (ε : ℝ) (z x : ℂ) :
    bpzSoftWeight γ χ α₁ α₂ α₃ ε z x ≤
      2 ^ (γ * χ / 2) * (bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x +
        (ε ^ 2) ^ (γ * χ / 2) * bpzBaseWeight γ χ α₁ α₂ α₃ x) := by
  have hb := bpzBaseWeight_nonneg (γ := γ) (χ := χ) (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) x
  have hle := bpz_add_rpow_le (Complex.normSq (x - z)) _ (γ * χ / 2)
    (Complex.normSq_nonneg _) (sq_nonneg ε) (by linarith)
  unfold bpzSoftWeight
  rw [show (0 : ℝ) ^ 2 = 0 by norm_num, add_zero]
  nlinarith

/-- The reduced four-point function, written with the real degenerate weight. -/
theorem fourPointT_eq_bpzMass
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M) (μ : ℝ) (z : ℂ) :
    fourPointT P M γ μ (-χ) α₁ α₂ α₃ z =
      2 * μ ^ (-fourPointSExp γ (-χ) α₁ α₂ α₃) / γ *
        Real.Gamma (fourPointSExp γ (-χ) α₁ α₂ α₃) *
        (∫⁻ ω, ENNReal.rpow (bpzMass γ χ α₁ α₂ α₃ 0 (M ω) z)
          (-fourPointSExp γ (-χ) α₁ α₂ α₃) ∂P).toReal := by
  unfold fourPointT
  congr 2
  apply lintegral_congr_ae
  filter_upwards [gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM z,
    gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM 0,
    gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM 1] with ω hz h0 h1
  rw [coulombMass_eq_lintegral_bpzSoftWeight (M ω) z hz h0 h1]
  rfl

private theorem bpz_ae_lt_top_of_moment
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → ℝ≥0∞} (hY : AEMeasurable Y P)
    {t : ℝ} (ht : 0 < t) (hfin : ∫⁻ ω, ENNReal.rpow (Y ω) t ∂P < ⊤) : ∀ᵐ ω ∂P, Y ω < ⊤ := by
  filter_upwards [ae_lt_top' (hY.pow_const t) hfin.ne] with ω hω
  by_contra h
  rw [not_lt, top_le_iff] at h
  rw [h, ENNReal.top_rpow_of_pos ht] at hω
  exact lt_irrefl _ hω

/-- For a measure without atoms at `0` and `1`, the integral of the base factor is a two-root
Coulomb mass. -/
theorem coulombMass_two_eq_lintegral_bpzBaseWeight (μ : Measure ℂ) (h0 : μ {0} = 0)
    (h1 : μ {1} = 0) :
    coulombMass γ μ ![α₁, α₂] ![0, 1] (α₃ - χ) =
      ∫⁻ x, ENNReal.ofReal (bpzBaseWeight γ χ α₁ α₂ α₃ x) ∂μ := by
  rw [coulombMass_eq_lintegral_coulombWeight]
  apply lintegral_congr_ae
  have h0' : ∀ᵐ x ∂μ, x ≠ 0 := by apply ae_iff.mpr; simpa using h0
  have h1' : ∀ᵐ x ∂μ, x ≠ 1 := by apply ae_iff.mpr; simpa using h1
  filter_upwards [h0', h1'] with x hx0 hx1
  /- The base factor is the Coulomb weight of the two finite charges and the shifted charge at
infinity. -/
  have hn := bpz_normPlus_pos x
  have h₁ := norm_pos_iff.mpr hx0
  have h₂ := norm_pos_iff.mpr (sub_ne_zero.mpr hx1)
  unfold coulombWeight
  simp only [Fin.prod_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Fin.prod_univ_zero, mul_one, sub_zero]
  change ((ENNReal.ofReal (normPlus x / ‖x‖)) ^ (γ * α₁) *
      (ENNReal.ofReal (normPlus x / ‖x - 1‖)) ^ (γ * α₂)) *
      (ENNReal.ofReal (normPlus x)) ^ (γ * (α₃ - χ)) = _
  rw [ENNReal.ofReal_rpow_of_pos (div_pos hn h₁), ENNReal.ofReal_rpow_of_pos (div_pos hn h₂),
    ENNReal.ofReal_rpow_of_pos hn,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (div_pos hn h₁).le _),
    ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (div_pos hn h₁).le _)
      (Real.rpow_nonneg (div_pos hn h₂).le _))]
  congr 1
  unfold bpzBaseWeight
  rw [Real.div_rpow hn.le h₁.le, Real.div_rpow hn.le h₂.le, Real.rpow_neg h₁.le,
    Real.rpow_neg h₂.le]
  conv_rhs => arg 2; arg 2; equals γ * α₁ + (γ * α₂ + γ * (α₃ - χ)) => ring
  rw [Real.rpow_add hn, Real.rpow_add hn]
  field_simp

theorem bpz_injective_two : Function.Injective ![(0 : ℂ), 1] := by
  simp

/-- A positive order below six positive bounds. -/
theorem bpz_exists_pos_lt_six {a b c d e f : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (he : 0 < e) (hf : 0 < f) :
    ∃ t : ℝ, 0 < t ∧ t < a ∧ t < b ∧ t < c ∧ t < d ∧ t < e ∧ t < f := by
  refine ⟨min a (min b (min c (min d (min e f)))) / 2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : 0 < min a (min b (min c (min d (min e f)))) := by
      simpa using ⟨ha, hb, hc, hd, he, hf⟩
    linarith
  all_goals
    have h0 : 0 < min a (min b (min c (min d (min e f)))) := by
      simpa using ⟨ha, hb, hc, hd, he, hf⟩
  · grind
  · grind
  · grind
  · grind
  · grind
  · grind

/-- The degenerate four-point mass is almost surely finite. -/
theorem bpzMass_lt_top_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (hχ : 0 < χ) (hα₁ : α₁ < Q γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ)
    (ε : ℝ) (z : ℂ) (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    ∀ᵐ ω ∂P, bpzMass γ χ α₁ α₂ α₃ ε (M ω) z < ⊤ := by
  have hQ : 0 < Q γ := by unfold Q; positivity
  have hg : 0 < 2 / γ := by positivity
  obtain ⟨t, htpos, ht1, ht2, ht3, ht4, ht5, ht6⟩ := bpz_exists_pos_lt_six
    (by positivity : (0 : ℝ) < 4 / γ ^ 2)
    (mul_pos hg (by linarith) : 0 < 2 / γ * (Q γ - -χ))
    (mul_pos hg (by linarith) : 0 < 2 / γ * (Q γ - α₁))
    (mul_pos hg (by linarith) : 0 < 2 / γ * (Q γ - α₂))
    (mul_pos hg (by linarith) : 0 < 2 / γ * (Q γ - α₃))
    (mul_pos hg (by linarith) : 0 < 2 / γ * (Q γ - (α₃ - χ)))
  -- the three-root Coulomb mass is almost surely finite
  have hmom3 := coulombMass_moment_lt_top_of_pos P X hX γ hγ hγ2 M hM ![z, 0, 1] (by
      intro i j hij
      fin_cases i <;> fin_cases j
      all_goals first
        | rfl
        | (exfalso; revert hij; simp [hz0, hz1, eq_comm]))
    ![-χ, α₁, α₂] α₃ t htpos ht1
    (fun k => by fin_cases k <;> simp <;> linarith) ht5
  -- the two-root Coulomb mass is almost surely finite
  have hmom2 := coulombMass_moment_lt_top_of_pos P X hX γ hγ hγ2 M hM ![0, 1] bpz_injective_two
    ![α₁, α₂] (α₃ - χ) t htpos ht1
    (fun k => by fin_cases k <;> simpa) ht6
  filter_upwards [(bpz_ae_lt_top_of_moment
    (gmc_coulombMass_aemeasurable P X hX γ hγ hγ2 M hM ![-χ, α₁, α₂] ![z, 0, 1] α₃) htpos hmom3), (bpz_ae_lt_top_of_moment
    (gmc_coulombMass_aemeasurable P X hX γ hγ hγ2 M hM ![α₁, α₂] ![0, 1] (α₃ - χ)) htpos hmom2), gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM z,
    gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM 0,
    gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM 1] with ω h3 h2 hz h0 h1
  rw [coulombMass_eq_lintegral_bpzSoftWeight (M ω) z hz h0 h1] at h3
  rw [coulombMass_two_eq_lintegral_bpzBaseWeight (M ω) h0 h1] at h2
  have hγχ : 0 ≤ γ * χ := by positivity
  set A : ℝ := 2 ^ (γ * χ / 2)
  set c : ℝ := (ε ^ 2) ^ (γ * χ / 2)
  have hA : 0 ≤ A := by positivity
  have hc : 0 ≤ c := Real.rpow_nonneg (sq_nonneg ε) _
  have hm0 : Measurable fun x => ENNReal.ofReal (bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x) :=
    ENNReal.measurable_ofReal.comp (measurable_bpzSoftWeight 0 z)
  have hmb : Measurable fun x => ENNReal.ofReal (bpzBaseWeight γ χ α₁ α₂ α₃ x) :=
    ENNReal.measurable_ofReal.comp measurable_bpzBaseWeight
  calc bpzMass γ χ α₁ α₂ α₃ ε (M ω) z
      ≤ ∫⁻ x, ENNReal.ofReal A * (ENNReal.ofReal (bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x) +
          ENNReal.ofReal c * ENNReal.ofReal (bpzBaseWeight γ χ α₁ α₂ α₃ x)) ∂M ω := by
        apply lintegral_mono
        intro x
        beta_reduce
        rw [← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_add (bpzSoftWeight_nonneg 0 z x)
          (mul_nonneg hc (bpzBaseWeight_nonneg x)), ← ENNReal.ofReal_mul hA]
        exact ENNReal.ofReal_le_ofReal (bpzSoftWeight_le hγχ ε z x)
    _ = ENNReal.ofReal A * (∫⁻ x, ENNReal.ofReal (bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x) ∂M ω +
          ENNReal.ofReal c * ∫⁻ x, ENNReal.ofReal (bpzBaseWeight γ χ α₁ α₂ α₃ x) ∂M ω) := by
        have hsum : Measurable fun x => ENNReal.ofReal (bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x) +
            ENNReal.ofReal c * ENNReal.ofReal (bpzBaseWeight γ χ α₁ α₂ α₃ x) :=
          hm0.add (hmb.const_mul _)
        rw [lintegral_const_mul _ hsum, lintegral_add_left hm0, lintegral_const_mul _ hmb]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.add_lt_top.mpr ⟨h3, ENNReal.mul_lt_top ENNReal.ofReal_lt_top h2⟩)

end DOZZ.Proofs

end

section

/-! # Rooted bounds for the degenerate four-point mass

The equator Green kernel satisfies `G(u,x) ≥ -log 2` for all points, so the rooted measure
`e^{γ²G(u,·)} M` dominates `2^{-γ²} M`. Combined with the rooted identity this bounds
`E[I^{-q} ∫ f dM]` by `2^{γ²q} E[I^{-q}] ∫ f dσ` for every nonnegative `f`, where `σ` is the
reference measure. No fusion estimate is needed: rooting only increases the mass. -/

open MeasureTheory _root_.ProbabilityTheory Filter Topology
open scoped _root_.ENNReal _root_.NNReal

namespace DOZZ.Proofs

variable {γ χ α₁ α₂ α₃ : ℝ}

/-- The equator Green kernel is bounded below by `-log 2`. -/
theorem gffKernel_ge_neg_log_two (u x : ℂ) : -Real.log 2 ≤ gffKernel u x := by
  unfold gffKernel
  have hu := bpz_one_le_normPlus u
  have hx := bpz_one_le_normPlus x
  have hu0 := bpz_normPlus_pos u
  have hx0 := bpz_normPlus_pos x
  rcases eq_or_ne u x with h | h
  · subst h
    simp only [sub_self, norm_zero, Real.log_zero, neg_zero, zero_add]
    have h1 := Real.log_nonneg hu
    have h2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    linarith
  · have hpos := norm_pos_iff.mpr (sub_ne_zero.mpr h)
    have hle : ‖u - x‖ ≤ 2 * (normPlus u * normPlus x) := by
      have h1 : ‖u‖ ≤ normPlus u := le_max_right _ _
      have h2 : ‖x‖ ≤ normPlus x := le_max_right _ _
      have h3 := norm_sub_le u x
      nlinarith
    have hlog := Real.log_le_log hpos hle
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul hu0.ne' hx0.ne'] at hlog
    linarith

/-- The density of the rooted measure is measurable. -/
theorem measurable_gmcRootedDensity (u : ℂ) :
    Measurable fun x => ENNReal.ofReal (Real.exp (γ ^ 2 * gffKernel u x)) := by
  refine ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ?_)
  refine Measurable.const_mul ?_ _
  exact (((measurable_const.sub measurable_id).norm.log.neg).add
    measurable_const).add
    (Real.measurable_log.comp bpz_measurable_normPlus)

/-- The rooted measure dominates `2^{-γ²}` times the measure. -/
theorem lintegral_le_lintegral_gmcRootedMeasure (u : ℂ) (m : Measure ℂ) (g : ℂ → ℝ≥0∞)
    (hg : Measurable g) :
    ENNReal.ofReal (2 ^ (-γ ^ 2)) * ∫⁻ x, g x ∂m ≤
      ∫⁻ x, g x ∂gmcRootedMeasure γ u m := by
  rw [gmcRootedMeasure, lintegral_withDensity_eq_lintegral_mul _
    (measurable_gmcRootedDensity u) hg, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro x
  simp only [Pi.mul_apply]
  gcongr
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply Real.exp_le_exp.mpr
  have := gffKernel_ge_neg_log_two u x
  nlinarith

/-- A lower bound by a positive multiple transfers to nonpositive powers, including the case of
an infinite lower bound. -/
theorem bpz_rpow_neg_le_of_le' {a b : ℝ≥0∞} {c : ℝ} (hc : 0 < c)
    (hab : ENNReal.ofReal c * b ≤ a) (q : ℝ) (hq : 0 ≤ q) :
    a ^ (-q) ≤ ENNReal.ofReal (c ^ (-q)) * b ^ (-q) := by
  rcases eq_or_ne b ⊤ with hb | hb
  · rcases hq.eq_or_lt with hq0 | hq0
    · subst hq0
      simp
    · rw [show a = ⊤ by
        rw [hb, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne'] at hab
        exact top_le_iff.mp hab,
        ENNReal.top_rpow_of_neg (by linarith)]
      exact zero_le
  · exact bpz_rpow_neg_le_of_le hc hb hab q hq

/-- The rooted mass dominates `2^{-γ²}` times the mass. -/
theorem bpzMass_le_rooted (ε : ℝ) (u : ℂ) (m : Measure ℂ) (z : ℂ) :
    ENNReal.ofReal (2 ^ (-γ ^ 2)) * bpzMass γ χ α₁ α₂ α₃ ε m z ≤
      bpzMass γ χ α₁ α₂ α₃ ε (gmcRootedMeasure γ u m) z :=
  lintegral_le_lintegral_gmcRootedMeasure u m _
    (ENNReal.measurable_ofReal.comp (measurable_bpzSoftWeight ε z))

/-- The rooted bound: a negative power of the mass against a chaos integral is controlled by the
same reference-measure integral, with the constant `2^{γ²q} E[I^{-q}]`. -/
theorem bpz_rooted_bound
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (ε q : ℝ) (hq : 0 ≤ q) (z : ℂ) (f : ℂ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ ω, bpzMass γ χ α₁ α₂ α₃ ε (M ω) z ^ (-q) * ∫⁻ x, f x ∂M ω ∂P ≤
      ENNReal.ofReal (2 ^ (γ ^ 2 * q)) *
        (∫⁻ ω, bpzMass γ χ α₁ α₂ α₃ ε (M ω) z ^ (-q) ∂P) *
          ∫⁻ x, f x ∂gmcReferenceMeasure := by
  set F : Measure ℂ → ℝ≥0∞ := (bpzMass γ χ α₁ α₂ α₃ ε · z ^ (-q)) with hF
  have hid := equatorGFF_rooted_GMC_identity P X hX γ hγ hγ2 M hM
    (fun u _ m => f u * F m) ((hf.comp measurable_fst).mul (((ENNReal.continuous_rpow_const.measurable).comp (Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp (measurable_bpzSoftWeight ε z)))).comp (measurable_snd.comp measurable_snd)))
  have hmeasI : AEMeasurable (fun ω => F (M ω)) P := by
    have := gmc_lintegral_aemeasurable P X hX γ hγ hγ2 M hM
      (fun x => ENNReal.ofReal (bpzSoftWeight γ χ α₁ α₂ α₃ ε z x))
      (ENNReal.measurable_ofReal.comp (measurable_bpzSoftWeight ε z))
    exact this.pow_const _
  have hpt : ∀ u ω, F (gmcRootedMeasure γ u (M ω)) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (γ ^ 2 * q)) * F (M ω) := by
    intro u ω
    have h := bpz_rpow_neg_le_of_le' (by positivity) (bpzMass_le_rooted (γ := γ) (χ := χ) (α₁ := α₁)
      (α₂ := α₂) (α₃ := α₃) ε u (M ω) z) q hq
    convert h using 3
    symm
    rw [← Real.rpow_mul (by norm_num)]
    ring_nf
  conv_lhs => equals ∫⁻ ω, ∫⁻ u, f u * F (M ω) ∂M ω ∂P =>
    apply lintegral_congr
    intro ω
    rw [lintegral_mul_const _ hf, mul_comm]
  rw [hid]
  refine le_of_le_of_eq (b := ∫⁻ u, f u * (ENNReal.ofReal ((2 : ℝ) ^ (γ ^ 2 * q)) * ∫⁻ ω, F (M ω) ∂P)
    ∂gmcReferenceMeasure) ?_ ?_
  · refine le_of_le_of_eq (b := ∫⁻ u, ∫⁻ ω, f u * (ENNReal.ofReal ((2 : ℝ) ^ (γ ^ 2 * q)) * F (M ω)) ∂P
      ∂gmcReferenceMeasure) ?_ ?_
    · apply lintegral_mono
      intro u
      apply lintegral_mono
      intro ω
      bound
    apply lintegral_congr
    intro u
    rw [lintegral_const_mul'' _ (hmeasI.const_mul _), lintegral_const_mul'' _ hmeasI]
  rw [lintegral_mul_const _ hf, mul_comm]

end DOZZ.Proofs

end

section

/-! # Rooting a joint functional of the cutoff and limit chaos

Tilting by `γ X_r(x)` multiplies the cutoff chaos by `e^{γ² C_r(·, x)}` and the limit chaos by
`e^{γ² G_r(x, ·)}`, where `C_r(y,x) = Λ_r(x - y) + h_r(x) + h_r(y)` is the covariance of two
circle averages and `G_r(x,y) = -log max(e^{-r}, |x - y|) + h_r(x) + log |y|₊` is the circle
average of the Green kernel. Integrating a functional against the cutoff chaos therefore roots it
at the integration point. -/

open MeasureTheory _root_.ProbabilityTheory Filter Topology
open scoped _root_.ENNReal _root_.NNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The density of the cutoff chaos after rooting at `x`. -/
def bpzCutRootDensity (γ r : ℝ) (x y : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (γ ^ 2 * (bpzLam r (x - y) + bpzPin r x + bpzPin r y)))

/-- The density of the limit chaos after rooting at `x` by a circle average. -/
def bpzLimRootDensity (γ r : ℝ) (x y : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (γ ^ 2 * (bpzTruncLog r (x - y) + bpzPin r x +
    Real.log (normPlus y))))

theorem bpz_gaussianCovariance_const_mul_right (P : Measure Ω) (Y Z : Ω → ℝ) (c : ℝ) :
    gaussianCovariance P Y (fun ω => c * Z ω) = c * gaussianCovariance P Y Z := by
  unfold gaussianCovariance
  rw [← integral_const_mul]
  congr 1
  funext ω
  ring

/-- The circle-average tilt of a joint functional of the cutoff and limit chaos. -/
theorem bpz_cutoff_root_tilt (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) (r : ℝ) (x : ℂ)
    (H : Measure ℂ → Measure ℂ → ℝ≥0∞)
    (hH : Measurable (fun q : Measure ℂ × Measure ℂ => H q.1 q.2)) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (γ * Xc ω x r - γ ^ 2 / 2 * ∫ ω', Xc ω' x r ^ 2 ∂P)) *
        H (regularizedGMC P Xc γ r ω) (M ω) ∂P =
      ∫⁻ ω, H ((regularizedGMC P Xc γ r ω).withDensity (bpzCutRootDensity γ r x))
        ((M ω).withDensity (bpzLimRootDensity γ r x)) ∂P := by
  set L : Ω → ℝ := fun ω => ∑ k : Fin 1, ![γ] k * Xc ω (![x] k) r with hLdef
  obtain ⟨c, hcx, hc⟩ := circleAverage_sum_covariance_uniform P X hX Xc hXc ![γ] ![x] r
  have htilt := equatorGFF_GMC_tilt_cutoff P X hX γ hγ hγ2 M hM Xc hXc L (circleAverage_sum_isGaussianL2Limit P X hX Xc hXc ![γ] ![x] r) c hc r
    (fun _ m₁ m₂ => H m₁ m₂) (hH.comp (measurable_fst.comp measurable_snd |>.prodMk (measurable_snd.comp measurable_snd)))
  rw [show L = (γ * Xc · x r) by
    funext ω
    simp [hLdef]] at htilt
  have hlhs : ∀ ω, Real.exp (γ * Xc ω x r - gaussianVariance P (fun ω => γ * Xc ω x r) / 2) =
      Real.exp (γ * Xc ω x r - γ ^ 2 / 2 * ∫ ω', Xc ω' x r ^ 2 ∂P) := by
    intro ω
    conv_lhs => arg 1; arg 2; arg 1; equals γ ^ 2 * ∫ ω', Xc ω' x r ^ 2 ∂P =>
      unfold gaussianVariance gaussianCovariance
      rw [← integral_const_mul]
      congr 1
      funext ω
      ring
    ring_nf
  simp_rw [hlhs] at htilt
  rw [htilt]
  apply lintegral_congr
  intro ω
  congr 2
  · funext y
    rw [bpzCutRootDensity, bpz_gaussianCovariance_const_mul_right,
      bpz_circle_covariance P X hX Xc hXc y x r, ← bpzLam_neg, neg_sub]
    congr 2
    ring
  · funext y
    rw [bpzLimRootDensity, hcx y]
    simp only [Fin.sum_univ_one, Matrix.cons_val_zero]
    simp_rw [gffKernel_comm y]
    rw [bpz_integral_gffKernel_circle_left x y r]
    congr 2
    ring

/-- The pointwise variance of the circle-average field is measurable. -/
theorem measurable_bpz_circle_variance (P : Measure Ω) [SFinite P] (Xc : Ω → ℂ → ℝ → ℝ)
    (hXc : ∀ r : ℝ, Measurable (fun p : Ω × ℂ => Xc p.1 p.2 r)) (r : ℝ) :
    Measurable (fun x => ∫ ω, Xc ω x r ^ 2 ∂P) := by
  exact (StronglyMeasurable.integral_prod_right' (((hXc r).comp measurable_swap).pow_const 2).stronglyMeasurable).measurable

/-- Integrating a joint functional against the cutoff chaos roots it at the integration point.
Only joint measurability along the two random measures and measurability in the measures at each
fixed point are needed. -/
theorem bpz_cutoff_deroot (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) (r : ℝ)
    (H : ℂ → Measure ℂ → Measure ℂ → ℝ≥0∞)
    (hHm : Measurable (fun p : Ω × ℂ => H p.2 (regularizedGMC P Xc γ r p.1) (M p.1)))
    (hHx : ∀ x, Measurable (fun q : Measure ℂ × Measure ℂ => H x q.1 q.2)) :
    ∫⁻ ω, ∫⁻ x, H x (regularizedGMC P Xc γ r ω) (M ω) ∂regularizedGMC P Xc γ r ω ∂P =
      ∫⁻ x, ENNReal.ofReal (normPlus x ^ (-4 : ℝ)) *
        ∫⁻ ω, H x ((regularizedGMC P Xc γ r ω).withDensity (bpzCutRootDensity γ r x))
          ((M ω).withDensity (bpzLimRootDensity γ r x)) ∂P := by
  let _ : IsProbabilityMeasure P := hX.1
  set V : ℂ → ℝ := fun x => ∫ ω, Xc ω x r ^ 2 ∂P with hV
  set dens : Ω → ℂ → ℝ≥0∞ := fun ω x => ENNReal.ofReal
    (Real.exp (γ * Xc ω x r - γ ^ 2 / 2 * V x) * normPlus x ^ (-4 : ℝ)) with hdens
  have hdensm : Measurable (fun p : Ω × ℂ => dens p.1 p.2) := by
    refine ENNReal.measurable_ofReal.comp (Measurable.mul ?_ ?_)
    · exact Real.measurable_exp.comp (((hXc.1 r).const_mul γ).sub
        (((measurable_bpz_circle_variance P Xc hXc.1 r).comp measurable_snd).const_mul _))
    · exact (bpz_measurable_normPlus.comp measurable_snd).pow_const _
  have hstep1 : ∀ ω, ∫⁻ x, H x (regularizedGMC P Xc γ r ω) (M ω) ∂regularizedGMC P Xc γ r ω =
      ∫⁻ x, dens ω x * H x (regularizedGMC P Xc γ r ω) (M ω) := by
    intro ω
    have hd : Measurable (dens ω) :=
      hdensm.comp (f := fun x => (ω, x)) (measurable_const.prodMk measurable_id)
    have hg : Measurable fun x => H x (regularizedGMC P Xc γ r ω) (M ω) :=
      hHm.comp (measurable_const.prodMk measurable_id)
    change ∫⁻ x, H x (regularizedGMC P Xc γ r ω) (M ω) ∂volume.withDensity (dens ω) = _
    rw [lintegral_withDensity_eq_lintegral_mul _ hd hg]
    rfl
  simp_rw [hstep1]
  rw [lintegral_lintegral_swap ((hdensm.mul hHm).aemeasurable)]
  apply lintegral_congr
  intro x
  have hsplit : ∀ ω, dens ω x * H x (regularizedGMC P Xc γ r ω) (M ω) =
      ENNReal.ofReal (normPlus x ^ (-4 : ℝ)) *
        (ENNReal.ofReal (Real.exp (γ * Xc ω x r - γ ^ 2 / 2 * ∫ ω', Xc ω' x r ^ 2 ∂P)) *
          H x (regularizedGMC P Xc γ r ω) (M ω)) := by
    intro ω
    show ENNReal.ofReal (Real.exp (γ * Xc ω x r - γ ^ 2 / 2 * V x) * normPlus x ^ (-4 : ℝ)) *
      H x (regularizedGMC P Xc γ r ω) (M ω) = _
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
    ring
  simp_rw [hsplit]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  exact bpz_cutoff_root_tilt P X hX hγ hγ2 M hM Xc hXc r x _ (hHx x)

/-- A measurable family of finite measures integrates jointly measurable integrands to a jointly
measurable function. -/
theorem bpz_measurable_lintegral_finite_family {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (m : α → Measure ℂ) (hm : Measurable m)
    (hfin : ∀ a, IsFiniteMeasure (m a)) (g : β → ℂ → ℝ≥0∞)
    (hg : Measurable (Function.uncurry g)) :
    Measurable (fun p : α × β => ∫⁻ y, g p.2 y ∂m p.1) := by
  set c : α → ℝ≥0∞ := (m · Set.univ + 1) with hc
  have hcm : Measurable c :=
    (Measure.measurable_coe MeasurableSet.univ |>.comp hm).add measurable_const
  have hc0 : ∀ a, c a ≠ 0 := fun a => by simp [hc]
  have hctop : ∀ a, c a ≠ ⊤ := fun a => by
    finiteness
  let κ : ProbabilityTheory.Kernel (α × β) ℂ := ⟨fun p => (c p.1)⁻¹ • m p.1, (by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    exact ((hcm.comp measurable_fst).inv).mul
      ((Measure.measurable_coe hs).comp (hm.comp measurable_fst)))⟩
  have hκfin : ProbabilityTheory.IsFiniteKernel κ := by
    refine ⟨⟨1, ENNReal.one_lt_top, fun p => ?_⟩⟩
    erw [Measure.smul_apply, smul_eq_mul]
    rw [← ENNReal.inv_mul_cancel (hc0 _) (hctop _)]
    gcongr
    simp [hc]
  conv => rhs; equals fun p => c p.1 * ∫⁻ y, g p.2 y ∂κ p =>
    funext p
    erw [lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel (hc0 _) (hctop _), one_mul]
  fun_prop

end DOZZ.Proofs

end

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory Topology
open scoped _root_.ENNReal _root_.NNReal

/-! # The mixed cutoff mass of the Ward identity

On a bounded region (a cutoff function `ρ`) the degenerate four-point weight is integrated
against the cutoff chaos, and elsewhere against the limit chaos. Rooting the mixed mass at a point
`x` of the cutoff region multiplies it by `e^{γ² h_r(x)}` and replaces the two chaos measures by
the translation kernels `e^{γ² Λ_r(x - ·)}` and `e^{γ² Λ¹_r(x - ·)}`; the factor `e^{γ² h_r(x)}`
is the only dependence on the pinning at the root. -/

/-- The degenerate four-point weight without its factors of `|x|₊`. -/
def bpzTildeWeight (γ χ α₁ α₂ : ℝ) (z x : ℂ) : ℝ :=
  ‖x - z‖ ^ (γ * χ) * ‖x‖ ^ (-(γ * α₁)) * ‖x - 1‖ ^ (-(γ * α₂))

/-- The cutoff-region kernel of the rooted mixed mass. -/
def bpzCutRootKernel (γ r : ℝ) (x y : ℂ) : ℝ :=
  Real.exp (γ ^ 2 * (bpzLam r (x - y) + bpzPin r y))

/-- The limit-region kernel of the rooted mixed mass. -/
def bpzLimRootKernel (γ r : ℝ) (x y : ℂ) : ℝ :=
  Real.exp (γ ^ 2 * (bpzTruncLog r (x - y) + Real.log (normPlus y)))

theorem continuous_bpzLam (r : ℝ) : Continuous (bpzLam r) := by
  refine (LipschitzWith.of_dist_le_mul fun w w' => ?_).continuous (K := Real.toNNReal (Real.exp r))
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (Real.exp_pos r).le]
  exact abs_bpzLam_sub_le r w w'

theorem bpzPin_eq_interval (r : ℝ) (x : ℂ) :
    bpzPin r x = (2 * Real.pi)⁻¹ *
      ∫ θ in 0..2 * Real.pi,
        Real.log (normPlus (x + Real.exp (-r) * Complex.exp (θ * Complex.I))) := by
  rw [bpzPin, bpz_integral_circleMeasure_eq x r (fun a => Real.log (normPlus a)) (Real.measurable_log.comp bpz_measurable_normPlus)]
  rfl

theorem abs_bpzPin_sub_le' (r : ℝ) (x x' : ℂ) : |bpzPin r x - bpzPin r x'| ≤ ‖x - x'‖ := by
  have hcont : ∀ c : ℂ, Continuous fun θ : ℝ =>
      Real.log (normPlus (c + Real.exp (-r) * Complex.exp (θ * Complex.I))) := by
    intro c
    refine (Real.continuousOn_log.comp_continuous (bpz_continuous_normPlus.comp
      (continuous_const.add (continuous_const.mul (Complex.continuous_exp.comp
        (Complex.continuous_ofReal.mul continuous_const))))) fun θ => ?_)
    exact (bpz_normPlus_pos _).ne'
  rw [bpzPin_eq_interval, bpzPin_eq_interval, ← mul_sub,
    ← intervalIntegral.integral_sub ((hcont x).intervalIntegrable _ _)
      ((hcont x').intervalIntegrable _ _)]
  have hpi : 0 < 2 * Real.pi := by positivity
  rw [abs_mul, abs_of_pos (inv_pos.mpr hpi)]
  have hb : ∀ θ ∈ Set.uIoc 0 (2 * Real.pi),
      ‖Real.log (normPlus (x + Real.exp (-r) * Complex.exp (θ * Complex.I))) -
        Real.log (normPlus (x' + Real.exp (-r) * Complex.exp (θ * Complex.I)))‖ ≤ ‖x - x'‖ := by
    intro θ _
    refine (abs_log_normPlus_sub_le' _ _).trans (le_of_eq ?_)
    congr 1
    ring
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos hpi] at hint
  refine le_of_le_of_eq (b := (2 * Real.pi)⁻¹ * (‖x - x'‖ * (2 * Real.pi))) ?_ ?_
  · gcongr
  field_simp

theorem continuous_bpzPin (r : ℝ) : Continuous (bpzPin r) := by
  refine (LipschitzWith.of_dist_le_mul fun w w' => ?_).continuous (K := 1)
  rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul]
  exact abs_bpzPin_sub_le' r w w'

theorem measurable_bpzCutRootDensity (γ r : ℝ) (x : ℂ) :
    Measurable (bpzCutRootDensity γ r x) := by
  refine ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (Measurable.const_mul ?_ _))
  exact (((continuous_bpzLam r).comp (continuous_const.sub continuous_id)).measurable.add
    measurable_const).add (continuous_bpzPin r).measurable

theorem measurable_bpzLimRootDensity (γ r : ℝ) (x : ℂ) :
    Measurable (bpzLimRootDensity γ r x) := by
  refine ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (Measurable.const_mul ?_ _))
  exact (((continuous_bpzTruncLog r).comp (continuous_const.sub continuous_id)).measurable.add
    measurable_const).add (Real.measurable_log.comp bpz_measurable_normPlus)

end DOZZ.Proofs

section

/-! # Signed cutoff rooting

The cutoff rooting identity for real functionals: if the functional is absolutely integrable
against the cutoff chaos, its expectation equals the reference-measure integral of the rooted
expectation. The proof applies the nonnegative identity to the positive and negative parts. -/

open MeasureTheory _root_.ProbabilityTheory Filter Topology
open scoped _root_.ENNReal _root_.NNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The rooted expectation of a nonnegative functional is measurable in the root. -/
theorem measurable_bpz_cutoff_root_lintegral (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ)
    (hM : IsGMCOf P X γ M) (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) (r : ℝ)
    (H : ℂ → Measure ℂ → Measure ℂ → ℝ≥0∞)
    (hHm : Measurable (fun p : Ω × ℂ => H p.2 (regularizedGMC P Xc γ r p.1) (M p.1)))
    (hHx : ∀ x, Measurable (fun q : Measure ℂ × Measure ℂ => H x q.1 q.2)) :
    Measurable (fun x => ∫⁻ ω, H x ((regularizedGMC P Xc γ r ω).withDensity
      (bpzCutRootDensity γ r x)) ((M ω).withDensity (bpzLimRootDensity γ r x)) ∂P) := by
  /- The pointwise rooted expectation of a nonnegative functional, written through the cutoff
density: it is measurable in the root. -/
  have bpz_cutoff_root_lintegral_eq (x : ℂ) :
      ∫⁻ ω, H x ((regularizedGMC P Xc γ r ω).withDensity (bpzCutRootDensity γ r x))
          ((M ω).withDensity (bpzLimRootDensity γ r x)) ∂P =
        ∫⁻ ω, ENNReal.ofReal (Real.exp (γ * Xc ω x r - γ ^ 2 / 2 * ∫ ω', Xc ω' x r ^ 2 ∂P)) *
          H x (regularizedGMC P Xc γ r ω) (M ω) ∂P := (bpz_cutoff_root_tilt P X hX hγ hγ2 M hM Xc hXc r x (H x) (hHx x)).symm
  let _ : IsProbabilityMeasure P := hX.1
  simp_rw [bpz_cutoff_root_lintegral_eq]
  exact (((ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (((hXc.1 r).const_mul γ).sub
    (((measurable_bpz_circle_variance P Xc hXc.1 r).comp measurable_snd).const_mul _)))).mul hHm).comp measurable_swap).lintegral_prod_right'

/-- Integrals of jointly measurable integrands against the cutoff chaos are measurable. -/
theorem measurable_lintegral_regularizedGMC (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) (γ r : ℝ)
    (G : Ω × ℂ → ℝ≥0∞) (hG : Measurable G) :
    Measurable (fun ω => ∫⁻ x, G (ω, x) ∂regularizedGMC P Xc γ r ω) := by
  let _ : IsProbabilityMeasure P := hX.1
  set dens : Ω × ℂ → ℝ≥0∞ := fun p => ENNReal.ofReal
    (Real.exp (γ * Xc p.1 p.2 r - γ ^ 2 / 2 * ∫ ω', Xc ω' p.2 r ^ 2 ∂P) *
      normPlus p.2 ^ (-4 : ℝ)) with hdens
  have hdm : Measurable dens := by
    refine ENNReal.measurable_ofReal.comp (Measurable.mul ?_ ?_)
    · exact Real.measurable_exp.comp (((hXc.1 r).const_mul γ).sub
        (((measurable_bpz_circle_variance P Xc hXc.1 r).comp measurable_snd).const_mul _))
    · exact (bpz_measurable_normPlus.comp measurable_snd).pow_const _
  have heq : ∀ ω, ∫⁻ x, G (ω, x) ∂regularizedGMC P Xc γ r ω = ∫⁻ x, dens (ω, x) * G (ω, x) := by
    intro ω
    change ∫⁻ x, G (ω, x) ∂(volume.withDensity fun x => dens (ω, x)) = _
    have hd : Measurable fun x => dens (ω, x) := hdm.comp (measurable_const.prodMk measurable_id)
    have hg : Measurable fun x => G (ω, x) := hG.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_withDensity_eq_lintegral_mul _ hd hg]
    rfl
  simp_rw [heq]
  fun_prop

/-- The signed cutoff rooting identity. -/
theorem bpz_cutoff_deroot_real (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (hMm : Measurable M) (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc) (r : ℝ)
    (F : ℂ → Measure ℂ → Measure ℂ → ℝ)
    (hFm : Measurable (fun p : Ω × ℂ => F p.2 (regularizedGMC P Xc γ r p.1) (M p.1)))
    (hFx : ∀ x, Measurable (fun q : Measure ℂ × Measure ℂ => F x q.1 q.2))
    (hint : ∫⁻ ω, ∫⁻ x, ENNReal.ofReal |F x (regularizedGMC P Xc γ r ω) (M ω)|
      ∂regularizedGMC P Xc γ r ω ∂P < ⊤) :
    ∫ ω, ∫ x, F x (regularizedGMC P Xc γ r ω) (M ω) ∂regularizedGMC P Xc γ r ω ∂P =
      ∫ x, normPlus x ^ (-4 : ℝ) *
        ∫ ω, F x ((regularizedGMC P Xc γ r ω).withDensity (bpzCutRootDensity γ r x))
          ((M ω).withDensity (bpzLimRootDensity γ r x)) ∂P := by
  let _ : IsProbabilityMeasure P := hX.1
  set Mr : Ω → Measure ℂ := fun ω => regularizedGMC P Xc γ r ω with hMr
  set T₁ : ℂ → Ω → Measure ℂ := fun x ω => (Mr ω).withDensity (bpzCutRootDensity γ r x)
  set T₂ : ℂ → Ω → Measure ℂ := fun x ω => (M ω).withDensity (bpzLimRootDensity γ r x)
  set Hp : ℂ → Measure ℂ → Measure ℂ → ℝ≥0∞ := fun x m₁ m₂ => ENNReal.ofReal (F x m₁ m₂)
  set Hn : ℂ → Measure ℂ → Measure ℂ → ℝ≥0∞ := fun x m₁ m₂ => ENNReal.ofReal (-F x m₁ m₂)
  have hHpm :=
    ENNReal.measurable_ofReal.comp hFm
  have hHnm :=
    ENNReal.measurable_ofReal.comp hFm.neg
  have hHpx : ∀ x, Measurable (fun q : Measure ℂ × Measure ℂ => Hp x q.1 q.2) :=
    fun x => ENNReal.measurable_ofReal.comp (hFx x)
  have hHnx : ∀ x, Measurable (fun q : Measure ℂ × Measure ℂ => Hn x q.1 q.2) :=
    fun x => ENNReal.measurable_ofReal.comp (hFx x).neg
  have hp := bpz_cutoff_deroot P X hX hγ hγ2 M hM Xc hXc r Hp hHpm hHpx
  have hn := bpz_cutoff_deroot P X hX hγ hγ2 M hM Xc hXc r Hn hHnm hHnx
  have habs : ∀ ω x, ENNReal.ofReal |F x (Mr ω) (M ω)| =
      Hp x (Mr ω) (M ω) + Hn x (Mr ω) (M ω) := by
    intro ω x
    simp only [Hp, Hn]
    rcases le_total 0 (F x (Mr ω) (M ω)) with h | h
    · rw [abs_of_nonneg h, ENNReal.ofReal_of_nonpos (neg_nonpos.mpr h), add_zero]
    · rw [abs_of_nonpos h, ENNReal.ofReal_of_nonpos h, zero_add]
  -- finiteness of the two parts
  have hApm :=
    measurable_lintegral_regularizedGMC P X hX Xc hXc γ r (fun p => Hp p.2 (Mr p.1) (M p.1))
      hHpm
  have hAnm :=
    measurable_lintegral_regularizedGMC P X hX Xc hXc γ r (fun p => Hn p.2 (Mr p.1) (M p.1))
      hHnm
  have hAp : ∫⁻ ω, ∫⁻ x, Hp x (Mr ω) (M ω) ∂Mr ω ∂P < ⊤ := by
    refine lt_of_le_of_lt (lintegral_mono fun ω => lintegral_mono fun x => ?_) hint
    rw [habs]; exact le_self_add
  have hAn : ∫⁻ ω, ∫⁻ x, Hn x (Mr ω) (M ω) ∂Mr ω ∂P < ⊤ := by
    refine lt_of_le_of_lt (lintegral_mono fun ω => lintegral_mono fun x => ?_) hint
    rw [habs]; exact le_add_self
  -- the left side
  -- the right side
  have hcoef_pos : ∀ x : ℂ, ENNReal.ofReal (normPlus x ^ (-4 : ℝ)) ≠ 0 := by
    intro x
    exact (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (bpz_normPlus_pos x) _)).ne'
  set c : ℂ → ℝ≥0∞ := fun x => ENNReal.ofReal (normPlus x ^ (-4 : ℝ)) with hc
  have hcm : Measurable c := ENNReal.measurable_ofReal.comp (bpz_measurable_normPlus.pow_const _)
  have hBpm' : Measurable fun x => c x * ∫⁻ ω, Hp x (T₁ x ω) (T₂ x ω) ∂P := hcm.mul (measurable_bpz_cutoff_root_lintegral P X hX hγ hγ2 M hM Xc hXc r Hp hHpm hHpx)
  have hBnm' : Measurable fun x => c x * ∫⁻ ω, Hn x (T₁ x ω) (T₂ x ω) ∂P := hcm.mul (measurable_bpz_cutoff_root_lintegral P X hX hγ hγ2 M hM Xc hXc r Hn hHnm hHnx)
  have hBp := hp.symm ▸ hAp
  have hBn := hn.symm ▸ hAn
  have hfinp := ae_lt_top hBpm' hBp.ne
  have hfinn := ae_lt_top hBnm' hBn.ne
  have hT₁ : ∀ x, Measurable (T₁ x) := by
    intro x
    refine Measure.measurable_of_measurable_coe _ fun t ht => ?_
    have h : (fun ω => T₁ x ω t) = (fun μ : Measure ℂ =>
        ∫⁻ y, t.indicator (bpzCutRootDensity γ r x) y ∂μ) ∘
          (fun ω => regularizedGMC P Xc γ r ω) := by
      funext ω
      simp [T₁, Mr, withDensity_apply _ ht, lintegral_indicator ht]
    exact h ▸ (Measure.measurable_lintegral ((measurable_bpzCutRootDensity γ r x).indicator ht)).comp
      (regularizedGMC_measurable P X hX Xc hXc γ r)
  have hT₂ : ∀ x, Measurable (T₂ x) := by
    intro x
    refine Measure.measurable_of_measurable_coe _ fun t ht => ?_
    have h : (T₂ x · t) = (fun μ =>
        ∫⁻ y, t.indicator (bpzLimRootDensity γ r x) y ∂μ) ∘ M := by
      funext ω
      simp [T₂, withDensity_apply _ ht, lintegral_indicator ht]
    exact h ▸ (Measure.measurable_lintegral ((measurable_bpzLimRootDensity γ r x).indicator ht)).comp
      hMm
  conv_lhs => equals (∫⁻ ω, ∫⁻ x, Hp x (Mr ω) (M ω) ∂Mr ω ∂P).toReal -
    (∫⁻ ω, ∫⁻ x, Hn x (Mr ω) (M ω) ∂Mr ω ∂P).toReal =>
    have hcongr : (fun ω => ∫ x, F x (Mr ω) (M ω) ∂Mr ω) =ᵐ[P]
        fun ω => (∫⁻ x, Hp x (Mr ω) (M ω) ∂Mr ω).toReal -
          (∫⁻ x, Hn x (Mr ω) (M ω) ∂Mr ω).toReal := by
      filter_upwards [(ae_lt_top (measurable_lintegral_regularizedGMC P X hX Xc hXc γ r
        (fun p => ENNReal.ofReal |F p.2 (Mr p.1) (M p.1)|)
        (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hFm))) hint.ne)] with ω hω
      exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part (by
        refine ⟨(hFm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_norm]
        simpa only [Real.norm_eq_abs] using hω)
    have e1 := integral_toReal hApm.aemeasurable (ae_lt_top hApm hAp.ne)
    have e2 := integral_toReal hAnm.aemeasurable (ae_lt_top hAnm hAn.ne)
    rw [integral_congr_ae hcongr, integral_sub
      (integrable_toReal_of_lintegral_ne_top hApm.aemeasurable hAp.ne)
      (integrable_toReal_of_lintegral_ne_top hAnm.aemeasurable hAn.ne), e1, e2]
  conv_rhs => equals (∫⁻ x, c x * ∫⁻ ω, Hp x (T₁ x ω) (T₂ x ω) ∂P).toReal -
    (∫⁻ x, c x * ∫⁻ ω, Hn x (T₁ x ω) (T₂ x ω) ∂P).toReal =>
    have hcongr : (fun x => normPlus x ^ (-4 : ℝ) * ∫ ω, F x (T₁ x ω) (T₂ x ω) ∂P) =ᵐ[volume]
        fun x => (c x * ∫⁻ ω, Hp x (T₁ x ω) (T₂ x ω) ∂P).toReal -
          (c x * ∫⁻ ω, Hn x (T₁ x ω) (T₂ x ω) ∂P).toReal := by
      filter_upwards [hfinp, hfinn] with x hxp hxn
      have hc0 : c x ≠ 0 := hcoef_pos x
      have hp' : ∫⁻ ω, Hp x (T₁ x ω) (T₂ x ω) ∂P < ⊤ := by
        rcases ENNReal.mul_lt_top_iff.mp hxp with h | h | h
        · exact h.2
        · exact absurd h hc0
        · exact h ▸ ENNReal.zero_lt_top
      have hn' : ∫⁻ ω, Hn x (T₁ x ω) (T₂ x ω) ∂P < ⊤ := by
        rcases ENNReal.mul_lt_top_iff.mp hxn with h | h | h
        · exact h.2
        · exact absurd h hc0
        · exact h ▸ ENNReal.zero_lt_top
      have hmeasω : Measurable fun ω => F x (T₁ x ω) (T₂ x ω) :=
        (hFx x).comp ((hT₁ x).prodMk (hT₂ x))
      have hIω : Integrable (fun ω => F x (T₁ x ω) (T₂ x ω)) P := by
        refine ⟨hmeasω.aestronglyMeasurable, ?_⟩
        simp [hasFiniteIntegral_iff_norm, Real.norm_eq_abs]
        have hsplit : ∀ ω, ENNReal.ofReal |F x (T₁ x ω) (T₂ x ω)| =
            Hp x (T₁ x ω) (T₂ x ω) + Hn x (T₁ x ω) (T₂ x ω) := by
          intro ω
          simp only [Hp, Hn]
          rcases le_total 0 (F x (T₁ x ω) (T₂ x ω)) with h | h
          · rw [abs_of_nonneg h, ENNReal.ofReal_of_nonpos (neg_nonpos.mpr h), add_zero]
          · rw [abs_of_nonpos h, ENNReal.ofReal_of_nonpos h, zero_add]
        simp_rw [hsplit]
        have hmHp : Measurable fun ω => Hp x (T₁ x ω) (T₂ x ω) :=
          ENNReal.measurable_ofReal.comp hmeasω
        rw [lintegral_add_left hmHp]
        exact ENNReal.add_lt_top.mpr ⟨hp', hn'⟩
      rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hIω, ENNReal.toReal_mul,
        ENNReal.toReal_mul, hc, ENNReal.toReal_ofReal (Real.rpow_nonneg
          (bpz_normPlus_pos x).le _)]
      ring
    have e1 := integral_toReal hBpm'.aemeasurable hfinp
    have e2 := integral_toReal hBnm'.aemeasurable hfinn
    rw [integral_congr_ae hcongr, integral_sub
      (integrable_toReal_of_lintegral_ne_top hBpm'.aemeasurable hBp.ne)
      (integrable_toReal_of_lintegral_ne_top hBnm'.aemeasurable hBn.ne), e1, e2]
  rw [hp, hn]

end DOZZ.Proofs

end

namespace DOZZ.Proofs

open Filter MeasureTheory Topology
open scoped _root_.ENNReal _root_.NNReal

/-! # Kernel estimates for the rooted mixed mass

The cutoff-region kernel `e^{γ²(Λ_r(x - y) + h_r(y))}` is differentiable in `x` off the diagonal
and log-Lipschitz in `x` uniformly in `y`. The limit-region kernel
`e^{γ²(Λ¹_r(x - y) + log|y|₊)}` equals `(|y|₊ / |x - y|)^{γ²}` once `|x - y| ≥ e^{-r}`; on a ball
kept at distance `δ` from the limit region it is differentiable and Lipschitz in `x` with a
constant independent of `y`. -/

theorem norm_bpzLamDeriv_le_exp (r : ℝ) (w : ℂ) : ‖bpzLamDeriv r w‖ ≤ Real.exp r := by
  have hpt : ∀ θ : ℝ, ‖bpzTruncLogDeriv r (w + Real.exp (-r) * Complex.exp (θ * Complex.I))‖ ≤
      Real.exp r := fun θ => (norm_bpzTruncLogDeriv_le r _).1
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const
    (fun θ (_ : θ ∈ Set.uIoc 0 (2 * Real.pi)) => hpt θ)
  rw [sub_zero, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hint
  unfold bpzLamDeriv
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by positivity :
    (0 : ℝ) < 2 * Real.pi))]
  refine le_of_le_of_eq (b := (2 * Real.pi)⁻¹ * (Real.exp r * (2 * Real.pi))) ?_ ?_
  · gcongr
  field_simp

theorem bpzLam_le (r : ℝ) (w : ℂ) : bpzLam r w ≤ r := by
  rw [bpzLam_eq_interval]
  have hpi : 0 < 2 * Real.pi := by positivity
  have hcont : Continuous fun θ : ℝ =>
      bpzTruncLog r (w + Real.exp (-r) * Complex.exp (θ * Complex.I)) :=
    (continuous_bpzTruncLog r).comp (continuous_const.add (continuous_const.mul
      (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))))
  have hle : ∫ θ in 0..2 * Real.pi,
      bpzTruncLog r (w + Real.exp (-r) * Complex.exp (θ * Complex.I)) ≤
        ∫ _θ in 0..2 * Real.pi, r :=
    intervalIntegral.integral_mono_on hpi.le (hcont.intervalIntegrable _ _)
      intervalIntegrable_const fun θ _ => bpzTruncLog_le r _
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hle
  refine le_of_le_of_eq (mul_le_mul_of_nonneg_left hle (by positivity)) ?_
  field_simp

theorem bpz_abs_exp_sub_exp_le (a b : ℝ) :
    |Real.exp a - Real.exp b| ≤ Real.exp (max a b) * |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm, max_comm, abs_sub_comm a b]
    exact this b a (le_of_not_ge hab)
  rw [max_eq_right hab, abs_of_nonpos (by linarith [Real.exp_le_exp.mpr hab]),
    abs_of_nonpos (by linarith)]
  have h := Real.add_one_le_exp (a - b)
  rw [show Real.exp a = Real.exp b * Real.exp (a - b) by
    rw [← Real.exp_add]; ring_nf]
  have hb := Real.exp_pos b
  nlinarith

/-- The cutoff-region kernel is differentiable off the diagonal. -/
theorem hasFDerivAt_bpzCutRootKernel (γ r : ℝ) {x y : ℂ} (hxy : x ≠ y) :
    HasFDerivAt (bpzCutRootKernel γ r · y)
      ((bpzCutRootKernel γ r x y * γ ^ 2) • bpzLamDeriv r (x - y)) x := by
  have hin : HasFDerivAt (fun x' => γ ^ 2 * (bpzLam r (x' - y) + bpzPin r y))
      (γ ^ 2 • bpzLamDeriv r (x - y)) x := by
    have := (((hasFDerivAt_bpzLam r (sub_ne_zero.mpr hxy)).comp x ((hasFDerivAt_id x).sub_const y)).add_const (bpzPin r y)).const_mul (γ ^ 2)
    simpa using this
  unfold bpzCutRootKernel
  convert hin.exp using 1
  rw [smul_smul]

/-- The Lipschitz bound of the cutoff-region kernel in the root. -/
theorem abs_bpzCutRootKernel_sub_le (γ r : ℝ) (x x' y : ℂ) :
    |bpzCutRootKernel γ r x y - bpzCutRootKernel γ r x' y| ≤
      γ ^ 2 * Real.exp (γ ^ 2 * r) * Real.exp (γ ^ 2 * bpzPin r y) * Real.exp r * ‖x - x'‖ := by
  unfold bpzCutRootKernel
  have hγ := sq_nonneg γ
  set a := γ ^ 2 * (bpzLam r (x - y) + bpzPin r y)
  set b := γ ^ 2 * (bpzLam r (x' - y) + bpzPin r y)
  have hmax : max a b ≤ γ ^ 2 * r + γ ^ 2 * bpzPin r y := by
    have h1 := bpzLam_le r (x - y)
    have h2 := bpzLam_le r (x' - y)
    apply max_le <;> nlinarith
  have hab : |a - b| ≤ γ ^ 2 * (Real.exp r * ‖x - x'‖) := by
    have h := abs_bpzLam_sub_le r (x - y) (x' - y)
    conv at h => rhs; rhs; rhs; ring
    have : a - b = γ ^ 2 * (bpzLam r (x - y) - bpzLam r (x' - y)) := by ring
    rw [this, abs_mul, abs_of_nonneg hγ]
    exact mul_le_mul_of_nonneg_left h hγ
  have hexp := bpz_abs_exp_sub_exp_le a b
  refine le_trans hexp ?_
  refine le_of_le_of_eq (b := Real.exp (γ ^ 2 * r + γ ^ 2 * bpzPin r y) * (γ ^ 2 * (Real.exp r * ‖x - x'‖))) ?_ ?_
  · gcongr
  rw [Real.exp_add]; ring

theorem bpzTruncLog_eq_of_le (r : ℝ) {w : ℂ} (hw : Real.exp (-r) ≤ ‖w‖) :
    bpzTruncLog r w = -Real.log ‖w‖ := by
  simp [bpzTruncLog, max_eq_right hw]

/-- The limit-region kernel is differentiable off the truncation circle. -/
theorem hasFDerivAt_bpzLimRootKernel (γ r : ℝ) {x y : ℂ} (hxy : ‖x - y‖ ≠ Real.exp (-r)) :
    HasFDerivAt (bpzLimRootKernel γ r · y)
      ((bpzLimRootKernel γ r x y * γ ^ 2) • bpzTruncLogDeriv r (x - y)) x := by
  have hin : HasFDerivAt (fun x' => γ ^ 2 * (bpzTruncLog r (x' - y) + Real.log (normPlus y)))
      (γ ^ 2 • bpzTruncLogDeriv r (x - y)) x := by
    have := (((hasFDerivAt_bpzTruncLog r hxy).comp x ((hasFDerivAt_id x).sub_const y)).add_const (Real.log (normPlus y))).const_mul (γ ^ 2)
    simpa using this
  unfold bpzLimRootKernel
  convert hin.exp using 1
  rw [smul_smul]

/-- Upper bound of the limit-region kernel on a separated bounded region. -/
theorem bpzLimRootKernel_le (γ r : ℝ) {δ R : ℝ} (hδ : 0 < δ) (hδr : Real.exp (-r) ≤ δ)
    {x y : ℂ} (hx : ‖x‖ ≤ R) (hxy : δ ≤ ‖x - y‖) :
    bpzLimRootKernel γ r x y ≤ (1 + (1 + R) / δ) ^ (γ ^ 2) := by
  have hpos := lt_of_lt_of_le hδ hxy
  conv_lhs => equals (normPlus y / ‖x - y‖) ^ (γ ^ 2) =>
    have hpos := lt_of_lt_of_le (Real.exp_pos _) (le_trans hδr hxy)
    unfold bpzLimRootKernel
    rw [bpzTruncLog_eq_of_le r (le_trans hδr hxy), Real.rpow_def_of_pos (div_pos (bpz_normPlus_pos y) hpos),
      Real.log_div (bpz_normPlus_pos y).ne' hpos.ne']
    congr 1
    ring
  have hR := le_trans (norm_nonneg x) hx
  have hny : normPlus y ≤ 1 + R + ‖x - y‖ := by
    unfold normPlus
    have := norm_le_norm_add_norm_sub' y x
    rw [norm_sub_rev] at this
    apply max_le <;> linarith [norm_nonneg (x - y)]
  refine Real.rpow_le_rpow (div_nonneg (bpz_normPlus_pos y).le hpos.le) ?_ (sq_nonneg γ)
  rw [div_le_iff₀ hpos]
  have h1 : (1 + R) ≤ (1 + R) / δ * ‖x - y‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
    exact mul_le_mul_of_nonneg_left hxy (by linarith)
  nlinarith

/-- Lipschitz bound of the limit-region kernel in the root on a separated bounded region. -/
theorem abs_bpzLimRootKernel_sub_le (γ r : ℝ) {δ R : ℝ} (hδ : 0 < δ) (hδr : Real.exp (-r) ≤ δ)
    {x x' y : ℂ} (hx : ‖x‖ ≤ R) (hx' : ‖x'‖ ≤ R) (hxy : δ ≤ ‖x - y‖) (hxy' : δ ≤ ‖x' - y‖) :
    |bpzLimRootKernel γ r x y - bpzLimRootKernel γ r x' y| ≤
      (1 + (1 + R) / δ) ^ (γ ^ 2) * (γ ^ 2 / δ) * ‖x - x'‖ := by
  set a := γ ^ 2 * (bpzTruncLog r (x - y) + Real.log (normPlus y))
  set b := γ ^ 2 * (bpzTruncLog r (x' - y) + Real.log (normPlus y))
  have hka : Real.exp a = bpzLimRootKernel γ r x y := rfl
  have hkb : Real.exp b = bpzLimRootKernel γ r x' y := rfl
  have hab : |a - b| ≤ γ ^ 2 / δ * ‖x - x'‖ := by
    have : a - b = γ ^ 2 * (Real.log ‖x' - y‖ - Real.log ‖x - y‖) := by
      simp only [a, b, bpzTruncLog_eq_of_le r (le_trans hδr hxy),
        bpzTruncLog_eq_of_le r (le_trans hδr hxy')]
      ring
    rw [this, abs_mul, abs_of_nonneg (sq_nonneg γ), abs_sub_comm]
    refine le_of_le_of_eq (b := γ ^ 2 * (‖x - x'‖ / δ)) ?_ ?_
    · gcongr
      exact (CirclePotential.abs_log_sub_log_le hδ hxy hxy').trans (div_le_div_of_nonneg_right (by
        have := abs_norm_sub_norm_le (x - y) (x' - y)
        rwa [show x - y - (x' - y) = x - x' by ring] at this) hδ.le)
    ring
  refine le_trans (bpz_abs_exp_sub_exp_le a b) ?_
  refine le_of_le_of_eq (mul_le_mul (by
    rcases le_total a b with h | h
    · rw [max_eq_right h, hkb]; exact bpzLimRootKernel_le γ r hδ hδr hx' hxy'
    · rw [max_eq_left h, hka]; exact bpzLimRootKernel_le γ r hδ hδr hx hxy) hab (abs_nonneg _) (Real.rpow_nonneg (by
    have hR := le_trans (norm_nonneg x) hx
    positivity) _)) ?_
  ring

theorem bpzCutRootKernel_pos (γ r : ℝ) (x y : ℂ) : 0 < bpzCutRootKernel γ r x y :=
  Real.exp_pos _

theorem bpzLimRootKernel_pos (γ r : ℝ) (x y : ℂ) : 0 < bpzLimRootKernel γ r x y :=
  Real.exp_pos _

/-- The cutoff-region kernel is log-Lipschitz in the root. -/
theorem abs_log_bpzCutRootKernel_sub_le (γ r : ℝ) (y x x' : ℂ) :
    |Real.log (bpzCutRootKernel γ r x y) - Real.log (bpzCutRootKernel γ r x' y)| ≤
      γ ^ 2 * Real.exp r * ‖x - x'‖ := by
  simp [bpzCutRootKernel, Real.log_exp]
  have h := abs_bpzLam_sub_le r (x - y) (x' - y)
  conv at h => rhs; rhs; rhs; ring
  conv_lhs => rhs; equals γ ^ 2 * (bpzLam r (x - y) - bpzLam r (x' - y)) => ring
  rw [abs_mul, abs_of_nonneg (sq_nonneg γ), mul_assoc]
  gcongr

/-- The limit-region kernel is log-Lipschitz in the root on a separated region. -/
theorem abs_log_bpzLimRootKernel_sub_le (γ r : ℝ) {δ : ℝ} (hδ : 0 < δ) (hδr : Real.exp (-r) ≤ δ)
    {x x' y : ℂ} (hxy : δ ≤ ‖x - y‖) (hxy' : δ ≤ ‖x' - y‖) :
    |Real.log (bpzLimRootKernel γ r x y) - Real.log (bpzLimRootKernel γ r x' y)| ≤
      γ ^ 2 / δ * ‖x - x'‖ := by
  simp [bpzLimRootKernel, Real.log_exp, bpzTruncLog_eq_of_le r (le_trans hδr hxy),
    bpzTruncLog_eq_of_le r (le_trans hδr hxy')]
  conv_lhs => arg 1; equals -(γ ^ 2 * (Real.log ‖x - y‖ - Real.log ‖x' - y‖)) => ring
  rw [abs_neg, abs_mul, abs_of_nonneg (sq_nonneg γ)]
  refine le_of_le_of_eq (b := γ ^ 2 * (‖x - x'‖ / δ)) ?_ ?_
  · gcongr
    exact (CirclePotential.abs_log_sub_log_le hδ hxy hxy').trans (div_le_div_of_nonneg_right (by
      have := abs_norm_sub_norm_le (x - y) (x' - y)
      rwa [show x - y - (x' - y) = x - x' by ring] at this) hδ.le)
  ring

end DOZZ.Proofs
