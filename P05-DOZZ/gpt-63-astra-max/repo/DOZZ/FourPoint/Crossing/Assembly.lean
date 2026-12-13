/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Correlations.Residue.ComplementMass
public import DOZZ.FourPoint.BPZ.UnreflectedD
public import DOZZ.FourPoint.Dual.MassComparison
public import DOZZ.Hypergeom.ODE.BranchOverlap

public section

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.Set Topology
open scoped _root_.ENNReal

/-! # Dominated convergence at the negative insertion

An insertion of negative charge contributes a uniformly bounded factor when its
location stays in the unit disk. The dominating mass retains the original positive
charge at zero; it is almost surely finite throughout the strict Seiberg domain.
-/

/-- Removing the bounded negative-charge factor yields a fixed three-point majorant. -/
theorem crossing_coulombWeight_le (γ a b c : ℝ) (z x : ℂ)
    (hz : ‖z‖ ≤ 1) (hxz : x ≠ z) :
    coulombWeight γ ![-γ / 2, a, b] ![z, 0, 1] c x ≤
      ENNReal.ofReal ((1 / 2) ^ (γ * (-γ / 2))) *
        coulombWeight γ ![a, b] ![0, 1] c x := by
  /- The negative half-charge factor is bounded independently of its moving location. -/
  have crossing_negative_factor_le :
      ENNReal.rpow (ENNReal.ofReal (normPlus x / ‖x - z‖)) (γ * (-γ / 2)) ≤
        ENNReal.ofReal ((1 / 2) ^ (γ * (-γ / 2))) := by
    have hn : 0 < normPlus x := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hd := norm_pos_iff.mpr (sub_ne_zero.mpr hxz)
    have hb : 1 / 2 ≤ normPlus x / ‖x - z‖ := by
      rw [le_div_iff₀ hd]
      have hh := norm_sub_le x z
      have h1 : 1 ≤ normPlus x := le_max_left _ _
      have h2 : ‖x‖ ≤ normPlus x := le_max_right _ _
      linarith only [hh, h1, h2, hz]
    rw [coulombWeight_rpow_ofReal (div_pos hn hd)]
    apply ENNReal.ofReal_le_ofReal
    exact Real.rpow_le_rpow_of_nonpos (by norm_num) hb (by nlinarith only [sq_nonneg γ])
  simp only [coulombWeight, Fin.prod_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Fin.prod_univ_zero, mul_one, mul_assoc]
  exact mul_le_mul' (crossing_negative_factor_le) le_rfl

/-- Integrating the negative-factor bound gives a finite fixed mass majorant. -/
theorem crossing_coulombMass_le (ν : Measure ℂ) (γ a b c : ℝ) (z : ℂ)
    (hz : ‖z‖ ≤ 1) (ha : ν {z} = 0) :
    coulombMass γ ν ![-γ / 2, a, b] ![z, 0, 1] c ≤
      ENNReal.ofReal ((1 / 2) ^ (γ * (-γ / 2))) *
        coulombMass γ ν ![a, b] ![0, 1] c := by
  simp only [coulombMass_eq_lintegral_coulombWeight,
    ← lintegral_const_mul _ (measurable_coulombWeight _ _ _ _)]
  apply lintegral_mono_ae
  have h : ∀ᵐ x ∂ν, x ≠ z := by rw [ae_iff]; simpa using ha
  exact h.mono fun x => crossing_coulombWeight_le γ a b c z x hz

/-- For an atomless measure with a finite unshifted mass, the half-charge mass
converges at the collision along every bounded sequence. -/
theorem crossing_coulombMass_tendsto_seq (ν : Measure ℂ) (γ a b c : ℝ)
    (z : ℕ → ℂ) (hz : Tendsto z atTop (𝓝 0)) (hb : ∀ n, ‖z n‖ ≤ 1)
    (h0 : ν {0} = 0) (h1 : ν {1} = 0) (hn : ∀ n, ν {z n} = 0)
    (hfin : coulombMass γ ν ![a, b] ![0, 1] c ≠ ⊤) :
    Tendsto (coulombMass γ ν ![-γ / 2, a, b] ![z ·, 0, 1] c)
      atTop (𝓝 (coulombMass γ ν ![-γ / 2, a, b] ![0, 0, 1] c)) := by
  simp only [coulombMass_eq_lintegral_coulombWeight]
  let C := ENNReal.ofReal ((1 / 2) ^ (γ * (-γ / 2)))
  refine tendsto_lintegral_of_dominated_convergence
    (C * coulombWeight γ ![a, b] ![0, 1] c ·)
    (fun n => measurable_coulombWeight _ _ _ _) ?_ ?_ ?_
  · intro n
    have ha : ∀ᵐ x ∂ν, x ≠ z n := by rw [ae_iff]; simpa using hn n
    exact ha.mono fun x hx => crossing_coulombWeight_le γ a b c _ x (hb n) hx
  · rw [lintegral_const_mul C (measurable_coulombWeight _ _ _ _)]
    finiteness
  · have ha : ∀ᵐ x ∂ν, x ≠ 0 := by rw [ae_iff]; simpa using h0
    have ha1 : ∀ᵐ x ∂ν, x ≠ 1 := by rw [ae_iff]; simpa using h1
    filter_upwards [ha, ha1] with x hx hx1
    have hf : ContinuousAt (fun w =>
        ENNReal.rpow (ENNReal.ofReal (normPlus x / ‖x - w‖)) (γ * (-γ / 2))) 0 := by
      change ContinuousAt (fun w =>
        ENNReal.ofReal (normPlus x / ‖x - w‖) ^ (γ * (-γ / 2))) 0
      apply ENNReal.continuous_rpow_const.continuousAt.comp
      apply ENNReal.continuous_ofReal.continuousAt.comp
      apply ContinuousAt.div continuousAt_const
      · fun_prop
      · simpa using norm_ne_zero_iff.mpr hx
    simp only [coulombWeight, Fin.prod_univ_succ, Matrix.cons_val_zero,
      Matrix.cons_val_succ, Fin.prod_univ_zero, mul_one]
    have hp : 0 < normPlus x := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hr : ENNReal.rpow (ENNReal.ofReal (normPlus x / ‖x - 0‖)) (γ * a) *
        ENNReal.rpow (ENNReal.ofReal (normPlus x / ‖x - 1‖)) (γ * b) *
        ENNReal.rpow (ENNReal.ofReal (normPlus x)) (γ * c) ≠ ⊤ := by
      rw [coulombWeight_rpow_ofReal (div_pos hp (by simpa using norm_pos_iff.mpr hx)),
        coulombWeight_rpow_ofReal (div_pos hp (norm_pos_iff.mpr (sub_ne_zero.mpr hx1))), coulombWeight_rpow_ofReal hp]
      exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
    simp only [mul_assoc] at hr ⊢
    exact ENNReal.Tendsto.mul_const (hf.tendsto.comp hz) (Or.inr hr)

/-! # The real connection determinant used in coefficient extraction -/

/-- The complex connection determinant `gauss_connection_det` specializes to real Gamma entries. -/
theorem crossing_connection_det_real (a b c : ℝ)
    (hc : ∀ n : ℤ, c ≠ n)
    (hδ : ∀ n : ℤ, c - a - b ≠ n) :
    (Real.Gamma c * Real.Gamma (c - a - b) *
        (Real.Gamma (c - a))⁻¹ * (Real.Gamma (c - b))⁻¹) *
      (Real.Gamma (2 - c) * Real.Gamma (a + b - c) *
        (Real.Gamma (a - c + 1))⁻¹ * (Real.Gamma (b - c + 1))⁻¹) -
      (Real.Gamma c * Real.Gamma (a + b - c) *
        (Real.Gamma a)⁻¹ * (Real.Gamma b)⁻¹) *
      (Real.Gamma (2 - c) * Real.Gamma (c - a - b) *
        (Real.Gamma (1 - a))⁻¹ * (Real.Gamma (1 - b))⁻¹) =
    (c - 1) / (c - a - b) := by
  have hd := gauss_connection_det (a : ℂ) (b : ℂ) (c : ℂ) (by
    intro n hn
    apply hc n
    exact_mod_cast hn) (by
    intro n hn
    apply hδ n
    exact_mod_cast hn)
  have hca : c - a = ((c - a : ℝ) : ℂ) := by push_cast; rfl
  have hcb : c - b = ((c - b : ℝ) : ℂ) := by push_cast; rfl
  have hδcast : c - a - b = ((c - a - b : ℝ) : ℂ) := by push_cast; rfl
  have hsum : a + b - c = ((a + b - c : ℝ) : ℂ) := by push_cast; rfl
  have hc2 : 2 - c = ((2 - c : ℝ) : ℂ) := by push_cast; rfl
  have ha1 : 1 - a = ((1 - a : ℝ) : ℂ) := by push_cast; rfl
  have hb1 : 1 - b = ((1 - b : ℝ) : ℂ) := by push_cast; rfl
  have hac : a - c + 1 = ((a - c + 1 : ℝ) : ℂ) := by push_cast; rfl
  have hbc : b - c + 1 = ((b - c + 1 : ℝ) : ℂ) := by push_cast; rfl
  have hcm : c - 1 = ((c - 1 : ℝ) : ℂ) := by push_cast; rfl
  rw [hδcast, hca, hcb, hsum, hc2, ha1, hb1, hac, hbc, hcm] at hd
  simp only [Complex.Gamma_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_inv,
    ← Complex.ofReal_sub, ← Complex.ofReal_div] at hd
  exact Complex.ofReal_injective hd

/-! # Nonresonance and the `K₂ ≠ 0` guard for ordinary half-charge crossing

The guard is the missing hypothesis of erratum K27, see docs/ERRATA-AND-DEVIATIONS.md. -/

/-- The strict crossing hypotheses discharge both integer exclusions and the explicit `K₂ ≠ 0`
requirement (erratum K27, see docs/ERRATA-AND-DEVIATIONS.md) via
`gauss_physical_parameter_range`. -/
theorem crossing_gammaHalf_parameter_guards (γ a ε c : ℝ)
    (hγ : 0 < γ) (hγ2 : γ < 2) (hε : ε < 2 / γ)
    (ha : a < Q γ) (hc : c < Q γ)
    (hs : 2 * Q γ < c + a + ε - γ / 2) :
    let A := gaussParameterA γ (γ / 2) a ε c
    let B := gaussParameterB γ (γ / 2) a ε c
    let C := gaussParameterC γ (γ / 2) a
    (∀ n : ℤ, C ≠ n) ∧
      (∀ n : ℤ, C - A - B ≠ n) ∧ gaussK₂ A B C ≠ 0 := by
  obtain ⟨hA, hAB, hBC, hC, hδ, hδ1, _, hK₂⟩ :=
    DOZZ.gauss_physical_parameter_range γ _ a ε c hγ hγ2 (Or.inl rfl)
      (by linarith) ha (by unfold Q; linarith only [hε, hγ]) hc
  refine ⟨?_, ?_, hK₂.ne'⟩
  · intro n hn
    have hn0 : 0 < n := by exact_mod_cast (hn ▸ (lt_trans (lt_trans hA hAB) hBC))
    have hn1 : n < 1 := by exact_mod_cast (hn ▸ hC)
    omega
  · intro n hn
    have hn0 : 0 < n := by exact_mod_cast (hn ▸ hδ)
    have hn1 : n < 1 := by exact_mod_cast (hn ▸ hδ1)
    omega

/-! # The coefficient ratio in ordinary crossing

The connection determinant is (c-1)/(c-a-b). Gamma recurrence is shared with
the dual seed computation; no new independent Gamma identities are assumed.
-/

/-- The inverse connection coefficient is exactly l(a)l(b)/(l(c)l(a+b-c)). -/
theorem crossing_connection_first_ratio (a b c : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hb1 : b < 1)
    (hc : 0 < c) (hc1 : c < 1)
    (hδ : 0 < c - a - b) (hδ1 : c - a - b < 1) :
    -(Real.Gamma (2 - c) * Real.Gamma (c - a - b) *
        (Real.Gamma (1 - a))⁻¹ * (Real.Gamma (1 - b))⁻¹) /
      ((Real.Gamma c * Real.Gamma (a + b - c) *
        (Real.Gamma a)⁻¹ * (Real.Gamma b)⁻¹) * ((c - 1) / (c - a - b))) =
      lR a * lR b / (lR c * lR (a + b - c)) := by
  let δ := c - a - b
  have hΓa := (Real.Gamma_pos_of_pos ha).ne'
  have hΓb := (Real.Gamma_pos_of_pos hb).ne'
  have hΓ1a := (Real.Gamma_pos_of_pos (sub_pos.mpr ha1)).ne'
  have hΓ1b := (Real.Gamma_pos_of_pos (sub_pos.mpr hb1)).ne'
  have hΓc : Real.Gamma c ≠ 0 := (Real.Gamma_pos_of_pos hc).ne'
  have hΓδ : Real.Gamma (-δ) ≠ 0 := Real.Gamma_ne_zero
    (real_ne_neg_nat_of_frac (k := -1) (by grind)
      (by grind))
  have hcm : c - 1 ≠ 0 := by linarith
  have hdm := hδ.ne'
  rw [show a + b - c = -δ by ring]
  refine Eq.trans ?_ (dual_connection_first_multiplier a b c δ hc hc1 hδ hδ1)
  unfold lR
  grind

/-! # Crossing from the two diagonal coefficients

This is finite matrix algebra on the source's physical Gauss intervals. The
hypotheses describe two diagonal quadratic forms related by the literal connection
matrix; the conclusion identifies their zero-channel and one-channel coefficients.
-/

/-- The zero-channel first coefficient is the exact l-ratio times the
one-channel second coefficient. -/
theorem crossing_diagonal_coefficient_extraction (a b c d₀ d₁ E : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hb1 : b < 1)
    (hc : 0 < c) (hc1 : c < 1)
    (hδ : 0 < c - a - b) (hδ1 : c - a - b < 1)
    (hcn : ∀ n : ℤ, c ≠ n)
    (hδn : ∀ n : ℤ, c - a - b ≠ n)
    (hcross :
      let u := Real.Gamma c * Real.Gamma (c - a - b) *
        (Real.Gamma (c - a))⁻¹ * (Real.Gamma (c - b))⁻¹
      let v := Real.Gamma c * Real.Gamma (a + b - c) *
        (Real.Gamma a)⁻¹ * (Real.Gamma b)⁻¹
      let w := Real.Gamma (2 - c) * Real.Gamma (c - a - b) *
        (Real.Gamma (1 - a))⁻¹ * (Real.Gamma (1 - b))⁻¹
      let x := Real.Gamma (2 - c) * Real.Gamma (a + b - c) *
        (Real.Gamma (a - c + 1))⁻¹ * (Real.Gamma (b - c + 1))⁻¹
      d₀ * u * v + d₁ * w * x = 0)
    (hE : E =
      d₀ * (Real.Gamma c * Real.Gamma (a + b - c) *
        (Real.Gamma a)⁻¹ * (Real.Gamma b)⁻¹) ^ 2 +
      d₁ * (Real.Gamma (2 - c) * Real.Gamma (a + b - c) *
        (Real.Gamma (a - c + 1))⁻¹ * (Real.Gamma (b - c + 1))⁻¹) ^ 2) :
    d₀ = (lR a * lR b / (lR c * lR (a + b - c))) * E := by
  let u := Real.Gamma c * Real.Gamma (c - a - b) *
    (Real.Gamma (c - a))⁻¹ * (Real.Gamma (c - b))⁻¹
  let v := Real.Gamma c * Real.Gamma (a + b - c) *
    (Real.Gamma a)⁻¹ * (Real.Gamma b)⁻¹
  let w := Real.Gamma (2 - c) * Real.Gamma (c - a - b) *
    (Real.Gamma (1 - a))⁻¹ * (Real.Gamma (1 - b))⁻¹
  let x := Real.Gamma (2 - c) * Real.Gamma (a + b - c) *
    (Real.Gamma (a - c + 1))⁻¹ * (Real.Gamma (b - c + 1))⁻¹
  have hdet :=
    crossing_connection_det_real a b c hcn hδn
  have hex := dual_connection_first_seed_scalar d₀ d₁ u v w x hcross (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (Real.Gamma_pos_of_pos (by linarith)).ne'
      (Real.Gamma_pos_of_pos hδ).ne')
      (inv_ne_zero (Real.Gamma_pos_of_pos (sub_pos.mpr ha1)).ne'))
      (inv_ne_zero (Real.Gamma_pos_of_pos (sub_pos.mpr hb1)).ne')) (mul_ne_zero (mul_ne_zero (mul_ne_zero (Real.Gamma_pos_of_pos hc).ne' (Real.Gamma_ne_zero
        (real_ne_neg_nat_of_frac (k := -1) (by push_cast; linarith)
          (by push_cast; linarith))))
        (inv_ne_zero (Real.Gamma_pos_of_pos ha).ne'))
        (inv_ne_zero (Real.Gamma_pos_of_pos hb).ne')) (hdet ▸ div_ne_zero (by linarith) hδ.ne')
  rw [← hE, hdet] at hex
  have hratio := crossing_connection_first_ratio a b c ha ha1 hb hb1 hc hc1 hδ hδ1
  rw [hratio] at hex
  exact hex

/-! # The unit-volume normalization of half-charge crossing

The zero-mode orders differ by exactly one. Cancellation uses positive Gamma
arguments and a positive cosmological constant, so no totalized pole is divided out.
-/

/-- Removing the zero-mode normalization from a full crossing identity gives
exactly the unit-volume multiplier of [KRV, Proposition 9.8]. -/
theorem gammaHalf_crossing_unit_of_full {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (M : Ω → Measure ℂ) (γ μ α' ε α : ℝ)
    (hγ : 0 < γ) (hμ : 0 < μ)
    (hs : 2 * Q γ < α + α' + ε - γ / 2)
    (hfull : structureConstant P M γ μ (α' - γ / 2) ε α =
      gammaHalfCrossingMultiplier γ μ α' ε α *
        structureConstant P M γ μ α' (ε + γ / 2) α) :
    unitVolumeStructureConstant P M γ (α' - γ / 2) ε α =
      gammaHalfUnitCrossingMultiplier γ μ α' ε α *
        unitVolumeStructureConstant P M γ α' (ε + γ / 2) α := by
  let s := sExp γ (α' - γ / 2) ε α
  have hspos : 0 < s := div_pos (by linarith) hγ
  have hr : sExp γ α' (ε + γ / 2) α = s + 1 := by
    dsimp [s, sExp]
    field_simp
    ring
  have hleft : (α + α' + ε - γ / 2 - 2 * Q γ) / γ = s := by
    dsimp [s, sExp]
    congr 1
    ring
  have hright : (α + α' + ε + γ / 2 - 2 * Q γ) / γ = s + 1 := by
    rw [← hr]
    unfold sExp
    congr 1
    ring
  have hG := (Real.Gamma_pos_of_pos hspos).ne'
  have hp := (Real.rpow_pos_of_pos hμ (-s)).ne'
  rw [residue_structureConstant_eq_unitVolume, residue_structureConstant_eq_unitVolume, hr] at hfull
  conv at hfull => rhs; rhs; lhs; lhs; equals μ ^ (-s) * μ⁻¹ =>
    conv_lhs => arg 2; equals -s + -1 => ring
    rw [Real.rpow_add hμ, Real.rpow_neg_one]
  unfold gammaHalfUnitCrossingMultiplier
  grind

/-! # The literal half-charge crossing multiplier

The coefficient extracted from the connection matrix multiplies the unreflected
fusion coefficient at epsilon. This file checks the resulting expression against
the crossing multiplier `gammaHalfCrossingMultiplier`, with all Gamma arguments and signs
retained.
-/

/-- On real inputs the planar Gauss constant is a real l-ratio, including its
totalized values. -/
theorem crossing_planarGauss_real (γ ε : ℝ) :
    (planarGaussConstant (γ ^ 2 / 2) (γ * ε)).re =
      Real.pi / (lR (γ * ε / 2) * lR (-(γ ^ 2) / 4) *
        lR (2 + γ ^ 2 / 4 - γ * ε / 2)) := by
  unfold planarGaussConstant
  have hneg : -(γ ^ 2 / 2) / 2 = -(γ ^ 2) / 4 := by ring
  have hlast : 2 - γ * ε / 2 + γ ^ 2 / 2 / 2 = 2 + γ ^ 2 / 4 - γ * ε / 2 := by ring
  simp only [hneg, hlast, lFun_ofReal_eq_lR, ← Complex.ofReal_mul, ← Complex.ofReal_div,
    Complex.ofReal_re]

/-- Combining the connection ratio and the epsilon-channel fusion coefficient produces the exact
multiplier `gammaHalfCrossingMultiplier`. No nonzero denominator is hidden here. -/
theorem crossing_connection_times_fusion (γ μ a ε c : ℝ) :
    (lR (gaussParameterA γ (γ / 2) a ε c) *
      lR (gaussParameterB γ (γ / 2) a ε c) /
      (lR (gaussParameterC γ (γ / 2) a) *
        lR (gaussParameterA γ (γ / 2) a ε c +
          gaussParameterB γ (γ / 2) a ε c - gaussParameterC γ (γ / 2) a))) *
      (-μ * (planarGaussConstant (γ ^ 2 / 2) (γ * ε)).re) =
        gammaHalfCrossingMultiplier γ μ a ε c := by
  rw [crossing_planarGauss_real]
  unfold gammaHalfCrossingMultiplier
  simp only [lFun_ofReal_re_eq_lR, div_eq_mul_inv, mul_inv]
  ring

/-! # Uniqueness of the real one-channel diagonal coefficients -/

/-- A diagonal norm-square form has unique coefficients on an open set where
the two holomorphic functions have a nonzero Wronskian. -/
theorem crossing_diagonal_norm_coefficients_unique
    {f g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U)
    (A D A' D' : ℝ) {z : ℂ} (hz : z ∈ U)
    (hW : f z * deriv g z - deriv f z * g z ≠ 0)
    (hEq : ∀ w ∈ U, A * ‖f w‖ ^ 2 + D * ‖g w‖ ^ 2 =
      A' * ‖f w‖ ^ 2 + D' * ‖g w‖ ^ 2) : A = A' ∧ D = D' := by
  have hd (a d : ℝ) (w : ℂ) :
      hermitianQuadraticTensor f g a 0 0 d w =
        (a * ‖f w‖ ^ 2 + d * ‖g w‖ ^ 2 : ℝ) := by
    simp only [hermitianQuadraticTensor, zero_mul, add_zero]
    trans a * (f w * star (f w)) + d * (g w * star (g w))
    · ring
    rw [complex_mul_star_eq_normSq, complex_mul_star_eq_normSq,
      Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    push_cast
    ring
  have hcoeff := hermitianTensor_coefficients_eq_of_eqOn hU hf hg A 0 0 D A' 0 0 D'
    hz hW (by
      intro w hw
      rw [hd, hd, hEq w hw])
  exact ⟨Complex.ofReal_injective hcoeff.1, Complex.ofReal_injective hcoeff.2.2.2⟩

/-- In particular, the two real one-channel coefficients in a physical crossing
comparison can be identified without taking a subleading endpoint limit. -/
theorem crossing_one_channel_coefficients_unique
    {H : ℂ → ℂ → ℂ → ℂ → ℂ} (hH : IsGaussHypergeometricFamily H)
    (a b c A D A' D' : ℝ) (hδ : ∀ n : ℤ, c - a - b ≠ n)
    (he : ∀ z ∈ gaussCutPlane,
      A * ‖gaussGMinus H a b c z‖ ^ 2 + D * ‖gaussGPlus H a b c z‖ ^ 2 =
        A' * ‖gaussGMinus H a b c z‖ ^ 2 + D' * ‖gaussGPlus H a b c z‖ ^ 2) :
    A = A' ∧ D = D' := by
  have hδC : ∀ n : ℤ, (c : ℂ) - a - b ≠ n := by
    intro n hn
    apply hδ n
    exact_mod_cast hn
  have hbases := gauss_local_basis_one hH _ _ _ hδC
  have hmid : (1 / 2) ∈ gaussCutPlane := by norm_num [gaussCutPlane]
  exact crossing_diagonal_norm_coefficients_unique gaussCutPlane_isOpen
    (hbases.1.analyticOnNhd gaussCutPlane_isOpen)
    (hbases.2.1.analyticOnNhd gaussCutPlane_isOpen) A D A' D' hmid (by
      refine (hbases.2.2.1 (1 / 2 : ℂ) hmid).2.2 ▸ mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr ?_)
        (Complex.cpow_ne_zero_iff.mpr (Or.inl (by norm_num))))
        (Complex.cpow_ne_zero_iff.mpr (Or.inl (by norm_num)))
      simpa using hδC 0) he

/-! # Interchanging the zero and one channels

The affine GMC moment identity `coulombMass_affine_moment_inf`, including the charge at infinity,
implements the map z ↦ 1-z. All moments retain their totalized convention.
-/

/-- Swapping the last two finite roots also swaps their charges. -/
theorem crossing_mass_swap_last (γ a b c : ℝ) (ν : Measure ℂ) (w : ℂ) :
    coulombMass γ ν ![-γ / 2, a, b] ![w, 1, 0] c =
      coulombMass γ ν ![-γ / 2, b, a] ![w, 0, 1] c := by
  apply lintegral_congr
  intro x
  simp only [Fin.prod_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Fin.prod_univ_zero, mul_one]
  ac_rfl

/-- The half-charge reduced four-point function is symmetric under exchange
of zero and one, throughout its whole carrier. -/
theorem gammaHalf_fourPoint_reflection {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (M : Ω → Measure ℂ) (γ μ a b c : ℝ)
    (hγ : 0 < γ) (hγ2 : γ < 2)
    (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M) (z : ℂ) :
    fourPointT P M γ μ (-γ / 2) a b c z =
      fourPointT P M γ μ (-γ / 2) b a c (1 - z) := by
  have he : infSExp γ ![-γ / 2, a, b] c = fourPointSExp γ (-γ / 2) a b c := by
    unfold infSExp fourPointSExp
    simp only [Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Fin.sum_univ_zero, add_zero]
    congr 1
    ring
  have hm := coulombMass_affine_moment_inf P X hX γ hγ hγ2 M hM
    ![-γ / 2, a, b] ![z, 0, 1] c (-1) 1 (by norm_num)
  rw [show ((-1 : ℂ) * (![z, 0, 1] : Fin 3 → ℂ) · + 1) =
      ![1 - z, 1, 0] by
    funext k
    fin_cases k
    · change (-1) * z + 1 = 1 - z
      ring
    · simp
    · simp,
    he] at hm
  simp only [norm_neg, norm_one, Real.one_rpow, ENNReal.ofReal_one, one_mul] at hm
  simp_rw [crossing_mass_swap_last] at hm
  unfold fourPointT
  rw [show fourPointSExp γ (-γ / 2) b a c = fourPointSExp γ (-γ / 2) a b c by
    unfold fourPointSExp
    congr 1
    ring]
  congr 2
  exact hm.symm

/-! # Using the literal unreflected formula in its admissible channel

The sole analytic premise below is the conclusion of
`gammaHalf_full_unreflected_formula`, specialized with epsilon as the first
charge. The charge a is not required to lie below 2/gamma. Reflection gives a
diagonal one-channel formula on the original cut plane.
-/

/-! # The zero-channel collision mass throughout the strict Seiberg domain -/

/-- The unrooted collision masses are finite almost surely, including at the
coincident configuration where generic injective-root lemmas do not apply. -/
theorem crossing_collision_mass_finite_ae {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (a b c : ℝ) (ha : a < Q γ) (hb : b < Q γ) (hc : c < Q γ)
    (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ∀ᵐ ω ∂P, coulombMass γ (M ω) ![-γ / 2, a, b] ![z, 0, 1] c ≠ ⊤ := by
  filter_upwards [coulomb_mass_pos_finite_ae P X hX γ hγ hγ2 M hM
    ![0, 1] (by
      intro i j h
      fin_cases i <;> fin_cases j <;> simp_all) ![a, b] c (by
      intro j
      fin_cases j
      · exact ha
      · exact hb) hc,
    gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM z] with ω hf hatom
  exact (lt_of_le_of_lt (crossing_coulombMass_le _ γ a b c z hz hatom)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.2.lt_top)).ne

/-! # Inverse expectations at the half-charge collision

A larger inverse order is uniformly bounded by the fixed-disk estimate
`coulombMass_moment_uniform_nonpos`. Vitali therefore applies to the almost sure mass
convergence, for every first charge below Q, including charges above 2/γ.
-/

/-- All inverse orders are uniformly bounded as the negative insertion moves. -/
theorem crossing_collision_inverse_uniform {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (a b c s : ℝ) (hs : s ≤ 0) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ z : ℂ, ‖z‖ ≤ 1 →
      (∫⁻ ω, coulombMass γ (M ω) ![-γ / 2, a, b] ![z, 0, 1] c ^ s ∂P) ≤ C := by
  let A := |γ / 2| + |a| + |b| + |c|
  obtain ⟨C, hC, hbound⟩ := coulombMass_moment_uniform_nonpos
    P X hX γ hγ hγ2 M hM 3 2 (by norm_num) A s hs
  refine ⟨C, hC, ?_⟩
  intro z hz
  apply hbound _ ![-γ / 2, a, b] c s
  · intro j
    fin_cases j
    · change 2 * ‖z‖ ≤ 2
      linarith
    · norm_num
    · norm_num
  · intro j
    fin_cases j
    · change |-γ / 2| ≤ A
      grind
    · change |a| ≤ A
      grind
    · change |b| ≤ A
      grind
  · bound
  · exact le_rfl
  · exact hs

/-- Inverse moments converge at the collision along every sequence in the unit disk. -/
theorem crossing_collision_inverse_expectation_seq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (a b c : ℝ) (ha : a < Q γ) (hb : b < Q γ) (hc : c < Q γ)
    (z : ℕ → ℂ) (hz : Tendsto z atTop (𝓝 0)) (hz1 : ∀ n, ‖z n‖ ≤ 1)
    (s : ℝ) (hs : s < 0) :
    Tendsto (fun n => ∫⁻ ω, coulombMass γ (M ω) ![-γ / 2, a, b] ![z n, 0, 1] c ^ s ∂P)
      atTop (𝓝 (∫⁻ ω, coulombMass γ (M ω) ![-γ / 2, a, b] ![0, 0, 1] c ^ s ∂P)) := by
  let _ : IsProbabilityMeasure P := hX.1
  let f : ℕ → Ω → ℝ≥0∞ := fun n ω => coulombMass γ (M ω) ![-γ / 2, a, b] ![z n, 0, 1] c
  let g : Ω → ℝ≥0∞ := fun ω => coulombMass γ (M ω) ![-γ / 2, a, b] ![0, 0, 1] c
  have hf : ∀ n, AEMeasurable (f n) P := fun n =>
    gmc_coulombMass_aemeasurable P X hX γ hγ hγ2 M hM _ _ _
  have hgfin :=
    crossing_collision_mass_finite_ae P X hX γ hγ hγ2 M hM a b c ha hb hc 0 (by simp)
  have hconv := tendstoInMeasure_of_tendsto_ae
    (fun n => (ENNReal.measurable_toReal.comp_aemeasurable (hf n)).aestronglyMeasurable) (by
      /- No upper bound of `2/γ` on the first charge is needed for the order-zero
collision limit. An almost surely finite unshifted three-point mass dominates. -/
      have crossing_collision_mass_ae :
          ∀ᵐ ω ∂P, Tendsto
            (coulombMass γ (M ω) ![-γ / 2, a, b] ![z ·, 0, 1] c)
            atTop (𝓝 (coulombMass γ (M ω) ![-γ / 2, a, b] ![0, 0, 1] c)) := by
        filter_upwards [coulomb_mass_pos_finite_ae P X hX γ hγ hγ2 M hM
          ![0, 1] (by
            intro i j h
            fin_cases i <;> fin_cases j <;> simp_all) ![a, b] c (by
            intro j
            fin_cases j
            · exact ha
            · exact hb) hc,
          gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM 0,
          gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM 1, (ae_all_iff.mpr fun n => gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM (z n))] with ω hf h0 h1 hnω
        exact crossing_coulombMass_tendsto_seq _ γ a b c z hz hz1 h0 h1 hnω hf.2
      filter_upwards [(crossing_collision_mass_ae), hgfin] with ω hω hωfin
      exact (ENNReal.continuousAt_toReal hωfin).tendsto.comp hω)
  obtain ⟨C, hC, hbound⟩ := crossing_collision_inverse_uniform
    P X hX γ hγ hγ2 M hM a b c (2 * s) (by linarith)
  exact lintegral_rpow_tendsto_of_uniform_moment P f g hf (gmc_coulombMass_aemeasurable P X hX γ hγ hγ2 M hM _ _ _) (fun n =>
    crossing_collision_mass_finite_ae P X hX γ hγ hγ2 M hM a b c ha hb hc (z n) (hz1 n)) hgfin hconv s (2 * s)
    (Or.inr ⟨by linarith, hs⟩) C hC.ne (fun n => hbound (z n) (hz1 n))

/-! # The normalized zero-channel coefficient

This is the probabilistic part of the zero-channel statement. It holds on the whole strict
four-point Seiberg domain, independently of hypergeometric nonresonance or diagonal
classification hypotheses.
-/

/-- The zero-channel constant is the fused structure constant for every first
charge below Q, with no restriction to the unreflected interval. -/
theorem gammaHalf_fourPoint_collision_limit {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (M : Ω → Measure ℂ) (γ μ a b c : ℝ)
    (hγ : 0 < γ) (hγ2 : γ < 2) (hμ : 0 < μ)
    (ha : a < Q γ) (hb : b < Q γ) (hc : c < Q γ)
    (hs : 2 * Q γ < a + b + c - γ / 2)
    (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M) :
    Tendsto (fourPointT P M γ μ (-γ / 2) a b c) (𝓝 0)
      (𝓝 (structureConstant P M γ μ (a - γ / 2) b c)) := by
  /- Removing the unit-disk restriction by taking a sequence tail gives the full
collision limit of the inverse expectation. -/
  have crossing_collision_inverse_expectation (s : ℝ) (hs : s < 0) :
      Tendsto (fun z => ∫⁻ ω, coulombMass γ (M ω) ![-γ / 2, a, b] ![z, 0, 1] c ^ s ∂P)
        (𝓝 0) (𝓝 (∫⁻ ω, coulombMass γ (M ω) ![-γ / 2, a, b] ![0, 0, 1] c ^ s ∂P)) := by
    apply tendsto_iff_seq_tendsto.mpr
    intro z hz
    obtain ⟨N, hN⟩ := eventually_atTop.mp (by
      have ht := continuous_norm.continuousAt.tendsto.comp hz
      simp only [norm_zero] at ht
      exact (ht.eventually_lt_const zero_lt_one).mono fun _ h => h.le)
    apply (tendsto_add_atTop_iff_nat N).mp
    exact crossing_collision_inverse_expectation_seq P X hX γ hγ hγ2 M hM a b c ha hb hc
      (fun n => z (n + N)) (hz.comp (tendsto_add_atTop_nat N))
      (fun n => hN _ (Nat.le_add_left N n)) s hs
  rw [← fourPointT_zero_eq_structureConstant P X M γ μ (γ / 2) a b c
    hγ hγ2 hμ (by linarith) hb hc hs hX hM]
  have hp : 0 < fourPointSExp γ (-γ / 2) a b c := by
    apply div_pos _ hγ
    linarith only [hs]
  obtain ⟨C, hC, hbound⟩ := crossing_collision_inverse_uniform P X hX γ hγ hγ2 M hM
    a b c (-fourPointSExp γ (-γ / 2) a b c) (neg_nonpos.mpr hp.le)
  unfold fourPointT
  simpa only [ENNReal.rpow_eq_pow, neg_div, Function.comp_def] using
    ((ENNReal.continuousAt_toReal (lt_of_le_of_lt (hbound 0 (by simp)) hC).ne).tendsto.comp (crossing_collision_inverse_expectation (-fourPointSExp γ (-γ / 2) a b c) (neg_neg_of_pos hp))).const_mul (2 * μ ^ (-fourPointSExp γ (-γ / 2) a b c) / γ *
      Real.Gamma (fourPointSExp γ (-γ / 2) a b c))

/-! # Crossing coefficient assembly with both analytic inputs visible

The two premises are literal specializations of the conclusions of
`degenerateFourPoint_diagonal_classification` and
`gammaHalf_full_unreflected_formula`. This is not the unconditional proof of
`DOZZ.gammaHalf_crossing`, nor a reduction from the unreflected formula alone. The global
zero-channel classification remains an additional BPZ input.
-/

/-- With the original diagonal classification and the admissible epsilon-channel
unreflected formula, the connection matrix gives both literal crossing identities. -/
theorem gammaHalf_crossing_of_diagonal_and_unreflected {Ω : Type*} [MeasurableSpace Ω]
    {H : ℂ → ℂ → ℂ → ℂ → ℂ} (hH : IsGaussHypergeometricFamily H)
    (P : Measure Ω) (X : Ω → Distr) (M : Ω → Measure ℂ) (γ μ α' ε α : ℝ)
    (hγ : 0 < γ) (hγ2 : γ < 2) (hμ : 0 < μ)
    (hεhi : ε < 2 / γ) (hα : α < Q γ) (hα' : α' < Q γ)
    (hs : 2 * Q γ < α + α' + ε - γ / 2)
    (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M)
    (hdiagonal :
      let a := gaussParameterA γ (γ / 2) α' ε α
      let b := gaussParameterB γ (γ / 2) α' ε α
      let c := gaussParameterC γ (γ / 2) α'
      ∀ z ∈ gaussCutPlane, fourPointT P M γ μ (-γ / 2) α' ε α z =
        structureConstant P M γ μ (α' - γ / 2) ε α *
          (‖gaussFMinus H a b c z‖ ^ 2 + gaussCoefficientRatio a b c *
            ‖gaussFPlus H a b c z‖ ^ 2))
    (hformula :
      let a := gaussParameterA γ (γ / 2) ε α' α
      let b := gaussParameterB γ (γ / 2) ε α' α
      let c := gaussParameterC γ (γ / 2) ε
      ∀ z ∈ gaussCutPlane, fourPointT P M γ μ (-γ / 2) ε α' α z =
        structureConstant P M γ μ (ε - γ / 2) α' α * ‖gaussFMinus H a b c z‖ ^ 2 +
        (-μ * (planarGaussConstant (γ ^ 2 / 2) (γ * ε)).re) *
          structureConstant P M γ μ (ε + γ / 2) α' α * ‖gaussFPlus H a b c z‖ ^ 2) :
    structureConstant P M γ μ (α' - γ / 2) ε α =
      gammaHalfCrossingMultiplier γ μ α' ε α *
        structureConstant P M γ μ α' (ε + γ / 2) α ∧
    unitVolumeStructureConstant P M γ (α' - γ / 2) ε α =
      gammaHalfUnitCrossingMultiplier γ μ α' ε α *
        unitVolumeStructureConstant P M γ α' (ε + γ / 2) α := by
  let a := gaussParameterA γ (γ / 2) α' ε α
  let b := gaussParameterB γ (γ / 2) α' ε α
  let c := gaussParameterC γ (γ / 2) α'
  let d₀ := structureConstant P M γ μ (α' - γ / 2) ε α
  let d₁ := d₀ * gaussCoefficientRatio a b c
  let u := Real.Gamma c * Real.Gamma (c - a - b) *
    (Real.Gamma (c - a))⁻¹ * (Real.Gamma (c - b))⁻¹
  let v := Real.Gamma c * Real.Gamma (a + b - c) * (Real.Gamma a)⁻¹ * (Real.Gamma b)⁻¹
  let w := Real.Gamma (2 - c) * Real.Gamma (c - a - b) *
    (Real.Gamma (1 - a))⁻¹ * (Real.Gamma (1 - b))⁻¹
  let x := Real.Gamma (2 - c) * Real.Gamma (a + b - c) *
    (Real.Gamma (a - c + 1))⁻¹ * (Real.Gamma (b - c + 1))⁻¹
  let e₀ := structureConstant P M γ μ (ε - γ / 2) α' α
  let Bε := -μ * (planarGaussConstant (γ ^ 2 / 2) (γ * ε)).re
  let e₁ := Bε * structureConstant P M γ μ (ε + γ / 2) α' α
  obtain ⟨ha, hab, hbc, hc1, hδ, hδ1, _, hK₂⟩ :=
    DOZZ.gauss_physical_parameter_range γ _ α' ε α hγ hγ2 (Or.inl rfl)
      (by linarith) hα' (by unfold Q; linarith only [hεhi, hγ]) hα
  obtain ⟨hcn, hδn, _⟩ := crossing_gammaHalf_parameter_guards γ α' ε α hγ hγ2 hεhi hα' hα hs
  have hb := lt_trans ha hab
  have hconstraint : gaussK₁ a b c * d₀ + gaussK₂ a b c * d₁ = 0 := by
    dsimp [d₁]
    linear_combination d₀ * (gaussCoefficientRatio_mul_K₂_add_K₁_eq_zero a b c hK₂.ne')
  have hcross : d₀ * u * v + d₁ * w * x = 0 := by
    trans Real.Gamma (c - a - b) * Real.Gamma (a + b - c) *
      (gaussK₁ a b c * d₀ + gaussK₂ a b c * d₁)
    · dsimp [u, v, w, x, gaussK₁, gaussK₂]
      ring
    rw [hconstraint, mul_zero]
  have he : ∀ z ∈ gaussCutPlane,
      (d₀ * u ^ 2 + d₁ * w ^ 2) * ‖gaussGMinus H a b c z‖ ^ 2 +
        (d₀ * v ^ 2 + d₁ * x ^ 2) * ‖gaussGPlus H a b c z‖ ^ 2 =
          e₀ * ‖gaussGMinus H a b c z‖ ^ 2 + e₁ * ‖gaussGPlus H a b c z‖ ^ 2 := by
    /- The exact unreflected formula in the epsilon channel transfers to the
original one-channel basis by the affine moment identity. -/
    have gammaHalf_one_channel_of_full_unreflected :
        let A := gaussParameterA γ (γ / 2) α' ε α
          let B := gaussParameterB γ (γ / 2) α' ε α
          let C := gaussParameterC γ (γ / 2) α'
          ∀ z ∈ gaussCutPlane, fourPointT P M γ μ (-γ / 2) α' ε α z =
            structureConstant P M γ μ (ε - γ / 2) α' α * ‖gaussGMinus H A B C z‖ ^ 2 +
            (-μ * (planarGaussConstant (γ ^ 2 / 2) (γ * ε)).re) *
              structureConstant P M γ μ (ε + γ / 2) α' α * ‖gaussGPlus H A B C z‖ ^ 2 := by
      dsimp only at hformula ⊢
      intro z hz
      rw [gammaHalf_fourPoint_reflection P X M γ μ α' ε α hγ hγ2 hX hM z,
        hformula (1 - z) (one_sub_gaussCutPlane_subset_gaussCutPlane hz), show gaussParameterA γ (γ / 2) ε α' α = gaussParameterA γ (γ / 2) α' ε α by
        unfold gaussParameterA
        ring, show gaussParameterB γ (γ / 2) ε α' α = gaussParameterB γ (γ / 2) α' ε α by
        unfold gaussParameterB
        ring]
      unfold gaussFMinus gaussFPlus gaussGMinus gaussGPlus
      rw [show (gaussParameterC γ (γ / 2) ε : ℂ) =
        1 + gaussParameterA γ (γ / 2) α' ε α +
          gaussParameterB γ (γ / 2) α' ε α - gaussParameterC γ (γ / 2) α' by
        exact_mod_cast (by
            unfold gaussParameterA gaussParameterB gaussParameterC Q
            field_simp
            ring)]
      ring
    intro z hz
    refine Eq.trans (gauss_diagonal_one_basis_of_constraint hH a b c d₀ d₁ hcn hδn hconstraint z hz).symm ?_
    refine Eq.trans ?_ (gammaHalf_one_channel_of_full_unreflected z hz)
    grind
  have hex := crossing_diagonal_coefficient_extraction a b c d₀ d₁ e₁
    ha (lt_trans (lt_trans hab hbc) hc1) hb (lt_trans hbc hc1) (lt_trans hb hbc) hc1 hδ hδ1 hcn hδn hcross (crossing_one_channel_coefficients_unique hH a b c
      _ _ e₀ e₁ hδn he).2.symm
  have hfull : structureConstant P M γ μ (α' - γ / 2) ε α =
      gammaHalfCrossingMultiplier γ μ α' ε α *
        structureConstant P M γ μ α' (ε + γ / 2) α := by
    dsimp [e₁, Bε] at hex
    conv at hex => rhs; rhs; rhs; equals structureConstant P M γ μ α' (ε + γ / 2) α =>
      rw [residue_structureConstant_eq_unitVolume, residue_structureConstant_eq_unitVolume]
      have hpQ : ε + γ / 2 < Q γ := by unfold Q; linarith only [hεhi]
      have hdom : ExtendedSeiberg3 γ (ε + γ / 2) α' α := by
        refine ⟨hpQ, hα', hα, ?_⟩
        apply lt_trans (neg_neg_of_pos (by
          apply div_pos _ hγ
          linarith only [hs, hγ]))
        apply lt_min
        · positivity
        · positivity
      have hsym := DOZZ.unitVolumeStructureConstant_symmetric_extended
        P X M γ (ε + γ / 2) α' α hγ hγ2 hX hM hdom
      rw [show sExp γ (ε + γ / 2) α' α = sExp γ α' (ε + γ / 2) α by
        unfold sExp
        congr 1
        ring,
        hsym.1]
    rw [← mul_assoc, crossing_connection_times_fusion γ μ α' ε α] at hex
    exact hex
  exact ⟨hfull, gammaHalf_crossing_unit_of_full P M γ μ α' ε α hγ hμ hs hfull⟩

/-! # The normalization part of physical diagonal classification

The only premise beyond the strict Seiberg domain is the literal half-charge
conclusion of the BPZ theorem `DOZZ.degenerateFourPoint_BPZ`. The generic Gauss classification
and the collision limit supply the normalized physical representation.
-/

/-! # A crossing reduction with the two BPZ inputs explicit

The inputs are the literal half-charge BPZ conclusion (`DOZZ.degenerateFourPoint_BPZ`) and the
literal unreflected formula conclusion (`DOZZ.gammaHalf_full_unreflected_formula`). The diagonal
classification `DOZZ.degenerateFourPoint_diagonal_classification` is discharged here by the generic
classification and the full-domain probabilistic collision limit.
-/

/-- Both crossing identities of `DOZZ.gammaHalf_crossing` follow from the two literal independent
BPZ inputs. -/
theorem gammaHalf_crossing_of_BPZ_and_unreflected {Ω : Type*} [MeasurableSpace Ω]
    {H : ℂ → ℂ → ℂ → ℂ → ℂ} (hH : IsGaussHypergeometricFamily H)
    (P : Measure Ω) (X : Ω → Distr) (M : Ω → Measure ℂ) (γ μ α' ε α : ℝ)
    (hγ : 0 < γ) (hγ2 : γ < 2) (hμ : 0 < μ)
    (hεhi : ε < 2 / γ) (hα : α < Q γ) (hα' : α' < Q γ)
    (hs : 2 * Q γ < α + α' + ε - γ / 2)
    (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M)
    (hBPZ : IsRealGaussSolution
      (gaussParameterA γ (γ / 2) α' ε α) (gaussParameterB γ (γ / 2) α' ε α)
      (gaussParameterC γ (γ / 2) α')
      (fun z => fourPointT P M γ μ (-γ / 2) α' ε α z))
    (hformula :
      let a := gaussParameterA γ (γ / 2) ε α' α
      let b := gaussParameterB γ (γ / 2) ε α' α
      let c := gaussParameterC γ (γ / 2) ε
      ∀ z ∈ gaussCutPlane, fourPointT P M γ μ (-γ / 2) ε α' α z =
        structureConstant P M γ μ (ε - γ / 2) α' α * ‖gaussFMinus H a b c z‖ ^ 2 +
        (-μ * (planarGaussConstant (γ ^ 2 / 2) (γ * ε)).re) *
          structureConstant P M γ μ (ε + γ / 2) α' α * ‖gaussFPlus H a b c z‖ ^ 2) :
    structureConstant P M γ μ (α' - γ / 2) ε α =
      gammaHalfCrossingMultiplier γ μ α' ε α *
        structureConstant P M γ μ α' (ε + γ / 2) α ∧
    unitVolumeStructureConstant P M γ (α' - γ / 2) ε α =
      gammaHalfUnitCrossingMultiplier γ μ α' ε α *
        unitVolumeStructureConstant P M γ α' (ε + γ / 2) α := by
  /- The half-charge specialization of physical classification follows from the
literal BPZ conclusion; its probabilistic normalization has no remaining input. -/
  have gammaHalf_zero_channel_of_gauss_solution :
      let A := gaussParameterA γ (γ / 2) α' ε α
        let B := gaussParameterB γ (γ / 2) α' ε α
        let C := gaussParameterC γ (γ / 2) α'
        ∀ z ∈ gaussCutPlane, fourPointT P M γ μ (-γ / 2) α' ε α z =
          structureConstant P M γ μ (α' - γ / 2) ε α *
            (‖gaussFMinus H A B C z‖ ^ 2 + gaussCoefficientRatio A B C * ‖gaussFPlus H A B C z‖ ^ 2) := by
    have hb : ε < Q γ := by unfold Q; linarith only [hεhi, hγ]
    have hs0 : 2 * Q γ < α' + ε + α - γ / 2 := by linarith
    have hzero := fourPointT_zero_eq_structureConstant P X M γ μ (γ / 2) α' ε α
      hγ hγ2 hμ (by linarith) hb hα hs0 hX hM
    have hlim := gammaHalf_fourPoint_collision_limit P X M γ μ α' ε α
      hγ hγ2 hμ hα' hb hα hs0 hX hM
    have hnorm := real_gauss_solution_physical_normalization hH γ _ α' ε α
      hγ hγ2 (Or.inl rfl) (by linarith) hα' hb hα
      _ hBPZ (continuousAt_of_tendsto_nhds hlim)
    dsimp only
    grind
  exact gammaHalf_crossing_of_diagonal_and_unreflected hH P X M γ μ α' ε α
    hγ hγ2 hμ hεhi hα hα' hs hX hM (gammaHalf_zero_channel_of_gauss_solution) hformula

/-! # The half-charge crossing reduction

Both external hypotheses retain all binders and the exact conclusions of the statements
`DOZZ.degenerateFourPoint_BPZ` and `DOZZ.gammaHalf_full_unreflected_formula`, for the ambient
probability space. The proofs of these two statements can be passed directly to this reduction,
which gives the unconditional theorem `gammaHalf_crossing`. The target is the exact conclusion of
`DOZZ.gammaHalf_crossing`.
-/

/-- Unconditional crossing theorem, with precisely the statement of `DOZZ.gammaHalf_crossing`. -/
theorem gammaHalf_crossing {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (M : Ω → Measure ℂ) (γ μ α' ε α : ℝ)
    (hγ : 0 < γ) (hγ₂ : γ < 2) (hμ : 0 < μ)
    (hεlo : γ / 2 < ε) (hεhi : ε < 2 / γ)
    (hα : α < Q γ) (hα' : α' < Q γ)
    (hs : 2 * Q γ < α + α' + ε - γ / 2)
    (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M) :
    structureConstant P M γ μ (α' - γ / 2) ε α =
        gammaHalfCrossingMultiplier γ μ α' ε α *
          structureConstant P M γ μ α' (ε + γ / 2) α ∧
      unitVolumeStructureConstant P M γ (α' - γ / 2) ε α =
        gammaHalfUnitCrossingMultiplier γ μ α' ε α *
          unitVolumeStructureConstant P M γ α' (ε + γ / 2) α := by
  /- The conclusion of `DOZZ.gammaHalf_crossing` follows from the two exact theorem inputs
  `DOZZ.degenerateFourPoint_BPZ` and `DOZZ.gammaHalf_full_unreflected_formula`. The Gauss family,
  physical guards, normalization and coefficient extraction are all discharged. -/
  obtain ⟨H, hH⟩ := DOZZ.gauss_hypergeometric_exists
  have hbpz := DOZZ.degenerateFourPoint_BPZ P X M γ μ _ α' ε α hγ hγ₂ hμ
    (Or.inl rfl) hα' (by unfold Q; linarith only [hεhi, hγ]) hα (by linarith) hX hM
  exact gammaHalf_crossing_of_BPZ_and_unreflected hH P X M γ μ α' ε α
    hγ hγ₂ hμ hεhi hα hα' hs hX hM (by simpa [neg_div] using hbpz) (DOZZ.gammaHalf_full_unreflected_formula hH P X M γ μ ε α' α hγ hγ₂ hμ
      hεlo hεhi hα' hα (by linarith) hX hM)

end DOZZ.Proofs
