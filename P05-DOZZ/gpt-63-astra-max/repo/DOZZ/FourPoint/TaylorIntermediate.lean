/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GMC.BallAnnulus.Ball
public import DOZZ.GMC.Construction.RootedIdentity
public import DOZZ.GMC.SharpMoments.WeightedLocalRange

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set Topology
open scoped _root_.ENNReal _root_.NNReal

/-! Absolute majorants for the actual two-rooted Taylor observables. -/

/-- The nonnegative absolute first-root mass from source `idefin`, with its absolute denominator. -/
def gammaHalfRootMajorant {Ω : Type*}
    (M : Ω → Measure ℂ) (γ α₁ α₂ α₃ : ℝ) (ω : Ω) (z : ℂ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x / ‖x - z‖) ∂M ω

/-- The positive square expectation controlling all three Taylor contributions. -/
def gammaHalfTwoRootedMajorant {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (M : Ω → Measure ℂ) (γ α₁ α₂ α₃ p : ℝ) (z : ℂ) : ℝ≥0∞ :=
  ∫⁻ ω, (coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃) ^ (-p - 2) *
    (gammaHalfRootMajorant M γ α₁ α₂ α₃ ω z) ^ 2 ∂P

/-- The literal real kernel is nonnegative even at the prescribed singular-point values. -/
theorem gammaHalfKernel_nonneg (γ α₁ α₂ α₃ : ℝ) (z x : ℂ) :
    0 ≤ gammaHalfKernel γ α₁ α₂ α₃ z x := by
  apply div_nonneg
  · exact mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (Real.rpow_nonneg (by unfold normPlus; positivity) _)
  · positivity

/-- The absolute root mass dominates the actual complex first-root integral. -/
theorem rootKernelZ_enorm_le {Ω : Type*}
    (M : Ω → Measure ℂ) (γ α₁ α₂ α₃ : ℝ) (ω : Ω) (z : ℂ) :
    ‖gammaHalfRootKernelZ M γ α₁ α₂ α₃ ω z‖ₑ ≤
      gammaHalfRootMajorant M γ α₁ α₂ α₃ ω z := by
  refine (enorm_integral_le_lintegral_enorm _).trans_eq ?_
  apply lintegral_congr
  intro x
  rw [← ofReal_norm, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (gammaHalfKernel_nonneg γ α₁ α₂ α₃ z x)]

/-- The same absolute mass dominates the conjugate-root integral. -/
theorem rootKernelBar_enorm_le {Ω : Type*}
    (M : Ω → Measure ℂ) (γ α₁ α₂ α₃ : ℝ) (ω : Ω) (z : ℂ) :
    ‖gammaHalfRootKernelBar M γ α₁ α₂ α₃ ω z‖ₑ ≤
      gammaHalfRootMajorant M γ α₁ α₂ α₃ ω z := by
  refine (enorm_integral_le_lintegral_enorm _).trans_eq ?_
  apply lintegral_congr
  intro x
  rw [← ofReal_norm, norm_div, norm_star, Complex.norm_real,
    Real.norm_of_nonneg (gammaHalfKernel_nonneg γ α₁ α₂ α₃ z x)]

/-- Taking `toReal` of a negative mass power cannot increase its extended absolute coefficient. -/
theorem mass_coefficient_enorm_le (a : ℝ≥0∞) :
    ‖(a.toReal : ℂ)‖ₑ ≤ a := by
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_toReal_le

/-- The square inner expectation is bounded by the nonnegative source expectation. -/
theorem twoRooted_square_expectation_enorm_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (M : Ω → Measure ℂ) (γ α₁ α₂ α₃ p : ℝ) (z : ℂ) :
    ‖∫ ω, (coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃ ^
      (-p - 2)).toReal * gammaHalfRootKernelZ M γ α₁ α₂ α₃ ω z ^ 2 ∂P‖ₑ ≤
      gammaHalfTwoRootedMajorant P M γ α₁ α₂ α₃ p z := by
  apply (enorm_integral_le_lintegral_enorm _).trans
  apply lintegral_mono
  intro ω
  simp only [enorm_mul, enorm_pow]
  apply mul_le_mul'
  · exact mass_coefficient_enorm_le _
  · exact pow_le_pow_left' (rootKernelZ_enorm_le M γ α₁ α₂ α₃ ω z) 2

/-- The mixed inner expectation has the same majorant, with two absolute denominators. -/
theorem twoRooted_mixed_expectation_enorm_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (M : Ω → Measure ℂ) (γ α₁ α₂ α₃ p : ℝ) (z : ℂ) :
    ‖∫ ω, (coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃ ^
      (-p - 2)).toReal * gammaHalfRootKernelZ M γ α₁ α₂ α₃ ω z *
        gammaHalfRootKernelBar M γ α₁ α₂ α₃ ω z ∂P‖ₑ ≤
      gammaHalfTwoRootedMajorant P M γ α₁ α₂ α₃ p z := by
  apply (enorm_integral_le_lintegral_enorm _).trans
  apply lintegral_mono
  intro ω
  dsimp only
  rw [enorm_mul, enorm_mul, pow_two, mul_assoc]
  exact mul_le_mul' (mass_coefficient_enorm_le _)
    (mul_le_mul' (rootKernelZ_enorm_le M γ α₁ α₂ α₃ ω z)
      (rootKernelBar_enorm_le M γ α₁ α₂ α₃ ω z))

/-! Integrating an absolute Taylor majorant and turning a strict power margin into little-o. -/

/-- The corrected time power is integrable whenever its exponent is greater than -1. -/
theorem time_rpow_integral (e : ℝ) (he : -1 < e) :
    IntegrableOn (fun t : ℝ => t ^ e) (Icc 0 1) volume ∧
      (∫ t in Icc 0 1, t ^ e) = 1 / (e + 1) := by
  refine ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mp
    (intervalIntegral.intervalIntegrable_rpow' he), ?_⟩
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  simpa only [Real.one_rpow, Real.zero_rpow (by linarith : e + 1 ≠ 0), sub_zero]
    using integral_rpow (a := 0) (b := 1) (Or.inl he)

/-- The time integration requires neither continuity nor a value for the integrand at t=0. -/
theorem time_integral_bound (F : ℂ → ℂ) (C e r : ℝ)
    (_hC : 0 ≤ C) (he : -1 < e) (_hr : 0 < r)
    (hF : ∀ w : ℂ, w ≠ 0 → ‖w‖ ≤ r → ‖F w‖ ≤ C * ‖w‖ ^ e)
    (z : ℂ) (hz : z ≠ 0) (hzr : ‖z‖ ≤ r) :
    ‖∫ t in Icc 0 1, (1 - t : ℝ) * F (t * z)‖ ≤
      C * ‖z‖ ^ e / (e + 1) := by
  obtain ⟨hint, hval⟩ := time_rpow_integral e he
  have hae : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_eq_eq_singleton] using (measure_singleton 0)
  have hdom : ∀ᵐ t ∂volume.restrict (Icc 0 1),
      ‖(1 - t : ℝ) * F (t * z)‖ ≤ (C * ‖z‖ ^ e) * t ^ e := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hae] with t ht ht0
    have htpos := lt_of_le_of_ne ht.1 (Ne.symm ht0)
    have htz : ‖t * z‖ = t * ‖z‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    have hfn := hF _ (mul_ne_zero (Complex.ofReal_ne_zero.mpr ht0) hz) (htz ▸ (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hzr)
    rw [htz, Real.mul_rpow ht.1 (norm_nonneg _)] at hfn
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
    refine le_trans (mul_le_of_le_one_left (norm_nonneg _) (by linarith)) ?_
    refine le_of_le_of_eq hfn ?_
    ring
  have h := norm_integral_le_of_norm_le (hint.const_mul _) hdom
  rw [integral_const_mul, hval] at h
  simpa only [mul_one_div] using h

/-- A uniform strict power bound implies the literal punctured-origin little-o convention. -/
theorem power_bound_littleO (f : ℂ → ℂ) (κ η C r : ℝ)
    (hη : 0 < η) (hr : 0 < r)
    (hf : ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ r → ‖f z‖ ≤ C * ‖z‖ ^ (κ + η)) :
    IsComplexLittleOAtZero κ f := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by
    have h := ((Real.continuous_rpow_const hη.le).continuousAt.tendsto.comp
      (tendsto_norm_zero : Tendsto (fun z : ℂ => ‖z‖) (nhds 0) (nhds 0))).const_mul C
    simpa only [Function.comp_apply, Real.zero_rpow hη.ne', mul_zero] using h.mono_left nhdsWithin_le_nhds)
  · exact Eventually.of_forall (fun z => div_nonneg (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))
  · have hradius : ∀ᶠ z : ℂ in nhds 0, ‖z‖ < r := by
      filter_upwards [(Metric.ball_mem_nhds (0 : ℂ) hr)] with z hz
      simpa only [Metric.mem_ball, dist_zero_right] using hz
    filter_upwards [hradius.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hzr hz
    have hnz := norm_pos_iff.mpr hz
    have h := div_le_div_of_nonneg_right (hf z hz hzr.le) (Real.rpow_pos_of_pos hnz κ).le
    rw [Real.rpow_add hnz] at h
    convert h using 1
    symm
    field_simp

/-! The positive Taylor square as an exact two-root integral, preserving both density factors. -/

/-- The exact Coulomb mass is a measurable functional on all measures; no clipping is used. -/
theorem coulombMass_measure_measurable {N : ℕ} (γ : ℝ)
    (α : Fin N → ℝ) (z : Fin N → ℂ) (αinf : ℝ) :
    Measurable (coulombMass γ · α z αinf) :=
  Measure.measurable_lintegral (measurable_coulombWeight γ α z αinf)

/-! Identifying the literal positive Taylor mass with the Coulomb mass. -/

/-- The four-factor real Coulomb weight identity on positive bases. -/
theorem four_weight_eq (n a b c e₀ e₁ e₂ e₃ : ℝ)
    (hn : 0 < n) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (n / a) ^ e₀ * (n / b) ^ e₁ * (n / c) ^ e₂ * n ^ e₃ =
      n ^ (e₀ + e₁ + e₂ + e₃) / (a ^ e₀ * b ^ e₁ * c ^ e₂) := by
  rw [Real.div_rpow hn.le ha.le, Real.div_rpow hn.le hb.le, Real.div_rpow hn.le hc.le,
    Real.rpow_add hn (e₀ + e₁ + e₂) e₃, Real.rpow_add hn (e₀ + e₁) e₂,
    Real.rpow_add hn e₀ e₁]
  field_simp

/-- The Coulomb weight is exactly K away from its finite roots, for every charge sign. -/
theorem gammaHalfKernel_coulombWeight (γ α₁ α₂ α₃ : ℝ) (z x : ℂ)
    (hxz : x ≠ z) (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    coulombWeight γ ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃ x =
      ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x) := by
  have hn : 0 < normPlus x := by unfold normPlus; positivity
  have ha := norm_pos_iff.mpr (sub_ne_zero.mpr hxz)
  have hb := norm_pos_iff.mpr hx0
  have hc := norm_pos_iff.mpr (sub_ne_zero.mpr hx1)
  have hbase₀ := div_pos hn ha
  have hbase₁ := div_pos hn hb
  have hbase₂ := div_pos hn hc
  unfold coulombWeight
  simp only [Fin.prod_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Fin.prod_univ_zero, mul_one, sub_zero]
  change ((ENNReal.ofReal (normPlus x / ‖x - z‖)) ^ (γ * (-γ / 2)) *
      ((ENNReal.ofReal (normPlus x / ‖x‖)) ^ (γ * α₁) *
      (ENNReal.ofReal (normPlus x / ‖x - 1‖)) ^ (γ * α₂))) *
      (ENNReal.ofReal (normPlus x)) ^ (γ * α₃) = _
  rw [← mul_assoc, ENNReal.ofReal_rpow_of_pos hbase₀, ENNReal.ofReal_rpow_of_pos hbase₁,
    ENNReal.ofReal_rpow_of_pos hbase₂, ENNReal.ofReal_rpow_of_pos hn,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hbase₀.le _),
    ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hbase₀.le _)
      (Real.rpow_nonneg hbase₁.le _)),
    ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (Real.rpow_nonneg hbase₀.le _)
      (Real.rpow_nonneg hbase₁.le _)) (Real.rpow_nonneg hbase₂.le _))]
  congr 1
  rw [four_weight_eq _ _ _ _ _ _ _ _ hn ha hb hc]
  conv_lhs => lhs; rhs; equals γ * (α₁ + α₂ + α₃ - γ / 2) => ring
  conv_lhs => rhs; lhs; lhs; rhs; equals -(γ ^ 2 / 2) => ring
  rw [Real.rpow_neg ha.le]
  unfold gammaHalfKernel
  field_simp

/-- The prescribed root values are harmless exactly when the measure has no atom there. -/
theorem gammaHalfMass_eq_coulombMass (γ α₁ α₂ α₃ : ℝ) (z : ℂ) (μ : Measure ℂ)
    (hz : μ {z} = 0) (h0 : μ {0} = 0) (h1 : μ {1} = 0) :
    (∫⁻ x, ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x) ∂μ) =
      coulombMass γ μ ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃ := by
  have hnz : ∀ᵐ x ∂μ, x ≠ z := by apply ae_iff.mpr; simpa using hz
  have hn0 : ∀ᵐ x ∂μ, x ≠ 0 := by apply ae_iff.mpr; simpa using h0
  have hn1 : ∀ᵐ x ∂μ, x ≠ 1 := by apply ae_iff.mpr; simpa using h1
  apply lintegral_congr_ae
  filter_upwards [hnz, hn0, hn1] with x hxz hx0 hx1
  exact (gammaHalfKernel_coulombWeight γ α₁ α₂ α₃ z x hxz hx0 hx1).symm

/-- The identity holds for every supplied GMC, at every deterministic Taylor parameter. -/
theorem gammaHalfMass_eq_coulombMass_ae
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α₁ α₂ α₃ : ℝ) (z : ℂ) :
    ∀ᵐ ω ∂P, (∫⁻ x, ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x) ∂M ω) =
      coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃ := by
  filter_upwards [gmc_atomless_at_root_of_isGMCOf P X hX γ hγ hγ2 M hM z,
    gmc_atomless_at_root_of_isGMCOf P X hX γ hγ hγ2 M hM 0,
    gmc_atomless_at_root_of_isGMCOf P X hX γ hγ hγ2 M hM 1] with ω hz h0 h1
  exact gammaHalfMass_eq_coulombMass γ α₁ α₂ α₃ z _ hz h0 h1

/-! Positive square interpolation with every extended-mass endpoint retained. -/

/-- A numerator bounded by a deterministic multiple of the full mass leaves one inverse
moment. -/
theorem square_inverse_mass_bound (A I : ℝ≥0∞) (k p : ℝ)
    (hk : 0 ≤ k) (hp : 0 ≤ p) (hA : A ≤ ENNReal.ofReal k * I) :
    A ^ 2 * I ^ (-p - 2) ≤ ENNReal.ofReal (k ^ 2) * I ^ (-p) := by
  by_cases hI0 : I = 0
  · have hA0 : A = 0 := le_zero_iff.mp (by grind)
    simp only [hA0, zero_pow (by norm_num : 2 ≠ 0), zero_mul]
    exact zero_le
  by_cases hItop : I = ⊤
  · have hneg2 : -p - 2 < 0 := by linarith
    simp only [hItop, ENNReal.top_rpow_of_neg hneg2, mul_zero]
    exact zero_le
  refine le_of_le_of_eq (mul_le_mul' (pow_le_pow_left' hA 2) le_rfl) ?_
  rw [mul_pow, mul_assoc]
  conv_lhs => rhs; equals I ^ (-p) =>
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_add 2 (-p - 2) hI0 hItop]
    congr 1
    ring
  rw [← ENNReal.ofReal_pow hk]

/-! The positive weighted Jensen step reducing the annular square to one root. -/

/-- Unnormalized nonnegative Jensen/Cauchy inequality, retaining all measure endpoints. -/
theorem lintegral_square_le_mass (μ : Measure ℂ) (f : ℂ → ℝ≥0∞)
    (hf : Measurable f) :
    (∫⁻ x, f x ∂μ) ^ 2 ≤ (∫⁻ x, f x ^ 2 ∂μ) * μ Set.univ := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    hf.aemeasurable (aemeasurable_const : AEMeasurable (fun _ : ℂ => (1 : ℝ≥0∞)) μ)
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, one_mul] at h
  have hh := pow_le_pow_left' h 2
  rw [mul_pow, ← ENNReal.rpow_two, ← ENNReal.rpow_two, ← ENNReal.rpow_mul,
    ← ENNReal.rpow_two, ← ENNReal.rpow_mul] at hh
  norm_num only [show (1 / (2 : ℝ)) * 2 = 1 by norm_num, ENNReal.rpow_one] at hh
  simpa using hh

/-- Jensen absorbs one inverse order without any hidden finiteness or nonvanishing assumption. -/
theorem jensen_inverse_square_bound (A L J I : ℝ≥0∞) (p : ℝ)
    (hp : 0 ≤ p) (hA : A ^ 2 ≤ J * L) (hL : L ≤ I) :
    A ^ 2 * I ^ (-p - 2) ≤ J * I ^ (-p - 1) := by
  by_cases hI0 : I = 0
  · have hh := mul_le_mul' hA (le_refl (I ^ (-p - 2)))
    simp only [le_zero_iff.mp (hI0 ▸ hL), mul_zero, zero_mul] at hh
    exact hh.trans zero_le
  by_cases hItop : I = ⊤
  · have hneg2 : -p - 2 < 0 := by linarith
    simp only [hItop, ENNReal.top_rpow_of_neg hneg2, mul_zero]
    exact zero_le
  refine le_trans (mul_le_mul' hA le_rfl) ?_
  refine le_of_le_of_eq (mul_le_mul' (mul_le_mul' le_rfl hL) le_rfl) ?_
  rw [mul_assoc]
  nth_rw 1 [← ENNReal.rpow_one I]
  rw [← ENNReal.rpow_add 1 (-p - 2) hI0 hItop]
  congr 1
  ring

/-! Endpoint-safe scalar reduction for the intermediate positive Taylor square. -/

/-- Bound the absolute numerator, reduce the local square order, and insert the weighted mass.
All four masses may be zero or infinite; only the deterministic weights are finite positive. -/
theorem intermediate_scalar_bound (A L I W : ℝ≥0∞) (d w p s : ℝ)
    (hd : 0 < d) (hw : 0 < w) (hp : 0 ≤ p) (hs : 0 < s) (hs2 : s ≤ 2)
    (hA : A ≤ ENNReal.ofReal d⁻¹ * L) (hL : L ≤ I) (hW : L ≤ ENNReal.ofReal w * W) :
    A ^ 2 * I ^ (-p - 2) ≤ ENNReal.ofReal ((d⁻¹) ^ 2 * w ^ s) * (W ^ s * I ^ (-p - s)) := by
  refine le_trans (mul_le_mul' (pow_le_pow_left' hA 2) le_rfl) ?_
  trans ENNReal.ofReal d⁻¹ ^ 2 * (L ^ s * I ^ (-p - s))
  · have mass_interpolation_bound : L ^ 2 * I ^ (-p - 2) ≤ L ^ s * I ^ (-p - s) := by
      by_cases hA0 : L = 0
      · simp only [hA0, zero_pow (by norm_num : 2 ≠ 0), ENNReal.zero_rpow_of_pos hs,
          zero_mul]
        exact le_rfl
      by_cases hI0 : I = 0
      · exact False.elim (hA0 (le_zero_iff.mp (hI0 ▸ hL)))
      by_cases hItop : I = ⊤
      · have hneg2 : -p - 2 < 0 := by linarith
        have hnegr : -p - s < 0 := by linarith
        simp only [hItop, ENNReal.top_rpow_of_neg hneg2, ENNReal.top_rpow_of_neg hnegr, mul_zero]
        exact le_rfl
      have hcombine : I ^ (2 - s) * I ^ (-p - 2) = I ^ (-p - s) := by
        rw [← ENNReal.rpow_add (2 - s) (-p - 2) hI0 hItop]
        congr 1
        ring
      rw [show L ^ 2 = L ^ s * L ^ (2 - s) by
        rw [← ENNReal.rpow_two, ← ENNReal.rpow_add s (2 - s) hA0 (ne_top_of_le_ne_top hItop hL)]
        congr 1
        ring,
        mul_assoc]
      exact hcombine.symm ▸ mul_le_mul' le_rfl (mul_le_mul' (ENNReal.rpow_le_rpow hL (sub_nonneg.mpr hs2)) le_rfl)
    refine le_of_eq_of_le ?_ (mul_le_mul' le_rfl (mass_interpolation_bound))
    ring
  refine le_of_le_of_eq (mul_le_mul' le_rfl (mul_le_mul' (ENNReal.rpow_le_rpow hW hs.le) le_rfl)) ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hs.le, ENNReal.ofReal_rpow_of_pos hw,
    ← ENNReal.ofReal_pow (inv_nonneg.mpr hd.le), ENNReal.ofReal_mul (sq_nonneg _)]
  ac_rfl

/-! A small-region Taylor mass is controlled by the sharp one-root weighted GMC mass. -/

/-- On the small origin disk, the negative degenerate charge supplies its exact radius power. -/
theorem gammaHalf_local_kernel_bound (γ α₁ α₂ α₃ : ℝ) (z x : ℂ) (ρ : ℝ)
    (hρ : 0 < ρ) (hρ2 : ρ ≤ 1 / 2) (hz : ‖z‖ ≤ ρ) (hx : ‖x‖ ≤ ρ) (hx0 : x ≠ 0) :
    ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x) ≤
      ENNReal.ofReal (2 ^ |γ * α₂| * (2 * ρ) ^ (γ ^ 2 / 2)) *
        ENNReal.ofReal ‖x‖ ^ (-γ * α₁) := by
  have hn : normPlus x = 1 := max_eq_left (hx.trans (by linarith))
  have hxpos := norm_pos_iff.mpr hx0
  have hlow : 1 / 2 ≤ ‖x - 1‖ := by
    have hh := norm_sub_norm_le 1 x
    rw [norm_one, norm_sub_rev] at hh
    linarith only [hh, hx, hρ2]
  have hhigh : ‖x - 1‖ ≤ 2 := by
    have hh := norm_sub_le x 1
    rw [norm_one] at hh
    linarith only [hh, hx, hρ2]
  have hxz : ‖x - z‖ ≤ 2 * ρ := by
    have hh := norm_sub_le x z
    linarith only [hh, hx, hz]
  have hp := Real.rpow_le_rpow (norm_nonneg _) hxz (by positivity : 0 ≤ γ ^ 2 / 2)
  have htail : ‖x - 1‖ ^ (-γ * α₂) ≤ (2 : ℝ) ^ |γ * α₂| := by
    have hh := coulombWeight_rpow_le (L := 2) (y := ‖x - 1‖) (by norm_num)
      (by norm_num; exact hlow) hhigh (-γ * α₂)
    simpa only [neg_mul, abs_neg] using hh
  have hW : 0 ≤ ‖x‖ ^ (-γ * α₁) := Real.rpow_nonneg (norm_nonneg _) _
  rw [ENNReal.ofReal_rpow_of_pos hxpos, ← ENNReal.ofReal_mul (by positivity)]
  conv_lhs => rhs; equals ‖x - z‖ ^ (γ ^ 2 / 2) * ‖x‖ ^ (-γ * α₁) * ‖x - 1‖ ^ (-γ * α₂) =>
    unfold gammaHalfKernel
    rw [hn, Real.one_rpow, mul_one, neg_mul γ α₁, neg_mul γ α₂,
      Real.rpow_neg hxpos.le, Real.rpow_neg (lt_of_lt_of_le (by norm_num) hlow).le]
    field_simp
  apply ENNReal.ofReal_le_ofReal
  have hh := mul_le_mul (mul_le_mul_of_nonneg_right hp hW) htail (Real.rpow_nonneg (norm_nonneg _) _) (by positivity)
  linarith

/-! The exact Taylor observable follows from the positive square estimate `fundest`. -/

/-- Integrate the actual three Taylor contributions against a positive source majorant.
This adapter keeps the analytic square estimate as an explicit input. -/
theorem twoRooted_term_power_bound {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (M : Ω → Measure ℂ) (γ α₁ α₂ α₃ p C e r : ℝ)
    (hC : 0 ≤ C) (he : -1 < e) (hr : 0 < r)
    (hI : ∀ w : ℂ, w ≠ 0 → ‖w‖ ≤ r →
      gammaHalfTwoRootedMajorant P M γ α₁ α₂ α₃ p w ≤ ENNReal.ofReal (C * ‖w‖ ^ e)) :
    ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ r →
      ‖gammaHalfTwoRootedTerm P M γ α₁ α₂ α₃ p z‖ ≤
        (4 * ‖p * (p + 1) * (γ ^ 2 / 4) ^ 2‖ * C / (e + 1)) * ‖z‖ ^ (e + 2) := by
  let F₁ : ℂ → ℂ := fun w => ∫ ω,
    (coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![w, 0, 1] α₃ ^ (-p - 2)).toReal *
      gammaHalfRootKernelZ M γ α₁ α₂ α₃ ω w ^ 2 ∂P
  let F₂ : ℂ → ℂ := fun w => ∫ ω,
    (coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![w, 0, 1] α₃ ^ (-p - 2)).toReal *
      gammaHalfRootKernelZ M γ α₁ α₂ α₃ ω w * gammaHalfRootKernelBar M γ α₁ α₂ α₃ ω w ∂P
  have hF₁ : ∀ w : ℂ, w ≠ 0 → ‖w‖ ≤ r → ‖F₁ w‖ ≤ C * ‖w‖ ^ e := by
    intro w hw hwr
    apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC (Real.rpow_nonneg (norm_nonneg _) _))).mp
    simpa using (twoRooted_square_expectation_enorm_le P M γ α₁ α₂ α₃ p w).trans (hI w hw hwr)
  have hF₂ : ∀ w : ℂ, w ≠ 0 → ‖w‖ ≤ r → ‖F₂ w‖ ≤ C * ‖w‖ ^ e := by
    intro w hw hwr
    apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC (Real.rpow_nonneg (norm_nonneg _) _))).mp
    simpa using (twoRooted_mixed_expectation_enorm_le P M γ α₁ α₂ α₃ p w).trans (hI w hw hwr)
  intro z hz hzr
  have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have htime₁ := time_integral_bound F₁ C e r hC he hr hF₁ z hz hzr
  have htime₂ := time_integral_bound F₂ C e r hC he hr hF₂ z hz hzr
  let c : ℝ := p * (p + 1) * (γ ^ 2 / 4) ^ 2
  have hP₁ : ‖gammaHalfTwoRootedP1 P M γ α₁ α₂ α₃ p z‖ ≤
      ‖c‖ * ‖z‖ ^ 2 * (C * ‖z‖ ^ e / (e + 1)) := by
    change ‖c * z ^ 2 * (∫ t in Icc 0 1, (1 - t : ℝ) * F₁ (t * z))‖ ≤ _
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_real]
    exact mul_le_mul_of_nonneg_left htime₁ (mul_nonneg (norm_nonneg _) (sq_nonneg _))
  have hP₂ : ‖gammaHalfTwoRootedP2 P M γ α₁ α₂ α₃ p z‖ ≤
      2 * ‖c‖ * ‖z‖ ^ 2 * (C * ‖z‖ ^ e / (e + 1)) := by
    have hc2 : 2 * p * (p + 1) * (γ ^ 2 / 4) ^ 2 = 2 * c := by ring
    simp only [gammaHalfTwoRootedP2, hc2, norm_mul, norm_star, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hcoef : 0 ≤ (2 * ‖c‖ * ‖z‖) * ‖z‖ := by positivity
    have h := mul_le_mul_of_nonneg_left htime₂ hcoef
    simpa only [F₂, ENNReal.rpow_eq_pow, pow_two, mul_assoc] using h
  have hP₃ : ‖gammaHalfTwoRootedP3 P M γ α₁ α₂ α₃ p z‖ =
      ‖gammaHalfTwoRootedP1 P M γ α₁ α₂ α₃ p z‖ := norm_star _
  have hsum : ‖gammaHalfTwoRootedTerm P M γ α₁ α₂ α₃ p z‖ ≤
      4 * ‖c‖ * ‖z‖ ^ 2 * (C * ‖z‖ ^ e / (e + 1)) := by
    have hadd := (norm_add_le
      (gammaHalfTwoRootedP1 P M γ α₁ α₂ α₃ p z + gammaHalfTwoRootedP2 P M γ α₁ α₂ α₃ p z)
      (gammaHalfTwoRootedP3 P M γ α₁ α₂ α₃ p z)).trans
        (add_le_add (norm_add_le (gammaHalfTwoRootedP1 P M γ α₁ α₂ α₃ p z)
          (gammaHalfTwoRootedP2 P M γ α₁ α₂ α₃ p z)) le_rfl)
    rw [hP₃] at hadd
    exact hadd.trans (by linarith)
  have heq : 4 * ‖c‖ * ‖z‖ ^ 2 * (C * ‖z‖ ^ e / (e + 1)) =
      (4 * ‖c‖ * C / (e + 1)) * ‖z‖ ^ (e + 2) := by
    rw [Real.rpow_add hnz, Real.rpow_two]
    ring
  exact hsum.trans_eq heq

/-- A strict positive gain in [KRV, (fundest)] closes the little-o definition of the Taylor
remainder. -/
theorem twoRooted_littleO_of_majorant {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (M : Ω → Measure ℂ) (γ α₁ α₂ α₃ p κ η C r : ℝ)
    (hκ : 1 < κ) (hη : 0 < η) (hC : 0 ≤ C) (hr : 0 < r)
    (hI : ∀ w : ℂ, w ≠ 0 → ‖w‖ ≤ r →
      gammaHalfTwoRootedMajorant P M γ α₁ α₂ α₃ p w ≤
        ENNReal.ofReal (C * ‖w‖ ^ (κ - 2 + η))) :
    IsComplexLittleOAtZero κ (gammaHalfTwoRootedTerm P M γ α₁ α₂ α₃ p) := by
  apply power_bound_littleO _ κ η
    (4 * ‖p * (p + 1) * (γ ^ 2 / 4) ^ 2‖ * C / (κ - 2 + η + 1)) r hη hr
  simpa [show κ - 2 + η + 2 = κ + η by ring] using twoRooted_term_power_bound P M γ α₁ α₂ α₃ p C (κ - 2 + η) r hC (by linarith) hr hI

/-! A fixed retained disk controls inverse Coulomb moments even when bounded roots collide. -/

/-- A disk around 3 avoids every root in the closed unit disk; its lower constant is uniform
in the roots and does not require a distinctness or a local charge-sum hypothesis. -/
theorem coulombMass_fixed_disk_lower {N : ℕ} (γ : ℝ) (μ : Measure ℂ)
    (α : Fin N → ℝ) (y : Fin N → ℂ) (αinf : ℝ) (hy : ∀ i, ‖y i‖ ≤ 1) :
    ENNReal.ofReal (2 ^ (-∑ i, |γ * α i|) * 4 ^ (-|γ * αinf|)) *
      μ (Metric.ball (3 : ℂ) (1 / 8)) ≤ coulombMass γ μ α y αinf := by
  let w := (2 : ℝ) ^ (-∑ i, |γ * α i|) * (4 : ℝ) ^ (-|γ * αinf|)
  have hw (x : ℂ) (hx : x ∈ Metric.ball 3 (1 / 8)) :
      ENNReal.ofReal w ≤ coulombWeight γ α y αinf x := by
    have hdist := hx
    simp [Metric.mem_ball, dist_eq_norm] at hdist
    have hn3 : ‖(3 : ℂ)‖ = 3 := by norm_num
    have hlow : 2 < ‖x‖ := by
      have hh := norm_sub_norm_le 3 x
      rw [hn3, norm_sub_rev] at hh
      linarith only [hh, hdist]
    have hupp : ‖x‖ ≤ 4 := by
      have hh := norm_sub_norm_le x (3 : ℂ)
      rw [hn3] at hh
      linarith only [hh, hdist]
    have hinf := ennreal_ofReal_le_rpow_ofReal_of_mem_Icc
      (by norm_num) (by linarith) hupp (γ * αinf)
    have hpos : 0 ≤ (2 : ℝ) ^ (-∑ i, |γ * α i|) := Real.rpow_nonneg (by norm_num) _
    exact ENNReal.ofReal_mul hpos ▸ (mul_le_mul' le_rfl hinf).trans (coulombWeight_ge_exterior γ α y αinf
      (by norm_num) (fun i => by linarith only [hy i]) hlow)
  calc
    ENNReal.ofReal w * μ (Metric.ball 3 (1 / 8)) =
        ∫⁻ x in Metric.ball 3 (1 / 8), ENNReal.ofReal w ∂μ := by simp
    _ ≤ ∫⁻ x in Metric.ball 3 (1 / 8), coulombWeight γ α y αinf x ∂μ :=
      setLIntegral_mono' measurableSet_ball hw
    _ ≤ coulombMass γ μ α y αinf := setLIntegral_le_lintegral _ _

/-- All inverse orders have a constant before bounded root configurations, including collisions.
Only the ball inverse-moment bound `equatorGFF_GMC_ball_moment_bound` is used; no full Seiberg
moment theorem is assumed here. -/
theorem coulomb_inverse_moment_uniform_roots
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    {N : ℕ} (α : Fin N → ℝ) (αinf q : ℝ) (hq : 0 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : Fin N → ℂ, (∀ i, ‖y i‖ ≤ 1) →
      (∫⁻ ω, (coulombMass γ (M ω) α y αinf) ^ (-q) ∂P) ≤ ENNReal.ofReal C := by
  let w := (2 : ℝ) ^ (-∑ i, |γ * α i|) * (4 : ℝ) ^ (-|γ * αinf|)
  have hw : 0 < w := by positivity
  obtain ⟨Cb, hCb, hball⟩ := equatorGFF_GMC_ball_moment_bound P X hX γ hγ hγ2 M hM
    (-q) (lt_of_le_of_lt (neg_nonpos.mpr hq) (by positivity)) {3} isCompact_singleton
  let C := w ^ (-q) * (Cb * (1 / 8) ^ (γ * Q γ * (-q) - γ ^ 2 * (-q) ^ 2 / 2))
  refine ⟨C, (by positivity), ?_⟩
  intro y hy
  have hpoint (ω : Ω) : coulombMass γ (M ω) α y αinf ^ (-q) ≤
      ENNReal.ofReal (w ^ (-q)) * M ω (Metric.ball 3 (1 / 8)) ^ (-q) := by
    have hanti : coulombMass γ (M ω) α y αinf ^ (-q) ≤
        (ENNReal.ofReal w * M ω (Metric.ball 3 (1 / 8))) ^ (-q) := by
      rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
      exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow (coulombMass_fixed_disk_lower γ _ α y αinf hy) hq)
    rwa [ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top (by
      let _ := hM.1 ω
      exact measure_ne_top _ _),
      ENNReal.ofReal_rpow_of_pos hw] at hanti
  refine le_trans (lintegral_mono hpoint) ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine le_of_le_of_eq ?_ (ENNReal.ofReal_mul (Real.rpow_pos_of_pos hw _).le).symm
  exact mul_le_mul' le_rfl (hball 3 (Set.mem_singleton _) _ (by norm_num) (by norm_num)).2

/-! The sharp supplied-GMC weighted small-radius estimate used by intermediate Taylor fusion. -/

/-- The constant is chosen before the radius; the exponent is the exact sharp weighted one. -/
theorem weighted_ball_moment_small_radius_bound
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α p : ℝ) (hα : α < Q γ) (hp : 0 < p)
    (hrange : p < min (4 / γ ^ 2) (2 / γ * (Q γ - α))) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 < r → r ≤ 1 / 2 →
      weightedGmcBallMoment P M γ α 0 r p ≤
        ENNReal.ofReal (C * r ^ (γ * (Q γ - α) * p - γ ^ 2 * p ^ 2 / 2)) := by
  let m := weightedGmcBallMoment P M γ α 0 (1 / 2) p
  let E := γ * (Q γ - α) * p - γ ^ 2 * p ^ 2 / 2
  refine ⟨(2 ^ E * (m.toReal + 1)), (by positivity), ?_⟩
  intro r hr hr2
  have hscale := gmc_weighted_ball_moment_scale P X hX γ M hM α
    (c := 2 * r) (R := 1 / 2) (by positivity) (by linarith)
    (by norm_num) (by norm_num) p
  conv at hscale => lhs; arg 6; ring
  conv at hscale => rhs; lhs; rhs; rhs; equals E =>
    dsimp only [E]
    unfold Q
    field_simp
    ring
  rw [hscale]
  refine le_of_le_of_eq (mul_le_mul' le_rfl (by
    calc
      m = ENNReal.ofReal m.toReal := (ENNReal.ofReal_toReal ((equatorGFF_GMC_weighted_local_moment_range P X hX γ hγ hγ2 M hM
        α hα p hp 0 (1 / 2) (by norm_num)).mpr hrange).ne).symm
      _ ≤ ENNReal.ofReal (m.toReal + 1) := ENNReal.ofReal_le_ofReal (by linarith))) ?_
  rw [← ENNReal.ofReal_mul (Real.rpow_pos_of_pos (by positivity) _).le, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr.le]
  grind

/-! The one-root annular inverse mass is uniformly controlled by the same fixed supplied-GMC
disk. -/

/-- Point insertion at any root in the half-unit disk leaves a fixed positive lower density
on the retained disk around 3. The original measure is retained. -/
theorem rooted_fixed_disk_lower (γ : ℝ) (u : ℂ) (hu : ‖u‖ ≤ 1 / 2) (μ : Measure ℂ) :
    ENNReal.ofReal (5 ^ (-(γ ^ 2))) * μ (Metric.ball 3 (1 / 8)) ≤
      gmcRootedMeasure γ u μ (Metric.ball 3 (1 / 8)) := by
  have hw (x : ℂ) (hx : x ∈ Metric.ball 3 (1 / 8)) :
      5 ^ (-(γ ^ 2)) ≤ Real.exp (γ ^ 2 * gffKernel u x) := by
    have hdist : ‖x - 3‖ < 1 / 8 := by simpa [Metric.mem_ball, dist_eq_norm] using hx
    have hn3 : ‖(3 : ℂ)‖ = 3 := by norm_num
    have hlow : 2 < ‖x‖ := by
      have hh := norm_sub_norm_le 3 x
      rw [hn3, norm_sub_rev] at hh
      linarith only [hh, hdist]
    have hupp : ‖x‖ ≤ 4 := by
      have hh := norm_sub_norm_le x 3
      rw [hn3] at hh
      linarith only [hh, hdist]
    have hdx5 : ‖u - x‖ ≤ 5 := by
      have hh := norm_sub_le u x
      linarith only [hh, hu, hupp]
    have hlog := Real.log_le_log (by
      have hh := norm_sub_norm_le x u
      rw [norm_sub_rev] at hh
      linarith only [hh, hlow, hu]) hdx5
    have hlogu : 0 ≤ Real.log (normPlus u) := Real.log_nonneg (le_max_left _ _)
    have hlogx : 0 ≤ Real.log (normPlus x) := Real.log_nonneg (le_max_left _ _)
    have hker : -Real.log 5 ≤ gffKernel u x := by unfold gffKernel; linarith only [hlog, hlogu, hlogx]
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 5)]
    apply Real.exp_le_exp.mpr
    nlinarith only [(mul_le_mul_of_nonneg_left hker (sq_nonneg γ))]
  unfold gmcRootedMeasure
  rw [withDensity_apply _ measurableSet_ball]
  refine le_of_eq_of_le ?_ (setLIntegral_mono' measurableSet_ball (fun x hx => ENNReal.ofReal_le_ofReal (hw x hx)))
  simp

/-- A uniform inverse bound for any mass dominating one fixed positive multiple of the disk.
This adapter does not assume the compared random mass itself is a GMC. -/
theorem inverse_fixed_disk_uniform
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (w q : ℝ) (hw : 0 < w) (hq : 0 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ I : Ω → ℝ≥0∞,
      (∀ ω, ENNReal.ofReal w * M ω (Metric.ball 3 (1 / 8)) ≤ I ω) →
        (∫⁻ ω, I ω ^ (-q) ∂P) ≤ ENNReal.ofReal C := by
  obtain ⟨Cb, hCb, hball⟩ := equatorGFF_GMC_ball_moment_bound P X hX γ hγ hγ2 M hM
    (-q) (lt_of_le_of_lt (neg_nonpos.mpr hq) (by positivity)) {3} isCompact_singleton
  refine ⟨(w ^ (-q) * (Cb * (1 / 8) ^ (γ * Q γ * (-q) - γ ^ 2 * (-q) ^ 2 / 2))), by positivity, ?_⟩
  intro I hI
  have hpoint (ω : Ω) : I ω ^ (-q) ≤
      ENNReal.ofReal (w ^ (-q)) * M ω (Metric.ball 3 (1 / 8)) ^ (-q) := by
    have hanti := ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow (hI ω) hq)
    rw [← ENNReal.rpow_neg, ← ENNReal.rpow_neg] at hanti
    rwa [ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top (by let _ := hM.1 ω; exact measure_ne_top _ _), ENNReal.ofReal_rpow_of_pos hw] at hanti
  refine le_trans (lintegral_mono hpoint) ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine le_of_le_of_eq ?_ (ENNReal.ofReal_mul (Real.rpow_pos_of_pos hw _).le).symm
  exact mul_le_mul' le_rfl (hball 3 (Set.mem_singleton _) _ (by norm_num) (by norm_num)).2

/-! Holder interpolation on the same supplied GMC for intermediate-region Taylor moments. -/

/-! The exterior part of the positive two-root Taylor square is uniformly bounded. -/

/-- Restrict the absolute first-root mass to one spatial region. -/
def gammaHalfRootMajorantOn {Ω : Type*}
    (M : Ω → Measure ℂ) (γ α₁ α₂ α₃ : ℝ) (ω : Ω) (z : ℂ) (B : Set ℂ) : ℝ≥0∞ :=
  ∫⁻ x in B, ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x / ‖x - z‖) ∂M ω

/-- The source `I(B,z)` for an arbitrary Borel region. -/
def gammaHalfTwoRootedMajorantOn {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (M : Ω → Measure ℂ) (γ α₁ α₂ α₃ p : ℝ) (z : ℂ) (B : Set ℂ) : ℝ≥0∞ :=
  ∫⁻ ω, (gammaHalfRootMajorantOn M γ α₁ α₂ α₃ ω z B) ^ 2 *
    (coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃) ^ (-p - 2) ∂P

/-- Source exterior contribution is O(1), with a constant before z and no hidden full-mass
finiteness assumption. Zero and infinite masses are handled by the scalar interpolation lemma. -/
theorem twoRooted_exterior_bound
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α₁ α₂ α₃ p : ℝ) (hp : 0 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, ‖z‖ ≤ 1 / 4 →
      gammaHalfTwoRootedMajorantOn P M γ α₁ α₂ α₃ p z (Metric.ball 0 (1 / 2))ᶜ ≤
        ENNReal.ofReal C := by
  obtain ⟨Cb, hCb, hbound⟩ := coulomb_inverse_moment_uniform_roots P X hX γ hγ hγ2 M hM
    ![-γ / 2, α₁, α₂] α₃ p hp
  refine ⟨16 * Cb, by positivity, ?_⟩
  intro z hz
  have hpoint : ∀ᵐ ω ∂P,
      gammaHalfRootMajorantOn M γ α₁ α₂ α₃ ω z (Metric.ball 0 (1 / 2))ᶜ ^ 2 *
        coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃ ^ (-p - 2) ≤
      ENNReal.ofReal 16 * coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃ ^ (-p) := by
    filter_upwards [gammaHalfMass_eq_coulombMass_ae P X hX γ hγ hγ2 M hM α₁ α₂ α₃ z]
      with ω hmass
    /- Outside the half-unit disk the absolute numerator is at most four times the full mass. -/
    have hnum :
        gammaHalfRootMajorantOn M γ α₁ α₂ α₃ ω z (Metric.ball 0 (1 / 2))ᶜ ≤
          ENNReal.ofReal 4 * ∫⁻ x, ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x) ∂M ω := by
      calc
        _ ≤ ∫⁻ x in (Metric.ball 0 (1 / 2))ᶜ,
            ENNReal.ofReal 4 * ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x) ∂M ω := by
          apply setLIntegral_mono' measurableSet_ball.compl
          intro x hx
          have hxnorm : 1 / 2 ≤ ‖x‖ := by
            simpa using hx
          have hdist : 1 / 4 ≤ ‖x - z‖ := by
            have hh := norm_sub_norm_le x z
            linarith only [hxnorm, hz, hh]
          have hk := gammaHalfKernel_nonneg γ α₁ α₂ α₃ z x
          rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
          apply ENNReal.ofReal_le_ofReal
          apply (div_le_iff₀ (lt_of_lt_of_le (by norm_num) hdist)).mpr
          nlinarith
        _ ≤ ∫⁻ x, ENNReal.ofReal 4 * ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x) ∂M ω :=
          setLIntegral_le_lintegral _ _
        _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    rw [hmass] at hnum
    simpa only [show (4 : ℝ) ^ 2 = 16 by norm_num] using
      square_inverse_mass_bound _ _ 4 p (by norm_num) hp hnum
  refine le_trans (lintegral_mono_ae hpoint) ?_
  exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top ▸ le_of_le_of_eq (mul_le_mul' le_rfl (hbound _ (by
    intro i
    fin_cases i
    · change ‖z‖ ≤ 1
      linarith
    · norm_num
    · norm_num))) (ENNReal.ofReal_mul (by norm_num)).symm

/-! Weighted Jensen reduces each annular positive Taylor square to a one-root expectation. -/

/-- Nonnegative weighted Cauchy inequality with no normalization or mass finiteness assumption. -/
theorem weighted_jensen_square (μ : Measure ℂ) (k f : ℂ → ℝ≥0∞)
    (hk : Measurable k) (hf : Measurable f) :
    (∫⁻ x, k x * f x ∂μ) ^ 2 ≤
      (∫⁻ x, k x * f x ^ 2 ∂μ) * ∫⁻ x, k x ∂μ := by
  have h := lintegral_square_le_mass (μ.withDensity k) f hf
  rw [lintegral_withDensity_eq_lintegral_mul μ hk hf,
    lintegral_withDensity_eq_lintegral_mul μ hk (hf.pow_const 2),
    withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at h
  exact h

/-- Measurability includes the prescribed values at all the finite roots. -/
theorem gammaHalfKernel_measurable (γ α₁ α₂ α₃ : ℝ) (z : ℂ) :
    Measurable (gammaHalfKernel γ α₁ α₂ α₃ z) := by
  exact (((measurable_id.sub_const z).norm.pow_const _).mul ((measurable_const.max measurable_norm).pow_const _)).div
    ((measurable_norm.pow_const _).mul ((measurable_id.sub_const 1).norm.pow_const _))

/-- The exact absolute numerator and its squared denominator satisfy weighted Jensen. -/
theorem gammaHalf_annular_jensen_bound (γ α₁ α₂ α₃ : ℝ) (z : ℂ)
    (μ : Measure ℂ) (B : Set ℂ) :
    (∫⁻ x in B, ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x / ‖x - z‖) ∂μ) ^ 2 ≤
      (∫⁻ x in B, ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x / ‖x - z‖ ^ 2) ∂μ) *
        ∫⁻ x in B, ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x) ∂μ := by
  let k : ℂ → ℝ≥0∞ := fun x => ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x)
  let f : ℂ → ℝ≥0∞ := fun x => ENNReal.ofReal (‖x - z‖⁻¹)
  have hprod (x : ℂ) : k x * f x = ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x / ‖x - z‖) := by
    rw [← ENNReal.ofReal_mul (gammaHalfKernel_nonneg γ α₁ α₂ α₃ z x)]
    congr 1
  have hprod₂ (x : ℂ) : k x * f x ^ 2 =
      ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x / ‖x - z‖ ^ 2) := by
    rw [← ENNReal.ofReal_pow (inv_nonneg.mpr (norm_nonneg _)),
      ← ENNReal.ofReal_mul (gammaHalfKernel_nonneg γ α₁ α₂ α₃ z x)]
    congr 1
    simp only [inv_pow, div_eq_mul_inv]
  have h := weighted_jensen_square (μ.restrict B) k f (ENNReal.measurable_ofReal.comp (gammaHalfKernel_measurable γ α₁ α₂ α₃ z)) (ENNReal.measurable_ofReal.comp (measurable_id.sub_const z).norm.inv)
  simp_rw [hprod, hprod₂] at h
  exact h

/-- Source Jensen reduction against the actual full Coulomb mass, for every spatial region. -/
theorem gammaHalf_region_jensen_reduction
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α₁ α₂ α₃ p : ℝ) (hp : 0 ≤ p) (z : ℂ) (B : Set ℂ) :
    gammaHalfTwoRootedMajorantOn P M γ α₁ α₂ α₃ p z B ≤
      ∫⁻ ω, (∫⁻ x in B, ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x / ‖x - z‖ ^ 2) ∂M ω) *
        coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃ ^ (-p - 1) ∂P := by
  apply lintegral_mono_ae
  filter_upwards [gammaHalfMass_eq_coulombMass_ae P X hX γ hγ hγ2 M hM α₁ α₂ α₃ z]
    with ω hmass
  exact jensen_inverse_square_bound _ _ _ _ p hp
    (gammaHalf_annular_jensen_bound γ α₁ α₂ α₃ z _ B) (by
      exact hmass.symm ▸ setLIntegral_le_lintegral _ _)

/-! Combining a finite spatial cover of the actual positive Taylor square. -/

/-- A finite measurable spatial cover bounds the whole positive Taylor square by its regional
squares. Each expectation uses the same full Coulomb inverse mass. -/
theorem twoRooted_region_cover
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α₁ α₂ α₃ p : ℝ) (z : ℂ) (B : Fin 4 → Set ℂ)
    (hB : ∀ i, MeasurableSet (B i)) (hcover : ⋃ i, B i = Set.univ) :
    gammaHalfTwoRootedMajorant P M γ α₁ α₂ α₃ p z ≤
      16 * ∑ i : Fin 4, gammaHalfTwoRootedMajorantOn P M γ α₁ α₂ α₃ p z (B i) := by
  let f : ℂ → ℝ≥0∞ := fun x => ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x / ‖x - z‖)
  let A : Fin 4 → Ω → ℝ≥0∞ := fun i ω => ∫⁻ x in B i, f x ∂M ω
  let I : Ω → ℝ≥0∞ := fun ω => coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃ ^ (-p - 2)
  /- The positive absolute kernel is measurable, with its prescribed values at the roots. -/
  have hf : Measurable (fun x => ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x / ‖x - z‖)) := by
    apply ENNReal.measurable_ofReal.comp
    have hxz := (measurable_id.sub_const z).norm
    exact (((hxz.pow_const _).mul ((measurable_const.max measurable_norm).pow_const _)).div
      ((measurable_norm.pow_const _).mul ((measurable_id.sub_const 1).norm.pow_const _))).div hxz
  have hMm := gmc_measure_aemeasurable_of_isGMCOf P X hX γ hγ hγ2 M hM
  have hA (i : Fin 4) : AEMeasurable (A i) P := by
    have hm := Measure.measurable_lintegral (hf.indicator (hB i))
    have hh := hm.comp_aemeasurable hMm
    simpa only [lintegral_indicator (hB i), Function.comp_def, A] using hh
  have hI : AEMeasurable I P :=
    ((coulombMass_measure_measurable γ _ _ α₃).comp_aemeasurable hMm).pow_const _
  have hpoint (ω : Ω) : I ω * (∫⁻ x, f x ∂M ω) ^ 2 ≤
      16 * ∑ i : Fin 4, (A i ω) ^ 2 * I ω := by
    have hmass := lintegral_iUnion_le (μ := M ω) B f
    simp only [hcover, setLIntegral_univ, tsum_fintype] at hmass
    have hpow := ennreal_finset_sum_rpow_le_card_rpow_sum Finset.univ
      (Finset.univ_nonempty : (Finset.univ : Finset (Fin 4)).Nonempty) (fun i => A i ω) 2 (by norm_num)
    simp only [ENNReal.rpow_two, Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat] at hpow
    norm_num only [show (4 : ℝ≥0∞) ^ 2 = 16 by norm_num] at hpow
    refine le_of_le_of_eq (mul_le_mul' le_rfl ((pow_le_pow_left' hmass 2).trans hpow)) ?_
    rw [← Finset.sum_mul]; ring
  refine le_of_le_of_eq (lintegral_mono hpoint) ?_
  have hm (i : Fin 4) : AEMeasurable (fun ω => A i ω ^ 2 * I ω) P := ((hA i).pow_const 2).mul hI
  rw [lintegral_const_mul' _ _ (by norm_num),
    lintegral_finsetSum' Finset.univ (fun i _ => hm i)]
  rfl

/-! The annular Jensen observable under the one-root identity `equatorGFF_rooted_GMC_identity`. -/

/-- The weighted one-root identity, with a measurable functional of the supplied measure. -/
theorem rooted_weight_identity
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (f : ℂ → ℝ≥0∞) (hf : Measurable f) (hft : ∀ x, f x ≠ ⊤)
    (G : Measure ℂ → ℝ≥0∞) (hG : Measurable G) :
    (∫⁻ ω, (∫⁻ x, f x ∂M ω) * G (M ω) ∂P) =
      ∫⁻ x, f x * (∫⁻ ω, G (gmcRootedMeasure γ x (M ω)) ∂P) ∂gmcReferenceMeasure := by
  trans ∫⁻ ω, ∫⁻ x, f x * G (M ω) ∂M ω ∂P
  · apply lintegral_congr
    intro ω
    exact (lintegral_mul_const _ hf).symm
  rw [equatorGFF_rooted_GMC_identity P X hX γ hγ hγ2 M hM
    (fun x _ μ => f x * G μ)
    ((hf.comp measurable_fst).mul (hG.comp (measurable_snd.comp measurable_snd)))]
  apply lintegral_congr
  intro x
  exact lintegral_const_mul' _ _ (hft x)

/-- Every measurable half-unit region obeys the one-root annular upper bound. -/
theorem twoRooted_annular_spatial_bound
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α₁ α₂ α₃ p : ℝ) (hp : 0 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, ‖z‖ ≤ 1 / 4 →
      ∀ B : Set ℂ, MeasurableSet B → (∀ x ∈ B, ‖x‖ ≤ 1 / 2) →
        gammaHalfTwoRootedMajorantOn P M γ α₁ α₂ α₃ p z B ≤
          ENNReal.ofReal C * ∫⁻ x in B,
            ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x / ‖x - z‖ ^ 2) := by
  /- The inserted Coulomb inverse moment is bounded uniformly in both the root and the other
bounded insertions. The root family is supplied by the one-root identity. -/
  have rooted_coulomb_inverse_uniform :
      ∃ C : ℝ, 0 < C ∧ ∀ u : ℂ, ‖u‖ ≤ 1 / 2 →
        ∀ y : Fin ((Nat.succ 0).succ.succ) → ℂ, (∀ i, ‖y i‖ ≤ 1) →
          (∫⁻ ω, (coulombMass γ (gmcRootedMeasure γ u (M ω)) (![-γ / 2, α₁, α₂]) y α₃) ^ (-(p + 1)) ∂P) ≤ ENNReal.ofReal C := by
    let w₀ := (2 : ℝ) ^ (-∑ i, |γ * (![-γ / 2, α₁, α₂]) i|) * (4 : ℝ) ^ (-|γ * α₃|)
    let w := w₀ * 5 ^ (-(γ ^ 2))
    obtain ⟨C, hC, hbound⟩ := inverse_fixed_disk_uniform P X hX γ hγ hγ2 M hM w (p + 1) (by positivity) (by linarith)
    refine ⟨C, hC, ?_⟩
    intro u hu y hy
    apply hbound
    intro ω
    refine le_of_eq_of_le ?_ ((mul_le_mul' le_rfl (rooted_fixed_disk_lower γ u hu _)).trans (coulombMass_fixed_disk_lower γ _ (![-γ / 2, α₁, α₂]) y α₃ hy))
    rw [ENNReal.ofReal_mul (by positivity)]
    ac_rfl
  obtain ⟨C, hC, hbound⟩ := rooted_coulomb_inverse_uniform
  refine ⟨C, hC, ?_⟩
  intro z hz B hB hunit
  let f : ℂ → ℝ≥0∞ := B.indicator (fun x => ENNReal.ofReal
    (gammaHalfKernel γ α₁ α₂ α₃ z x / ‖x - z‖ ^ 2))
  have hf : Measurable f := (ENNReal.measurable_ofReal.comp
    ((gammaHalfKernel_measurable γ α₁ α₂ α₃ z).div
      (((measurable_id.sub_const z).norm).pow_const 2))).indicator hB
  let G : Measure ℂ → ℝ≥0∞ := fun μ => coulombMass γ μ ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃ ^ (-p - 1)
  have hG : Measurable G := (coulombMass_measure_measurable γ
    _ _ α₃).pow_const _
  have hzunit : ∀ i : Fin 3, ‖(![z, 0, 1]) i‖ ≤ 1 := by
    intro i
    fin_cases i
    · change ‖z‖ ≤ 1
      linarith
    · simp
    · simp
  calc
    _ ≤ ∫⁻ ω, (∫⁻ x in B, ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x / ‖x - z‖ ^ 2) ∂M ω) * G (M ω) ∂P :=
      gammaHalf_region_jensen_reduction P X hX γ hγ hγ2 M hM α₁ α₂ α₃ p hp z B
    _ = ∫⁻ x, f x * (∫⁻ ω, G (gmcRootedMeasure γ x (M ω)) ∂P) ∂gmcReferenceMeasure := by
      simp only [← lintegral_indicator hB]
      exact rooted_weight_identity P X hX γ hγ hγ2 M hM f hf (fun x => by
        dsimp only [f]
        by_cases hx : x ∈ B
        · rw [Set.indicator_of_mem hx]
          exact ENNReal.ofReal_ne_top
        · rw [Set.indicator_of_notMem hx]
          exact ENNReal.zero_ne_top) G hG
    _ ≤ ∫⁻ x, f x * ENNReal.ofReal C ∂gmcReferenceMeasure := by
      apply lintegral_mono
      intro x
      by_cases hx : x ∈ B
      · apply mul_le_mul' le_rfl
        simpa only [G, show -p - 1 = -(p + 1) by ring] using hbound x (hunit x hx) _ hzunit
      · simp [f, Set.indicator_of_notMem hx, zero_mul]
  rw [lintegral_mul_const _ hf, mul_comm, lintegral_indicator hB,
    gmcReferenceMeasure_restrict_unit_chart B hB (fun x hx => (hunit x hx).trans (by norm_num))]

/-! The actual intermediate Taylor region: local square reduction and sharp weighted moments. -/

/-- Removing the near-root disk bounds the absolute denominator by d^{-1}. -/
theorem intermediate_numerator_bound {Ω : Type*}
    (M : Ω → Measure ℂ) (γ α₁ α₂ α₃ : ℝ) (ω : Ω) (z : ℂ) (ρ d : ℝ) (hd : 0 < d) :
    gammaHalfRootMajorantOn M γ α₁ α₂ α₃ ω z
      (Metric.ball 0 ρ \ Metric.ball z d) ≤ ENNReal.ofReal d⁻¹ *
        ∫⁻ x in Metric.ball 0 ρ \ Metric.ball z d,
          ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x) ∂M ω := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_mono' (measurableSet_ball.diff measurableSet_ball)
  intro x hx
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hd.le)]
  apply ENNReal.ofReal_le_ofReal
  have hh := div_le_div_of_nonneg_left (gammaHalfKernel_nonneg γ α₁ α₂ α₃ z x) hd (by
    simpa [Metric.mem_ball, dist_eq_norm, not_lt] using hx.2)
  grind

/-- The supplied-GMC intermediate square has its full Holder/radius exponent. The constant
precedes z, rho and the deleted near-root radius d. -/
theorem twoRooted_intermediate_physical_bound
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (α₁ α₂ α₃ p s q : ℝ) (hα₁ : α₁ < Q γ) (hp : 0 ≤ p)
    (hs : 0 < s) (hs2 : s ≤ 2) (hq : 1 < q)
    (hrange : q * s < min (4 / γ ^ 2) (2 / γ * (Q γ - α₁))) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 / 4 →
      ∀ z : ℂ, ‖z‖ ≤ ρ → ∀ d : ℝ, 0 < d →
        gammaHalfTwoRootedMajorantOn P M γ α₁ α₂ α₃ p z
          (Metric.ball 0 ρ \ Metric.ball z d) ≤ ENNReal.ofReal
            (C * (d⁻¹) ^ 2 * ρ ^ ((γ ^ 2 / 2) * s +
              (γ * (Q γ - α₁) * (q * s) - γ ^ 2 * (q * s) ^ 2 / 2) / q)) := by
  /- A weighted local positive mass and the full inverse mass have their sharp joint radius bound.
The measures are the same supplied GMC; the only decoupling is Holder's inequality. -/
  have weighted_ball_coulomb_mixed_bound :
      ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, ‖z‖ ≤ 1 / 4 → ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 / 2 →
        (∫⁻ ω, weightedGmcBallMass γ (M ω) α₁ 0 ρ ^ s *
          (coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃) ^ (-p - s) ∂P) ≤
            ENNReal.ofReal (C * ρ ^ ((γ * (Q γ - α₁) * (q * s) -
              γ ^ 2 * (q * s) ^ 2 / 2) / q)) := by
    have hqpos : 0 < q := zero_lt_one.trans hq
    let q' : ℝ := q.conjExponent
    have hHolder : Real.HolderConjugate q q' := Real.HolderConjugate.conjExponent hq
    have hq' : 0 < q' := hHolder.symm.pos
    obtain ⟨CA, hCA, hA⟩ := weighted_ball_moment_small_radius_bound P X hX γ hγ hγ2 M hM
      α₁ (q * s) hα₁ (mul_pos hqpos hs) hrange
    obtain ⟨CB, hCB, hB⟩ := coulomb_inverse_moment_uniform_roots P X hX γ hγ hγ2 M hM
      ![-γ / 2, α₁, α₂] α₃ (q' * (p + s)) (mul_nonneg hq'.le (by linarith))
    let C : ℝ := CA ^ (1 / q) * CB ^ (1 / q')
    have hC : 0 < C := by positivity
    refine ⟨C, hC, ?_⟩
    intro z hz ρ hρ hρ2
    have hW := gmc_weighted_mass_aemeasurable P X hX γ hγ hγ2 M hM α₁ 0 ρ
    have hI := gmc_coulombMass_aemeasurable P X hX γ hγ hγ2 M hM ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃
    have h := ENNReal.lintegral_mul_le_Lp_mul_Lq P hHolder (hW.pow_const s) (hI.pow_const (-p - s))
    have heB : (-p - s) * q' = -(q' * (p + s)) := by ring
    simp only [← ENNReal.rpow_mul, mul_comm s q, heB] at h
    have h1 := ENNReal.rpow_le_rpow (hA ρ hρ hρ2) (by positivity : 0 ≤ 1 / q)
    have h2 := ENNReal.rpow_le_rpow (hB ![z, 0, 1] (by
      intro i
      fin_cases i
      · change ‖z‖ ≤ 1
        linarith
      · norm_num
      · norm_num)) (by positivity : 0 ≤ 1 / q')
    let E : ℝ := γ * (Q γ - α₁) * (q * s) - γ ^ 2 * (q * s) ^ 2 / 2
    have hscale : 0 < CA * ρ ^ E := mul_pos hCA (Real.rpow_pos_of_pos hρ _)
    have htotal := h.trans (mul_le_mul' h1 h2)
    refine le_of_le_of_eq htotal ?_
    rw [ENNReal.ofReal_rpow_of_pos hscale, ENNReal.ofReal_rpow_of_pos hCB,
      ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hscale _).le,
      Real.mul_rpow hCA.le (Real.rpow_nonneg hρ.le _), ← Real.rpow_mul hρ.le]
    grind
  obtain ⟨Cmix, hCmix, hmixed⟩ := weighted_ball_coulomb_mixed_bound
  let E : ℝ := γ * (Q γ - α₁) * (q * s) - γ ^ 2 * (q * s) ^ 2 / 2
  let T := (2 : ℝ) ^ (|γ * α₂| * s + (γ ^ 2 / 2) * s)
  have hT : 0 < T := by positivity
  refine ⟨(T * Cmix), mul_pos hT hCmix, ?_⟩
  intro ρ hρ hρ4 z hz d hd
  have hρ2 : ρ ≤ 1 / 2 := hρ4.trans (by norm_num)
  let S := Metric.ball 0 ρ \ Metric.ball z d
  let L : Ω → ℝ≥0∞ := fun ω => ∫⁻ x in S, ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x) ∂M ω
  let I : Ω → ℝ≥0∞ := fun ω => coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃
  let w := 2 ^ |γ * α₂| * (2 * ρ) ^ (γ ^ 2 / 2)
  have hw : 0 < w := by positivity
  have hpoint : ∀ᵐ ω ∂P,
      gammaHalfRootMajorantOn M γ α₁ α₂ α₃ ω z S ^ 2 * I ω ^ (-p - 2) ≤
        ENNReal.ofReal ((d⁻¹) ^ 2 * w ^ s) * ((fun ω => weightedGmcBallMass γ (M ω) α₁ 0 ρ) ω ^ s * I ω ^ (-p - s)) := by
    /- The local mass comparison is valid for atomless measures with the exact extended one-root
weight at the origin. No regularization or replacement measure is used. -/
    have gammaHalf_local_mass_bound (μ : Measure ℂ) (h0 : μ {0} = 0) :
        (∫⁻ x in Metric.ball 0 ρ, ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x) ∂μ) ≤
          ENNReal.ofReal (2 ^ |γ * α₂| * (2 * ρ) ^ (γ ^ 2 / 2)) *
            weightedGmcBallMass γ μ α₁ 0 ρ := by
      have hx0 : ∀ᵐ x ∂μ, x ≠ 0 := by apply ae_iff.mpr; simpa using h0
      unfold weightedGmcBallMass
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_of_ae hx0, ae_restrict_mem measurableSet_ball] with x hnonzero hx
      simpa only [sub_zero, ENNReal.rpow_eq_pow] using
        gammaHalf_local_kernel_bound γ α₁ α₂ α₃ z x ρ hρ hρ2 hz (by
          apply le_of_lt
          simpa using hx) hnonzero
    filter_upwards [gammaHalfMass_eq_coulombMass_ae P X hX γ hγ hγ2 M hM α₁ α₂ α₃ z,
      gmc_atomless_at_root_of_isGMCOf P X hX γ hγ hγ2 M hM 0] with ω hmass h0
    exact intermediate_scalar_bound _ _ _ _ d w p s hd hw hp hs hs2 (intermediate_numerator_bound M γ α₁ α₂ α₃ ω z ρ d hd) (by
      simp [I, ← hmass]
      exact setLIntegral_le_lintegral _ _) ((lintegral_mono_set Set.sdiff_subset).trans
      (gammaHalf_local_mass_bound _ h0))
  have hwscale : w ^ s = T * ρ ^ ((γ ^ 2 / 2) * s) := by
    dsimp only [w, T]
    rw [Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (by positivity) _),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_mul (by positivity : 0 ≤ 2 * ρ),
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hρ.le, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    ring
  refine le_of_le_of_eq (((lintegral_mono_ae hpoint).trans_eq
    (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)).trans (mul_le_mul' le_rfl (hmixed z (hz.trans hρ4) ρ hρ hρ2))) ?_
  rw [← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hw.le _)), hwscale]
  congr 1
  rw [Real.rpow_add hρ]
  ring

end DOZZ.Proofs
