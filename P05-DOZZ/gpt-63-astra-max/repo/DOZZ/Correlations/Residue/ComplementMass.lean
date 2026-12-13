/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Complex.TwoTail
public import DOZZ.Correlations.Symmetry.ReflectionChaosMeasure
public import DOZZ.GMC.SharpMoments.CutoffUIBound
public import DOZZ.ShiftEquations.Mobius.AffineMomentInf
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set Topology
open scoped _root_.ENNReal _root_.NNReal

/-- Move the two finite insertions from 0,1 to 3,7. Both are outside the equator and their
separation is four, so the exact local-tail domains hold. -/
theorem residue_unitVolume_finite_chart
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (M : Ω → Measure ℂ) (γ a b c : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M) :
    unitVolumeStructureConstant P M γ a b c =
      2 / γ * (4 : ℝ) ^ (-(γ * (a + b - c) * sExp γ a b c / 2)) *
        (∫⁻ ω, ENNReal.rpow (coulombMass γ (M ω) ![a, b] ![3, 7] c)
          (-sExp γ a b c) ∂P).toReal := by
  have h := coulombMass_affine_moment_inf P X hX γ hγ hγ2 M hM
    ![a, b] ![0, 1] c 4 3 (by norm_num)
  have hr := congrArg ENNReal.toReal h
  have hroots : (fun k => (4 : ℂ) * ![0, 1] k + 3) = ![3, 7] := by
    ext k; fin_cases k <;> norm_num
  rw [hroots, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hr
  simp only [infSExp, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.norm_ofNat] at hr
  unfold unitVolumeStructureConstant sExp
  rw [hr, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4)]
  have hp : 0 < (4 : ℝ) ^ (γ * (a + b - c) * ((a + b + c - 2 * Q γ) / γ) / 2) := by positivity
  field_simp
  congr 1
  apply lintegral_congr_ae
  filter_upwards [gmc_rho_eq_coulombMass_ae P X hX γ hγ hγ2 M hM a b c] with ω hω
  rw [hω, ENNReal.rpow_eq_pow]

/-! Exact tail-error margins on the residue domain (erratum K30, see
docs/ERRATA-AND-DEVIATIONS.md). -/

/-- The critical order is strictly below the bulk threshold, including on the branch (erratum K30,
see docs/ERRATA-AND-DEVIATIONS.md) where the smaller charge need not exceed gamma/2. -/
theorem residue_critical_order_bounds (γ α : ℝ) (hγ : 0 < γ)
    (hα : γ / 2 < α) (hαQ : α < Q γ) :
    0 < reflectionExponent γ α ∧ reflectionExponent γ α < 4 / γ ^ 2 := by
  have he : 4 / γ ^ 2 - reflectionExponent γ α = 2 * (α - γ / 2) / γ := by
    unfold reflectionExponent Q
    field_simp [hγ.ne']
    ring
  have hg : 0 < 2 * (α - γ / 2) / γ := by positivity
  refine ⟨?_, by linarith⟩
  unfold reflectionExponent; positivity

/-- A one-root tail always has a positive admissible error on the physical charge interval. -/
theorem residue_oneInsertionErrorCeiling_pos (γ α : ℝ) (hγ : 0 < γ)
    (hα : γ / 2 < α) (hαQ : α < Q γ) : 0 < oneInsertionErrorCeiling γ α := by
  obtain ⟨hp, hpbulk⟩ := residue_critical_order_bounds γ α hγ hα hαQ
  have hceil : reflectionExponent γ α < oneInsertionMomentCeiling γ α := by
    exact lt_min (lt_add_of_pos_right _ (by positivity)) hpbulk
  unfold oneInsertionErrorCeiling
  bound

/-- The two-root equal-charge tail has a strict error above the common critical order. -/
theorem residue_equal_twoInsertionTailCeiling_gt (γ α : ℝ) (hγ : 0 < γ)
    (hα : γ / 2 < α) (hαQ : α < Q γ) :
    reflectionExponent γ α < twoInsertionTailCeiling γ α α := by
  have hl : 0 < twoInsertionPointLoss γ α α := lt_min (residue_oneInsertionErrorCeiling_pos γ α hγ hα hαQ) (lt_min (div_pos (sub_pos.mpr hαQ) hγ) (by norm_num))
  unfold twoInsertionTailCeiling
  grind

/-! Pole-free multiplication turning the unit-volume residue into the full three-to-two
residue. -/

/-- The full moment formula is exactly Gamma times the unit-volume moment, including the
normalization. This algebra does not divide by Gamma at a totalized pole. -/
theorem residue_structureConstant_eq_unitVolume
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (M : Ω → Measure ℂ)
    (γ μ a b c : ℝ) :
    structureConstant P M γ μ a b c =
      μ ^ (-sExp γ a b c) * Real.Gamma (sExp γ a b c) *
        unitVolumeStructureConstant P M γ a b c := by
  unfold structureConstant unitVolumeStructureConstant
  ring

/-! Real positive-moment residues from the Mellin tail statements
`DOZZ.complexMoment_uniform_tail_bridge` and `DOZZ.complexMoment_two_tail_residues`. -/

/-- The complex Abelian limit `DOZZ.complexMoment_uniform_tail_bridge` gives the real moment
residue, with the same uniform family and coefficient. No limiting-variable-only tail assumption
is substituted. -/
theorem residue_real_uniform_tail_limit
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : ℝ → Ω → ℝ) (c : ℝ → ℝ) (c₀ β η γ d₀ C : ℝ)
    (hβ : 0 < β) (hη : 0 < η) (hγ : 0 < γ) (hd₀ : 0 < d₀) (hC : 0 ≤ C)
    (hY : ∀ d, 0 < d → d < d₀ → AEMeasurable (Y d) P)
    (hpos : ∀ d, 0 < d → d < d₀ → ∀ᵐ ω ∂P, 0 ≤ Y d ω)
    (hc : Tendsto c (𝓝[>] 0) (𝓝 c₀))
    (htail : ∀ d (hd : 0 < d) (hd' : d < d₀) t, 1 ≤ t →
      |realUpperTail P (Y d) (hY d hd hd') t - c d * t ^ (-β)| ≤ C * t ^ (-β - η)) :
    Tendsto (fun d => d * ∫ ω, Y d ω ^ (β - d / γ) ∂P)
      (𝓝[>] 0) (𝓝 (γ * β * c₀)) := by
  have h := (complexMoment_uniform_tail_bridge P Y c c₀ β η γ d₀ C
    hβ hη hγ hd₀ hC hY hpos hc htail).2
  have hnear : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d ∧ d < d₀ := by
    filter_upwards [self_mem_nhdsWithin, (Filter.eventually_of_mem (Iio_mem_nhds hd₀) (fun _ h => h)).filter_mono nhdsWithin_le_nhds] with d hd hd'
    exact ⟨hd, hd'⟩
  apply (Complex.continuous_re.continuousAt.tendsto.comp h).congr'
  filter_upwards [hnear] with d hd
  simp only [Function.comp_def,
    integral_congr_ae ((hpos d hd.1 hd.2).mono (fun ω hω => (Complex.ofReal_cpow hω _).symm)),
    integral_complex_ofReal, ← Complex.ofReal_mul]
  rfl

/-- A finite extended mass has exactly the same upper tail as its real value. -/
theorem residue_realUpperTail_toReal
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Ω → ℝ≥0∞) (hY : AEMeasurable Y P) (hfinite : ∀ᵐ ω ∂P, Y ω ≠ ⊤)
    (t : ℝ) (ht : 0 ≤ t) :
    realUpperTail P (fun ω => (Y ω).toReal) (ENNReal.measurable_toReal.comp_aemeasurable hY) t =
      (P {ω | ENNReal.ofReal t < Y ω}).toReal := by
  unfold realUpperTail
  congr 1
  apply measure_congr
  filter_upwards [hfinite] with ω hω
  exact propext (ENNReal.ofReal_lt_iff_lt_toReal ht hω).symm

/-! Deterministic power comparisons for the noncritical mass. -/

/-- A bounded higher moment controls all the positive powers below it. -/
theorem residue_rpow_le_one_add (x q r : ℝ) (hx : 0 ≤ x) (hq : 0 ≤ q) (hqr : q ≤ r) :
    x ^ q ≤ 1 + x ^ r := by
  rcases le_total x 1 with hx1 | hx1
  · exact (Real.rpow_le_one hx hx1 hq).trans (le_add_of_nonneg_right (Real.rpow_nonneg hx _))
  · exact (Real.rpow_le_rpow_of_exponent_le hx1 hqr).trans
      (le_add_of_nonneg_left zero_le_one)

/-- The competitor coefficient may be bounded using the fixed critical order. -/
theorem residue_add_rpow_le_fixed (a b q β δ : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hq : 0 ≤ q) (hqβ : q ≤ β) (hδ : 0 < δ) :
    (a + b) ^ q ≤ (1 + δ) ^ β * a ^ q + (1 + 1 / δ) ^ β * b ^ q := by
  /- An adjustable comparison makes the multiplier of the critical moment arbitrarily close
 to one. It does not require independence between the critical mass and its competitor. -/
  have residue_add_rpow_le : (a + b) ^ q ≤ (1 + δ) ^ q * a ^ q + (1 + 1 / δ) ^ q * b ^ q := by
    rcases le_total b (δ * a) with hh | hh
    · refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg (by positivity) (Real.rpow_nonneg hb _)))
      exact le_of_le_of_eq (Real.rpow_le_rpow (add_nonneg ha hb) (by linarith) hq) (Real.mul_rpow (by positivity) ha)
    · have hba : a ≤ b / δ := (le_div_iff₀ hδ).mpr (by simpa [mul_comm] using hh)
      refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg (by positivity) (Real.rpow_nonneg ha _)))
      exact le_of_le_of_eq (Real.rpow_le_rpow (add_nonneg ha hb) (by grind) hq) (Real.mul_rpow (by positivity) hb)
  apply (residue_add_rpow_le).trans
  bound

/-! Adding the noncritical mass does not change the moment residue of the three-to-two residue
bridge. -/

/-- A uniform higher moment gives integrability and a uniform bound for the varying powers. -/
theorem residue_integral_lower_power_le
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Ω → ℝ) (hY : AEMeasurable Y P) (hpos : ∀ᵐ ω ∂P, 0 ≤ Y ω)
    (q r : ℝ) (hq : 0 ≤ q) (hqr : q ≤ r)
    (hr : Integrable (Y · ^ r) P) :
    Integrable (Y · ^ q) P ∧
      (∫ ω, Y ω ^ q ∂P) ≤ 1 + ∫ ω, Y ω ^ r ∂P := by
  have hb : Integrable (1 + Y · ^ r) P := (integrable_const _).add hr
  have hi :=
    hb.mono' (hY.pow_const q).aestronglyMeasurable (by
      filter_upwards [hpos] with ω hω
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hω _)]
      exact residue_rpow_le_one_add _ q r hω hq hqr)
  refine ⟨hi, ?_⟩
  refine le_of_le_of_eq (integral_mono_ae hi hb (hpos.mono fun ω hω => residue_rpow_le_one_add _ q r hω hq hqr)) ?_
  simp [integral_add (integrable_const _) hr]

/-- A nonnegative competitor with uniformly bounded moments cannot change the critical
residue. The adjustable deterministic comparison replaces an independence assumption. -/
theorem residue_addition_preserves_limit
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (A R : ℝ → Ω → ℝ) (q : ℝ → ℝ) (β d₀ C L : ℝ)
    (hd₀ : 0 < d₀)
    (hA : ∀ d, 0 < d → d < d₀ → AEMeasurable (A d) P)
    (hR : ∀ d, 0 < d → d < d₀ → AEMeasurable (R d) P)
    (hAnn : ∀ d, 0 < d → d < d₀ → ∀ᵐ ω ∂P, 0 ≤ A d ω)
    (hRnn : ∀ d, 0 < d → d < d₀ → ∀ᵐ ω ∂P, 0 ≤ R d ω)
    (hq : ∀ d, 0 < d → d < d₀ → 0 ≤ q d ∧ q d ≤ β)
    (hiA : ∀ d, 0 < d → d < d₀ → Integrable (A d · ^ q d) P)
    (hiR : ∀ d, 0 < d → d < d₀ → Integrable (R d · ^ q d) P)
    (hC : ∀ d, 0 < d → d < d₀ → (∫ ω, R d ω ^ q d ∂P) ≤ C)
    (hlim : Tendsto (fun d => d * ∫ ω, A d ω ^ q d ∂P) (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun d => d * ∫ ω, (A d ω + R d ω) ^ q d ∂P) (𝓝[>] 0) (𝓝 L) := by
  have hnear : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d ∧ d < d₀ := by
    filter_upwards [self_mem_nhdsWithin,
      (Filter.eventually_of_mem (Iio_mem_nhds hd₀) (fun _ h => h)).filter_mono nhdsWithin_le_nhds]
      with d hd hd'
    exact ⟨hd, hd'⟩
  have hbounds (d : ℝ) (hd : 0 < d) (hd' : d < d₀) (δ : ℝ) (hδ : 0 < δ) :
      d * (∫ ω, A d ω ^ q d ∂P) ≤ d * ∫ ω, (A d ω + R d ω) ^ q d ∂P ∧
      d * (∫ ω, (A d ω + R d ω) ^ q d ∂P) ≤
        (1 + δ) ^ β * (d * ∫ ω, A d ω ^ q d ∂P) + (1 + 1 / δ) ^ β * (d * C) := by
    let U := fun ω => (1 + δ) ^ β * A d ω ^ q d + (1 + 1 / δ) ^ β * R d ω ^ q d
    have hUi : Integrable U P :=
      ((hiA d hd hd').const_mul _).add ((hiR d hd hd').const_mul _)
    have hdom : ∀ᵐ ω ∂P, (A d ω + R d ω) ^ q d ≤ U ω := by
      filter_upwards [hAnn d hd hd', hRnn d hd hd'] with ω ha hr
      exact residue_add_rpow_le_fixed _ _ _ _ _ ha hr (hq d hd hd').1 (hq d hd hd').2 hδ
    have hsumi : Integrable (fun ω => (A d ω + R d ω) ^ q d) P := by
      apply hUi.mono' (((hA d hd hd').add (hR d hd hd')).pow_const (q d)).aestronglyMeasurable
      filter_upwards [hAnn d hd hd', hRnn d hd hd', hdom] with ω ha hr hh
      simp [Pi.add_apply, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (add_nonneg ha hr) _)]
      exact hh
    constructor
    · apply mul_le_mul_of_nonneg_left _ hd.le
      apply integral_mono_ae (hiA d hd hd') hsumi
      filter_upwards [hAnn d hd hd', hRnn d hd hd'] with ω ha hr
      exact Real.rpow_le_rpow ha (le_add_of_nonneg_right hr) (hq d hd hd').1
    · have hu := integral_mono_ae hsumi hUi hdom
      conv at hu => rhs; rw [integral_add ((hiA d hd hd').const_mul _) ((hiR d hd hd').const_mul _),
        integral_const_mul, integral_const_mul]
      have hh := mul_le_mul_of_nonneg_left (hu.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hC d hd hd') (by positivity)))) hd.le
      convert hh using 1
      ring
  apply tendsto_order.2
  constructor
  · intro a ha
    filter_upwards [hnear, hlim.eventually (Ioi_mem_nhds ha)] with d hd hh
    grind
  · intro b hb
    have hf : Tendsto (fun δ => (1 + δ) ^ β * L) (𝓝[>] 0) (𝓝 L) := by
      have hh : ContinuousAt (fun δ => (1 + δ) ^ β * L) 0 :=
        ((continuousAt_const.add continuousAt_id).rpow_const (Or.inl (by norm_num))).mul continuousAt_const
      simpa only [add_zero, Real.one_rpow, one_mul] using hh.tendsto.mono_left nhdsWithin_le_nhds
    obtain ⟨δ, hδb, hδ⟩ := ((hf.eventually (Iio_mem_nhds hb)).and self_mem_nhdsWithin).exists
    have he : Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    have hub : ∀ᶠ d : ℝ in 𝓝[>] 0,
        (1 + δ) ^ β * (d * ∫ ω, A d ω ^ q d ∂P) + (1 + 1 / δ) ^ β * (d * C) < b := by
      refine Tendsto.eventually ?_ (Iio_mem_nhds hδb)
      simpa using (hlim.const_mul ((1 + δ) ^ β)).add
        ((he.mul_const C).const_mul ((1 + 1 / δ) ^ β))
    filter_upwards [hnear, hub] with d hd hh
    grind

/-! The tail hypothesis itself implies almost-sure finiteness of extended insertion masses. -/

/-- A strictly decaying power-tail estimate excludes infinite insertion mass. -/
theorem residue_ae_finite_of_tail
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Ω → ℝ≥0∞) (c β η C : ℝ) (hβ : 0 < β) (hη : 0 < η)
    (htail : ∀ t : ℝ, 1 ≤ t →
      |(P {ω | ENNReal.ofReal t < Y ω}).toReal - c * t ^ (-β)| ≤ C * t ^ (-β - η)) :
    ∀ᵐ ω ∂P, Y ω ≠ ⊤ := by
  have hb := ((tendsto_rpow_neg_atTop hβ).const_mul c).add
    ((by simpa [neg_add_rev, add_comm, sub_eq_add_neg] using tendsto_rpow_neg_atTop (add_pos hβ hη) :
      Tendsto (fun t : ℝ => t ^ (-β - η)) atTop (𝓝 0)).const_mul C)
  simp only [mul_zero, add_zero] at hb
  have hbound : ∀ᶠ t : ℝ in atTop,
      (P {ω | Y ω = ⊤}).toReal ≤ c * t ^ (-β) + C * t ^ (-β - η) := by
    filter_upwards [eventually_ge_atTop 1] with t ht
    have hm : P {ω | Y ω = ⊤} ≤ P {ω | ENNReal.ofReal t < Y ω} :=
      measure_mono (fun ω hω => by simp only [mem_ofPred_eq] at hω ⊢; exact hω ▸ ENNReal.ofReal_lt_top)
    linarith only [(ENNReal.toReal_mono (measure_ne_top P _) hm), (abs_le.mp (htail t ht)).2]
  exact measure_eq_zero_iff_ae_notMem.mp ((ENNReal.toReal_eq_zero_iff _).mp (le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds hb hbound) ENNReal.toReal_nonneg) |>.resolve_right (measure_ne_top P _))

/-- Extended masses with the uniform tail remainder have the real moment residue used in the
three-to-two residue bridge. Almost-sure finiteness is derived from the tail estimate for each
member of the family. -/
theorem residue_extended_uniform_tail_limit
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : ℝ → Ω → ℝ≥0∞) (c : ℝ → ℝ) (c₀ β η γ d₀ C : ℝ)
    (hβ : 0 < β) (hη : 0 < η) (hγ : 0 < γ) (hd₀ : 0 < d₀) (hC : 0 ≤ C)
    (hY : ∀ d, 0 < d → d < d₀ → AEMeasurable (Y d) P)
    (hc : Tendsto c (𝓝[>] 0) (𝓝 c₀))
    (htail : ∀ d, 0 < d → d < d₀ → ∀ t : ℝ, 1 ≤ t →
      |(P {ω | ENNReal.ofReal t < Y d ω}).toReal - c d * t ^ (-β)| ≤ C * t ^ (-β - η)) :
    Tendsto (fun d => d * ∫ ω, (Y d ω).toReal ^ (β - d / γ) ∂P)
      (𝓝[>] 0) (𝓝 (γ * β * c₀)) := by
  apply residue_real_uniform_tail_limit P (fun d ω => (Y d ω).toReal) c c₀ β η γ d₀ C
    hβ hη hγ hd₀ hC
    (fun d hd hd' => ENNReal.measurable_toReal.comp_aemeasurable (hY d hd hd'))
    (fun _ _ _ => ae_of_all _ fun _ => ENNReal.toReal_nonneg) hc
  intro d hd hd' t ht
  rw [residue_realUpperTail_toReal P (Y d) (hY d hd hd')
    (residue_ae_finite_of_tail P (Y d) (c d) β η C hβ hη (htail d hd hd')) t (by linarith)]
  exact htail d hd hd' t ht

/-! Almost-sure finiteness and real/extended moment conversion for the residue masses. -/

/-- A finite positive moment excludes infinite mass and gives real-power integrability. -/
theorem residue_real_moment_of_extended_bound
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : Ω → ℝ≥0∞)
    (hY : AEMeasurable Y P) (r : ℝ) (hr : 0 < r)
    (hfinite : (∫⁻ ω, ENNReal.rpow (Y ω) r ∂P) ≠ ⊤) :
    (∀ᵐ ω ∂P, Y ω ≠ ⊤) ∧ Integrable (fun ω => (Y ω).toReal ^ r) P ∧
      (∫ ω, (Y ω).toReal ^ r ∂P) = (∫⁻ ω, ENNReal.rpow (Y ω) r ∂P).toReal := by
  have hpow := hY.pow_const r
  have hf := ae_lt_top' hpow hfinite
  refine ⟨hf.mono fun ω hω =>
    (ENNReal.rpow_eq_top_iff_of_pos hr).not.mp hω.ne, ?_, ?_⟩
  · simpa [ENNReal.rpow_eq_pow, ENNReal.toReal_rpow] using integrable_toReal_of_lintegral_ne_top hpow hfinite
  · simpa [ENNReal.rpow_eq_pow, ENNReal.toReal_rpow] using integral_toReal hpow hf

/-- Finite masses permit conversion between their literal extended moment and real moment. -/
theorem residue_integral_toReal_rpow
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : Ω → ℝ≥0∞)
    (hY : AEMeasurable Y P) (hfinite : ∀ᵐ ω ∂P, Y ω ≠ ⊤)
    (q : ℝ) (hq : 0 ≤ q) :
    (∫ ω, (Y ω).toReal ^ q ∂P) = (∫⁻ ω, ENNReal.rpow (Y ω) q ∂P).toReal := by
  simpa [ENNReal.rpow_eq_pow, ENNReal.toReal_rpow] using integral_toReal (hY.pow_const q) (hfinite.mono fun ω => ENNReal.rpow_lt_top_of_nonneg hq)

/-- Tail-derived integrability inside the convergent moment strip. -/
theorem residue_real_power_integrable_of_extended_tail
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Ω → ℝ≥0∞) (hY : AEMeasurable Y P)
    (c β η C q : ℝ) (hβ : 0 < β) (hη : 0 < η) (hC : 0 ≤ C)
    (hq : 0 < q) (hqβ : q < β)
    (htail : ∀ t : ℝ, 1 ≤ t →
      |(P {ω | ENNReal.ofReal t < Y ω}).toReal - c * t ^ (-β)| ≤ C * t ^ (-β - η)) :
    Integrable (fun ω => (Y ω).toReal ^ q) P := by
  apply (realMoment_tail_error P (fun ω => (Y ω).toReal)
    (ENNReal.measurable_toReal.comp_aemeasurable hY) (ae_of_all _ fun _ => ENNReal.toReal_nonneg)
    c β η C q hq hqβ hη hC ?_).1
  intro t ht
  exact residue_realUpperTail_toReal P Y hY (residue_ae_finite_of_tail P Y c β η C hβ hη htail) t (by linarith) ▸ htail t ht

/-! Uniform higher moments justify the complete extended-real addition step. -/

/-- Adding a uniformly higher-integrable extended mass preserves the moment
residue. All real/extended conversions and finiteness conditions are proved explicitly. -/
theorem residue_extended_addition_preserves_limit
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (A R : ℝ → Ω → ℝ≥0∞) (β γ d₀ r L : ℝ) (K : ℝ≥0∞)
    (hβ : 0 < β) (hγ : 0 < γ) (hd₀ : 0 < d₀) (hdβ : d₀ ≤ γ * β)
    (hβr : β < r) (hK : K < ⊤)
    (hA : ∀ d, 0 < d → d < d₀ → AEMeasurable (A d) P)
    (hR : ∀ d, 0 < d → d < d₀ → AEMeasurable (R d) P)
    (hAfin : ∀ d, 0 < d → d < d₀ → ∀ᵐ ω ∂P, A d ω ≠ ⊤)
    (hiA : ∀ d, 0 < d → d < d₀ → Integrable (fun ω => (A d ω).toReal ^ (β - d / γ)) P)
    (hRbound : ∀ d, 0 < d → d < d₀ → ∫⁻ ω, ENNReal.rpow (R d ω) r ∂P ≤ K)
    (hlim : Tendsto (fun d => d * ∫ ω, (A d ω).toReal ^ (β - d / γ) ∂P)
      (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun d => d * (∫⁻ ω, ENNReal.rpow (A d ω + R d ω) (β - d / γ) ∂P).toReal)
      (𝓝[>] 0) (𝓝 L) := by
  have hr := hβ.trans hβr
  have hq (d : ℝ) (hd : 0 < d) (hd' : d < d₀) : 0 < β - d / γ ∧ β - d / γ < β := by
    have hh : d / γ < β := (div_lt_iff₀ hγ).mpr (by bound)
    exact ⟨sub_pos.mpr hh, sub_lt_self _ (div_pos hd hγ)⟩
  have hRp (d : ℝ) (hd : 0 < d) (hd' : d < d₀) :=
    residue_real_moment_of_extended_bound P (R d) (hR d hd hd') r hr
      ((hRbound d hd hd').trans_lt hK).ne
  have hRlower (d : ℝ) (hd : 0 < d) (hd' : d < d₀) :
      Integrable (fun ω => (R d ω).toReal ^ (β - d / γ)) P ∧
        (∫ ω, (R d ω).toReal ^ (β - d / γ) ∂P) ≤ 1 + K.toReal := by
    have hh := residue_integral_lower_power_le P (fun ω => (R d ω).toReal)
      (ENNReal.measurable_toReal.comp_aemeasurable (hR d hd hd'))
      (ae_of_all _ fun _ => ENNReal.toReal_nonneg)
      (β - d / γ) r (hq d hd hd').1.le ((hq d hd hd').2.trans hβr).le (hRp d hd hd').2.1
    refine ⟨hh.1, hh.2.trans ?_⟩
    exact (hRp d hd hd').2.2 ▸ add_le_add le_rfl (ENNReal.toReal_mono hK.ne (hRbound d hd hd'))
  have hadd := residue_addition_preserves_limit P (fun d ω => (A d ω).toReal)
    (fun d ω => (R d ω).toReal) (β - · / γ) β d₀ (1 + K.toReal) L hd₀
    (fun d hd hd' => ENNReal.measurable_toReal.comp_aemeasurable (hA d hd hd'))
    (fun d hd hd' => ENNReal.measurable_toReal.comp_aemeasurable (hR d hd hd'))
    (fun _ _ _ => ae_of_all _ fun _ => ENNReal.toReal_nonneg)
    (fun _ _ _ => ae_of_all _ fun _ => ENNReal.toReal_nonneg)
    (fun d hd hd' => ⟨(hq d hd hd').1.le, (hq d hd hd').2.le⟩)
    hiA (fun d hd hd' => (hRlower d hd hd').1) (fun d hd hd' => (hRlower d hd hd').2) hlim
  have hnear : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d ∧ d < d₀ := by
    filter_upwards [self_mem_nhdsWithin,
      (Filter.eventually_of_mem (Iio_mem_nhds hd₀) (fun _ h => h)).filter_mono nhdsWithin_le_nhds]
      with d hd hd'
    exact ⟨hd, hd'⟩
  apply hadd.congr'
  filter_upwards [hnear] with d hd
  congr 1
  rw [← residue_integral_toReal_rpow P (fun ω => A d ω + R d ω)
    ((hA d hd.1 hd.2).add (hR d hd.1 hd.2)) ((hAfin d hd.1 hd.2).and (hRp d hd.1 hd.2).1 |>.mono (fun _ hh => ENNReal.add_ne_top.mpr hh)) (β - d / γ) (hq d hd.1 hd.2).1.le]
  apply integral_congr_ae
  filter_upwards [hAfin d hd.1 hd.2, (hRp d hd.1 hd.2).1] with ω ha hr
  rw [ENNReal.toReal_add ha hr]

/-! Return from the separated finite-root chart to the exact unit-volume residue. -/

/-- Exact normalization of the finite-chart moment residue. One critical root gives factor
2, while the coalesced pair gives factor 4. No large-position limiting theorem is used. -/
theorem residue_unit_limit_from_chart_limit
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (M : Ω → Measure ℂ) (γ α2 α3 m Rbar : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M)
    (hmass : Tendsto (fun ε => ε *
        (∫⁻ ω, ENNReal.rpow (coulombMass γ (M ω) ![α3, α2] ![3, 7] (α3 - α2 + ε))
          (reflectionExponent γ α3 - ε / γ) ∂P).toReal)
      (𝓝[>] 0) (𝓝 (m * γ * reflectionExponent γ α3 *
        (4 : ℝ) ^ (-(γ * α2 * reflectionExponent γ α3)) * Rbar))) :
    Tendsto (fun ε : ℝ => ε * unitVolumeStructureConstant P M γ
      (α3 - α2 + ε) α2 α3) (𝓝[>] 0)
      (𝓝 (2 * m * reflectionExponent γ α3 * Rbar)) := by
  let p := reflectionExponent γ α3
  have hs (ε : ℝ) : sExp γ α3 α2 (α3 - α2 + ε) = -p + ε / γ := by
    dsimp only [p]
    unfold sExp reflectionExponent
    ring
  have hexp (ε : ℝ) : -(γ * (α3 + α2 - (α3 - α2 + ε)) *
      sExp γ α3 α2 (α3 - α2 + ε) / 2) =
      -(γ * (2 * α2 - ε) * (-p + ε / γ) / 2) := by rw [hs]; ring
  have he : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hexplim : Tendsto (fun ε =>
      -(γ * (2 * α2 - ε) * (-p + ε / γ) / 2)) (𝓝[>] 0) (𝓝 (γ * α2 * p)) := by
    have hl : Tendsto (2 * α2 - ·) (𝓝[>] 0) (𝓝 (2 * α2)) := by
      simpa only [sub_zero] using
        (tendsto_const_nhds.sub he)
    convert (((hl.const_mul γ).mul (by
      simpa only [zero_div, add_zero] using
        (tendsto_const_nhds.add (he.div_const γ) : Tendsto (-p + · / γ) (𝓝[>] 0) (𝓝 (-p + 0 / γ))))).div_const 2).neg using 1
    congr 1
    ring
  convert (((Real.continuous_const_rpow (by norm_num : (4 : ℝ) ≠ 0)).continuousAt.tendsto.comp hexplim).const_mul (2 / γ)).mul hmass using 1
  · ext ε
    rw [unitVolumeStructureConstant_swap13 P X M γ _ α2 α3 hγ hγ2 hX hM,
      residue_unitVolume_finite_chart P X M γ α3 α2 _ hγ hγ2 hX hM, hexp ε]
    grind
  · have hpowers : (4 : ℝ) ^ (γ * α2 * p) * 4 ^ (-(γ * α2 * p)) = 1 := by
      rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
    grind

/-! The uniform higher moments needed for the unequal-charge residue branch (erratum K30, see
docs/ERRATA-AND-DEVIATIONS.md). -/

/-- After removing the critical root, the remaining finite root and infinity charge both
have strict positive-moment slack, throughout the full unequal-charge domain (erratum K30, see
docs/ERRATA-AND-DEVIATIONS.md). -/
theorem residue_unequal_competitor_coulomb_moment
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (M : Ω → Measure ℂ) (γ α2 α3 : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M)
    (hα2 : 0 < α2) (hα23 : α2 < α3) (hα3 : γ / 2 < α3) (hα3Q : α3 < Q γ) :
    ∃ d₀ ρ : ℝ, 0 < d₀ ∧ 0 < ρ ∧ ∃ K : ℝ≥0∞, K < ⊤ ∧
      ∀ ε : ℝ, 0 < ε → ε < d₀ →
        ∫⁻ ω, ENNReal.rpow (coulombMass γ (M ω) ![α2] ![7] (α3 - α2 + ε))
          (reflectionExponent γ α3 + ρ) ∂P ≤ K := by
  let p := reflectionExponent γ α3
  let τ := min (2 * (α3 - γ / 2) / γ)
    (min (2 * α2 / γ) (2 * (α3 - α2) / γ))
  /- The smaller-charge singularity is strictly above the critical order whenever unequal,
without adding the printed alpha2>gamma/2 restriction. -/
  have hτ :
      0 < min (2 * (α3 - γ / 2) / γ)
        (min (2 * α2 / γ) (2 * (α3 - α2) / γ)) := by positivity
  have hτb : τ ≤ 2 * (α3 - γ / 2) / γ := min_le_left _ _
  have hτi : τ ≤ 2 * (α3 - α2) / γ := (min_le_right _ _).trans (min_le_right _ _)
  have hτinf : τ ≤ 2 * α2 / γ := (min_le_right _ _).trans (min_le_left _ _)
  let d₀ := min (α2 / 2) (γ * τ / 8)
  obtain ⟨K, hK, hKb⟩ := coulombMass_moment_uniform_pos P X hX γ hγ hγ2 M hM
    1 (δ := 1 / 8) (by norm_num) (by norm_num) (Rr := 14) (by norm_num)
    (Zs := 7) (A := α3 + 1) (g := τ / 8) (by norm_num) (by positivity)
  refine ⟨d₀, τ / 8, lt_min (by positivity) (by positivity), by positivity, K, hK, ?_⟩
  intro ε hε hεd
  have hεa := hεd.trans_le (min_le_left _ _)
  have hεloss : 2 * ε / γ < τ / 4 := by
    apply (div_lt_iff₀ hγ).mpr
    nlinarith only [(hεd.trans_le (min_le_right _ _))]
  have hp := (residue_critical_order_bounds γ α3 hγ hα3 hα3Q).1
  have hbulk : 4 / γ ^ 2 - p = 2 * (α3 - γ / 2) / γ := by
    dsimp only [p]
    unfold reflectionExponent Q
    field_simp [hγ.ne']
    ring
  have hi : 2 / γ * (Q γ - α2) - p = 2 * (α3 - α2) / γ := by
    simp [p, reflectionExponent]
    ring
  have hinf : 2 / γ * (Q γ - (α3 - α2 + ε)) - p = 2 * α2 / γ - 2 * ε / γ := by
    simp [p, reflectionExponent]
    ring
  apply hKb _ _ _ (p + τ / 8)
  · grind
  · norm_num
  · intro j; fin_cases j; norm_num
  · intro j; fin_cases j
    erw [abs_of_pos hα2]
    linarith
  · grind
  · positivity
  · linarith
  · intro k; fin_cases k
    change _ ≤ _ * (_ - α2)
    linarith
  · linarith

end DOZZ.Proofs

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.Set Topology
open scoped Classical _root_.ENNReal _root_.NNReal

/-! Domination of the actual GMC mass outside the critical insertion balls. -/

/-- The extended insertion factor has the same deterministic bound. -/
theorem residue_coulomb_factor_le (γ α : ℝ) (hγα : 0 ≤ γ * α) (z x : ℂ)
    (hx : x ∉ Metric.ball z 1) :
    ENNReal.rpow (ENNReal.ofReal (normPlus x / ‖x - z‖)) (γ * α) ≤
      ENNReal.ofReal ((‖z‖ + 2) ^ (γ * α)) := by
  /- Outside a unit insertion ball, the corresponding Coulomb factor is bounded globally. -/
  have residue_normPlus_div_le : normPlus x / ‖x - z‖ ≤ ‖z‖ + 2 := by
    have hd := hx
    simp [Metric.mem_ball, dist_eq_norm, not_lt] at hd
    have hn : ‖x‖ ≤ ‖x - z‖ + ‖z‖ := by
      simpa using norm_add_le (x - z) z
    have hnp : normPlus x ≤ ‖x - z‖ + ‖z‖ + 1 := max_le (by bound) (by linarith)
    apply (div_le_iff₀ (lt_of_lt_of_le zero_lt_one hd)).mpr
    nlinarith only [hnp, hd, norm_nonneg z]
  have hd : 0 < ‖x - z‖ := by
    linarith only [(by simpa [Metric.mem_ball, dist_eq_norm, not_lt] using hx)]
  rw [ENNReal.rpow_eq_pow, ENNReal.ofReal_rpow_of_pos (div_pos (normPlus_pos' x) hd)]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (div_pos (normPlus_pos' x) hd).le
    (residue_normPlus_div_le) hγα)

/-- Factor the critical root off the two-root Coulomb weight. -/
theorem residue_coulombWeight_two_split (γ a b c : ℝ) (z w x : ℂ) :
    coulombWeight γ ![a, b] ![z, w] c x =
      ENNReal.rpow (ENNReal.ofReal (normPlus x / ‖x - z‖)) (γ * a) *
        coulombWeight γ ![b] ![w] c x := by
  unfold coulombWeight
  ac_rfl

/-- The whole complement of the critical ball is dominated by the subcritical one-root
Coulomb mass. This includes the second insertion and the background at infinity. -/
theorem residue_complement_mass_le (γ a b c : ℝ) (hγα : 0 ≤ γ * a)
    (z w : ℂ) (μ : Measure ℂ) :
    (∫⁻ x, if x ∉ Metric.ball z 1 then coulombWeight γ ![a, b] ![z, w] c x else 0 ∂μ) ≤
      ENNReal.ofReal ((‖z‖ + 2) ^ (γ * a)) * coulombMass γ μ ![b] ![w] c := by
  rw [coulombMass_eq_lintegral_coulombWeight, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro x
  dsimp only
  by_cases hx : x ∈ Metric.ball z 1
  · simp [hx]
  · rw [ite_eq_left hx, residue_coulombWeight_two_split]
    exact mul_le_mul_left (residue_coulomb_factor_le γ a hγα z x hx) _

/-- Quantitative moment domination of the critical-ball complement. -/
theorem residue_complement_moment_le
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (M : Ω → Measure ℂ)
    (γ a b c t : ℝ) (hγα : 0 ≤ γ * a) (ht : 0 ≤ t) (z w : ℂ) :
    (∫⁻ ω, ENNReal.rpow
      (∫⁻ x, if x ∉ Metric.ball z 1 then coulombWeight γ ![a, b] ![z, w] c x else 0 ∂M ω) t ∂P) ≤
      ENNReal.ofReal ((‖z‖ + 2) ^ (γ * a)) ^ t *
        ∫⁻ ω, ENNReal.rpow (coulombMass γ (M ω) ![b] ![w] c) t ∂P := by
  rw [← lintegral_const_mul' _ _ (ENNReal.rpow_lt_top_of_nonneg ht ENNReal.ofReal_ne_top).ne]
  apply lintegral_mono
  intro ω
  refine le_of_le_of_eq (ENNReal.rpow_le_rpow (residue_complement_mass_le γ a b c hγα z w _) ht) ?_
  rw [inversionMoment_mul_rpow (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (by positivity) _)).ne' ENNReal.ofReal_ne_top]
  rfl

/-- Moment version of the all-critical-ball complement domination. -/
theorem residue_all_complement_moment_le
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (M : Ω → Measure ℂ)
    {N : ℕ} (γ c t : ℝ) (α : Fin N → ℝ) (hα : ∀ k, 0 ≤ γ * α k)
    (z : Fin N → ℂ) (ht : 0 ≤ t) :
    (∫⁻ ω, ENNReal.rpow
      (∫⁻ x, if ∀ k, x ∉ Metric.ball (z k) 1 then coulombWeight γ α z c x else 0 ∂M ω) t ∂P) ≤
      (∏ k, ENNReal.ofReal ((‖z k‖ + 2) ^ (γ * α k))) ^ t *
        ∫⁻ ω, ENNReal.rpow (coulombMass γ (M ω) ![] ![] c) t ∂P := by
  /- Outside every critical insertion ball, all finite-root factors may be removed. -/
  have residue_all_complement_mass_le (μ : Measure ℂ) :
      (∫⁻ x, if ∀ k, x ∉ Metric.ball (z k) 1 then coulombWeight γ α z c x else 0 ∂μ) ≤
        (∏ k, ENNReal.ofReal ((‖z k‖ + 2) ^ (γ * α k))) * coulombMass γ μ ![] ![] c := by
    rw [coulombMass_eq_lintegral_coulombWeight,
      ← lintegral_const_mul' _ _ (ENNReal.prod_lt_top (fun _ _ => ENNReal.ofReal_lt_top)).ne]
    apply lintegral_mono
    intro x
    change (if ∀ k, x ∉ Metric.ball (z k) 1 then coulombWeight γ α z c x else 0) ≤ _
    by_cases hx : ∀ k, x ∉ Metric.ball (z k) 1
    · rw [ite_eq_left hx]
      unfold coulombWeight
      simpa using mul_le_mul_left (Finset.prod_le_prod fun k _ => residue_coulomb_factor_le γ _ (hα k) _ x (hx k)) _
    · rw [ite_eq_right hx]
      exact zero_le
  have hAtop : (∏ k, ENNReal.ofReal ((‖z k‖ + 2) ^ (γ * α k))) ≠ ⊤ := (ENNReal.prod_lt_top (fun _ _ => ENNReal.ofReal_lt_top)).ne
  rw [← lintegral_const_mul' _ _ (ENNReal.rpow_lt_top_of_nonneg ht hAtop).ne]
  apply lintegral_mono
  intro ω
  refine le_of_le_of_eq (ENNReal.rpow_le_rpow (residue_all_complement_mass_le _) ht) ?_
  rw [inversionMoment_mul_rpow (Finset.prod_ne_zero_iff.mpr fun k _ =>
  (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (by positivity) _)).ne') hAtop]; rfl

/-! Uniform higher moments of the actual noncritical complement masses. -/

/-- The equal-charge complement outside both critical balls also has a uniform moment
strictly above the common pole. -/
theorem residue_equal_complement_moment_uniform
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (M : Ω → Measure ℂ) (γ α : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M)
    (hα : γ / 2 < α) (hαQ : α < Q γ) :
    ∃ d₀ ρ : ℝ, 0 < d₀ ∧ 0 < ρ ∧ ∃ K : ℝ≥0∞, K < ⊤ ∧
      ∀ ε : ℝ, 0 < ε → ε < d₀ →
        ∫⁻ ω, ENNReal.rpow (∫⁻ x, if ∀ k : Fin 2, x ∉ Metric.ball (![3, 7] k) 1 then
          coulombWeight γ ![α, α] ![3, 7] ε x else 0 ∂M ω)
          (reflectionExponent γ α + ρ) ∂P ≤ K := by
  /- On the equal-charge branch both critical roots are removed. The remaining charge at
infinity tends to zero and its Coulomb mass has a uniform moment strictly above the pole. -/
  have residue_equal_background_coulomb_moment :
      ∃ d₀ ρ : ℝ, 0 < d₀ ∧ 0 < ρ ∧ ∃ K : ℝ≥0∞, K < ⊤ ∧
        ∀ ε : ℝ, 0 < ε → ε < d₀ →
          ∫⁻ ω, ENNReal.rpow (coulombMass γ (M ω) ![] ![] ε)
            (reflectionExponent γ α + ρ) ∂P ≤ K := by
    let p := reflectionExponent γ α
    let τ := min (2 * (α - γ / 2) / γ) (2 * α / γ)
    have hα0 : 0 < α := lt_trans (by positivity) hα
    have hτ : 0 < τ := lt_min (by positivity) (by positivity)
    have hτb : τ ≤ 2 * (α - γ / 2) / γ := min_le_left _ _
    have hτinf : τ ≤ 2 * α / γ := min_le_right _ _
    let d₀ := min (α / 2) (γ * τ / 8)
    obtain ⟨K, hK, hKb⟩ := coulombMass_moment_uniform_pos P X hX γ hγ hγ2 M hM
      0 (δ := 1 / 8) (by norm_num) (by norm_num) (Rr := 1) (by norm_num)
      (Zs := 0) (A := α + 1) (g := τ / 8) (by norm_num) (by positivity)
    refine ⟨d₀, τ / 8, lt_min (by positivity) (by positivity), by positivity, K, hK, ?_⟩
    intro ε hε hεd
    have hεa := hεd.trans_le (min_le_left _ _)
    have hεloss : 2 * ε / γ < τ / 4 := by
      apply (div_lt_iff₀ hγ).mpr
      nlinarith only [(hεd.trans_le (min_le_right _ _))]
    have hp := (residue_critical_order_bounds γ α hγ hα hαQ).1
    have hbulk : 4 / γ ^ 2 - p = 2 * (α - γ / 2) / γ := by
      dsimp only [p]
      unfold reflectionExponent Q
      field_simp [hγ.ne']
      ring
    have hinf : 2 / γ * (Q γ - ε) - p = 2 * α / γ - 2 * ε / γ := by
      simp [p, reflectionExponent]
      ring
    apply hKb ![] ![] ε (p + τ / 8)
    · intro j; exact j.elim0
    · simp
    · intro j; exact j.elim0
    · intro j; exact j.elim0
    · rw [abs_of_pos hε]; linarith
    · positivity
    · linarith
    · intro j; exact j.elim0
    · linarith
  obtain ⟨d₀, ρ, hd₀, hρ, K, hK, hKb⟩ := residue_equal_background_coulomb_moment
  let t := reflectionExponent γ α + ρ
  let A := ∏ k : Fin 2, ENNReal.ofReal ((‖(![3, 7] : Fin 2 → ℂ) k‖ + 2) ^ (γ * α))
  have ht := (add_pos (residue_critical_order_bounds γ α hγ hα hαQ).1 hρ).le
  refine ⟨d₀, ρ, hd₀, hρ, A ^ t * K, ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg ht (ENNReal.prod_lt_top (fun _ _ => ENNReal.ofReal_lt_top)).ne) hK, ?_⟩
  intro ε hε hεd
  exact (residue_all_complement_moment_le P M γ ε t ![α, α]
    (fun k => by fin_cases k <;> exact mul_nonneg hγ.le (lt_trans (by positivity) hα).le) ![3, 7] ht).trans (mul_le_mul_right (hKb ε hε hεd) _)

end DOZZ.Proofs
