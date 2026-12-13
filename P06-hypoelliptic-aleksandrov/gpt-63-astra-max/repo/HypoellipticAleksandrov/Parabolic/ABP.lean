module

public import HypoellipticAleksandrov.Measure.VaryingCenterIntervalUnion
public import HypoellipticAleksandrov.Parabolic.Jacobian
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Tactic.FieldSimp
public import PDEFoundation.Measure.LpPower

/-!
# One-sided area formula for the parabolic normal map

This module records the exact product-volume normalization of the
slope--intercept wedge and specializes the one-sided area formula to the
parabolic normal map.  The `TimeVelocity` volume is the product
Lebesgue measure; no competing Haar instance is introduced.  The area bound
does not assume injectivity.
-/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.Parabolic

open MeasureTheory Set
open scoped ENNReal

section
variable {d : ℕ} {M : ℝ} (hM : 0 < M)
include hM

/-- The exact product-volume normalization of the slope--intercept wedge. -/
theorem volume_slopeInterceptWedge :
    volume (slopeInterceptWedge d M) =
      ENNReal.ofReal (M / 4) *
        (ENNReal.ofReal ((M / 4) ^ d) *
          volume (PDE.euclideanBall (0 : PDE.Vec d) 1)) := by
  unfold slopeInterceptWedge
  have hinterval : 3 * M / 4 - M / 2 = M / 4 := by ring
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, hinterval,
    PDE.volume_euclideanBall_eq_unit_mul_of_pos (0 : PDE.Vec d) (div_pos hM (by norm_num))]

/-- The wedge volume with its time and velocity scaling combined into one power. -/
theorem volume_slopeInterceptWedge_eq :
    volume (slopeInterceptWedge d M) =
      ENNReal.ofReal ((M / 4) ^ (d + 1)) *
        volume (PDE.euclideanBall (0 : PDE.Vec d) 1) := by
  rw [volume_slopeInterceptWedge hM]
  calc
    ENNReal.ofReal (M / 4) *
        (ENNReal.ofReal ((M / 4) ^ d) * volume (PDE.euclideanBall 0 1)) =
        ENNReal.ofReal (M / 4) * ENNReal.ofReal ((M / 4) ^ d) *
          volume (PDE.euclideanBall 0 1) := by
      rw [mul_assoc]
    _ = ENNReal.ofReal (M / 4 * (M / 4) ^ d) *
          volume (PDE.euclideanBall 0 1) := by
      rw [← ENNReal.ofReal_mul (div_pos hM (by norm_num)).le]
    _ = ENNReal.ofReal ((M / 4) ^ (d + 1)) *
          volume (PDE.euclideanBall 0 1) := by ring

end

open Filter
open scoped MatrixOrder

/-!
# Smooth determinant-weighted parabolic ABP estimate

This module combines first-contact coverage, the one-sided area formula, and
the pointwise Jacobian bound into the exact power-form smooth parabolic
Aleksandrov--Bakelman--Pucci estimate on a unit velocity ball.
-/

section
variable {d : ℕ}

private def weightedDensity (A : CoefficientField d)
    (f : TimeVelocity d → ℝ) (z : TimeVelocity d) : ℝ :=
  (max (f z) 0) ^ (d + 1) / (coefficientAt A z).det

private theorem continuousOn_weightedDensity (A : CoefficientField d) (f : TimeVelocity d → ℝ) (hAcont : IsContinuousCoefficient A)
    (hfcont : Continuous f) {T} {y₀}
    (hA : ∀ z ∈ closedParabolicCylinder T y₀, (coefficientAt A z).PosDef) :
    ContinuousOn (weightedDensity A f) (closedParabolicCylinder T y₀) := by
  refine ((hfcont.max continuous_const).pow _).continuousOn.div
    hAcont.matrix_det.continuousOn ?_
  intro z hz
  exact (hA z hz).det_pos.ne'

/-- The exact real power-form smooth parabolic ABP estimate on the unit
velocity ball. -/
theorem parabolic_abp_unit_pow (hd : 0 < d)
    {T} (hT : 0 < T) (hT_le_one : T ≤ 1)
    y₀ (A : CoefficientField d)
    f u
    (hAcont : IsContinuousCoefficient A) (hfcont : Continuous f)
    (hu : ContDiff ℝ 2 u)
    (hA : ∀ z ∈ closedParabolicCylinder T y₀,
      (coefficientAt A z).PosDef)
    (hsub : IsParabolicSubsolutionOn A f u (parabolicInterior T y₀))
    (hboundary : ∀ z ∈ forwardParabolicBoundary T y₀, u z ≤ 0)
    {zStar}
    (hzStar : zStar ∈ closedParabolicCylinder T y₀) :
    (volume (PDE.euclideanBall (0 : PDE.Vec d) 1)).toReal *
        (max (u zStar) 0) ^ (d + 1) ≤
      (4 / (d + 1)) ^ (d + 1) *
        ∫ z in parabolicInterior T y₀,
          (max (f z) 0) ^ (d + 1) /
            (coefficientAt A z).det ∂volume := by
  let M := max (u zStar) 0
  let density := weightedDensity A f
  have hT_unit : T ∈ Set.Ioc 0 1 := ⟨hT, hT_le_one⟩
  have hExponent_pos : 0 < (d : ℝ) + 1 := by linarith
  have hDensity_integrable : IntegrableOn (weightedDensity A f) (parabolicInterior T y₀) volume :=
    ((continuousOn_weightedDensity A f hAcont hfcont hA).integrableOn_compact
      (isCompact_closedParabolicCylinder T y₀)).mono_set
      (parabolicInterior_subset_closedParabolicCylinder T y₀)
  have hDensity_nonneg : ∀ z ∈ parabolicInterior T y₀, 0 ≤ density z := by
    intro z hz
    exact div_nonneg (pow_nonneg (le_max_right _ _) _) (hA z (parabolicInterior_subset_closedParabolicCylinder T y₀ hz)).det_pos.le
  have hDensity_integral_eq := by
    refine integral_eq_lintegral_of_nonneg_ae ?_
      hDensity_integrable.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (measurableSet_parabolicInterior T y₀)] with z hz
    exact hDensity_nonneg z hz
  by_cases hM_zero : M = 0
  · rw [show max (u zStar) 0 = M by rfl, hM_zero]
    simp
    have hright_nonneg : 0 ≤ ∫ z in parabolicInterior T y₀, density z ∂volume := by
      rw [hDensity_integral_eq]
      exact ENNReal.toReal_nonneg
    bound
  have hzPositive : 0 < u zStar := by
    grind
  have hmeasure_coverage :
      volume (slopeInterceptWedge d (u zStar)) ≤
        volume (parabolicNormalMap u y₀ '' parabolicSignSet T y₀ u) :=
    measure_mono (slopeInterceptWedge_subset_image_parabolicSignSet hu hT_unit.1 hboundary
      hzStar hzPositive)
  have harea :
    volume (parabolicNormalMap u y₀ '' parabolicSignSet T y₀ u) ≤
    ∫⁻ z in parabolicSignSet T y₀ u,
      ENNReal.ofReal |(fderiv ℝ (parabolicNormalMap u y₀) z).det| ∂volume := by
    apply MeasureTheory.addHaar_image_le_lintegral_abs_det_fderiv volume
    · exact measurableSet_parabolicSignSet hu T y₀
    · intro z _hz
      simpa only [parabolicNormalMap_fderiv hu y₀ z] using
        (parabolicNormalMap_hasFDerivAt hu y₀ z).hasFDerivWithinAt
  have hDensity_aeMeasurable :
      AEMeasurable (fun z => ENNReal.ofReal (density z))
        (volume.restrict (parabolicInterior T y₀)) := by
    apply AEMeasurable.ennreal_ofReal
    apply ContinuousOn.aemeasurable
      ((continuousOn_weightedDensity A f hAcont hfcont hA).mono
        (parabolicInterior_subset_closedParabolicCylinder T y₀))
    exact measurableSet_parabolicInterior T y₀
  have hsign_bound :
      (∫⁻ z in parabolicSignSet T y₀ u,
          ENNReal.ofReal |(fderiv ℝ (parabolicNormalMap u y₀) z).det| ∂volume) ≤
        (∫⁻ z in parabolicSignSet T y₀ u,
          ENNReal.ofReal (density z) /
            ENNReal.ofReal (((d : ℝ) + 1) ^ (d + 1)) ∂volume) := by
    apply setLIntegral_mono_ae
    · apply AEMeasurable.div_const
      apply AEMeasurable.ennreal_ofReal
      apply ContinuousOn.aemeasurable
        ((continuousOn_weightedDensity A f hAcont hfcont hA).mono
          (fun z hz => parabolicInterior_subset_closedParabolicCylinder T y₀ hz.1))
      exact measurableSet_parabolicSignSet hu T y₀
    · refine ae_of_all _ ?_
      intro z hz
      rw [← ENNReal.ofReal_div_of_pos (pow_pos hExponent_pos _)]
      exact ENNReal.ofReal_le_ofReal (by
        simpa [density, weightedDensity, div_div, mul_comm] using
          abs_det_fderiv_parabolicNormalMap_le_source hu hz
            (hA z (parabolicInterior_subset_closedParabolicCylinder T y₀ hz.1))
            (hsub z hz.1))
  let q := ((d : ℝ) + 1) ^ (d + 1)
  let qE := ENNReal.ofReal q
  have hq_pos : 0 < q := pow_pos hExponent_pos _
  have hsign_to_interior :
      (∫⁻ z in parabolicSignSet T y₀ u,
          ENNReal.ofReal (density z) / qE ∂volume) ≤
        (∫⁻ z in parabolicInterior T y₀,
          ENNReal.ofReal (density z) / qE ∂volume) :=
    lintegral_mono_set (fun z hz => hz.1)
  have hinterior_factor :
      (∫⁻ z in parabolicInterior T y₀,
          ENNReal.ofReal (density z) / qE ∂volume) =
        (∫⁻ z in parabolicInterior T y₀, ENNReal.ofReal (density z) ∂volume) / qE := by
    simp_rw [div_eq_mul_inv]
    rw [lintegral_mul_const'' qE⁻¹ hDensity_aeMeasurable]
  have hrhs_ne_top :
      (∫⁻ z in parabolicInterior T y₀, ENNReal.ofReal (density z) ∂volume) / qE ≠ ∞ := by
    apply ENNReal.div_ne_top (by
      apply ne_of_lt
      refine (lintegral_congr_ae ?_).symm ▸ (MeasureTheory.hasFiniteIntegral_iff_norm _).mp
        hDensity_integrable.integrable.hasFiniteIntegral
      filter_upwards [ae_restrict_mem (measurableSet_parabolicInterior T y₀)] with z hz
      rw [Real.norm_eq_abs, abs_of_nonneg (hDensity_nonneg z hz)])
    exact ne_of_gt (ENNReal.ofReal_pos.mpr hq_pos)
  have hwedge_real := ENNReal.toReal_mono hrhs_ne_top (by
    calc
      volume (slopeInterceptWedge d (u zStar)) ≤
          volume (parabolicNormalMap u y₀ '' parabolicSignSet T y₀ u) := hmeasure_coverage
      _ ≤ ∫⁻ z in parabolicSignSet T y₀ u,
          ENNReal.ofReal |(fderiv ℝ (parabolicNormalMap u y₀) z).det| ∂volume := harea
      _ ≤ ∫⁻ z in parabolicSignSet T y₀ u,
          ENNReal.ofReal (density z) / qE ∂volume := hsign_bound
      _ ≤ ∫⁻ z in parabolicInterior T y₀,
          ENNReal.ofReal (density z) / qE ∂volume := hsign_to_interior
      _ = _ := hinterior_factor)
  have hM_eq : M = u zStar := by
    dsimp [M]
    exact max_eq_left hzPositive.le
  rw [volume_slopeInterceptWedge_eq (d := d) hzPositive, ENNReal.toReal_mul, ENNReal.toReal_div,
    ENNReal.toReal_ofReal (pow_nonneg (div_nonneg hzPositive.le (by norm_num)) _),
    ENNReal.toReal_ofReal hq_pos.le] at hwedge_real
  rw [← hDensity_integral_eq] at hwedge_real
  change (volume (PDE.euclideanBall 0 1)).toReal * M ^ (d + 1) ≤ _
  rw [hM_eq]
  change (volume (PDE.euclideanBall 0 1)).toReal * u zStar ^ (d + 1) ≤
    (4 / ((d : ℝ) + 1)) ^ (d + 1) *
      ∫ z in parabolicInterior T y₀, density z ∂volume
  have hconstant_nonneg : 0 ≤ (4 / ((d : ℝ) + 1)) ^ (d + 1) := by positivity
  have hscaled : (u zStar / 4) ^ (d + 1) *
      (volume (PDE.euclideanBall (0 : PDE.Vec d) 1)).toReal * q ≤
        ∫ z in parabolicInterior T y₀, density z ∂volume := by
    apply (le_div_iff₀ hq_pos).mp
    exact hwedge_real
  calc
    (volume (PDE.euclideanBall 0 1)).toReal * u zStar ^ (d + 1) =
        (4 / ((d : ℝ) + 1)) ^ (d + 1) *
          ((u zStar / 4) ^ (d + 1) *
            (volume (PDE.euclideanBall 0 1)).toReal * q) := by
      dsimp [q]
      rw [div_pow, div_pow]
      field_simp [hExponent_pos.ne']
    _ ≤ (4 / ((d : ℝ) + 1)) ^ (d + 1) *
        ∫ z in parabolicInterior T y₀, density z ∂volume :=
      mul_le_mul_of_nonneg_left hscaled hconstant_nonneg

end

/-- Raising the quotient-form ABP root bound to a positive natural power. -/
private theorem abp_root_constant_mul_rpow_pow {n : ℕ} (hn : n ≠ 0)
    {a omega B : ℝ} (homega : 0 < omega) (hB : 0 ≤ B) :
    omega *
        ((a / omega ^ ((n : ℝ)⁻¹)) * B ^ ((n : ℝ)⁻¹)) ^ n =
      a ^ n * B := by
  calc
    omega * (a / omega ^ ((n : ℝ)⁻¹) * B ^ ((n : ℝ)⁻¹)) ^ n =
        omega * ((a / omega ^ ((n : ℝ)⁻¹)) ^ n *
          (B ^ ((n : ℝ)⁻¹)) ^ n) := by
      rw [mul_pow]
    _ = omega * (a ^ n / (omega ^ ((n : ℝ)⁻¹)) ^ n *
          (B ^ ((n : ℝ)⁻¹)) ^ n) := by
      rw [div_pow]
    _ = omega * (a ^ n / omega * B) := by
      rw [Real.rpow_inv_natCast_pow homega.le hn, Real.rpow_inv_natCast_pow hB hn]
    _ = a ^ n * B := by
      field_simp [homega.ne']

/-- The determinant-weighted smooth parabolic ABP estimate in root form. -/
theorem parabolic_abp_unit d (hd : 0 < d) :
    ∃ C, 0 < C ∧
      ∀ {T}, 0 < T → T ≤ 1 →
      ∀ y₀ (A : CoefficientField d)
        f u,
        IsContinuousCoefficient A → Continuous f → ContDiff ℝ 2 u →
        (∀ z ∈ closedParabolicCylinder T y₀,
          (coefficientAt A z).PosDef) →
        IsParabolicSubsolutionOn A f u (parabolicInterior T y₀) →
        (∀ z ∈ forwardParabolicBoundary T y₀, u z ≤ 0) →
        ∀ zStar ∈ closedParabolicCylinder T y₀,
          u zStar ≤ C *
            (∫ z in parabolicInterior T y₀,
              (max (f z) 0) ^ (d + 1) /
                (coefficientAt A z).det ∂volume) ^
              (1 / (d + 1) : ℝ) := by
  let omega :=
    (volume (PDE.euclideanBall (0 : PDE.Vec d) 1)).toReal
  have homega : 0 < omega := PDE.volume_euclideanBall_toReal_pos 0 (by norm_num)
  have hrecip :
      1 / ((d : ℝ) + 1) = ((d + 1 : ℕ) : ℝ)⁻¹ := by simp
  refine ⟨4 / ((d : ℝ) + 1) /
      omega ^ (1 / ((d : ℝ) + 1)), ?_, ?_⟩
  · positivity
  · intro T hT hT_le_one y₀ A f u hAcont hfcont hu hA hsub hboundary zStar hzStar
    let B := ∫ z in parabolicInterior T y₀,
      max (f z) 0 ^ (d + 1) / (coefficientAt A z).det ∂volume
    have hB : 0 ≤ B := by
      apply integral_nonneg_of_ae
      filter_upwards [ae_restrict_mem (measurableSet_parabolicInterior T y₀)] with z hz
      exact div_nonneg (pow_nonneg (le_max_right _ _) _)
        (hA z (parabolicInterior_subset_closedParabolicCylinder T y₀ hz)).det_pos.le
    have hpower :=
            parabolic_abp_unit_pow hd hT hT_le_one y₀ A f u hAcont hfcont hu hA hsub
              hboundary hzStar
    have hroot :
        max (u zStar) 0 ≤
          4 / ((d : ℝ) + 1) /
              omega ^ (1 / ((d : ℝ) + 1)) *
            B ^ (1 / ((d : ℝ) + 1)) :=
      le_of_pow_le_pow_left₀ (Nat.succ_ne_zero d) (mul_nonneg
        (le_of_lt (div_pos (div_pos (by norm_num) (by positivity))
          (Real.rpow_pos_of_pos homega _)))
        (Real.rpow_nonneg hB _)) (by
        apply le_of_mul_le_mul_left ?_ homega
        calc
          omega * max (u zStar) 0 ^ (d + 1) ≤
              (4 / ((d : ℝ) + 1)) ^ (d + 1) * B := hpower
          _ = omega *
              (4 / ((d : ℝ) + 1) /
                  omega ^ (1 / ((d : ℝ) + 1)) *
                B ^ (1 / ((d : ℝ) + 1))) ^ (d + 1) := by
            rw [hrecip]
            symm
            exact abp_root_constant_mul_rpow_pow (Nat.succ_ne_zero d) homega hB)
    calc
      u zStar ≤ max (u zStar) 0 := le_max_left _ _
      _ ≤ 4 / ((d : ℝ) + 1) /
              omega ^ (1 / ((d : ℝ) + 1)) *
            B ^ (1 / ((d : ℝ) + 1)) := hroot
      _ = 4 / ((d : ℝ) + 1) /
              omega ^ (1 / ((d : ℝ) + 1)) *
            (∫ z in parabolicInterior T y₀,
              max (f z) 0 ^ (d + 1) /
                (coefficientAt A z).det ∂volume) ^
              (1 / ((d : ℝ) + 1) : ℝ) := rfl

section
variable {d : ℕ} {lam : ℝ} {T : ℝ} {y₀ : PDE.Vec d} {A : CoefficientField d} (hlam : 0 < lam)
  (hlo : ∀ z ∈ closedParabolicCylinder T y₀, lam • (1 : PDE.Mat d) ≤ coefficientAt A z)
include hlam hlo

private theorem lower_loewner_posDef_on :
    ∀ z ∈ closedParabolicCylinder T y₀, (coefficientAt A z).PosDef := fun z hz => posDef_of_loewner_lower hlam (hlo z hz)

private theorem lower_loewner_det_on :
    ∀ z ∈ closedParabolicCylinder T y₀, lam ^ d ≤ (coefficientAt A z).det := fun z hz => det_lower_of_loewner hlam (hlo z hz)

end

theorem parabolicExponent_eq_ofReal d :
    parabolicExponent d = ENNReal.ofReal (d + 1) := by
  simpa [parabolicExponent] using
    (ENNReal.ofReal_natCast (d + 1)).symm

private theorem norm_positive_part x : ‖max x 0‖ = max x 0 := by simp

section
variable {d : ℕ}

private theorem source_memLp_on_parabolicInterior {T : ℝ} {y₀ : PDE.Vec d} {f : TimeVelocity d → ℝ} (hf : Continuous f) :
    MemLp (fun z => max (f z) 0) (parabolicExponent d)
      (volume.restrict (parabolicInterior T y₀)) := by
  have hmeasure : volume (parabolicInterior T y₀) < ∞ :=
    (measure_mono (parabolicInterior_subset_closedParabolicCylinder T y₀)).trans_lt
      (isCompact_closedParabolicCylinder T y₀).measure_lt_top
  letI : Fact (volume (parabolicInterior T y₀) < ∞) :=
    ⟨hmeasure⟩
  let g := fun z => max (f z) 0
  have hg : Continuous g := hf.max continuous_const
  obtain ⟨C, hC⟩ :=
    (isCompact_closedParabolicCylinder T y₀).exists_bound_of_continuousOn hg.continuousOn
  refine MemLp.of_bound hg.aestronglyMeasurable C ?_
  rw [ae_restrict_iff' (measurableSet_parabolicInterior T y₀)]
  exact Eventually.of_forall fun z hz =>
    hC z (parabolicInterior_subset_closedParabolicCylinder T y₀ hz)

private theorem source_integrableOn {lam : ℝ} {T}
    {y₀ : PDE.Vec d} {f} (hlam : 0 < lam)
    (hf : Continuous f) :
    IntegrableOn (fun z => (max (f z) 0) ^ (d + 1) / lam ^ d)
      (parabolicInterior T y₀) volume := ((((hf.max continuous_const).pow _).div continuous_const
    (fun _ => (pow_pos hlam d).ne')).continuousOn.integrableOn_compact
    (isCompact_closedParabolicCylinder T y₀)).mono_set
      (parabolicInterior_subset_closedParabolicCylinder T y₀)

private theorem weighted_integrableOn {T}
    {y₀} {A} {f : TimeVelocity d → ℝ}
    (hAcont : IsContinuousCoefficient A) (hf : Continuous f)
    (hA : ∀ z ∈ closedParabolicCylinder T y₀, (coefficientAt A z).PosDef) :
    IntegrableOn (fun z =>
      (max (f z) 0) ^ (d + 1) / (coefficientAt A z).det)
      (parabolicInterior T y₀) volume := by
  have hcont : ContinuousOn (fun z =>
      max (f z) 0 ^ (d + 1) / (coefficientAt A z).det)
      (closedParabolicCylinder T y₀) := by
    refine ((hf.max continuous_const).pow _).continuousOn.div
      hAcont.matrix_det.continuousOn ?_
    intro z hz
    exact (hA z hz).det_pos.ne'
  exact (hcont.integrableOn_compact (isCompact_closedParabolicCylinder T y₀)).mono_set
    (parabolicInterior_subset_closedParabolicCylinder T y₀)

end

/-- The smooth parabolic ABP estimate under lower Loewner ellipticity, with
the exact restricted `L^(d + 1)` norm. -/
theorem parabolic_abp_unit_of_lower_ellipticity
    d (hd : 0 < d) (lam : ℝ) (hlam : 0 < lam) :
    ∃ C, 0 < C ∧
      ∀ {T}, 0 < T → T ≤ 1 →
      ∀ y₀ A
        f u,
        IsContinuousCoefficient A → Continuous f → ContDiff ℝ 2 u →
        (∀ z ∈ closedParabolicCylinder T y₀,
          lam • 1 ≤ coefficientAt A z) →
        IsParabolicSubsolutionOn A f u (parabolicInterior T y₀) →
        (∀ z ∈ forwardParabolicBoundary T y₀, u z ≤ 0) →
        ∀ zStar ∈ closedParabolicCylinder T y₀,
          u zStar ≤ C *
            parabolicLpNormOn d (fun z => max (f z) 0)
              (parabolicInterior T y₀) := by
  obtain ⟨C_d, hC_d, hABP⟩ := parabolic_abp_unit d hd
  refine ⟨C_d / (lam ^ d) ^ (1 / ((d : ℝ) + 1)),
    div_pos hC_d (Real.rpow_pos_of_pos (pow_pos hlam d) _), ?_⟩
  intro T hT hT_le_one y₀ A f u hAcont hf hu hlo hsub hboundary zStar hzStar
  have hpos := lower_loewner_posDef_on hlam hlo
  have hroot := hABP hT hT_le_one y₀ A f u hAcont hf hu hpos hsub hboundary zStar hzStar
  have hcomparison := by
    refine setIntegral_mono_on (weighted_integrableOn hAcont hf hpos) (source_integrableOn hlam hf)
      (measurableSet_parabolicInterior T y₀) fun z hz => ?_
    refine div_le_div_of_nonneg_left (pow_nonneg (le_max_right _ _) _)
      (pow_pos hlam d) ?_
    exact lower_loewner_det_on hlam hlo z
      (parabolicInterior_subset_closedParabolicCylinder T y₀ hz)
  let W := ∫ z in parabolicInterior T y₀,
    max (f z) 0 ^ (d + 1) / (coefficientAt A z).det ∂volume
  let I := ∫ z in parabolicInterior T y₀, max (f z) 0 ^ (d + 1) ∂volume
  calc
    u zStar ≤ C_d * W ^ (1 / ((d : ℝ) + 1)) := hroot
    _ ≤ C_d / (lam ^ d) ^ (1 / ((d : ℝ) + 1)) *
        I ^ (1 / ((d : ℝ) + 1)) :=
      by
        have hpow : W ^ (1 / ((d : ℝ) + 1)) ≤
            (I / lam ^ d) ^ (1 / ((d : ℝ) + 1)) :=
          Real.rpow_le_rpow (by
            apply integral_nonneg_of_ae
            filter_upwards [ae_restrict_mem (measurableSet_parabolicInterior T y₀)] with z hz
            exact div_nonneg (pow_nonneg (le_max_right _ _) _)
              (hpos z (parabolicInterior_subset_closedParabolicCylinder T y₀ hz)).det_pos.le) (by
            rw [integral_div] at hcomparison
            exact hcomparison) (by positivity)
        calc
          C_d * W ^ (1 / ((d : ℝ) + 1)) ≤
              C_d * (I / lam ^ d) ^ (1 / ((d : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hpow hC_d.le
          _ = C_d * (I ^ (1 / ((d : ℝ) + 1)) /
              (lam ^ d) ^ (1 / ((d : ℝ) + 1))) := by
            rw [Real.div_rpow (integral_nonneg fun z => pow_nonneg (le_max_right _ _) _) (pow_pos hlam d).le]
          _ = C_d / (lam ^ d) ^ (1 / ((d : ℝ) + 1)) *
              I ^ (1 / ((d : ℝ) + 1)) := by ring
    _ = C_d / (lam ^ d) ^ (1 / ((d : ℝ) + 1)) *
        parabolicLpNormOn d (fun z => max (f z) 0)
          (parabolicInterior T y₀) := by
      have parabolicLpNormOn_eq_integral_pow :
        parabolicLpNormOn d (fun z => max (f z) 0) (parabolicInterior T y₀) =
        (∫ z in parabolicInterior T y₀,
          max (f z) 0 ^ (d + 1) ∂volume) ^
            (1 / (d + 1) : ℝ) := by
        have hp : 0 < (d : ℝ) + 1 := by positivity
        have hf' := (source_memLp_on_parabolicInterior hf (d := d) (T := T) (y₀ := y₀))
        rw [parabolicExponent_eq_ofReal] at hf'
        rw [parabolicLpNormOn, parabolicELpNormOn, parabolicExponent_eq_ofReal]
        calc
          (eLpNorm (fun z => max (f z) 0) (ENNReal.ofReal (d + 1)
            ) (volume.restrict (parabolicInterior T y₀))).toReal =
              (∫ z in parabolicInterior T y₀,
                ‖max (f z) 0‖ ^ ((d : ℝ) + 1) ∂volume) ^
                  (1 / ((d : ℝ) + 1)) :=
            PDE.toReal_eLpNorm_ofReal_eq_integral_rpow_norm_rpow_inv hp hf'
          _ = (∫ z in parabolicInterior T y₀,
                max (f z) 0 ^ (d + 1) ∂volume) ^
                  (1 / ((d : ℝ) + 1)) := by
            congr 1
            apply integral_congr_ae
            filter_upwards with z
            rw [norm_positive_part,
              show (d : ℝ) + 1 = (d + 1 : ℕ) by norm_num,
              Real.rpow_natCast]
      rw [parabolicLpNormOn_eq_integral_pow]

end HypoellipticAleksandrov.Parabolic
