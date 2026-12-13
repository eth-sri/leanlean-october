/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GFF.CovarianceAlgebra
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import GaussianFields

/-!
# DOZZ.GFF.RadialEnergy

Polar integration tools for the radial approximations of the equator measure.
-/

public section

open Real Set MeasureTheory MeasureTheory.Measure
open scoped Interval

namespace DOZZ

/-- A triangular radial profile concentrated in a shrinking annulus about the unit circle. -/
@[expose] noncomputable def annularProfile (n : ℕ) (r : ℝ) : ℝ :=
  max 0 (1 - ((n : ℝ) + 2) * |r - 1|)

theorem annularProfile_nonneg (n : ℕ) (r : ℝ) : 0 ≤ annularProfile n r := le_max_left _ _

/-- Any nonzero value of the triangular annular profile lies in its defining radial window. -/
theorem annularProfile_radius_bound (n : ℕ) (r : ℝ) (hr : annularProfile n r ≠ 0) :
    |r - 1| < 1 / ((n : ℝ) + 2) := by
  have harg : 0 < 1 - ((n : ℝ) + 2) * |r - 1| := by
    simpa [annularProfile] using lt_of_le_of_ne (annularProfile_nonneg n r) (Ne.symm hr)
  rw [lt_div_iff₀ (by positivity : 0 < (n : ℝ) + 2)]; nlinarith

/-- The unnormalized radial annular density on the plane. -/
@[expose] noncomputable def annularProfileOnPlane (n : ℕ) (z : ℂ) : ℝ :=
  annularProfile n ‖z‖

private lemma continuous_annularProfileOnPlane (n : ℕ) : Continuous (annularProfileOnPlane n) := by
  unfold annularProfileOnPlane annularProfile; fun_prop

private lemma hasCompactSupport_annularProfileOnPlane (n : ℕ) :
    HasCompactSupport (annularProfileOnPlane n) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) 2) fun z hz => by
    have hdist := annularProfile_radius_bound n ‖z‖ hz
    have hfrac : 1 / ((n : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast Nat.le_add_left 2 n)
    simpa [Metric.mem_closedBall, Complex.dist_eq] using show ‖z‖ ≤ 2 by linarith [(abs_le.1 hdist.le).2]

/-- The total mass of the unnormalized annular profile. -/
@[expose] noncomputable def annularProfileMass (n : ℕ) : ℝ :=
  ∫ z : ℂ, annularProfileOnPlane n z

theorem integrable_annularProfileOnPlane (n : ℕ) :
    Integrable (annularProfileOnPlane n) (volume : Measure ℂ) :=
  (continuous_annularProfileOnPlane n).integrable_of_hasCompactSupport
    (hasCompactSupport_annularProfileOnPlane n)

theorem annularProfileMass_pos (n : ℕ) : 0 < annularProfileMass n :=
  integral_pos_of_integrable_nonneg_nonzero (continuous_annularProfileOnPlane n)
    (integrable_annularProfileOnPlane n) (fun z => annularProfile_nonneg n ‖z‖)
    (by simp [annularProfileOnPlane, annularProfile] : annularProfileOnPlane n 1 ≠ 0)

/-- A continuous compactly supported probability density in a shrinking annulus about the
unit circle. -/
@[expose] noncomputable def annularProbabilityDensity (n : ℕ) (z : ℂ) : ℝ :=
  (annularProfileMass n)⁻¹ * annularProfileOnPlane n z

theorem continuous_annularProbabilityDensity (n : ℕ) : Continuous (annularProbabilityDensity n) :=
  continuous_const.mul (continuous_annularProfileOnPlane n)

theorem hasCompactSupport_annularProbabilityDensity (n : ℕ) :
    HasCompactSupport (annularProbabilityDensity n) :=
  (hasCompactSupport_annularProfileOnPlane n).mul_left

theorem integrable_annularProbabilityDensity (n : ℕ) :
    Integrable (annularProbabilityDensity n) (volume : Measure ℂ) :=
  (continuous_annularProbabilityDensity n).integrable_of_hasCompactSupport
    (hasCompactSupport_annularProbabilityDensity n)

theorem integral_annularProbabilityDensity (n : ℕ) :
    ∫ z : ℂ, annularProbabilityDensity n z = 1 := by
  change ∫ z : ℂ, (annularProfileMass n)⁻¹ * annularProfileOnPlane n z = 1
  rw [integral_const_mul]
  exact inv_mul_cancel₀ (annularProfileMass_pos n).ne'

/-- The normalized radial profile as a function of radius. -/
@[expose] noncomputable def annularProbabilityRadial (n : ℕ) (r : ℝ) : ℝ :=
  (annularProfileMass n)⁻¹ * annularProfile n r

theorem annularProbabilityDensity_eq_radial (n : ℕ) (z : ℂ) :
    annularProbabilityDensity n z = annularProbabilityRadial n ‖z‖ := rfl

/-- Every point in the support of the annular density has radius close to one. -/
theorem annularProbabilityDensity_radius_bound (n : ℕ) (z : ℂ)
    (hz : annularProbabilityDensity n z ≠ 0) : |‖z‖ - 1| < 1 / ((n : ℝ) + 2) :=
  annularProfile_radius_bound n ‖z‖ fun h => hz (by simp [annularProbabilityDensity, annularProfileOnPlane, h])

/-- The annular probability density transported to GaussianFields' `Vec 2`. -/
@[expose] noncomputable def annularProbabilityDensityVec (n : ℕ) (x : GaussianFields.Vec 2) : ℝ :=
  annularProbabilityDensity n (complexLinearEquivVecTwo.symm x)

/-- Center a DOZZ test density by the smooth annular probability density, producing an ABK
mean-zero test function. -/
@[expose] noncomputable def annularCenteredTestFn (f : TestFn) (n : ℕ) :
    GaussianFields.MeanZeroTestFunction 2 := by
  have hc : Continuous (annularProbabilityDensityVec n) :=
    (continuous_annularProbabilityDensity n).comp complexLinearEquivVecTwo.symm.continuous
  have hcs : HasCompactSupport (annularProbabilityDensityVec n) :=
    (hasCompactSupport_annularProbabilityDensity n).comp_homeomorph complexLinearEquivVecTwo.symm.toHomeomorph
  have hi : Integrable (annularProbabilityDensityVec n) volume := hc.integrable_of_hasCompactSupport hcs
  refine
    { toFun := fun x => testFnVec f x - testMass f * annularProbabilityDensityVec n x
      continuous := (continuous_testFnVec f).sub (hc.const_mul _)
      hasCompactSupport := (hasCompactSupport_testFnVec f).sub hcs.mul_left
      integrable := (integrable_testFnVec f).sub (hi.const_mul _)
      memLp_two := ((continuous_testFnVec f).memLp_of_hasCompactSupport (hasCompactSupport_testFnVec f)).sub
        ((hc.memLp_of_hasCompactSupport hcs).const_mul _)
      integral_eq_zero := ?_ }
  have hint : ∫ x : GaussianFields.Vec 2, annularProbabilityDensityVec n x = 1 := by
    rw [← volume_preserving_complexToVecTwo.integral_comp' (f := complexToVecTwo) (g := annularProbabilityDensityVec n),
      show (fun z => annularProbabilityDensityVec n (complexToVecTwo z)) = annularProbabilityDensity n from
        funext fun z => by simp [annularProbabilityDensityVec, ← complexLinearEquivVecTwo_apply],
      integral_annularProbabilityDensity]
  rw [integral_sub (integrable_testFnVec f) (hi.const_mul _), integral_testFnVec, integral_const_mul, hint]
  simp [testMass]

theorem testFnVec_eq_annularCenteredTestFn_add (f : TestFn) (n : ℕ) (x : GaussianFields.Vec 2) :
    testFnVec f x = annularCenteredTestFn f n x + testMass f * annularProbabilityDensityVec n x := by
  simp [annularCenteredTestFn]

/-- The logarithmic kernel is integrable against any two continuous compactly supported
densities. Centering each one outside its support reduces this to the ABK mean-zero theorem. -/
theorem integrable_compactLogKernelPair (u v : GaussianFields.Vec 2 → ℝ)
    (hu : Continuous u) (hv : Continuous v)
    (huc : HasCompactSupport u) (hvc : HasCompactSupport v) :
    Integrable
      (fun p : GaussianFields.Vec 2 × GaussianFields.Vec 2 =>
        u p.1 * v p.2 * GaussianFields.abkLogCovarianceKernel p.1 p.2)
      ((volume : Measure (GaussianFields.Vec 2)).prod (volume : Measure (GaussianFields.Vec 2))) := by
  have hball {w : GaussianFields.Vec 2 → ℝ} (hw : HasCompactSupport w) :
      ∃ R : ℝ, 0 ≤ R ∧ Function.support w ⊆ {x | GaussianFields.euclideanNorm x ≤ R} := by
    obtain ⟨r, hr, hvan⟩ := hw.exists_pos_le_norm
    refine ⟨2 * r, by positivity, fun x hx => ?_⟩
    have hn : ‖x‖ ≤ r := by by_contra h; exact hx (hvan x (le_of_not_ge h))
    exact (GaussianFields.euclideanNorm_le_card_mul_norm x).trans
      (by simpa using mul_le_mul_of_nonneg_left hn (by norm_num : (0 : ℝ) ≤ 2))
  obtain ⟨Ru, hRu, huball⟩ := hball huc
  obtain ⟨Rv, _, hvball⟩ := hball hvc
  set R := max Ru Rv
  set a : GaussianFields.Vec 2 := GaussianFields.abkRadialPoint 2 (R + 2)
  have ha : R + 1 < GaussianFields.euclideanNorm a := by
    rw [GaussianFields.euclideanNorm_abkRadialPoint (by norm_num : 0 < 2),
      abs_of_nonneg (by linarith [hRu.trans (le_max_left Ru Rv)])]; linarith
  let mkC (w : GaussianFields.Vec 2 → ℝ) (hw : Continuous w) (hwc : HasCompactSupport w) :
      GaussianFields.MeanZeroTestFunction 2 :=
    { toFun := fun x => w x - (∫ y, w y) * abkUnitMassBumpAt a x
      continuous := hw.sub ((continuous_abkUnitMassBumpAt a).const_mul _)
      hasCompactSupport := hwc.sub (hasCompactSupport_abkUnitMassBumpAt a).mul_left
      integrable := (hw.integrable_of_hasCompactSupport hwc).sub ((integrable_abkUnitMassBumpAt a).const_mul _)
      memLp_two := (hw.memLp_of_hasCompactSupport hwc).sub ((memLp_two_abkUnitMassBumpAt a).const_mul _)
      integral_eq_zero := by
        rw [integral_sub (hw.integrable_of_hasCompactSupport hwc) ((integrable_abkUnitMassBumpAt a).const_mul _),
          integral_const_mul, integral_abkUnitMassBumpAt]; simp }
  set ψ := mkC u hu huc; set φ := mkC v hv hvc
  set S : Set (GaussianFields.Vec 2 × GaussianFields.Vec 2) := {p | u p.1 ≠ 0 ∧ v p.2 ≠ 0}
  have hS : MeasurableSet S :=
    ((MeasurableSet.singleton (0 : ℝ)).compl.preimage hu.measurable).prod
      ((MeasurableSet.singleton (0 : ℝ)).compl.preimage hv.measurable)
  have heq : (fun p : GaussianFields.Vec 2 × GaussianFields.Vec 2 =>
      u p.1 * v p.2 * GaussianFields.abkLogCovarianceKernel p.1 p.2) =
      S.indicator (fun p => ψ p.1 * φ p.2 * GaussianFields.abkLogCovarianceKernel p.1 p.2) := funext fun p => by
    by_cases hux : u p.1 ≠ 0
    · by_cases hvx : v p.2 ≠ 0
      · have h1 : abkUnitMassBumpAt a p.1 = 0 :=
          abkUnitMassBumpAt_eq_zero_of_norm_le p.1 a ((huball hux).trans (le_max_left _ _)) ha
        have h2 : abkUnitMassBumpAt a p.2 = 0 :=
          abkUnitMassBumpAt_eq_zero_of_norm_le p.2 a ((hvball hvx).trans (le_max_right _ _)) ha
        simp [S, hux, hvx, ψ, φ, mkC, h1, h2]
      · simp [S, hux, not_not.1 hvx]
    · simp [S, not_not.1 hux]
  rw [heq]; exact (integrable_abkLogCovarianceKernel_integrand ψ φ).indicator hS

/-- The radial density induced by the planar annular probability density. -/
@[expose] noncomputable def annularRadiusLaw (n : ℕ) (r : ℝ) : ℝ :=
  2 * Real.pi * r * annularProbabilityRadial n r

/-- The radial law of the annular probability density has total mass one. -/
theorem integral_annularRadiusLaw (n : ℕ) :
    ∫ r in Ioi (0 : ℝ), annularRadiusLaw n r = 1 := by
  have hpolar : ∫ z : ℂ, annularProbabilityRadial n ‖z‖ =
      2 * Real.pi * ∫ r in Ioi (0 : ℝ), r * annularProbabilityRadial n r := by
    calc ∫ z : ℂ, annularProbabilityRadial n ‖z‖
        = ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi, p.1 * annularProbabilityRadial n ‖Complex.polarCoord.symm p‖ := by
          simpa only [smul_eq_mul, polarCoord_target] using
            (Complex.integral_comp_polarCoord_symm (fun z : ℂ => annularProbabilityRadial n ‖z‖)).symm
      _ = ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi, p.1 * annularProbabilityRadial n p.1 :=
          setIntegral_congr_fun Complex.polarCoord.open_target.measurableSet fun p hp => by
            simp only [Complex.norm_polarCoord_symm, abs_of_pos hp.1]
      _ = (∫ r in Ioi (0 : ℝ), r * annularProbabilityRadial n r) * ∫ _θ in Ioo (-Real.pi) Real.pi, (1 : ℝ) := by
          rw [← setIntegral_prod_mul, volume_eq_prod]; simp_rw [mul_one]
      _ = _ := by
          simp_rw [integral_const, measureReal_restrict_apply MeasurableSet.univ, Set.univ_inter,
            volume_real_Ioo_of_le (a := -Real.pi) (b := Real.pi) (by linarith [Real.pi_pos]),
            sub_neg_eq_add, ← two_mul, smul_eq_mul, mul_one, mul_comm]
  rw [show (∫ r in Ioi (0 : ℝ), annularRadiusLaw n r) = 2 * Real.pi * ∫ r in Ioi (0 : ℝ), r * annularProbabilityRadial n r by
        rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioi fun r _ => by simp only [annularRadiusLaw]; ring,
    ← hpolar]
  exact integral_annularProbabilityDensity n

/-- The radial law is continuous. -/
theorem continuous_annularRadiusLaw (n : ℕ) : Continuous (annularRadiusLaw n) := by
  unfold annularRadiusLaw annularProbabilityRadial annularProfile; fun_prop

/-- The radial law vanishes outside a fixed compact interval around radius one. -/
theorem support_annularRadiusLaw_subset (n : ℕ) :
    Function.support (annularRadiusLaw n) ⊆ Set.Icc (1 / 2 : ℝ) (3 / 2) := fun r hr => by
  have hprof : annularProfile n r ≠ 0 := fun h => hr (by simp [annularRadiusLaw, annularProbabilityRadial, h])
  have hnear := abs_le.1 (annularProfile_radius_bound n r hprof).le
  have hδ : 1 / ((n : ℝ) + 2) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast Nat.le_add_left 2 n)
  exact ⟨by linarith, by linarith⟩

/-- The radial law is compactly supported and integrable on the line. -/
theorem hasCompactSupport_annularRadiusLaw (n : ℕ) : HasCompactSupport (annularRadiusLaw n) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc (support_annularRadiusLaw_subset n)

theorem integrable_annularRadiusLawOn (n : ℕ) :
    Integrable (annularRadiusLaw n) ((volume : Measure ℝ).restrict (Ioi (0 : ℝ))) :=
  ((continuous_annularRadiusLaw n).integrable_of_hasCompactSupport (hasCompactSupport_annularRadiusLaw n)).restrict

/-- The integral of a circle-parametrized function over the polar angle interval is its circle
average multiplied by the angle length. -/
theorem integral_circleAngle_eq_twoPi_mul_circleAverage (f : ℂ → ℝ) (r : ℝ) :
    (∫ θ in Ioo (-Real.pi) Real.pi, f (circleMap 0 r θ)) =
      2 * Real.pi * Real.circleAverage f 0 r := by
  have hshift : (∫ θ in (0 : ℝ)..2 * Real.pi, f (circleMap 0 r (θ + -Real.pi))) =
      ∫ θ in -Real.pi..Real.pi, f (circleMap 0 r θ) := by
    rw [intervalIntegral.integral_comp_add_right (f := fun θ => f (circleMap 0 r θ)) (-Real.pi)]
    congr 1 <;> ring
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    Real.circleAverage_eq_integral_add (f := f) (c := 0) (R := r) (-Real.pi), smul_eq_mul, hshift]
  field_simp

/-- Integrating a compact density against the logarithmic kernel of an annular radial density
reduces to the one-dimensional logarithmic potential of its radii. -/
theorem integral_logKernel_annular (u : ℂ → ℝ) (hu : Continuous u)
    (huc : HasCompactSupport u) (n : ℕ) :
    Integrable (fun x : ℂ => u x *
        (∫ r in Ioi (0 : ℝ), annularRadiusLaw n r * Real.log (max r ‖x‖))) (volume : Measure ℂ) ∧
      (∫ q : ℂ × ℂ, u q.1 * annularProbabilityDensity n q.2 * (-Real.log ‖q.1 - q.2‖)
        ∂((volume : Measure ℂ).prod (volume : Measure ℂ))) =
      -∫ x : ℂ, u x * (∫ r in Ioi (0 : ℝ), annularRadiusLaw n r * Real.log (max r ‖x‖))
        ∂(volume : Measure ℂ) := by
  set F : ℂ × ℂ → ℝ := fun q => u q.1 * annularProbabilityDensity n q.2 * (-Real.log ‖q.1 - q.2‖)
  have hFVec := integrable_compactLogKernelPair (fun x => u (complexLinearEquivVecTwo.symm x))
    (annularProbabilityDensityVec n) (hu.comp complexLinearEquivVecTwo.symm.continuous)
    ((continuous_annularProbabilityDensity n).comp complexLinearEquivVecTwo.symm.continuous)
    (huc.comp_homeomorph complexLinearEquivVecTwo.symm.toHomeomorph)
    ((hasCompactSupport_annularProbabilityDensity n).comp_homeomorph complexLinearEquivVecTwo.symm.toHomeomorph)
  have hF : Integrable F ((volume : Measure ℂ).prod (volume : Measure ℂ)) := by
    have hcomp : F = (fun q : GaussianFields.Vec 2 × GaussianFields.Vec 2 =>
        u (complexLinearEquivVecTwo.symm q.1) * annularProbabilityDensityVec n q.2 *
          GaussianFields.abkLogCovarianceKernel q.1 q.2) ∘ complexPairToVecTwo := funext fun ⟨z, w⟩ => by
      have hb (x : ℂ) : complexLinearEquivVecTwo.symm (complexToVecTwo x) = x := by
        rw [← complexLinearEquivVecTwo_apply]; simp
      change u z * annularProbabilityDensity n w * (-Real.log ‖z - w‖) =
        u (complexLinearEquivVecTwo.symm (complexToVecTwo z)) *
        annularProbabilityDensity n (complexLinearEquivVecTwo.symm (complexToVecTwo w)) *
        GaussianFields.abkLogCovarianceKernel (complexToVecTwo z) (complexToVecTwo w)
      rw [hb, hb, GaussianFields.abkLogCovarianceKernel, ← complexToVecTwo_sub, euclideanNorm_complexToVecTwo]
    rw [hcomp]; exact volume_preserving_complexPairToVecTwo.integrable_comp_of_integrable hFVec
  have hFmeas : Measurable F := by
    have hρm : Measurable (annularProbabilityDensity n) := (continuous_annularProbabilityDensity n).measurable
    change Measurable (fun q : ℂ × ℂ => u q.1 * annularProbabilityDensity n q.2 * (-Real.log ‖q.1 - q.2‖))
    fun_prop
  set P : ℂ × (ℝ × ℝ) → ℝ := fun q => q.2.1 * F (q.1, Complex.polarCoord.symm q.2)
  have hPmeas : Measurable P := by
    change Measurable (fun q : ℂ × (ℝ × ℝ) => q.2.1 * F (q.1, Complex.polarCoord.symm q.2))
    simp only [Complex.polarCoord_symm_apply]; fun_prop
  have hpolar : Integrable P ((volume : Measure ℂ).prod ((volume : Measure (ℝ × ℝ)).restrict Complex.polarCoord.target)) := by
    refine ⟨hPmeas.aestronglyMeasurable, (hasFiniteIntegral_iff_enorm).2 ?_⟩
    rw [lintegral_prod _ hPmeas.enorm.aemeasurable]
    calc ∫⁻ x : ℂ, ∫⁻ p in Complex.polarCoord.target, ‖P (x, p)‖ₑ ∂volume
        = ∫⁻ x : ℂ, ∫⁻ y : ℂ, ‖F (x, y)‖ₑ ∂volume := by
          congr 1; funext x
          exact (lintegral_congr_ae <| (ae_restrict_mem Complex.polarCoord.open_target.measurableSet).mono fun p hp => by
            show ‖P (x, p)‖ₑ = ENNReal.ofReal p.1 * ‖F (x, Complex.polarCoord.symm p)‖ₑ
            simp only [P, enorm_mul, Real.enorm_eq_ofReal hp.1.le]).trans
            (Complex.lintegral_comp_polarCoord_symm (fun y : ℂ => ‖F (x, y)‖ₑ))
      _ = ∫⁻ q : ℂ × ℂ, ‖F q‖ₑ ∂((volume : Measure ℂ).prod volume) := (lintegral_prod _ hFmeas.enorm.aemeasurable).symm
      _ < ⊤ := hF.hasFiniteIntegral
  have hinner {x : ℂ} (hx : Integrable (fun p : ℝ × ℝ => P (x, p))
      ((volume : Measure (ℝ × ℝ)).restrict Complex.polarCoord.target)) :
      (∫ p in Complex.polarCoord.target, P (x, p)) = -(u x * ∫ r in Ioi (0 : ℝ), annularRadiusLaw n r * Real.log (max r ‖x‖)) := by
    have htarget : (volume : Measure (ℝ × ℝ)).restrict Complex.polarCoord.target =
        ((volume : Measure ℝ).restrict (Ioi (0 : ℝ))).prod ((volume : Measure ℝ).restrict (Ioo (-Real.pi) Real.pi)) := by
      rw [Complex.polarCoord_target, Measure.prod_restrict, volume_eq_prod]
    rw [htarget] at hx ⊢; rw [integral_prod _ hx]
    have hstep : (∫ r in Ioi (0 : ℝ), ∫ θ in Ioo (-Real.pi) Real.pi, P (x, (r, θ))) =
        ∫ r in Ioi (0 : ℝ), (-u x) * (annularRadiusLaw n r * Real.log (max r ‖x‖)) :=
      integral_congr_ae <| (ae_restrict_mem measurableSet_Ioi).mono fun r hr => by
        have hrpos : 0 < r := hr
        have havg : Real.circleAverage (fun z : ℂ => Real.log ‖z - x‖) 0 r = Real.log (max r ‖x‖) := by
          rw [circleAverage_log_norm_sub_const_eq_log_radius_add_posLog hrpos.ne',
            Real.posLog_eq_log_max_one (by positivity), zero_sub, norm_neg,
            ← Real.log_mul hrpos.ne' (by positivity), mul_max_of_nonneg 1 (r⁻¹ * ‖x‖) hrpos.le, mul_one,
            ← mul_assoc, mul_inv_cancel₀ hrpos.ne', one_mul]
        calc (∫ θ in Ioo (-Real.pi) Real.pi, P (x, (r, θ)))
            = ∫ θ in Ioo (-Real.pi) Real.pi, -(u x * (r * annularProbabilityRadial n r)) * Real.log ‖circleMap 0 r θ - x‖ :=
              setIntegral_congr_fun measurableSet_Ioo fun θ _ => by
                simp only [P, F, annularProbabilityDensity_eq_radial, Complex.norm_polarCoord_symm, abs_of_pos hrpos,
                  show Complex.polarCoord.symm (r, θ) = circleMap 0 r θ by
                    simp [Complex.polarCoord_symm_apply, circleMap_zero, Complex.exp_mul_I], norm_sub_rev x]; ring
          _ = -(u x * (r * annularProbabilityRadial n r)) * (2 * Real.pi * Real.log (max r ‖x‖)) := by
              rw [integral_const_mul, integral_circleAngle_eq_twoPi_mul_circleAverage (fun z => Real.log ‖z - x‖) r, havg]
          _ = _ := by simp only [annularRadiusLaw]; ring
    rw [hstep, integral_const_mul]; ring
  have houterEq : (fun x : ℂ => ∫ p in Complex.polarCoord.target, P (x, p)) =ᵐ[volume]
      fun x => -(u x * ∫ r in Ioi (0 : ℝ), annularRadiusLaw n r * Real.log (max r ‖x‖)) :=
    hpolar.prod_right_ae.mono fun _ hx => hinner hx
  refine ⟨by simpa using (hpolar.integral_prod_left.congr houterEq).neg, ?_⟩
  calc (∫ q : ℂ × ℂ, F q ∂((volume : Measure ℂ).prod volume))
      = ∫ x : ℂ, ∫ y : ℂ, F (x, y) := integral_prod _ hF
    _ = ∫ x : ℂ, ∫ p in Complex.polarCoord.target, P (x, p) := by
        congr 1; funext x
        rw [Complex.polarCoord_target]
        simpa only [P, smul_eq_mul, polarCoord_target] using (Complex.integral_comp_polarCoord_symm (fun y : ℂ => F (x, y))).symm
    _ = -∫ x : ℂ, u x * ∫ r in Ioi (0 : ℝ), annularRadiusLaw n r * Real.log (max r ‖x‖) := by
        rw [← integral_neg]; exact integral_congr_ae houterEq

end DOZZ
