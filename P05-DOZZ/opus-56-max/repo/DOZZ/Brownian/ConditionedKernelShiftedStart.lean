module

public import DOZZ.Brownian.ConditionedKernelShiftedRatio
public import DOZZ.Brownian.ConditionedKernelProbability
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import DOZZ.Brownian.ReflectionExponentBounds
public import DOZZ.Brownian.ConditionedFDDUniqueness
import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import DOZZ.Statements.GMC.GmcRootedMeasure

@[expose] public noncomputable section

open MeasureTheory Filter ProbabilityTheory Set Topology
open scoped ENNReal

namespace DOZZ.Proofs

/-- State likelihood ratio after shifting the endpoint of the larger-start kernel. -/
def conditionedKernelShiftedStartDensityRatio
    (ν c c' t d y : ℝ) : ℝ :=
  Real.exp (-(d / t) * y - d ^ 2 / (2 * t)) *
    (Real.sinh (ν * (y + d)) / Real.sinh (ν * y)) *
      (Real.sinh (c * (y + d)) / Real.sinh (c' * y))

variable {ν c c' t x d y : ℝ} (hν : 0 < ν) (hc' : 0 < c') {z : ℝ} (hcc' : c' ≤ c) (ht _ht : 0 < t)
  (hy : 0 < y) (hx : 0 < x) (hd : 0 ≤ d) (hshift : d / t = c - c')

include hν hc' hy hd in
theorem conditionedKernelShiftedStartDensityRatio_hasDerivAt (hc : 0 < c) :
    HasDerivAt (conditionedKernelShiftedStartDensityRatio ν c c' t d)
      (conditionedKernelShiftedStartDensityRatio ν c c' t d y *
        (-(d / t) +
          (conditionedKernelScore ν (y + d) - conditionedKernelScore ν y) +
          (conditionedKernelScore c (y + d) - conditionedKernelScore c' y))) y := by
  convert  (((Real.hasDerivAt_exp _).comp y (by convert ((hasDerivAt_id y).const_mul (-(d / t))).sub_const (d ^ 2 / (2 * t)) using 1 <;> simp)).mul (hasDerivAt_sinhShift_ratio hν hν hd hy)).mul (hasDerivAt_sinhShift_ratio hc' hc hd hy)  using 1
  · rfl
  · dsimp [conditionedKernelShiftedStartDensityRatio]
    ring_nf

include hν hc' hd hcc' _ht hshift in
/-- The shifted start likelihood ratio is antitone when `d = x - x'`. Its derivative is bounded
by `-d/t + (x-x')/t = 0`, using the score's state monotonicity and parameter Lipschitz bound. -/
theorem conditionedKernelShiftedStartDensityRatio_antitoneOn :
    AntitoneOn (conditionedKernelShiftedStartDensityRatio ν c c' t d) (Set.Ioi 0) := by
  have hc  := lt_of_lt_of_le hc' hcc'
  apply antitoneOn_of_deriv_nonpos (convex_Ioi 0) (by
      change ContinuousOn (fun y : ℝ =>
        Real.exp (_ - _ / (2 * t)) *
          _ *
            _) (Set.Ioi 0)
      have hratio1 : ContinuousOn (fun y : ℝ =>
          Real.sinh (ν * (y + d)) / Real.sinh (ν * y)) (Set.Ioi 0) := by
        apply (show Continuous _ by fun_prop).continuousOn.div (by fun_prop)
        aesop
      have hratio2 : ContinuousOn (fun y : ℝ =>
          Real.sinh (c * (y + d)) / Real.sinh (c' * y)) (Set.Ioi 0) := by
        apply (show Continuous _ by fun_prop).continuousOn.div (by fun_prop)
        aesop
      fun_prop)
  · intro y hy
    exact (conditionedKernelShiftedStartDensityRatio_hasDerivAt hν hc' (by simpa using hy) hd hc).differentiableAt.differentiableWithinAt
  · intro y hy
    have hypos : 0 < y := by simpa using hy
    rw [(conditionedKernelShiftedStartDensityRatio_hasDerivAt hν hc' hypos hd hc).deriv]
    have hνstate : conditionedKernelScore ν (y + d) - _ ≤ 0 := sub_nonpos.mpr ((conditionedKernelScore_strictAntiOn_state hν).antitoneOn (Set.mem_Ioi.mpr hypos)
                                                                                    (Set.mem_Ioi.mpr (by positivity)) (by linarith))
    have hmixed := conditionedKernelScore_mixed_increment_upper (z := y + d) hc' hypos hcc' (by linarith)
    have hratio : 0 ≤ conditionedKernelShiftedStartDensityRatio ν c c' t d y := by
      dsimp [conditionedKernelShiftedStartDensityRatio]
      positivity
    nlinarith

/-- The BES(3) endpoint likelihood ratio after shifting a larger start left by `d`. -/
def conditionedKernelZeroShiftedStartDensityRatio
    (c c' t d y : ℝ) : ℝ :=
  Real.exp (-(d / t) * y - d ^ 2 / (2 * t)) *
    ((y + d) / y) * (Real.sinh (c * (y + d)) / Real.sinh (c' * y))

include hc' hy hd in
theorem conditionedKernelZeroShiftedStartDensityRatio_hasDerivAt (hc : 0 < c) :
    HasDerivAt (conditionedKernelZeroShiftedStartDensityRatio c c' t d)
      (conditionedKernelZeroShiftedStartDensityRatio c c' t d y *
        (-(d / t) + (1 / (y + d) - 1 / y) +
          (conditionedKernelScore c (y + d) - conditionedKernelScore c' y))) y := by
  convert  (((Real.hasDerivAt_exp _).comp y (by convert ((hasDerivAt_id y).const_mul (-(d / t))).sub_const (d ^ 2 / (2 * t)) using 1 <;> simp)).mul (show HasDerivAt (fun z : ℝ => (z + d) / z) ( (y + d) / y  * (1 / (y + d) - 1 / y)) y by
      have hquot := (show HasDerivAt (fun z  => z + d) 1 y by
          convert (hasDerivAt_id y).add_const d using 1
          simp).div (hasDerivAt_id y) hy.ne'
      have hquot' : HasDerivAt (fun z  => (z + d) / z)
          _ y := by
        assumption
      grind)).mul (hasDerivAt_sinhShift_ratio hc' hc hd hy)  using 1
  · rfl
  · dsimp [conditionedKernelZeroShiftedStartDensityRatio]
    ring_nf

include hc' hd hcc' _ht hshift in
/-- The shifted BES(3) start likelihood ratio is antitone when `d=x-x'`. -/
theorem conditionedKernelZeroShiftedStartDensityRatio_antitoneOn :
    AntitoneOn (conditionedKernelZeroShiftedStartDensityRatio c c' t d) (Set.Ioi 0) := by
  have hc  := lt_of_lt_of_le hc' hcc'
  apply antitoneOn_of_deriv_nonpos (convex_Ioi 0) (by
      change ContinuousOn (fun y : ℝ =>
        Real.exp (_ - _ / (2 * t)) * _ *
          _) (Set.Ioi 0)
      have hlin : ContinuousOn (fun y : ℝ => (y + d) / y) (Set.Ioi 0) := by
        apply (continuous_id.add continuous_const).continuousOn.div continuous_id.continuousOn
        grind
      have hratio : ContinuousOn (fun y : ℝ =>
          Real.sinh (c * (y + d)) / Real.sinh (c' * y)) (Set.Ioi 0) := by
        apply (show Continuous _ by fun_prop).continuousOn.div (by fun_prop)
        aesop
      fun_prop)
  · intro y hy
    exact (conditionedKernelZeroShiftedStartDensityRatio_hasDerivAt hc' (by simpa using hy) hd hc).differentiableAt.differentiableWithinAt
  · intro y hy
    have hypos : 0 < y := by simpa using hy
    rw [(conditionedKernelZeroShiftedStartDensityRatio_hasDerivAt hc' hypos hd hc).deriv]
    have hlin : 1 / (y + d) - 1 / y ≤ 0 := by
      apply sub_nonpos.mpr
      bound
    have hmixed := conditionedKernelScore_mixed_increment_upper (z := y + d) hc' hypos hcc' (by linarith)
    have hratio : 0 ≤ conditionedKernelZeroShiftedStartDensityRatio c c' t d y := by
      dsimp [conditionedKernelZeroShiftedStartDensityRatio]
      positivity
    nlinarith

def conditionedKernelShiftCoefficient (ν t x x' _d : ℝ) : ℝ :=
  Real.exp (-(x ^ 2 - x' ^ 2) / (2 * t)) *
    (Real.sinh (ν * x') / Real.sinh (ν * x))

theorem integral_Iic_add_shift {f : ℝ → ℝ} :
     ∫ y in Set.Iic z, f (y + d) ∂volume  =
      ∫ y in Set.Iic (z + d), f y ∂volume := by
  have he : MeasurableEmbedding  fun x : ℝ => x + d  :=
    (Homeomorph.addRight d).isClosedEmbedding.measurableEmbedding
  have h := he.setIntegral_map (μ := (volume : Measure ℝ)) f (Set.Iic (z + d))
  have hpre : (fun x  => x + d) ⁻¹' Set.Iic (z + d) = Set.Iic z := by
    simp
  rw [volume_map_add_right ] at h
  grind

/-- State-independent prefactor for shifting a zero-drift transition from a larger start. -/
def conditionedKernelZeroShiftCoefficient (t x x' _d : ℝ) : ℝ :=
  Real.exp (-(x ^ 2 - x' ^ 2) / (2 * t)) * (x' / x)

/-- Probability measure associated to a shifted positive-drift transition density. -/
def conditionedPositiveTransitionShiftedMeasure (ν t x d : ℝ) : Measure ℝ :=
  (volume : Measure ℝ).withDensity
    (fun y => ENNReal.ofReal (conditionedPositiveTransitionDensity ν t x (y + d)))

include ht hx

theorem isProbabilityMeasure_conditionedPositiveTransitionShiftedMeasure (hν : 0 ≤ ν) :
    IsProbabilityMeasure (conditionedPositiveTransitionShiftedMeasure ν t x d) := by
  rw [isProbabilityMeasure_iff]
  have he  :=
    (Homeomorph.addRight d).isClosedEmbedding.measurableEmbedding
  have hmap  :=
    volume_map_add_right (a := d)
  have hlin := ofReal_integral_eq_lintegral_ofReal (by
      have hbase : Integrable (conditionedPositiveTransitionDensity ν t x)
          (volume.map fun y => y + d) := by
        rw [hmap]
        exact integrable_conditionedPositiveTransitionDensity hν ht hx
      exact he.integrable_map_iff.mp hbase) (ae_of_all _ fun y => conditionedPositiveTransitionDensity_nonneg hν ht hx (y + d))
  rw [conditionedPositiveTransitionShiftedMeasure,
    withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, ← hlin, show ∫ y , conditionedPositiveTransitionDensity ν t x _ = 1 by
      exact Eq.trans (by
              symm
              apply he.integral_map <;> assumption) (Eq.trans (by aesop) (conditionedPositiveTransitionDensity_integral_eq_one hν ht hx))]
  norm_num

/-- The CDF of a shifted transition measure is the original transition CDF translated by `d`. -/
theorem conditionedPositiveTransitionShiftedMeasure_cdf_eq_shifted_integral (hν : 0 ≤ ν) :
    ProbabilityTheory.cdf (conditionedPositiveTransitionShiftedMeasure ν t x d) z =
      ∫ y in Set.Iic z, conditionedPositiveTransitionDensity ν t x (y + d) := by
  rw [@ProbabilityTheory.cdf_eq_real
    _ (isProbabilityMeasure_conditionedPositiveTransitionShiftedMeasure  ht hx hν) z, measureReal_def, conditionedPositiveTransitionShiftedMeasure,
    withDensity_apply _ measurableSet_Iic]
  have hkernel : Integrable (fun y => conditionedPositiveTransitionDensity ν t x (y + d)) volume := by
    have hbase : Integrable (conditionedPositiveTransitionDensity ν t x)
        (volume.map fun y => y + d) := by
      rw [volume_map_add_right ]
      exact integrable_conditionedPositiveTransitionDensity hν ht hx
    exact (Homeomorph.addRight d).isClosedEmbedding.measurableEmbedding.integrable_map_iff.mp hbase
  rw [← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y => conditionedPositiveTransitionDensity_nonneg hν ht hx _) hkernel.integrableOn.aestronglyMeasurable]

/-- The common-uniform upper drift bound from the zero-drift BES(3) endpoint. Increasing the
positive drift by `b` raises the endpoint quantile by at most `b * t`. -/
theorem conditionedPositiveTransitionQuantile_drift_add_zero {b u : ℝ} (hb : 0 < b) (hu : 0 < u) (hu1 : u < 1) :
    cdfGeneralizedQuantile
        (ProbabilityTheory.cdf (conditionedPositiveTransitionMeasure b t x)) u ≤
      cdfGeneralizedQuantile
        (ProbabilityTheory.cdf (conditionedPositiveTransitionMeasure 0 t x)) u + b * t := by
  have hzeroDrift : 0 ≤ (0 : ℝ) := le_rfl
  let d := b * t
  have hd : 0 ≤ d := mul_nonneg hb.le ht.le
  have hdt : d / t = b := by
    grind
  let μsmall := conditionedPositiveTransitionMeasure 0 t x
  let μlarge := conditionedPositiveTransitionMeasure b t x
  let μshift := conditionedPositiveTransitionShiftedMeasure b t x d
  have hμsmall : IsProbabilityMeasure μsmall :=
    isProbabilityMeasure_conditionedPositiveTransitionMeasure hzeroDrift ht hx
  have hμlarge : IsProbabilityMeasure μlarge :=
    isProbabilityMeasure_conditionedPositiveTransitionMeasure hb.le ht hx
  have hzeroSmall (z : ℝ) (hz : z ≤ 0) : ProbabilityTheory.cdf μsmall z = 0 := by
    rw [conditionedPositiveTransitionMeasure_cdf_eq_integral hzeroDrift ht hx, setIntegral_congr_fun measurableSet_Iic
      fun y hy => conditionedPositiveTransitionDensity_eq_zero_of_nonpos hzeroDrift ht hx
       (hy.trans hz)]
    simp
  have hf  :=
    integrable_conditionedPositiveTransitionDensity hzeroDrift ht hx
  let g : ℝ → ℝ := fun y => conditionedPositiveTransitionDensity b t x (y + d)
  have hg : Integrable g (volume : Measure ℝ) := by
    have he : MeasurableEmbedding (fun y : ℝ => y + d) :=
      (Homeomorph.addRight d).isClosedEmbedding.measurableEmbedding
    have hmap  :=
      volume_map_add_right (a := d)
    have hbase : Integrable (conditionedPositiveTransitionDensity b t x)
        ((volume : Measure ℝ).map fun y => y + d) := by
      rw [hmap]
      exact integrable_conditionedPositiveTransitionDensity hb.le ht hx
    dsimp [g]
    exact he.integrable_map_iff.mp hbase
  have hng : ∀ y, 0 ≤ g y := by
    intro y
    exact conditionedPositiveTransitionDensity_nonneg hb.le ht hx (y + d)
  have hunitf  :=
    conditionedPositiveTransitionDensity_integral_eq_one hzeroDrift ht hx
  have hunitg : ∫ y, g y = 1 := by
    change ∫ y, conditionedPositiveTransitionDensity b t x (y + d) = 1
    let e  := (Homeomorph.addRight d).toMeasurableEquiv
    have he : MeasurableEmbedding (fun y : ℝ => y + d) :=
      (Homeomorph.addRight d).isClosedEmbedding.measurableEmbedding
    have hmap  :=
      volume_map_add_right (a := d)
    calc
      ∫ y, conditionedPositiveTransitionDensity b t x (y + d) =
          ∫ y, conditionedPositiveTransitionDensity b t x y ∂((volume : Measure ℝ).map e) := by
            symm
            exact he.integral_map (conditionedPositiveTransitionDensity b t x)
      _ = ∫ y, conditionedPositiveTransitionDensity b t x y := by
            aesop
      _ = 1 := conditionedPositiveTransitionDensity_integral_eq_one hb.le ht hx
  have hgpos : ∀ y, 0 < y → 0 < g y := by
    intro y hy
    dsimp [g]
    exact conditionedPositiveTransitionDensity_pos hb.le ht hx (by positivity)
  let m  := ∫ y in Set.Ioi 0, g y
  have hmpos : 0 < m := by
    have hnonneg : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Set.Ioi 0)] g :=
      ae_of_all _ fun y => hng y
    have hIoi : 0 < volume (Set.Ioi (0 : ℝ)) :=
      isOpen_Ioi.measure_pos (volume : Measure ℝ) ⟨1, by norm_num⟩
    have hsubset : Set.Ioi (0 : ℝ) ⊆ Function.support g ∩ Set.Ioi 0 := by
      intro y hy
      refine ⟨?_, hy⟩
      simp only [Function.mem_support, ne_eq]
      grind
    have hsupport  :=
      lt_of_lt_of_le hIoi (measure_mono hsubset)
    exact (setIntegral_pos_iff_support_of_nonneg_ae hnonneg hg.integrableOn).2 hsupport
  have hcomplNonneg : 0 ≤ ∫ y in Set.Iic 0, g y := by
    apply integral_nonneg_of_ae
    exact ae_of_all _ fun y => hng y
  have hsplit := integral_add_compl (μ := (volume : Measure ℝ)) (f := g)
    (s := Set.Ioi 0) measurableSet_Ioi hg
  have hmass_le : m ≤ 1 := by
    have hsum : m + (∫ y in Set.Iic 0, g y) = 1 := by
      aesop
    linarith
  have hmass : (∫ y in Set.Ioi 0,
      conditionedPositiveTransitionDensity b t x (y + d)) = m := by
    rfl
  have hnonempty  :=
    @probability_cdf_superlevel_nonempty μsmall hμsmall u hu1
  have hcdfOrder : ∀ z, ProbabilityTheory.cdf μsmall z ≤ ProbabilityTheory.cdf μshift z := by
    intro z
    rw [conditionedPositiveTransitionMeasure_cdf_eq_integral hzeroDrift ht hx,
      conditionedPositiveTransitionShiftedMeasure_cdf_eq_shifted_integral ht hx hb.le]
    let f  :=  conditionedPositiveTransitionDensity 0 t x 
    let g : ℝ → ℝ := fun y => conditionedPositiveTransitionDensity b t x (y + d)
    let r : ℝ → ℝ := fun y => g y / f y
    have hfpos : ∀ y, 0 < y → 0 < f y := by
      intro y hy
      change 0 < conditionedPositiveTransitionDensity 0 t x y
      rw [conditionedPositiveTransitionDensity_zero_eq_sinh_gaussian_factor ht hx hy]
      positivity
    have hfactor : ∀ y, 0 < y → g y = r y * f y := by
      intro y hy
      dsimp [r]
      field_simp [ne_of_gt (hfpos y hy)]
    exact integral_Iic_ge_of_shiftedAntitoneDensityRatio z (by exact hf) (by exact hg) (by exact hng) (by
        intro y hy
        simp [conditionedPositiveTransitionDensity, hy]) (by exact hunitf) (by exact hunitg) hmpos hmass_le (by exact hmass) (by exact hfactor) (fun y hy => div_pos ((show ∀ y, 0 < y → 0 < g y by
    intro y hy
    change 0 < conditionedPositiveTransitionDensity b t x (y + d)
    rw [conditionedPositiveTransitionDensity_eq_sinh_gaussian_factor hb ht hx
      (by positivity)]
    positivity) y hy) (hfpos y hy) ) (by exact (by
                               have hR := conditionedPositiveTransitionDensity_shifted_zero_ratio_antitoneOn
                                 hb ht hx hd hdt
                               assumption))
  have hquantShift : cdfGeneralizedQuantile (ProbabilityTheory.cdf μshift) u =
      cdfGeneralizedQuantile (ProbabilityTheory.cdf μlarge) u - d := by
    let S  := {z | u ≤ ProbabilityTheory.cdf μlarge z}
    have hSnonempty : S.Nonempty := @probability_cdf_superlevel_nonempty μlarge hμlarge u hu1
    have hSbdd : BddBelow S := @probability_cdf_superlevel_bddBelow_of_zero μlarge hμlarge u hu
      (fun z hz => by
        rw [conditionedPositiveTransitionMeasure_cdf_eq_integral hb.le ht hx, setIntegral_congr_fun measurableSet_Iic
          fun y hy => conditionedPositiveTransitionDensity_eq_zero_of_nonpos hb.le ht hx
           (hy.trans hz)]
        simp)
    have hshiftcdf (z : ℝ) : ProbabilityTheory.cdf μshift z =
        ProbabilityTheory.cdf μlarge (z + d) := by
      rw [conditionedPositiveTransitionShiftedMeasure_cdf_eq_shifted_integral ht hx hb.le,
        conditionedPositiveTransitionMeasure_cdf_eq_integral hb.le ht hx,
        integral_Iic_add_shift (d := d) (z := z)]
    have hset : {z | u ≤ ProbabilityTheory.cdf μshift z} =
        (fun z : ℝ => z - d) '' S := by
      ext z
      constructor
      · intro hz
        refine ⟨z + d, ?_, ?_⟩
        · change u ≤ ProbabilityTheory.cdf μshift z at hz
          rw [hshiftcdf] at hz
          simpa [S] using hz
        · ring
      · rintro ⟨y, hy, rfl⟩
        change u ≤ ProbabilityTheory.cdf μshift (y - d)
        rw [hshiftcdf]
        simpa [S] using hy
    have himage : (fun z : ℝ => z - d) '' S =
        (OrderIso.addRight (-d)) '' S := by
      ext z
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y, hy, by rw [OrderIso.addRight_apply]; ring⟩
      · rintro ⟨y, hy, hz⟩
        refine ⟨y, hy, ?_⟩
        rw [OrderIso.addRight_apply] at hz
        exact hz
    have hmap := (OrderIso.addRight (-d)).map_csInf' hSnonempty hSbdd
    have hmap' : sInf ((fun z : ℝ => z - d) '' S) = sInf S - d := by
      rw [himage, ← hmap, OrderIso.addRight_apply]
      ring
    unfold cdfGeneralizedQuantile
    grind
  have hzeroShift (z : ℝ) (hz : z ≤ -d) : ProbabilityTheory.cdf μshift z = 0 := by
    rw [conditionedPositiveTransitionShiftedMeasure_cdf_eq_shifted_integral ht hx hb.le]
    have hzero : ∀ y, y ∈ Set.Iic z →
        conditionedPositiveTransitionDensity b t x (y + d) = 0 := by
      intro y hy
      exact conditionedPositiveTransitionDensity_eq_zero_of_nonpos hb.le ht hx
        (by change y ≤ z at hy; linarith [hy, hz])
    rw [setIntegral_congr_fun measurableSet_Iic hzero]
    simp
  have hshiftBdd : BddBelow {z | u ≤ ProbabilityTheory.cdf μshift z} := by
    refine ⟨-d, ?_⟩
    intro z hz
    change u ≤ ProbabilityTheory.cdf μshift z at hz
    by_contra hnot
    have hbelow : z ≤ -d := le_of_lt (lt_of_not_ge hnot)
    rw [hzeroShift z hbelow] at hz
    linarith
  have hqorder := cdfGeneralizedQuantile_antitone hcdfOrder hnonempty hshiftBdd
  linarith

end DOZZ.Proofs
