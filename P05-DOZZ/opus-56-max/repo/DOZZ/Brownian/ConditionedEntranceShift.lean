module

public import DOZZ.Brownian.ConditionedEntranceProbability
public import DOZZ.Brownian.ReflectionExponentBounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import DOZZ.Brownian.ConditionedFDDMeasure
public import DOZZ.Brownian.ConditionedFDDUniqueness
public import DOZZ.Brownian.ConditionedKernelProbability
public import DOZZ.Statements.GMC.GmcRootedMeasure

@[expose] public noncomputable section

open MeasureTheory Filter ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace DOZZ.Proofs

/-- The non-Gaussian factor in the entrance density, including its zero-drift limit. -/
def conditionedEntranceShape (ν y : ℝ) : ℝ :=
  if ν = 0 then y ^ 2 else y * Real.sinh (ν * y) / ν

/-- The logarithmic derivative of the entrance shape in its positive state variable. -/
def conditionedEntranceScore (ν y : ℝ) : ℝ :=
  if ν = 0 then 2 / y else 1 / y + conditionedKernelScore ν y

variable {a ν b t y d u : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hν : 0 ≤ ν) (ht : 0 < t) (hd : 0 ≤ d)
  (hy : 0 < y)

include hν hy

theorem conditionedEntranceShape_pos :
    0 < conditionedEntranceShape ν y := by
  by_cases hν0 : ν = 0
  · grind [conditionedEntranceShape, sq_pos_of_pos]
  · simp only [conditionedEntranceShape, hν0, ite_false]
    positivity

theorem hasDerivAt_conditionedEntranceShape :
    HasDerivAt (conditionedEntranceShape ν)
      (conditionedEntranceShape ν y * conditionedEntranceScore ν y) y := by
  by_cases hν0 : ν = 0
  · subst ν
    rw [show conditionedEntranceShape _ = fun z  => z ^ 2 by
        funext z
        simp [conditionedEntranceShape], show conditionedEntranceScore .. = 2 / y by simp [conditionedEntranceScore]]
    convert  (hasDerivAt_id y).pow 2  using 1
    · rfl
    grind
  · have hquot := ((hasDerivAt_id y).mul ((Real.hasDerivAt_sinh (ν * y)).comp y ((hasDerivAt_id y).const_mul ν))).div_const ν
    have halg : (Real.sinh (ν * y) + y * (Real.cosh (ν * y) * ν)) / ν =
         y * Real.sinh (ν * y) / ν  *
          (1 / y + conditionedKernelScore ν y) := by
      dsimp [conditionedKernelScore]
      field_simp
    have hshape : conditionedEntranceShape ν =
         fun z  => z * Real.sinh (ν * z) / ν  := by
      grind [conditionedEntranceShape]
    simp_all [conditionedEntranceScore]

omit hν hy

/-- The shifted entrance-density likelihood ratio. -/
def conditionedEntranceShiftedDensityRatio
    (a b t d y : ℝ) : ℝ :=
  Real.exp (-(d / t) * y - d ^ 2 / (2 * t)) *
    (conditionedEntranceShape b (y + d) / conditionedEntranceShape a y)

include ht

include hy ha hd in
theorem conditionedEntranceShiftedDensityRatio_hasDerivAt (hb : a ≤ b) :
    HasDerivAt (conditionedEntranceShiftedDensityRatio a b t d)
      (conditionedEntranceShiftedDensityRatio a b t d y *
        (-(d / t) + conditionedEntranceScore b (y + d) -
          conditionedEntranceScore a y)) y := by
  have hyD : 0 < y + d := by linarith
  convert (((Real.hasDerivAt_exp _).comp y (by convert ((hasDerivAt_id y).const_mul (-(d / t))).sub_const (d ^ 2 / (2 * t)) using 1 <;> simp)).mul ((show HasDerivAt (fun z  => conditionedEntranceShape b (z + d))
 (conditionedEntranceShape b (y + d) * conditionedEntranceScore b (y + d)) y by
 convert (hasDerivAt_conditionedEntranceShape (by linarith) hyD).comp y ((hasDerivAt_id y).add_const d) using 1
 · rfl
 simp).div (hasDerivAt_conditionedEntranceShape ha hy) (conditionedEntranceShape_pos ha hy).ne')) using 1
  · rfl
  · dsimp [conditionedEntranceShiftedDensityRatio]
    grind

include ha hd hab in
/-- The shifted entrance likelihood ratio is antitone for the exact shift
`d = (b-a)t`, including the Maxwell endpoint `a=0`. -/
theorem conditionedEntranceShiftedDensityRatio_antitoneOn (hshift : d / t = b - a) :
    AntitoneOn (conditionedEntranceShiftedDensityRatio a b t d) (Set.Ioi 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ioi 0) (by
      change ContinuousOn (fun y : ℝ => Real.exp (_ - _ / (2 * t)) *
        _) (Set.Ioi 0)
      have hratio : ContinuousOn
          (fun y  => conditionedEntranceShape b (y + d) / conditionedEntranceShape a y)
          (Set.Ioi 0) := by
        apply ((show Continuous (conditionedEntranceShape b) by
            unfold conditionedEntranceShape
            split_ifs <;> fun_prop).comp (continuous_id.add continuous_const)).continuousOn.div (show Continuous _ by
            unfold conditionedEntranceShape
            split_ifs <;> fun_prop).continuousOn
        grind [conditionedEntranceShape_pos]
      fun_prop)
  · intro y hy
    exact (conditionedEntranceShiftedDensityRatio_hasDerivAt ha ht hd (by simpa using hy) hab).differentiableAt.differentiableWithinAt
  · intro y hy
    have hypos : 0 < y := by simpa using hy
    rw [(conditionedEntranceShiftedDensityRatio_hasDerivAt ha ht hd hypos hab).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by positivity) (le_of_lt (div_pos
                                      (conditionedEntranceShape_pos (by linarith) (by positivity))
                                      (conditionedEntranceShape_pos ha hypos)))) (by
        rw [hshift]
        exact sub_nonpos.mpr (by
          have h : conditionedEntranceScore b (y + d) - conditionedEntranceScore a y ≤ b - a := by
              have hyz : y ≤ (y + d) := (by linarith)
              have hstate  :=
                (show AntitoneOn (conditionedEntranceScore b) _ by
                  intro y hy z hz hyz
                  by_cases hν0 : b = 0
                  · rw [show conditionedEntranceScore b = fun x  => 2 / x by
                        grind [conditionedEntranceScore]]
                    bound
                  · simp only [conditionedEntranceScore, hν0, ite_false]
                    apply add_le_add
                    · gcongr
                    · exact  (conditionedKernelScore_strictAntiOn_state (lt_of_le_of_ne (by linarith) (Ne.symm hν0))).antitoneOn
                        (by assumption) (by assumption) hyz)
                  (Set.mem_Ioi.mpr hypos) (Set.mem_Ioi.mpr (by positivity)) hyz
              have hparam : conditionedEntranceScore b y - conditionedEntranceScore a y ≤ b - a := by
                  by_cases ha0 : a = 0
                  · subst a
                    by_cases hb0 : b = 0
                    · grind
                    · simp only [conditionedEntranceScore, hb0, ite_false, ite_eq_left]
                      have hs := conditionedKernelScore_zero_increment_bounds (lt_of_le_of_ne (ha.trans hab) (Ne.symm hb0)) hypos
                      grind
                  · have hapos  := lt_of_le_of_ne ha (Ne.symm ha0)
                    by_cases hb0 : b = 0
                    · linarith
                    · simp only [conditionedEntranceScore, ha0, hb0, ite_false]
                      have hs := conditionedKernelScore_increment_bounds hapos hypos hab
                      linarith
              linarith
          linarith))

include hν hy

theorem conditionedPositiveEntranceDensity_eq_shape :
    conditionedPositiveEntranceDensity ν t y =
      Real.sqrt (2 / Real.pi) * t ^ (-(3 / 2 : ℝ)) *
        conditionedEntranceShape ν y *
          Real.exp (- y ^ 2  / (2 * t) - ν ^ 2 * t / 2) := by
  grind [conditionedPositiveEntranceDensity, conditionedEntranceShape, Real.rpow_neg]

omit hy

theorem conditionedPositiveEntranceDensity_nonneg_ConditionedEntranceShift :
    0 ≤ conditionedPositiveEntranceDensity ν t y := DOZZ.Proofs.conditionedPositiveEntranceDensity_nonneg hν t ht y

omit hν ht in
/-- The entrance law with its endpoint shifted left by `d`. -/
def conditionedPositiveEntranceShiftedMeasure (ν t d : ℝ) : Measure ℝ :=
  (volume : Measure ℝ).withDensity
    (fun y => ENNReal.ofReal (conditionedPositiveEntranceDensity ν t (y + d)))

theorem integrable_conditionedPositiveEntranceDensity_shifted :
    Integrable (fun y  => conditionedPositiveEntranceDensity ν t (y + d))
      volume := by
  have hbase : Integrable (conditionedPositiveEntranceDensity ν t)
      (volume.map fun y => y + d) := by
    rw [volume_map_add_right ]
    exact integrable_conditionedPositiveEntranceDensity hν ht
  exact (Homeomorph.addRight d).isClosedEmbedding.measurableEmbedding.integrable_map_iff.mp hbase

theorem conditionedPositiveEntranceDensity_shifted_integral_eq_one :
    ∫ y , conditionedPositiveEntranceDensity ν t (y + d) = 1 := by
  have hmap  := volume_map_add_right (a := d)
  exact Eq.trans (by
          symm
          exact (Homeomorph.addRight d).isClosedEmbedding.measurableEmbedding.integral_map _) (Eq.trans (by simp_all) (conditionedPositiveEntranceDensity_integral_eq_one hν ht))

theorem conditionedPositiveEntranceShiftedMeasure_cdf_eq_integral {z : ℝ} :
    ProbabilityTheory.cdf (conditionedPositiveEntranceShiftedMeasure ν t d) z =
      ∫ y in Set.Iic z, conditionedPositiveEntranceDensity ν t (y + d) := by
  rw [@ProbabilityTheory.cdf_eq_real
    (conditionedPositiveEntranceShiftedMeasure ν t d) (by
      rw [isProbabilityMeasure_iff, conditionedPositiveEntranceShiftedMeasure,
        withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, ← ofReal_integral_eq_lintegral_ofReal (integrable_conditionedPositiveEntranceDensity_shifted  hν ht) (ae_of_all _ fun y => conditionedPositiveEntranceDensity_nonneg_ConditionedEntranceShift  hν ht),
        conditionedPositiveEntranceDensity_shifted_integral_eq_one hν ht]
      norm_num) z, measureReal_def, conditionedPositiveEntranceShiftedMeasure,
    withDensity_apply _ measurableSet_Iic, ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y => conditionedPositiveEntranceDensity_nonneg_ConditionedEntranceShift  hν ht) (integrable_conditionedPositiveEntranceDensity_shifted  hν ht).integrableOn.aestronglyMeasurable]

omit hν ht

theorem entranceShift_cdf_superlevel_nonempty {μ : Measure ℝ} (hμ : IsProbabilityMeasure μ) (hu : u < 1) :
    {x | u ≤ ProbabilityTheory.cdf μ x}.Nonempty := by
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.1 ((ProbabilityTheory.tendsto_cdf_atTop μ).eventually (Ioi_mem_nhds hu))
  refine ⟨max a 0, ?_⟩
  grind

include ha ht hab

/-- The upper common-uniform drift bound for the conditioned entrance law. -/
theorem conditionedPositiveEntranceQuantile_drift_add (hu : 0 < u) (hu1 : u < 1) :
    cdfGeneralizedQuantile
        (ProbabilityTheory.cdf (conditionedPositiveEntranceMeasure b t)) u ≤
      cdfGeneralizedQuantile
        (ProbabilityTheory.cdf (conditionedPositiveEntranceMeasure a t)) u + (b - a) * t := by
  have hb  := ha.trans hab
  let d := (b - a) * t
  let μlarge := conditionedPositiveEntranceMeasure b t
  let μshift := conditionedPositiveEntranceShiftedMeasure b t d
  have hμlarge  :=
    isProbabilityMeasure_conditionedPositiveEntranceMeasure hb ht
  have hquantShift : cdfGeneralizedQuantile (ProbabilityTheory.cdf μshift) u =
      cdfGeneralizedQuantile (ProbabilityTheory.cdf μlarge) u - d := by
    let S  := {z | u ≤ ProbabilityTheory.cdf μlarge z}
    have hzeroLarge z (hz : z ≤ 0) : ProbabilityTheory.cdf μlarge z = 0 := by
      rw [conditionedPositiveEntranceMeasure_cdf_eq_integral hb ht, setIntegral_congr_fun measurableSet_Iic
        fun y hy => conditionedPositiveEntranceDensity_eq_zero_of_nonpos hb ht
         (hy.trans hz)]
      simp
    have hshiftcdf z : ProbabilityTheory.cdf μshift z =
        ProbabilityTheory.cdf μlarge (z + d) := by
      rw [conditionedPositiveEntranceShiftedMeasure_cdf_eq_integral hb ht,
        conditionedPositiveEntranceMeasure_cdf_eq_integral hb ht,
        show  ∫ y in Set.Iic z, (conditionedPositiveEntranceDensity b t) (y + d) ∂(volume : Measure ℝ)  = ∫ y in Set.Iic (z + d), (conditionedPositiveEntranceDensity b t) y ∂(volume : Measure ℝ) by
          have he : MeasurableEmbedding  fun x : ℝ => x + d  :=
            (Homeomorph.addRight d).isClosedEmbedding.measurableEmbedding
          have h := he.setIntegral_map (μ := (volume : Measure ℝ)) (conditionedPositiveEntranceDensity b t) (Set.Iic (z + d))
          rw [volume_map_add_right (a := d)] at h
          simp_all]
    have hset : {z | u ≤ ProbabilityTheory.cdf μshift z} =
        (fun z : ℝ => z - d) '' S := by
      ext z
      constructor
      · intro hz
        refine ⟨z + d, ?_, ?_⟩
        · grind
        simp
      · rintro ⟨y, hy, rfl⟩
        grind
    have hmap' : sInf ((fun z : ℝ => z - d) '' S) = sInf S - d := by
      rw [show (fun z : ℝ => z - d) '' S =  OrderIso.addRight (-d)  '' S by rfl, ← (OrderIso.addRight (-d)).map_csInf' (entranceShift_cdf_superlevel_nonempty hμlarge hu1) (by
          refine ⟨0, ?_⟩
          intro x hx
          grind), OrderIso.addRight_apply]
      ring
    unfold cdfGeneralizedQuantile
    grind
  have hzeroShift z (hz : z ≤ -d) : ProbabilityTheory.cdf μshift z = 0 := by
    rw [conditionedPositiveEntranceShiftedMeasure_cdf_eq_integral hb ht, setIntegral_congr_fun measurableSet_Iic (by
        intro y hy
        exact conditionedPositiveEntranceDensity_eq_zero_of_nonpos hb ht (by
          grind))]
    simp
  have hshiftBdd : BddBelow {z | u ≤ ProbabilityTheory.cdf μshift z} := by
    refine ⟨-d, ?_⟩
    intro z hz
    grind
  have hqorder := cdfGeneralizedQuantile_antitone (by
      intro z
      rw [conditionedPositiveEntranceMeasure_cdf_eq_integral ha ht,
        conditionedPositiveEntranceShiftedMeasure_cdf_eq_integral hb ht]
      have hd : 0 ≤ d :=  mul_nonneg (sub_nonneg.mpr hab) ht.le 
      have hshift : d / t = b - a :=  by grind 
      have hb : 0 ≤ b := ha.trans hab
      let f  := conditionedPositiveEntranceDensity a t
      let g : ℝ → ℝ := fun y => conditionedPositiveEntranceDensity b t (y + d)
      let C  := Real.exp ((a ^ 2 - b ^ 2) * t / 2)
      have hg : Integrable g (volume : Measure ℝ) :=
        integrable_conditionedPositiveEntranceDensity_shifted (d := d) hb ht
      have hng : ∀ y, 0 ≤ g y := fun y =>
        conditionedPositiveEntranceDensity_nonneg_ConditionedEntranceShift (y := y + d) hb ht
      have hzero : ∀ y, y ≤ 0 → f y = 0 := by
        grind [conditionedPositiveEntranceDensity_eq_zero_of_nonpos]
      have hunitf : ∫ y, f y = 1 := conditionedPositiveEntranceDensity_integral_eq_one ha ht
      have hunitg : ∫ y, g y = 1 :=
        conditionedPositiveEntranceDensity_shifted_integral_eq_one hb ht
      have hmassLe :  ∫ y in Set.Ioi 0, g y  ≤ 1 := by
        have hcomp : 0 ≤ ∫ y in Set.Iic 0, g y :=
          setIntegral_nonneg measurableSet_Iic fun y _ => hng y
        grind [integral_add_compl, measurableSet_Ioi, Set.compl_Ioi]
      exact integral_Iic_ge_of_shiftedAntitoneDensityRatio z (integrable_conditionedPositiveEntranceDensity ha ht) hg hng hzero hunitf hunitg (by
          have hpos : ∀ y, 0 < y → 0 < g y := by
            intro y hy
            dsimp [g]
            have hy : 0 <  y + d  :=  by linarith 
            rw [conditionedPositiveEntranceDensity_eq_shape hb ht hy]
            exact mul_pos (mul_pos (by positivity)
              (conditionedEntranceShape_pos hb hy)) (Real.exp_pos _)
          have hsubset : Set.Ioi (0 : ℝ) ⊆ Function.support g ∩ Set.Ioi 0 := by
            intro y hy
            refine ⟨?_, hy⟩
            simp
            grind
          exact (setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ hng) hg.integrableOn).2 (lt_of_lt_of_le (by simp) (measure_mono hsubset))) hmassLe (by rfl) (by
          intro y hy
          show conditionedPositiveEntranceDensity b t (y + d) = Real.exp ((a ^ 2 - b ^ 2) * t / 2) * conditionedEntranceShiftedDensityRatio a b t d y * conditionedPositiveEntranceDensity a t y
          rw [conditionedPositiveEntranceDensity_eq_shape (ha.trans hab) ht (by linarith),
            conditionedPositiveEntranceDensity_eq_shape ha ht hy]
          dsimp [conditionedEntranceShiftedDensityRatio]
          have hshapeA  :=
            (conditionedEntranceShape_pos ha hy).ne'
          have hdrel : d = (b - a) * t := by
            grind
          let A := (a ^ 2 - b ^ 2) * t / 2
          let B := -(d / t) * y - d ^ 2 / (2 * t)
          let C := -y ^ 2 / (2 * t) - a ^ 2 * t / 2
          have hExpFactor : Real.exp A * Real.exp B * Real.exp C =
              Real.exp (- (y + d) ^ 2  / (2 * t) - b ^ 2 * t / 2) := by
            calc
              Real.exp A * Real.exp B * Real.exp C = Real.exp (A + B) * Real.exp C := by
                rw [← Real.exp_add]
              _ = Real.exp (A + B + C) := by rw [← Real.exp_add]
              _ = Real.exp (- (y + d) ^ 2  / (2 * t) - b ^ 2 * t / 2) := by
                grind
          grind) (by
          intro y hy
          exact mul_pos (Real.exp_pos _) (mul_pos (Real.exp_pos _)
            (div_pos (conditionedEntranceShape_pos hb (by positivity))
              (conditionedEntranceShape_pos ha hy)))) (by
          intro y hy z hz hyz
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply conditionedEntranceShiftedDensityRatio_antitoneOn <;> assumption)) (entranceShift_cdf_superlevel_nonempty (isProbabilityMeasure_conditionedPositiveEntranceMeasure ha ht) hu1) hshiftBdd
  linarith

end DOZZ.Proofs
