module

public import DOZZ.Brownian.ConditionedKernelShiftedStart
import DOZZ.Brownian.ReflectionExponentBounds
public import DOZZ.Brownian.ConditionedFDDUniqueness
import DOZZ.Brownian.ConditionedKernelProbability
import DOZZ.Brownian.ConditionedKernelShiftedRatio
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import DOZZ.Statements.GMC.GmcRootedMeasure

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace DOZZ.Proofs

/-- The generalized-inverse quantile of the positive conditioned transition kernel. -/
def conditionedTransitionQuantile (ν t x u : ℝ) : ℝ :=
  cdfGeneralizedQuantile
    (ProbabilityTheory.cdf (conditionedPositiveTransitionMeasure ν t x)) u

/-- Increasing the start by `d` raises the common-uniform transition quantile by at most `d`,
including the BES(3) zero-drift endpoint. -/
theorem conditionedTransitionQuantile_start_add
    {ν t x x' u : ℝ} (hν : 0 ≤ ν) (ht : 0 < t) (hx' : 0 < x')
    (hxx' : x' ≤ x) (hu : 0 < u) (hu1 : u < 1) :
    conditionedTransitionQuantile ν t x u ≤
      conditionedTransitionQuantile ν t x' u + (x - x') := by
  by_cases hνzero : ν = 0
  · subst ν
    simpa [conditionedTransitionQuantile] using
       by
        have hν : 0 ≤ (0 : ℝ) := le_rfl
        let d := x - x'
        have hd : 0 ≤ d := sub_nonneg.mpr hxx'
        let μsmall := conditionedPositiveTransitionMeasure 0 t x'
        let μlarge := conditionedPositiveTransitionMeasure 0 t x
        let μshift := conditionedPositiveTransitionShiftedMeasure 0 t x d
        have hμsmall : IsProbabilityMeasure μsmall :=
          isProbabilityMeasure_conditionedPositiveTransitionMeasure hν ht hx'
        have hμlarge : IsProbabilityMeasure μlarge :=
          isProbabilityMeasure_conditionedPositiveTransitionMeasure hν ht (by linarith)
        have hnonempty  :=
          @probability_cdf_superlevel_nonempty μsmall hμsmall u hu1
        have hcdfOrder : ∀ z, ProbabilityTheory.cdf μsmall z ≤ ProbabilityTheory.cdf μshift z := by
          intro z
          rw [conditionedPositiveTransitionMeasure_cdf_eq_integral hν ht hx',
            conditionedPositiveTransitionShiftedMeasure_cdf_eq_shifted_integral ht (by linarith) hν]
          have hshift : d = x - x' :=  by rfl 
          have hx  := lt_of_lt_of_le hx' hxx'
          let g : ℝ → ℝ := fun y => conditionedPositiveTransitionDensity 0 t x (y + d)
          have he  :=
            (Homeomorph.addRight d).isClosedEmbedding.measurableEmbedding
          have hmap  :=
            volume_map_add_right (a := d)
          have hfx : Integrable (conditionedPositiveTransitionDensity 0 t x)
              volume := integrable_conditionedPositiveTransitionDensity (by norm_num) ht hx
          have hg : Integrable g volume := by
            have hbase : Integrable (conditionedPositiveTransitionDensity 0 t x)
                (volume.map fun y  => y + d) := by
              measurability
            exact he.integrable_map_iff.mp hbase
          have hunitg : ∫ y, g y = 1 := by
            calc
              ∫ y, g y = ∫ y, conditionedPositiveTransitionDensity 0 t x y
                  ∂ volume.map (Homeomorph.addRight d).toMeasurableEquiv  := by
                    symm
                    apply he.integral_map <;> assumption
              _ = 1 := Eq.trans (by aesop) (conditionedPositiveTransitionDensity_integral_eq_one (by norm_num) ht hx)
          have hng : ∀ y, 0 ≤ g y := by
            grind [conditionedPositiveTransitionDensity_nonneg]
          let m  := ∫ y in Set.Ioi 0, g y ∂(volume : Measure ℝ)
          have hmpos : 0 < m := by
            rw [show m = ∫ y in Set.Ioi 0, g y ∂(volume : Measure ℝ) by rfl,
              setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ hng) hg.integrableOn]
            calc
              0 < (volume : Measure ℝ) (Set.Ioc 1 2) := by simp
              _ ≤ (volume : Measure ℝ) (Function.support g ∩ Set.Ioi 0) := measure_mono (by
                grind [Function.mem_support, conditionedPositiveTransitionDensity_pos])
          have hcoef : 0 < conditionedKernelZeroShiftCoefficient t x x' d := mul_pos (Real.exp_pos _) (by positivity)
          have hcomp := integral_Iic_ge_of_shiftedAntitoneDensityRatio z (integrable_conditionedPositiveTransitionDensity (by norm_num) ht hx') hg hng (by
              grind [conditionedPositiveTransitionDensity_eq_zero_of_nonpos]) (conditionedPositiveTransitionDensity_integral_eq_one (by norm_num) ht hx') hunitg hmpos (by
              have hsplit := integral_add_compl (μ := (volume : Measure ℝ))
                (f := g) (s := Set.Ioi 0) measurableSet_Ioi hg
              have hnonneg : 0 ≤ ∫ y in Set.Iic 0, g y ∂(volume : Measure ℝ) :=
                setIntegral_nonneg measurableSet_Iic fun y _ => hng y
              grind [Set.compl_Ioi]) rfl  fun y hy =>  show conditionedPositiveTransitionDensity 0 t x (y + d) = conditionedKernelZeroShiftCoefficient t x x' d * conditionedKernelZeroShiftedStartDensityRatio (x / t) (x' / t) t d y * conditionedPositiveTransitionDensity 0 t x' y by
              have hx  := lt_of_lt_of_le hx' hxx'
              have hyD : 0 < y + d := by linarith
              have hroot : Real.sqrt (2 * Real.pi * t) ≠ 0 := by positivity
              have hExpY : Real.exp (-(y + d) ^ 2 / (2 * t)) =
                  Real.exp (-(d / t) * y - d ^ 2 / (2 * t)) *
                    Real.exp (-y ^ 2 / (2 * t)) := by
                rw [← Real.exp_add]
                ring_nf
              have hExpX : Real.exp (-(x ^ 2 - x' ^ 2) / (2 * t)) *
                  Real.exp (-x' ^ 2 / (2 * t)) = Real.exp (-x ^ 2 / (2 * t)) := by
                rw [← Real.exp_add]
                ring_nf
              rw [conditionedPositiveTransitionDensity_zero_eq_sinh_gaussian_factor
                  ht hx hyD,
                conditionedPositiveTransitionDensity_zero_eq_sinh_gaussian_factor ht hx' hy]
              dsimp [conditionedKernelZeroShiftCoefficient,
                conditionedKernelZeroShiftedStartDensityRatio]
              have hyne  := ne_of_gt hy
              have hyDne  := ne_of_gt hyD
              have hs1  :=
                (Real.sinh_pos_iff.mpr (by positivity)).ne'
              have hs2 : Real.sinh (x' / t * y) ≠ 0 :=
                (Real.sinh_pos_iff.mpr (by positivity)).ne'
              grind   (by
              intro y hy
              apply mul_pos hcoef
              dsimp [conditionedKernelZeroShiftedStartDensityRatio]
              positivity) (by
              intro y₁ hy₁ y₂ hy₂ hy₁₂
              apply mul_le_mul_of_nonneg_left _ (le_of_lt hcoef)
              exact conditionedKernelZeroShiftedStartDensityRatio_antitoneOn
                (by positivity) (div_le_div_of_nonneg_right hxx' ht.le) ht hd
                (by ring) hy₁ hy₂ hy₁₂)
          assumption
        have hquantShift : cdfGeneralizedQuantile (ProbabilityTheory.cdf μshift) u =
            cdfGeneralizedQuantile (ProbabilityTheory.cdf μlarge) u - d := by
          let S  := {z | u ≤ ProbabilityTheory.cdf μlarge z}
          have hSnonempty : S.Nonempty := @probability_cdf_superlevel_nonempty μlarge hμlarge u hu1
          have hSbdd : BddBelow S := @probability_cdf_superlevel_bddBelow_of_zero μlarge hμlarge u hu
            fun z hz => by
             rw [conditionedPositiveTransitionMeasure_cdf_eq_integral hν ht
               (by linarith), setIntegral_congr_fun measurableSet_Iic
               fun y hy => conditionedPositiveTransitionDensity_eq_zero_of_nonpos hν ht
                (by linarith) (hy.trans hz)]
             simp
          have hshiftcdf (z : ℝ) : ProbabilityTheory.cdf μshift z =
              ProbabilityTheory.cdf μlarge (z + d) := by
            grind [conditionedPositiveTransitionShiftedMeasure_cdf_eq_shifted_integral, conditionedPositiveTransitionMeasure_cdf_eq_integral, integral_Iic_add_shift]
          have hset : {z | u ≤ ProbabilityTheory.cdf μshift z} =
              (fun z : ℝ => z - d) '' S := by
            aesop
          have himage : (fun z : ℝ => z - d) '' S =
               OrderIso.addRight (-d)  '' S := by
            rfl
          have hmap := (OrderIso.addRight (-d)).map_csInf' hSnonempty hSbdd
          have hmap' : sInf ((fun z : ℝ => z - d) '' S) = sInf S - d := by
            grind [OrderIso.addRight_apply]
          unfold cdfGeneralizedQuantile
          grind
        have hzeroShift (z : ℝ) (hz : z ≤ -d) : ProbabilityTheory.cdf μshift z = 0 := by
          rw [conditionedPositiveTransitionShiftedMeasure_cdf_eq_shifted_integral ht (by linarith) hν]
          have hzero : ∀ y, y ∈ Set.Iic z →
              conditionedPositiveTransitionDensity 0 t x (y + d) = 0 := by
            grind [conditionedPositiveTransitionDensity_eq_zero_of_nonpos]
          simp [setIntegral_congr_fun measurableSet_Iic hzero]
        have hshiftBdd : BddBelow {z | u ≤ ProbabilityTheory.cdf μshift z} := by
          refine ⟨-d, ?_⟩
          intro z hz
          grind
        have hqorder := cdfGeneralizedQuantile_antitone hcdfOrder hnonempty hshiftBdd
        linarith 
  · have hνpos : 0 < ν := lt_of_le_of_ne hν (Ne.symm hνzero)
    simpa [conditionedTransitionQuantile] using
       by
        let d := x - x'
        let μlarge := conditionedPositiveTransitionMeasure ν t x
        let μshift := conditionedPositiveTransitionShiftedMeasure ν t x d
        have hμlarge  :=
          isProbabilityMeasure_conditionedPositiveTransitionMeasure hνpos.le ht (lt_of_lt_of_le hx' hxx')
        have hquantShift : cdfGeneralizedQuantile (ProbabilityTheory.cdf μshift) u =
            cdfGeneralizedQuantile (ProbabilityTheory.cdf μlarge) u - d := by
          let S  := {z | u ≤ ProbabilityTheory.cdf μlarge z}
          have hshiftcdf (z : ℝ) : ProbabilityTheory.cdf μshift z =
              ProbabilityTheory.cdf μlarge (z + d) := by
            grind [conditionedPositiveTransitionShiftedMeasure_cdf_eq_shifted_integral, conditionedPositiveTransitionMeasure_cdf_eq_integral, integral_Iic_add_shift]
          have hset : {z | u ≤ ProbabilityTheory.cdf μshift z} =
              (fun z : ℝ => z - d) '' S := by
            aesop
          have hmap' : sInf ((fun z : ℝ => z - d) '' S) = sInf S - d := by
            rw [show (fun z : ℝ => z - d) '' S =
               OrderIso.addRight (-d)  '' S by rfl, ← (OrderIso.addRight (-d)).map_csInf' (@probability_cdf_superlevel_nonempty μlarge hμlarge u hu1) (@probability_cdf_superlevel_bddBelow_of_zero μlarge hμlarge u hu
                                                                              fun z hz => by
                                                                               rw [conditionedPositiveTransitionMeasure_cdf_eq_integral hνpos.le ht
                                                                                 (lt_of_lt_of_le hx' hxx'), setIntegral_congr_fun measurableSet_Iic
                                                                                 fun y hy => conditionedPositiveTransitionDensity_eq_zero_of_nonpos hνpos.le ht
                                                                                  (lt_of_lt_of_le hx' hxx') (hy.trans hz)]
                                                                               simp), OrderIso.addRight_apply]
            ring
          unfold cdfGeneralizedQuantile
          grind
        have hzeroShift (z : ℝ) (hz : z ≤ -d) : ProbabilityTheory.cdf μshift z = 0 := by
          rw [conditionedPositiveTransitionShiftedMeasure_cdf_eq_shifted_integral ht (by linarith) hνpos.le, setIntegral_congr_fun measurableSet_Iic (by
              intro y hy
              exact conditionedPositiveTransitionDensity_eq_zero_of_nonpos
                    hνpos.le ht
                (by linarith) (by
                  grind))]
          simp
        have hshiftBdd : BddBelow {z | u ≤ ProbabilityTheory.cdf μshift z} := by
          refine ⟨-d, ?_⟩
          intro z hz
          grind
        have hqorder := cdfGeneralizedQuantile_antitone (by
            intro z
            rw [conditionedPositiveTransitionMeasure_cdf_eq_integral hνpos.le ht hx',
              conditionedPositiveTransitionShiftedMeasure_cdf_eq_shifted_integral ht (by linarith) hνpos.le]
            have hd : 0 ≤  x - x'  :=  sub_nonneg.mpr hxx' 
            have hshift :  x - x'  = x - x' :=  by rfl 
            have hx  := lt_of_lt_of_le hx' hxx'
            let g : ℝ → ℝ := fun y => conditionedPositiveTransitionDensity ν t x (y + (x - x'))
            have hfx  := integrable_conditionedPositiveTransitionDensity hνpos.le ht hx
            let e  := (Homeomorph.addRight (x - x')).toMeasurableEquiv
            have he  :=
              (Homeomorph.addRight (x - x')).isClosedEmbedding.measurableEmbedding
            have hmap  :=
              volume_map_add_right (a := x - x')
            have hg : Integrable g volume := by
              have hmapInt : Integrable (conditionedPositiveTransitionDensity ν t x)
                  (volume.map fun y  => y + (x - x')) := by
                rwa [hmap]
              exact he.integrable_map_iff.mp hmapInt
            have hunitg : ∫ y, g y = 1 := by
              calc
                ∫ y, g y = ∫ y, conditionedPositiveTransitionDensity ν t x y
                    ∂ volume.map e  := by
                      symm
                      apply he.integral_map <;> assumption
                _ = 1 := Eq.trans (by rw [show volume.map e = volume by assumption]) (conditionedPositiveTransitionDensity_integral_eq_one hνpos.le ht hx)
            have hng : ∀ y, 0 ≤ g y := by
              grind [conditionedPositiveTransitionDensity_nonneg]
            let m  := ∫ y in Set.Ioi 0, g y ∂(volume : Measure ℝ)
            have hmpos : 0 < m := by
              rw [show m = ∫ y in Set.Ioi 0, g y ∂(volume : Measure ℝ) by rfl,
                setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ hng) hg.integrableOn]
              calc
                0 < (volume : Measure ℝ) (Set.Ioc 1 2) := by
                  rw [Real.volume_Ioc]
                  simp
                _ ≤ (volume : Measure ℝ) (Function.support g ∩ Set.Ioi 0) := measure_mono (by
                  grind [Function.mem_support, conditionedPositiveTransitionDensity_pos])
            have hcoef : 0 < conditionedKernelShiftCoefficient ν t x x' (x - x') := mul_pos (Real.exp_pos _) (by positivity)
            have hcomp := integral_Iic_ge_of_shiftedAntitoneDensityRatio z (integrable_conditionedPositiveTransitionDensity hνpos.le ht hx') hg hng (by
                grind [conditionedPositiveTransitionDensity_eq_zero_of_nonpos]) (conditionedPositiveTransitionDensity_integral_eq_one hνpos.le ht hx') hunitg hmpos (by
                have hsplit := integral_add_compl (μ := (volume : Measure ℝ))
                  (f := g) (s := Set.Ioi 0) measurableSet_Ioi hg
                have hnonneg : 0 ≤ ∫ y in Set.Iic 0, g y ∂(volume : Measure ℝ) :=
                  setIntegral_nonneg measurableSet_Iic fun y _ => hng y
                grind [Set.compl_Ioi]) rfl  fun y hy =>  show conditionedPositiveTransitionDensity ν t x (y + (x - x')) = conditionedKernelShiftCoefficient ν t x x' (x - x') * conditionedKernelShiftedStartDensityRatio ν (x / t) (x' / t) t (x - x') y * conditionedPositiveTransitionDensity ν t x' y by
                have hx : 0 < x := lt_of_lt_of_le hx' hxx'
                have hyD : 0 < y + (x - x') := by linarith
                rw [conditionedPositiveTransitionDensity_eq_sinh_gaussian_factor hνpos ht hx hyD,
                  conditionedPositiveTransitionDensity_eq_sinh_gaussian_factor hνpos ht hx' hy]
                dsimp [conditionedKernelShiftCoefficient, conditionedKernelShiftedStartDensityRatio]
                rw [show Real.exp (-(y + (x - x')) ^ 2 / (2 * t)) =
                    Real.exp (-((x - x') / t) * y - (x - x') ^ 2 / (2 * t)) *
                      Real.exp (-y ^ 2 / (2 * t)) by
                    rw [← Real.exp_add]
                    ring_nf]
                field_simp
                rw [← Real.exp_add]
                ring_nf  (by
                intro y hy
                apply mul_pos hcoef
                dsimp [conditionedKernelShiftedStartDensityRatio]
                positivity) (by
                intro y₁ hy₁ y₂ hy₂ hy₁₂
                apply mul_le_mul_of_nonneg_left _ (le_of_lt hcoef)
                exact conditionedKernelShiftedStartDensityRatio_antitoneOn hνpos
                  (by positivity) (div_le_div_of_nonneg_right hxx' ht.le)
                  ht hd (by field_simp) hy₁ hy₂ hy₁₂)
            assumption) (@probability_cdf_superlevel_nonempty (conditionedPositiveTransitionMeasure ν t x') (isProbabilityMeasure_conditionedPositiveTransitionMeasure hνpos.le ht hx') u hu1) hshiftBdd
        linarith 

/-- Increasing the drift from `a` to `b` raises the common-uniform transition quantile by at most
`(b-a)t`, including `a=0`. -/
theorem conditionedTransitionQuantile_drift_add
    {a b t x u : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (ht : 0 < t) (hx : 0 < x)
    (hu : 0 < u) (hu1 : u < 1) :
    conditionedTransitionQuantile b t x u ≤
      conditionedTransitionQuantile a t x u + (b - a) * t := by
  by_cases hazero : a = 0
  · subst a
    by_cases hbzero : b = 0
    · subst b
      linarith
    · have hbpos : 0 < b := lt_of_le_of_ne (by positivity) (Ne.symm hbzero)
      grind [conditionedTransitionQuantile, conditionedPositiveTransitionQuantile_drift_add_zero]
  · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm hazero)
    simpa [conditionedTransitionQuantile] using
      (by
        have hb : 0 < b := lt_of_lt_of_le hapos hab
        let d := (b - a) * t
        have hd : 0 ≤ d := mul_nonneg (sub_nonneg.mpr hab) ht.le
        have hdt : d / t = b - a := by
          grind
        let μsmall := conditionedPositiveTransitionMeasure a t x
        let μlarge := conditionedPositiveTransitionMeasure b t x
        let μshift := conditionedPositiveTransitionShiftedMeasure b t x d
        have hμsmall : IsProbabilityMeasure μsmall :=
          isProbabilityMeasure_conditionedPositiveTransitionMeasure hapos.le ht hx
        have hμlarge : IsProbabilityMeasure μlarge :=
          isProbabilityMeasure_conditionedPositiveTransitionMeasure hb.le ht hx
        have hzeroSmall (z : ℝ) (hz : z ≤ 0) : ProbabilityTheory.cdf μsmall z = 0 := by
          rw [conditionedPositiveTransitionMeasure_cdf_eq_integral hapos.le ht hx, setIntegral_congr_fun measurableSet_Iic
            fun y hy => conditionedPositiveTransitionDensity_eq_zero_of_nonpos hapos.le ht hx
             (hy.trans hz)]
          simp
        have hnonempty  :=
          @probability_cdf_superlevel_nonempty μsmall hμsmall u hu1
        have hcdfOrder : ∀ z, ProbabilityTheory.cdf μsmall z ≤ ProbabilityTheory.cdf μshift z := by
          intro z
          rw [conditionedPositiveTransitionMeasure_cdf_eq_integral hapos.le ht hx,
            conditionedPositiveTransitionShiftedMeasure_cdf_eq_shifted_integral ht hx hb.le]
          have hb  := lt_of_lt_of_le hapos hab
          let f  := conditionedPositiveTransitionDensity a t x
          let g : ℝ → ℝ := fun y => conditionedPositiveTransitionDensity b t x (y + d)
          let r : ℝ → ℝ := fun y =>
            conditionedPositiveTransitionDensity b t x (y + d) /
              conditionedPositiveTransitionDensity a t x y
          let e  := (Homeomorph.addRight d).toMeasurableEquiv
          have he  :=
            (Homeomorph.addRight d).isClosedEmbedding.measurableEmbedding
          have hmap  :=
            volume_map_add_right (a := d)
          have hg : Integrable g volume := by
            have hbase : Integrable (conditionedPositiveTransitionDensity b t x)
                (volume.map fun y => y + d) := by
              rw [hmap]
              exact integrable_conditionedPositiveTransitionDensity hb.le ht hx
            exact he.integrable_map_iff.mp hbase
          have hunitg : ∫ y, g y = 1 := by
            calc
              ∫ y, g y = ∫ y, conditionedPositiveTransitionDensity b t x y ∂(volume.map e) := by
                symm
                apply he.integral_map <;> assumption
              _ = 1 := Eq.trans (by rw [show volume.map e = volume by assumption]) (conditionedPositiveTransitionDensity_integral_eq_one hb.le ht hx)
          have hng : ∀ y, 0 ≤ g y := by
            grind [conditionedPositiveTransitionDensity_nonneg]
          let m  := ∫ y in Set.Ioi 0, g y ∂(volume : Measure ℝ)
          have hmpos : 0 < m := by
            rw [show m = ∫ y in Set.Ioi 0, g y ∂(volume : Measure ℝ) by rfl,
              setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ hng) hg.integrableOn]
            calc
              0 < (volume : Measure ℝ) (Set.Ioc 1 2) := by
                simp
              _ ≤ (volume : Measure ℝ) (Function.support g ∩ Set.Ioi 0) := measure_mono (by
                grind [Function.mem_support, conditionedPositiveTransitionDensity_pos])
          have hfp : ∀ y, 0 < y → 0 < f y := fun y hy => conditionedPositiveTransitionDensity_pos hapos.le ht hx hy
          have hrpos : ∀ y, 0 < y → 0 < r y := fun y hy => div_pos ((fun y hy => conditionedPositiveTransitionDensity_pos hb.le ht hx (by linarith)) y hy) (hfp y hy)
          have hcomp := integral_Iic_ge_of_shiftedAntitoneDensityRatio z (integrable_conditionedPositiveTransitionDensity hapos.le ht hx) hg hng (by
              grind [conditionedPositiveTransitionDensity_eq_zero_of_nonpos]) (conditionedPositiveTransitionDensity_integral_eq_one hapos.le ht hx) hunitg hmpos (by
              have hsplit := integral_add_compl (μ := (volume : Measure ℝ))
                (f := g) (s := Set.Ioi 0) measurableSet_Ioi hg
              have hnonneg : 0 ≤ ∫ y in Set.Iic 0, g y ∂(volume : Measure ℝ) :=
                setIntegral_nonneg measurableSet_Iic fun y _ => hng y
              grind [Set.compl_Ioi]) rfl (by
              intro y hy
              simpa using
                (div_mul_cancel₀ (conditionedPositiveTransitionDensity b t x (y + d))
                  (ne_of_gt (hfp y hy))).symm) hrpos (by
              simpa using (by
                  let C  := Real.exp (-((b ^ 2 - a ^ 2) * t / 2)) *
                    (Real.sinh (a * x) / Real.sinh (b * x))
                  have hC : 0 < C := mul_pos (Real.exp_pos _)
                                 (by positivity)
                  have hR : AntitoneOn (conditionedKernelShiftedDensityRatio a b (x / t) t d) (Set.Ioi 0) := by
                      have hc := (div_pos hx ht)
                      have hb  := lt_of_lt_of_le hapos hab
                      apply antitoneOn_of_deriv_nonpos (convex_Ioi 0) (by
                          change ContinuousOn (fun y : ℝ =>
                            Real.exp (-(d / t) * y - d ^ 2 / (2 * t)) *
                              (Real.sinh (b * (y + d)) / Real.sinh (a * y)) *
                                (Real.sinh ((x / t) * (y + d)) / Real.sinh ((x / t) * y))) (Set.Ioi 0)
                          have hr1 : ContinuousOn (fun y : ℝ =>
                              Real.sinh (b * (y + d)) / Real.sinh (a * y)) (Set.Ioi 0) := by
                            apply (show Continuous (fun y : ℝ => Real.sinh (b * (y + d))) by fun_prop).continuousOn.div (by fun_prop)
                            intro y hy
                            exact (Real.sinh_pos_iff.mpr (mul_pos hapos (by assumption))).ne'
                          have hr2 : ContinuousOn (fun y : ℝ =>
                              Real.sinh ((x / t) * (y + d)) / Real.sinh ((x / t) * y)) (Set.Ioi 0) := by
                            apply (show Continuous (fun y : ℝ => Real.sinh ((x / t) * (y + d))) by fun_prop).continuousOn.div (by fun_prop)
                            intro y hy
                            exact (Real.sinh_pos_iff.mpr (mul_pos hc (by assumption))).ne'
                          fun_prop)
                      · intro y hy
                        exact (hasDerivAt_conditionedKernelShiftedDensityRatio hapos hb hc hd (by simpa using hy)).differentiableAt.differentiableWithinAt
                      · intro y hy
                        have hypos : 0 < y := by simpa using hy
                        rw [(hasDerivAt_conditionedKernelShiftedDensityRatio hapos hb hc hd hypos).deriv]
                        have hparam := conditionedKernelScore_mixed_increment_upper (z := y + d) hapos hypos hab (by linarith)
                        have hstate : conditionedKernelScore (x / t) (y + d) - conditionedKernelScore (x / t) y ≤ 0 := sub_nonpos.mpr ((conditionedKernelScore_strictAntiOn_state hc).antitoneOn (Set.mem_Ioi.mpr hypos)
                                                                                                       (Set.mem_Ioi.mpr (by linarith)) (by linarith))
                        exact mul_nonpos_of_nonneg_of_nonpos (by
                            dsimp [conditionedKernelShiftedDensityRatio]
                            positivity) (by linarith)
                  have hdenPos y (hy : 0 < y) :
                      0 < conditionedPositiveTransitionDensity a t x y := by
                    rw [conditionedPositiveTransitionDensity_eq_sinh_gaussian_factor hapos ht hx hy]
                    positivity
                  have hfactor y (hy : 0 < y) :
                      conditionedPositiveTransitionDensity b t x (y + d) /
                        conditionedPositiveTransitionDensity a t x y =
                      C * conditionedKernelShiftedDensityRatio a b (x / t) t d y := by
                    rw [conditionedPositiveTransitionDensity_shifted_eq_ratio hapos ht hx hd hy hab]
                    dsimp [C]
                    field_simp [(hdenPos y hy).ne']
                  intro y₁ hy₁ y₂ hy₂ hy₁₂
                  aesop))
          assumption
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
          rwa [hset]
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
        linarith)

end DOZZ.Proofs
