module

public import DOZZ.Brownian.ReflectionExponentBounds
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import DOZZ.Brownian.ConditionedFDDUniqueness
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import Mathlib.Probability.CDF
import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology

namespace DOZZ.Proofs

variable {ν t x x' a u : ℝ} (hν : 0 ≤ ν) {y z : ℝ} (ht : 0 < t) (hx' : 0 < x') (hxx' : x' ≤ x)
  (hx : 0 < x) (hu : 0 < u) (hu1 : u < 1)

include ht

theorem integrable_mul_brownianHeatDensity :
    Integrable (fun z  => z * brownianHeatDensity t z) volume := by
  have hcoef : 0 < 1 / (2 * t) := by positivity
  have hbase := integrable_mul_exp_neg_mul_sq hcoef
  have hmul := hbase.mul_const  (Real.sqrt (2 * Real.pi * t))⁻¹ 
  refine hmul.congr ?_
  filter_upwards [] with z
  have hq : brownianHeatDensity t z =
      Real.exp (-(1 / (2 * t)) * z ^ 2) * (Real.sqrt (2 * Real.pi * t))⁻¹ := by
    simp only [brownianHeatDensity, ite_eq_left ht]
    ring_nf
  grind

theorem brownianHeatDensity_hasDerivAt :
    HasDerivAt (brownianHeatDensity t) (-(z / t) * brownianHeatDensity t z) z := by
  have harg : HasDerivAt (fun w  => - w ^ 2  / (2 * t)) (-(z / t)) z := by
    convert ((hasDerivAt_id z).pow 2).const_mul (-(1 / (2 * t))) using 1
    · funext w
      field_simp
      rfl
    grind
  have hexp := (Real.hasDerivAt_exp _).comp z harg
  have hqfun : brownianHeatDensity t = fun w  =>
      Real.exp (- w ^ 2  / (2 * t)) * (Real.sqrt (2 * Real.pi * t))⁻¹ := by
    funext w
    simp [brownianHeatDensity, ite_eq_left ht, div_eq_mul_inv]
  rw [hqfun]
  convert hexp.const_mul  (Real.sqrt (2 * Real.pi * t))⁻¹  using 1
  · grind
  ring

theorem integrableOn_mul_brownianHeatDensity_translate :
    IntegrableOn (fun y  => (y + a) * brownianHeatDensity t (y + a))
      (Set.Ioi 0) volume :=
  (show Integrable _ volume by
      have hmapInt : Integrable (fun z  => z * brownianHeatDensity t z)
          (volume.map fun y  => y + a) := by
        rw [Measure.IsAddRightInvariant.map_add_right_eq_self a]
        exact integrable_mul_brownianHeatDensity ht
      exact (Homeomorph.addRight a).isClosedEmbedding.measurableEmbedding.integrable_map_iff.mp hmapInt).integrableOn

/-- A Gaussian first-moment tail is its heat-kernel boundary value. -/
theorem integral_brownianHeatDensity_linear_tail :
    ∫ y in Set.Ioi 0, (y + a) * brownianHeatDensity t (y + a)
      ∂volume = t * brownianHeatDensity t a := by
  let F (y : ℝ) := -t * brownianHeatDensity t (y + a)
  have hderiv : ∀ y ∈ Set.Ici 0,
      HasDerivAt F ((y + a) * brownianHeatDensity t (y + a)) y := by
    intro y hy
    have hF := ((brownianHeatDensity_hasDerivAt   ht).comp y ((hasDerivAt_id y).add_const a)).const_mul (-t)
    grind
  have hint := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (integrableOn_mul_brownianHeatDensity_translate ht) ((show Tendsto (fun y  => brownianHeatDensity ..) atTop (𝓝 0) by
                                             simpa [brownianHeatDensity, ht, div_eq_mul_inv, mul_comm] using
                                               (Real.tendsto_exp_atBot.comp (by
                                                 have hcoef : 0 < 1 / (2 * t) := by positivity
                                                 have hscale := (show Tendsto (fun y  => (y + a) ^ 2) atTop atTop by
                                                     refine Filter.tendsto_atTop.2 ?_
                                                     intro b
                                                     refine Filter.eventually_atTop.2 ⟨max 1 b - a, ?_⟩
                                                     intro y hy
                                                     have h1 : 1 ≤ y + a := by grind
                                                     have hb : b ≤ y + a := by grind
                                                     nlinarith).const_mul_atTop_of_neg (neg_lt_zero.mpr hcoef)
                                                 grind)).const_mul ((Real.sqrt (2 * Real.pi * t))⁻¹)).const_mul _)
  grind

theorem integrableOn_brownianHeatDensity_translate :
    IntegrableOn (fun y  => brownianHeatDensity t (y + a))
      (Set.Ioi 0) volume :=
  (show Integrable _ volume by
      have hmapInt : Integrable (brownianHeatDensity t)
          (volume.map fun y  => y + a) := by
        rw [Measure.IsAddRightInvariant.map_add_right_eq_self a]
        exact integrable_brownianHeatDensity ht
      exact (Homeomorph.addRight a).isClosedEmbedding.measurableEmbedding.integrable_map_iff.mp hmapInt).integrableOn

omit ht

@[fun_prop] theorem measurable_brownianHeatDensity_probability :
    Measurable (brownianHeatDensity t) := by
  unfold brownianHeatDensity
  split_ifs <;> fun_prop

@[fun_prop] theorem measurable_conditionedH_probability :
    Measurable (conditionedH ν) := by
  unfold conditionedH
  split_ifs <;> fun_prop

include ht in
theorem brownianHeatDensity_nonneg :
    0 ≤ brownianHeatDensity t z := by
  simp only [brownianHeatDensity, ite_eq_left ht]
  positivity

include hx

theorem conditionedH_pos_of_pos_drift (hν : 0 < ν) : 0 < conditionedH ν x := by
  simp_all [conditionedH, ite_eq_right hν.ne']

theorem conditionedH_bounds_of_pos_drift (hν : 0 < ν) :
    0 ≤ conditionedH ν x ∧ conditionedH ν x ≤ 1 := by
  have hp := conditionedH_pos_of_pos_drift hx hν
  have hxexp : 0 < Real.exp (-2 * ν * x) := Real.exp_pos _
  have hexplt : Real.exp (-2 * ν * x) < 1 := by
    apply (Real.exp_lt_one_iff).2
    nlinarith
  rw [conditionedH, ite_eq_right hν.ne']
  grind

include ht hν in
/-- The explicit conditioned transition density is strictly positive at every positive endpoint. -/
theorem conditionedPositiveTransitionDensity_pos (hy : 0 < y) :
    0 < conditionedPositiveTransitionDensity ν t x y := by
  have hdiff : 0 < brownianHeatDensity t (y - x) - brownianHeatDensity t (y + x) := by
    rw [brownianHeatDensity_sub_factor ht]
    positivity
  have hHx : 0 < conditionedH ν x := by
    by_cases hνzero : ν = 0
    · grind [conditionedH]
    · apply conditionedH_pos_of_pos_drift <;> grind
  have hHy : 0 < conditionedH ν y := by
    by_cases hνzero : ν = 0
    · grind [conditionedH]
    · apply conditionedH_pos_of_pos_drift <;> grind
  simp only [conditionedPositiveTransitionDensity, hν, ht, hx, hy,
    and_self, ite_true]
  positivity

omit hx

/-- The explicit conditioned transition density is nonnegative on all of `ℝ` for every
nonnegative drift, positive elapsed time, and positive starting state. -/
theorem conditionedPositiveTransitionDensity_nonneg
    {ν t x : ℝ} (hν : 0 ≤ ν) (ht : 0 < t) (hx : 0 < x) (y : ℝ) :
    0 ≤ conditionedPositiveTransitionDensity ν t x y := by
  by_cases hy : 0 < y
  · have hdiff : 0 ≤ brownianHeatDensity t (y - x) - brownianHeatDensity t (y + x) := by
      rw [brownianHeatDensity_sub_factor ht]
      positivity
    by_cases hνzero : ν = 0
    · have hH : conditionedH ν x = x := by simp [conditionedH, hνzero]
      have hHy : conditionedH ν y = y := by simp [conditionedH, hνzero]
      rw [conditionedPositiveTransitionDensity]
      bound
    · have hνpos  := lt_of_le_of_ne hν (Ne.symm hνzero)
      have hHx := conditionedH_pos_of_pos_drift hx hνpos
      have hHy := conditionedH_bounds_of_pos_drift hy hνpos
      simp only [conditionedPositiveTransitionDensity, hν, ht, hx, hy,
        and_self, ite_true]
      bound
  simp [conditionedPositiveTransitionDensity, not_lt.mpr (le_of_not_gt hy)]

include ht hx

theorem conditionedPositiveTransitionDensity_zero_formula :
    conditionedPositiveTransitionDensity 0 t x y =
      if 0 < y then
         y / x  * (brownianHeatDensity t (y - x) - brownianHeatDensity t (y + x))
      else 0 := by
  by_cases hy : 0 < y
  · simp [conditionedPositiveTransitionDensity, conditionedH, ht, hx, hy]
    ring_nf
  simp [conditionedPositiveTransitionDensity, hy]

include hν

/-- Every nonnegative-drift conditioned transition density is Lebesgue integrable on `ℝ` when
extended by zero outside the positive half-line. -/
theorem integrable_conditionedPositiveTransitionDensity :
    Integrable (conditionedPositiveTransitionDensity ν t x) volume := by
  have hmeasKernel : Measurable (conditionedPositiveTransitionDensity ν t x) := by
    unfold conditionedPositiveTransitionDensity
    rw [show (fun y : ℝ =>
        if 0 ≤ ν ∧ 0 < t ∧ 0 < x ∧ 0 < y then
          Real.exp _ *
            (brownianHeatDensity .. - brownianHeatDensity ..) *
              conditionedH .. / conditionedH ..
        else 0) = fun y =>
          if 0 < y then
            Real.exp (ν * (y - x) - ν ^ 2 * t / 2) *
              (brownianHeatDensity t (y - x) - brownianHeatDensity t (y + x)) *
                conditionedH ν y / conditionedH ν x
          else 0 by grind]
    exact Measurable.ite (by measurability)
      (by fun_prop) measurable_const
  by_cases hνzero : ν = 0
  · subst ν
    let C  := x⁻¹
    let g (y : ℝ) := C *
(‖(y - x) * brownianHeatDensity t (y - x)‖ +
x * brownianHeatDensity t (y - x))
    have hq : Integrable (fun y  => brownianHeatDensity t (y - x))
        volume := integrable_brownianHeatDensity_translate _ ht
    have hmq : Integrable (fun y  => (y - x) * brownianHeatDensity t (y - x))
        volume := by
      have hmapInt : Integrable (fun z  => z * brownianHeatDensity t z)
          (volume.map fun y  => y + (-x)) := by
        rw [Measure.IsAddRightInvariant.map_add_right_eq_self _]
        exact integrable_mul_brownianHeatDensity ht
      exact (Homeomorph.addRight _).isClosedEmbedding.measurableEmbedding.integrable_map_iff.mp hmapInt
    have hg : Integrable g volume := by
      fun_prop
    exact Integrable.mono' hg hmeasKernel.aestronglyMeasurable (ae_of_all _ (by
        intro y
        by_cases hy : 0 < y
        · rw [conditionedPositiveTransitionDensity_zero_formula (y := y) ht hx, ite_eq_left hy]
          have hdiff : 0 ≤ brownianHeatDensity t (y - x) - brownianHeatDensity t (y + x) := by
            rw [brownianHeatDensity_sub_factor ht]
            positivity
          have hdiff_le : brownianHeatDensity t (y - x) - brownianHeatDensity t (y + x) ≤
              brownianHeatDensity t (y - x) := by
            grind [brownianHeatDensity_nonneg]
          have hval_nonneg  :=
            mul_nonneg (div_nonneg (le_of_lt hy) (le_of_lt hx)) hdiff
          rw [Real.norm_eq_abs, abs_of_nonneg hval_nonneg]
          have hsum : y * brownianHeatDensity t (y - x) ≤
              ‖(y - x) * brownianHeatDensity t (y - x)‖ +
                x * brownianHeatDensity t (y - x) := by
            have hfirst : (y - x) * brownianHeatDensity .. ≤
                ‖_ * brownianHeatDensity t (y - x)‖ := le_abs_self _
            linarith
          calc
            (y / x) * (brownianHeatDensity t (y - x) - brownianHeatDensity t (y + x)) ≤ C * (y * brownianHeatDensity t (y - x)) := (mul_le_mul_of_nonneg_left hdiff_le (by positivity)).trans_eq (by ring)
            _ ≤ g y := by
              bound
        · have hy'  := not_lt.mpr (le_of_not_gt hy)
          rw [conditionedPositiveTransitionDensity_zero_formula (y := y) ht hx, ite_eq_right hy']
          simp only [Real.norm_eq_abs, abs_zero]
          have hqnonneg := brownianHeatDensity_nonneg (z := y - x) ht
          positivity))
  · have hνpos  := lt_of_le_of_ne hν (Ne.symm hνzero)
    let Hx := conditionedH ν x
    have hHx  := conditionedH_pos_of_pos_drift hx hνpos
    have hq : Integrable (fun y  => brownianHeatDensity t (y - (x + ν * t)))
        volume := by
      apply integrable_brownianHeatDensity_translate <;> assumption
    have hbound (y : ℝ) : ‖conditionedPositiveTransitionDensity ν t x y‖ ≤ (fun y => (Hx⁻¹) * brownianHeatDensity t (y - (x + ν * t))) y := by
      by_cases hy : 0 < y
      · have hdiff : 0 ≤ brownianHeatDensity t (y - x) - brownianHeatDensity t (y + x) := by
          rw [brownianHeatDensity_sub_factor ht]
          positivity
        have hdiffle : brownianHeatDensity t (y - x) - brownianHeatDensity t (y + x) ≤
            brownianHeatDensity t (y - x) := by
          grind [brownianHeatDensity_nonneg]
        have hqpos := brownianHeatDensity_nonneg (z := y - x) ht
        have hHy := conditionedH_bounds_of_pos_drift hy hνpos
        have hU : 0 < Real.exp (ν * (y - x) - ν ^ 2 * t / 2) := Real.exp_pos _
        have hnum :
            Real.exp (ν * (y - x) - ν ^ 2 * t / 2) *
                (brownianHeatDensity t (y - x) - brownianHeatDensity t (y + x)) *
                conditionedH ν y ≤
              Real.exp (ν * (y - x) - ν ^ 2 * t / 2) * brownianHeatDensity t (y - x) := by
          calc
            _ ≤ (Real.exp (ν * (y - x) - ν ^ 2 * t / 2) *
                  brownianHeatDensity t (y - x)) * 1 := (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hdiffle hU.le) hHy.1).trans (Eq.trans_le (by ring) (mul_le_mul_of_nonneg_left hHy.2 (by positivity)))
            _ = _ := by ring
        have htilt := brownianHeatDensity_tilt (t := t) (ν := ν) (z := y - x) ht
        have hkernel :
            conditionedPositiveTransitionDensity ν t x y =
              (Real.exp (ν * (y - x) - ν ^ 2 * t / 2) *
                (brownianHeatDensity t (y - x) - brownianHeatDensity t (y + x)) *
                conditionedH ν y) / Hx := by
          simp_all [conditionedPositiveTransitionDensity, Hx]
        rw [Real.norm_eq_abs, abs_of_nonneg
          (conditionedPositiveTransitionDensity_nonneg hν ht hx y), hkernel]
        exact (div_le_div_of_nonneg_right hnum hHx.le).trans_eq (by grind)
      · rw [show conditionedPositiveTransitionDensity .. = 0 by grind [conditionedPositiveTransitionDensity]]
        simp only [Real.norm_eq_abs, abs_zero]
        exact mul_nonneg (inv_nonneg.mpr hHx.le) (brownianHeatDensity_nonneg ht)
    exact Integrable.mono' (by fun_prop) hmeasKernel.aestronglyMeasurable (ae_of_all _ hbound)

theorem conditionedPositiveTransitionDensity_eq_zero_of_nonpos (hy : y ≤ 0) :
    conditionedPositiveTransitionDensity ν t x y = 0 := by
  grind [conditionedPositiveTransitionDensity]

/-- The full-line Lebesgue integral of the zero-extended conditioned transition density is one.
The imported kernel calculations evaluate its positive-half-line mass separately for positive
drift and for the BES(3) zero-drift endpoint. -/
theorem conditionedPositiveTransitionDensity_integral_eq_one :
    ∫ y , conditionedPositiveTransitionDensity ν t x y = 1 := by
  have hIoi : ∫ y in Set.Ioi 0, conditionedPositiveTransitionDensity ν t x y = 1 := by
    by_cases hνzero : ν = 0
    · subst ν
      have hkernel y : 0 < y →
          conditionedPositiveTransitionDensity 0 t x y =
            (y / x) * (brownianHeatDensity t (y - x) - brownianHeatDensity t (y + x)) := by
        intro hy
        simp [conditionedPositiveTransitionDensity, conditionedH, ht, hx, hy]
        ring
      rw [setIntegral_congr_fun measurableSet_Ioi]
      · exact by
            rw [show (fun y  => (y / x) *
                (brownianHeatDensity t (y - x) - brownianHeatDensity t (y + x))) =
                fun y => x⁻¹ * (y *
                  (brownianHeatDensity t (y - x) - brownianHeatDensity t (y + x))) by
                  grind, integral_const_mul, show (∫ y in Set.Ioi 0, y *
              (brownianHeatDensity .. - brownianHeatDensity ..)
              ∂(volume : Measure ℝ)) = x by
                have hlin :
                    (∫ y in Set.Ioi 0,
                      ((y - x) * brownianHeatDensity t (y - x) -
                        (y + x) * brownianHeatDensity t (y + x) +
                        x * (brownianHeatDensity t (y - x) + brownianHeatDensity t (y + x)))
                      ∂(volume : Measure ℝ)) = x := by
                  have hleft := integral_brownianHeatDensity_linear_tail (t := t) (a := -x) ht
                  have hA : IntegrableOn (fun y  => (y - x) * brownianHeatDensity t (y - x))
                      (Set.Ioi 0) volume := by
                    apply integrableOn_mul_brownianHeatDensity_translate <;> assumption
                  have hB := integrableOn_mul_brownianHeatDensity_translate (t := t) (a := x) ht
                  have hqA : IntegrableOn (fun y  => brownianHeatDensity t (y - x))
                      (Set.Ioi 0) volume := by
                    apply integrableOn_brownianHeatDensity_translate <;> assumption
                  have hqB := integrableOn_brownianHeatDensity_translate (t := t) (a := x) ht
                  calc
                    _ = ∫ y in Set.Ioi 0,
                          ((y - x) * brownianHeatDensity t (y - x) -
                            (y + x) * brownianHeatDensity t (y + x) +
                            x * (brownianHeatDensity t (y - x) + brownianHeatDensity t (y + x)))
                          ∂volume := by
                        rfl
                    _ = (∫ y in Set.Ioi 0, (y - x) * brownianHeatDensity t (y - x)
                            ∂volume) -
                          ∫ y in Set.Ioi 0, (y + x) * brownianHeatDensity t (y + x)
                            ∂volume +
                          x * (∫ y in Set.Ioi 0,
                            brownianHeatDensity t (y - x) + brownianHeatDensity t (y + x)
                            ∂volume) := by
                        calc
                          _ = (∫ y in Set.Ioi 0,
                                (y - x) * brownianHeatDensity t (y - x) -
                                  (y + x) * brownianHeatDensity t (y + x)
                                ∂volume) +
                              ∫ y in Set.Ioi 0,
                                x * (brownianHeatDensity t (y - x) + brownianHeatDensity t (y + x))
                                ∂volume :=
                              integral_add (hA.sub hB) ((hqA.add hqB).integrable.const_mul x)
                          _ = _ := by
                              rw [integral_sub hA hB, integral_const_mul]
                    _ = t * brownianHeatDensity t (-x) - t * brownianHeatDensity t x + x * 1 := by
                        rw [show ∫ y in Set.Ioi 0, (y - x) * brownianHeatDensity t (y - x)
                        ∂volume = t * brownianHeatDensity t (-x) by assumption, integral_brownianHeatDensity_linear_tail (t := t) (a := x) ht, integral_add hqA hqB, integral_brownianHeatDensity_halfline_pair (t := t) (a := x) ht]
                    _ = x := by
                        simp [brownianHeatDensity]
                grind]
            field_simp
      assumption
    · have hν := (lt_of_le_of_ne hν (Ne.symm hνzero))
      have hH : conditionedH ν x = 1 - Real.exp (-2 * ν * x) := by
        simp [conditionedH, hν.ne']
      have hexpansion y : 0 < y →
          conditionedPositiveTransitionDensity ν t x y =
            (brownianHeatDensity t (y - (x + ν * t)) -
              Real.exp (-2 * ν * x) * brownianHeatDensity t (y + (x - ν * t)) -
              Real.exp (-2 * ν * x) * brownianHeatDensity t (y - (x - ν * t)) +
              brownianHeatDensity t (y + (x + ν * t))) /
              conditionedH ν x := by
        intro hy
        have htilt₁ := brownianHeatDensity_tilt (t := t) (ν := ν) (z := y - x) ht
        have htilt₂ := brownianHeatDensity_tilt (t := t) (ν := ν) (z := y + x) ht
        have hshift₁ := brownianHeatDensity_shift_exp (t := t) (ν := ν) (z := y - x) ht
        have hshift₂ := brownianHeatDensity_shift_exp (t := t) (ν := ν) (z := y + x) ht
        have hfactor₂ : Real.exp (ν * (y - x) - ν ^ 2 * t / 2) *
            brownianHeatDensity t (y + x) =
              Real.exp (-2 * ν * x) * brownianHeatDensity t (y + x - ν * t) := by
          rw [show ν * (y - x) - ν ^ 2 * t / 2 =
              (-2 * ν * x) + (ν * (y + x) - ν ^ 2 * t / 2) by ring,
            Real.exp_add]
          grind
        have hcross₁ : Real.exp (-2 * ν * y) *
            brownianHeatDensity t (y - x - ν * t) =
              Real.exp (-2 * ν * x) * brownianHeatDensity t (y - x + ν * t) := by
          rw [show -2 * ν * y = (-2 * ν * x) + (-2 * ν * (y - x)) by ring,
            Real.exp_add]
          grind
        have hcross₂ : Real.exp (-2 * ν * (x + y)) *
            brownianHeatDensity t (y + x - ν * t) =
              brownianHeatDensity t (y + x + ν * t) := by
          grind
        have hcross₂' : Real.exp (-2 * ν * x) *
            brownianHeatDensity t (y + x - ν * t) * Real.exp (-2 * ν * y) =
            brownianHeatDensity t (y + x + ν * t) := by
          calc
            _ = (Real.exp (-2 * ν * x) * Real.exp (-2 * ν * y)) *
                brownianHeatDensity t (y + x - ν * t) := by ring
            _ = _ := Eq.trans (by rw [← Real.exp_add]) (Eq.trans (by ring_nf) hcross₂)
        have hcrossA : brownianHeatDensity t (y - (x + ν * t)) * Real.exp (-2 * ν * y) =
            Real.exp (-2 * ν * x) * brownianHeatDensity t (y - (x - ν * t)) := by
          grind
        have hcrossD : Real.exp (-2 * ν * x) *
            brownianHeatDensity t (y + (x - ν * t)) * Real.exp (-2 * ν * y) =
              brownianHeatDensity t (y + (x + ν * t)) := by
          grind
        rw [conditionedPositiveTransitionDensity]
        rw [ite_eq_left (show 0 ≤ ν ∧ 0 < t ∧ 0 < x ∧ 0 < y by grind)]
        have hH_y : conditionedH ν y = 1 - Real.exp (-2 * ν * y) := by
          simp [conditionedH, hν.ne']
        grind
      have hA : IntegrableOn _
          (Set.Ioi 0) (volume : Measure ℝ) := (show Integrable (fun y : ℝ => brownianHeatDensity t (y - (x + ν * t)))
          _ by
          apply integrable_brownianHeatDensity_translate <;> assumption).integrableOn
      have hB : IntegrableOn _
          (Set.Ioi 0) (volume : Measure ℝ) := (integrable_brownianHeatDensity_translate (t := t) (a := x - ν * t) ht).integrableOn
      have hC : IntegrableOn _
          (Set.Ioi 0) (volume : Measure ℝ) := (show Integrable (fun y : ℝ => brownianHeatDensity t (y - (x - ν * t)))
          _ by
          apply integrable_brownianHeatDensity_translate <;> assumption).integrableOn
      have hD : IntegrableOn _
          (Set.Ioi 0) (volume : Measure ℝ) := (integrable_brownianHeatDensity_translate (t := t) (a := x + ν * t) ht).integrableOn
      have hsum  :=
        integral_brownianHeatDensity_halfline_pair ht (a := x + ν * t)
      have hsum'  :=
        integral_brownianHeatDensity_halfline_pair ht (a := x - ν * t)
      have hlin :
          (∫ y in Set.Ioi 0, (brownianHeatDensity t (y - (x + ν * t)) -
            Real.exp (-2 * ν * x) * brownianHeatDensity t (y + (x - ν * t)) -
            Real.exp (-2 * ν * x) * brownianHeatDensity t (y - (x - ν * t)) +
            brownianHeatDensity t (y + (x + ν * t))) ∂(volume : Measure ℝ)) =
            1 - Real.exp (-2 * ν * x) := by
        calc
          _ = (∫ y in Set.Ioi 0,
              brownianHeatDensity t (y - (x + ν * t)) +
                brownianHeatDensity t (y + (x + ν * t)) ∂(volume : Measure ℝ)) -
              ∫ y in Set.Ioi 0,
                Real.exp (-2 * ν * x) *
                  (brownianHeatDensity t (y + (x - ν * t)) +
                    brownianHeatDensity t (y - (x - ν * t))) ∂(volume : Measure ℝ) := Eq.trans (by grind) (integral_sub (hA.add hD) ((hB.add hC).const_mul _))
          _ = ((∫ y in Set.Ioi 0, brownianHeatDensity t (y - (x + ν * t)) ∂(volume : Measure ℝ)) +
              ∫ y in Set.Ioi 0, brownianHeatDensity t (y + (x + ν * t)) ∂(volume : Measure ℝ)) -
              Real.exp (-2 * ν * x) *
                ((∫ y in Set.Ioi 0, brownianHeatDensity t (y + (x - ν * t)) ∂(volume : Measure ℝ)) +
                  ∫ y in Set.Ioi 0, brownianHeatDensity t (y - (x - ν * t)) ∂(volume : Measure ℝ)) := by
              rw [integral_add hA hD, integral_const_mul, integral_add hB hC]
          _ = _ := by grind
      have hint :
          (∫ y in Set.Ioi 0, conditionedPositiveTransitionDensity ν t x y
            ∂(volume : Measure ℝ)) =
              (∫ y in Set.Ioi 0,
              (brownianHeatDensity t (y - (x + ν * t)) -
                Real.exp (-2 * ν * x) * brownianHeatDensity t (y + (x - ν * t)) -
                Real.exp (-2 * ν * x) * brownianHeatDensity t (y - (x - ν * t)) +
                brownianHeatDensity t (y + (x + ν * t))) / conditionedH ν x ∂(volume : Measure ℝ)) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        assumption
      have hscale :
          (∫ y in Set.Ioi 0,
            (brownianHeatDensity t (y - (x + ν * t)) -
              Real.exp (-2 * ν * x) * brownianHeatDensity t (y + (x - ν * t)) -
              Real.exp (-2 * ν * x) * brownianHeatDensity t (y - (x - ν * t)) +
              brownianHeatDensity t (y + (x + ν * t))) / conditionedH ν x
            ∂(volume : Measure ℝ)) =
            (∫ y in Set.Ioi 0,
              brownianHeatDensity t (y - (x + ν * t)) -
                Real.exp (-2 * ν * x) * brownianHeatDensity t (y + (x - ν * t)) -
                Real.exp (-2 * ν * x) * brownianHeatDensity t (y - (x - ν * t)) +
                brownianHeatDensity t (y + (x + ν * t)) ∂(volume : Measure ℝ)) /
              conditionedH ν x := by
        simp [div_eq_mul_inv, integral_mul_const]
      have hHpos : 0 < conditionedH ν x := by
        simp_all
      grind
  have hIic : ∫ y in Set.Iic 0, conditionedPositiveTransitionDensity ν t x y = 0 := by
    calc
      _ =
          ∫ y in Set.Iic 0, (fun _ : ℝ => (0 : ℝ)) y := by
            apply setIntegral_congr_fun measurableSet_Iic
            intro y hy
            exact conditionedPositiveTransitionDensity_eq_zero_of_nonpos hν ht hx hy
      _ = 0 := by simp
  have hsplit := integral_add_compl 
    (f := conditionedPositiveTransitionDensity ν t x) (s := Set.Iic 0)
    measurableSet_Iic (integrable_conditionedPositiveTransitionDensity hν ht hx)
  simp_all

omit ht hx hν in
/-- The probability measure whose density is the explicit positive conditioned transition
kernel, extended by zero to the whole real line. -/
def conditionedPositiveTransitionMeasure (ν t x : ℝ) : Measure ℝ :=
  (volume : Measure ℝ).withDensity
    (fun y => ENNReal.ofReal (conditionedPositiveTransitionDensity ν t x y))

theorem isProbabilityMeasure_conditionedPositiveTransitionMeasure :
    IsProbabilityMeasure (conditionedPositiveTransitionMeasure ν t x) := by
  rw [isProbabilityMeasure_iff, conditionedPositiveTransitionMeasure,
    withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, ← ofReal_integral_eq_lintegral_ofReal (integrable_conditionedPositiveTransitionDensity hν ht hx) (ae_of_all _ (conditionedPositiveTransitionDensity_nonneg hν ht hx)),
    conditionedPositiveTransitionDensity_integral_eq_one hν ht hx]
  norm_num

omit hx in
include hx' hxx' in
/-- Increasing endpoint likelihood ratio for a larger start yields lower-tail CDF order: the
transition law from the larger positive state puts less mass below every fixed threshold. -/
theorem conditionedPositiveTransitionDensity_start_cdf_le :
     ∫ y in Set.Iic z, conditionedPositiveTransitionDensity ν t x y  ≤
      ∫ y in Set.Iic z, conditionedPositiveTransitionDensity ν t x' y := by
  have hx  := lt_of_lt_of_le hx' hxx'
  let r (y : ℝ) := conditionedPositiveTransitionDensity ν t x y /
                     conditionedPositiveTransitionDensity ν t x' y
  have hfactor : ∀ y, 0 < y →
      conditionedPositiveTransitionDensity ν t x y = r y *
        conditionedPositiveTransitionDensity ν t x' y := by
    grind [conditionedPositiveTransitionDensity_pos]
  exact integral_Iic_le_of_monotoneDensityRatio z (integrable_conditionedPositiveTransitionDensity hν ht hx') (integrable_conditionedPositiveTransitionDensity hν ht hx) (conditionedPositiveTransitionDensity_nonneg hν ht hx') (fun y => conditionedPositiveTransitionDensity_eq_zero_of_nonpos hν ht hx') (fun y => conditionedPositiveTransitionDensity_eq_zero_of_nonpos hν ht hx) (conditionedPositiveTransitionDensity_integral_eq_one hν ht hx') (conditionedPositiveTransitionDensity_integral_eq_one hν ht hx) hfactor (by
      have hratio := conditionedKernelParameterRatio_monotoneOn_state
        (div_pos hx' ht) ((div_le_div_iff_of_pos_right ht).2 hxx')
      have hconst : 0 < Real.exp (-ν * (x - x') - (x ^ 2 - x' ^ 2) / (2 * t)) *
          _ / _ := div_pos (mul_pos (Real.exp_pos _) (conditionedH_pos_of_nonneg hν hx'))
                                              (conditionedH_pos_of_nonneg hν (lt_of_lt_of_le hx' hxx'))
      have hfactor y (hy : 0 < y) :
          conditionedPositiveTransitionDensity ν t x y /
            conditionedPositiveTransitionDensity ν t x' y =
               Real.exp (-ν * (x - x') - (x ^ 2 - x' ^ 2) / (2 * t)) *
                conditionedH ν x' / conditionedH ν x  *
                conditionedKernelParameterRatio (x' / t) (x / t) y := by
        rw [show conditionedPositiveTransitionDensity ν t x y = (Real.exp (-ν * (x - x') - (x ^ 2 - x' ^ 2) / (2 * t)) * conditionedH ν x' / conditionedH ν x) * conditionedKernelParameterRatio (x' / t) (x / t) y * conditionedPositiveTransitionDensity ν t x' y by
            have hx : 0 < x := lt_of_lt_of_le hx' hxx'
            simp only [conditionedPositiveTransitionDensity, hν, ht, hx, hx', hy,
              and_self, ite_true]
            rw [brownianHeatDensity_sub_factor ht (x := x) (y := y), brownianHeatDensity_sub_factor ht (x := x') (y := y)]
            simp only [conditionedKernelParameterRatio]
            field_simp [(conditionedH_pos_of_nonneg hν hx).ne', (conditionedH_pos_of_nonneg hν hx').ne', (conditionedH_pos_of_nonneg hν hy).ne']
            simp_rw [← Real.exp_add]
            grind]
        have hden : 0 < conditionedPositiveTransitionDensity ν t x' y := by
            have hHₓ := conditionedH_pos_of_nonneg hν hx'
            have hHᵧ := conditionedH_pos_of_nonneg hν hy
            have hheat : 0 < brownianHeatDensity t (y - x') - brownianHeatDensity t (y + x') := by
              rw [brownianHeatDensity_sub_factor ht]
              positivity
            simp only [conditionedPositiveTransitionDensity, hν, ht, hx', hy,
              and_self, ite_true]
            positivity
        field_simp
      intro y₁ hy₁ y₂ hy₂ hyy
      aesop)

/-- The CDF of the kernel probability measure is the integral of its explicit density. -/
theorem conditionedPositiveTransitionMeasure_cdf_eq_integral :
    ProbabilityTheory.cdf (conditionedPositiveTransitionMeasure ν t x) z =
      ∫ y in Set.Iic z, conditionedPositiveTransitionDensity ν t x y := by
  rw [@ProbabilityTheory.cdf_eq_real
    (conditionedPositiveTransitionMeasure ν t x) (isProbabilityMeasure_conditionedPositiveTransitionMeasure hν ht hx) z, measureReal_def, conditionedPositiveTransitionMeasure,
    withDensity_apply _ measurableSet_Iic, ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (conditionedPositiveTransitionDensity_nonneg hν ht hx)) (integrable_conditionedPositiveTransitionDensity hν ht hx).integrableOn.aestronglyMeasurable]

omit ht hx hν

theorem probability_cdf_superlevel_nonempty
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {u : ℝ} (hu : u < 1) :
    {x | u ≤ ProbabilityTheory.cdf μ x}.Nonempty := by
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.1 ((ProbabilityTheory.tendsto_cdf_atTop μ).eventually (Ioi_mem_nhds hu))
  refine ⟨max a 0, ?_⟩
  grind

theorem probability_cdf_superlevel_bddBelow_of_zero
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {u : ℝ} (hu : 0 < u)
    (hzero : ∀ x ≤ 0, ProbabilityTheory.cdf μ x = 0) :
    BddBelow {x | u ≤ ProbabilityTheory.cdf μ x} := by
  refine ⟨0, ?_⟩
  intro x hx
  grind

include ht hx hν

theorem conditionedPositiveTransitionMeasure_cdf_eq_zero_of_nonpos (hz : z ≤ 0) :
    ProbabilityTheory.cdf (conditionedPositiveTransitionMeasure ν t x) z = 0 := by
  rw [conditionedPositiveTransitionMeasure_cdf_eq_integral hν ht hx, setIntegral_congr_fun measurableSet_Iic
    fun y hy => conditionedPositiveTransitionDensity_eq_zero_of_nonpos hν ht hx
     (hy.trans hz)]
  simp

include hu hu1

/-- Every common-level quantile of a positive-start conditioned transition kernel is strictly
positive. -/
theorem conditionedPositiveTransitionQuantile_pos :
    0 < cdfGeneralizedQuantile
      (ProbabilityTheory.cdf (conditionedPositiveTransitionMeasure ν t x)) u := @cdfGeneralizedQuantile_pos_of_cdf_zero_nonpos
                                                                            _ (isProbabilityMeasure_conditionedPositiveTransitionMeasure hν ht hx) u hu hu1
                                                                            fun z => conditionedPositiveTransitionMeasure_cdf_eq_zero_of_nonpos
                                                                             hν ht hx

omit hx in
include hx' hxx' in
/-- The one-step probability kernels are stochastically increasing in the starting state, in
quantile form. The same uniform variable can therefore order the next endpoint at every fixed
time step. -/
theorem conditionedPositiveTransitionQuantile_start_le :
    cdfGeneralizedQuantile
        (ProbabilityTheory.cdf (conditionedPositiveTransitionMeasure ν t x')) u ≤
      cdfGeneralizedQuantile
        (ProbabilityTheory.cdf (conditionedPositiveTransitionMeasure ν t x)) u := cdfGeneralizedQuantile_antitone (by
                                                                                grind [conditionedPositiveTransitionMeasure_cdf_eq_integral, conditionedPositiveTransitionDensity_start_cdf_le]) (@probability_cdf_superlevel_nonempty _ (isProbabilityMeasure_conditionedPositiveTransitionMeasure hν ht (lt_of_lt_of_le hx' hxx')) u hu1) (@probability_cdf_superlevel_bddBelow_of_zero _ (isProbabilityMeasure_conditionedPositiveTransitionMeasure hν ht hx') u hu
                                                                                                                               fun z => conditionedPositiveTransitionMeasure_cdf_eq_zero_of_nonpos hν ht hx')

/-- Increasing the drift parameter moves every common-uniform quantile of the conditioned
transition law to the right. -/
theorem conditionedPositiveTransitionQuantile_drift_le {ν' : ℝ} (hνν' : ν ≤ ν') :
    cdfGeneralizedQuantile
        (ProbabilityTheory.cdf (conditionedPositiveTransitionMeasure ν t x)) u ≤
      cdfGeneralizedQuantile
        (ProbabilityTheory.cdf (conditionedPositiveTransitionMeasure ν' t x)) u := by
  have hν'  := hν.trans hνν'
  exact cdfGeneralizedQuantile_antitone (by
      intro z
      rw [conditionedPositiveTransitionMeasure_cdf_eq_integral hν' ht hx,
        conditionedPositiveTransitionMeasure_cdf_eq_integral hν ht hx]
      have hν'  := hν.trans hνν'
      let r (y : ℝ) := conditionedPositiveTransitionDensity ν' t x y /
                         conditionedPositiveTransitionDensity ν t x y
      have hfactor : ∀ y, 0 < y →
          conditionedPositiveTransitionDensity ν' t x y = r y *
            conditionedPositiveTransitionDensity ν t x y := by
        grind [conditionedPositiveTransitionDensity_pos]
      exact integral_Iic_le_of_monotoneDensityRatio z (integrable_conditionedPositiveTransitionDensity hν ht hx) (integrable_conditionedPositiveTransitionDensity hν' ht hx) (conditionedPositiveTransitionDensity_nonneg hν ht hx) (fun y => conditionedPositiveTransitionDensity_eq_zero_of_nonpos hν ht hx) (fun y => conditionedPositiveTransitionDensity_eq_zero_of_nonpos hν' ht hx) (conditionedPositiveTransitionDensity_integral_eq_one hν ht hx) (conditionedPositiveTransitionDensity_integral_eq_one hν' ht hx) hfactor (by
          by_cases hνzero : ν = 0
          · subst ν
            by_cases hν'zero : ν' = 0
            · subst ν'
              intro y hy z hz _
              have hpy := conditionedPositiveTransitionDensity_pos (ν := 0) (t := t)
                (x := x) (y := y) (by norm_num) ht hx (by assumption)
              have hpz := conditionedPositiveTransitionDensity_pos (ν := 0) (t := t)
                (x := x) (y := z) (by norm_num) ht hx (by assumption)
              grind
            · have hb := (lt_of_le_of_ne hνν' (Ne.symm hν'zero))
              have hratio := conditionedKernelZeroParameterRatio_monotoneOn_state hb
              have hconst : 0 < Real.exp (-ν' ^ 2 * t / 2) * (ν' * x / Real.sinh (ν' * x)) :=
                mul_pos (Real.exp_pos _) (by positivity)
              have hfactor y (hy : 0 < y) :
                  conditionedPositiveTransitionDensity ν' t x y /
                    conditionedPositiveTransitionDensity 0 t x y =
                       Real.exp (-ν' ^ 2 * t / 2) * (ν' * x / Real.sinh (ν' * x))  *
                        conditionedKernelZeroParameterRatio ν' y := by
                rw [show conditionedPositiveTransitionDensity ν' t x y = (Real.exp (-ν' ^ 2 * t / 2) * (ν' * x / Real.sinh (ν' * x))) * conditionedKernelZeroParameterRatio ν' y * conditionedPositiveTransitionDensity 0 t x y by
                    simp [conditionedPositiveTransitionDensity, conditionedH,
                      conditionedKernelZeroParameterRatio, hb.le, ht, hx, hy, hb.ne']
                    rw [show -(2 * ν' * y) = -2 * (ν' * y) by ring, one_sub_exp_neg_two_mul_eq_two_exp_neg_mul_sinh,
                      show -(2 * ν' * x) = -2 * (ν' * x) by ring, one_sub_exp_neg_two_mul_eq_two_exp_neg_mul_sinh]
                    field_simp [(brownianHeatDensity_sub_pos ht hx hy).ne']
                    conv_lhs => rw [← Real.exp_add]
                    conv_rhs => rw [← Real.exp_add]
                    ring_nf]
                have hzero : 0 < conditionedPositiveTransitionDensity 0 t x y := by
                  simp [conditionedPositiveTransitionDensity, conditionedH, ht, hx, hy]
                  exact sub_pos.mp (brownianHeatDensity_sub_pos ht hx hy)
                field_simp
              intro y₁ hy₁ y₂ hy₂ hy₁₂
              aesop
          · simpa only using (by
                have ha := (lt_of_le_of_ne hν (Ne.symm hνzero))
                have hratio := conditionedKernelParameterRatio_monotoneOn_state ha hνν'
                have hconst : 0 < Real.exp (-((ν' ^ 2 - ν ^ 2) * t / 2) - (ν' - ν) * x) *
                    _ / _ := div_pos (mul_pos (Real.exp_pos _) (conditionedH_pos_of_pos _ hx ha))
                                                       (conditionedH_pos_of_pos _ hx (by linarith))
                have hfactor y (hy : 0 < y) :
                    conditionedPositiveTransitionDensity ν' t x y /
                      conditionedPositiveTransitionDensity ν t x y =
                         Real.exp (-((ν' ^ 2 - ν ^ 2) * t / 2) - (ν' - ν) * x) *
                          conditionedH ν x / conditionedH ν' x  *
                          conditionedKernelParameterRatio ν ν' y := by
                  rw [show conditionedPositiveTransitionDensity ν' t x y = (Real.exp (-((ν' ^ 2 - ν ^ 2) * t / 2) - (ν' - ν) * x) * conditionedH ν x / conditionedH ν' x) * conditionedKernelParameterRatio ν ν' y * conditionedPositiveTransitionDensity ν t x y by
                      have hb  := lt_of_lt_of_le ha hνν'
                      simp [conditionedPositiveTransitionDensity, ha.le, hb.le, ht, hx, hy,
                        show conditionedH ν y = 2 * Real.exp (-ν * y) * Real.sinh (ν * y) by
                          simp only [conditionedH, ite_eq_right (ne_of_gt ha)]
                          grind [mul_assoc, one_sub_exp_neg_two_mul_eq_two_exp_neg_mul_sinh], show conditionedH ν' y = 2 * Real.exp (-ν' * y) * Real.sinh (ν' * y) by
                          simp only [conditionedH, ite_eq_right (ne_of_gt hb)]
                          grind [mul_assoc, one_sub_exp_neg_two_mul_eq_two_exp_neg_mul_sinh], show conditionedH ν x = 2 * Real.exp (-ν * x) * Real.sinh (ν * x) by
                          simp only [conditionedH, ite_eq_right (ne_of_gt ha)]
                          grind [mul_assoc, one_sub_exp_neg_two_mul_eq_two_exp_neg_mul_sinh], show conditionedH ν' x = 2 * Real.exp (-ν' * x) * Real.sinh (ν' * x) by
                          simp only [conditionedH, ite_eq_right (ne_of_gt hb)]
                          grind [mul_assoc, one_sub_exp_neg_two_mul_eq_two_exp_neg_mul_sinh], conditionedKernelParameterRatio]
                      field_simp [(brownianHeatDensity_sub_pos ht hx hy).ne']
                      conv_rhs => rw [← Real.exp_add, ← Real.exp_add]
                      conv_lhs => rw [← Real.exp_add]
                      ring_nf]
                  have hden : 0 < conditionedPositiveTransitionDensity ν t x y := by
                      simp only [conditionedPositiveTransitionDensity, ha.le, ht, hx, hy, and_self, ite_true]
                      exact div_pos
                        (mul_pos (mul_pos (Real.exp_pos _) (brownianHeatDensity_sub_pos ht hx hy))
                          (conditionedH_pos_of_pos _ hy ha))
                        (conditionedH_pos_of_pos _ hx ha)
                  field_simp
                intro y₁ hy₁ y₂ hy₂ hy₁₂
                aesop))) (@probability_cdf_superlevel_nonempty (conditionedPositiveTransitionMeasure ν' t x) (isProbabilityMeasure_conditionedPositiveTransitionMeasure hν' ht hx) u hu1) (@probability_cdf_superlevel_bddBelow_of_zero (conditionedPositiveTransitionMeasure ν t x) (isProbabilityMeasure_conditionedPositiveTransitionMeasure hν ht hx) u hu
                                                     fun z => conditionedPositiveTransitionMeasure_cdf_eq_zero_of_nonpos hν ht hx)

end DOZZ.Proofs
