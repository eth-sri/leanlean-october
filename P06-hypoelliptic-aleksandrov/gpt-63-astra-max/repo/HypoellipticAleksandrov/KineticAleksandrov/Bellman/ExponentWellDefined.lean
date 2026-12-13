module

public import HypoellipticAleksandrov.KineticAleksandrov.Bellman.AngularTail
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic

/-! # Power lower bounds incompatible with the finite angular tail -/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov

open MeasureTheory Set

/-- A finite angular tail cannot dominate a positive nonintegrable power on a positive half-
line. -/
theorem bellmanAngularTail_not_power_lower_bound (f : ℝ → ℝ) (β a c p : ℝ)
    (htail : IntegrableOn (fun y => f y * |y| ^ (β - 4)) {y : ℝ | 2 < |y|} volume)
    (ha : 2 ≤ a) (hc : 0 < c) (hp : -1 ≤ p)
    (hlower : ∀ᵐ y ∂volume.restrict (Ioi a), c * y ^ p ≤ f y * y ^ (β - 4)) : False := by
  have hap : 0 < a := by linarith
  have hi : IntegrableOn (fun y => f y * y ^ (β - 4)) (Ioi a) volume := by
    apply (htail.mono_set (show Ioi a ⊆ {y : ℝ | 2 < |y|} by
      intro y hy; change a < y at hy
      change 2 < _
      rw [abs_of_pos (by linarith : 0 < y)]
      linarith)).congr_fun _ measurableSet_Ioi
    intro y hy
    change f y * |y| ^ (β - 4) = _
    rw [abs_of_pos (hap.trans hy)]
  have hpow : IntegrableOn (c * · ^ p) (Ioi a) volume := by
    apply hi.mono' (by fun_prop)
    filter_upwards [hlower, ae_restrict_mem measurableSet_Ioi] with y hy hya
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hc.le (Real.rpow_nonneg (hap.trans hya).le _))]
    exact hy
  have he := (integrableOn_Ioi_rpow_iff hap).mp (by
    have hs := Integrable.const_mul hpow c⁻¹
    change Integrable (· ^ p) _
    convert! hs using 1
    funext y
    field_simp [hc.ne'])
  linarith

open Filter
open scoped Topology

/-! # The angular tail rules out a positive linear growth limit -/

/-- Ellipticity and the finite tail exclude a positive limit of h(y)/y. -/
theorem bellmanAngularTail_no_positive_linear_limit (R β : ℝ) (hR : 1 ≤ R) (hβ : 3 ≤ β)
    (f h : ℝ → ℝ)
    (htail : IntegrableOn (fun y => f y * |y| ^ (β - 4)) {y : ℝ | 2 < |y|} volume)
    (hcomp : ∀ᵐ y ∂volume, h y ≤ R * f y) L (hL : 0 < L)
    (hlim : Tendsto (fun y => h y / y) atTop (𝓝 L)) : False := by
  obtain ⟨a, ha⟩ := eventually_atTop.mp (hlim.eventually (eventually_gt_nhds (by linarith : L / 2 < L)))
  apply bellmanAngularTail_not_power_lower_bound f β (max 2 a) (L / (2 * R)) (β - 3)
    htail (le_max_left _ _) (div_pos hL (by positivity)) (by linarith)
  filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae hcomp] with y hy hcy
  have hyp : 0 < y := by have := (le_max_left 2 a).trans hy.le; linarith
  have hly := (lt_div_iff₀ hyp).mp (ha y ((le_max_right 2 a).trans hy.le))
  have hfy := by
    have heq : R * (L / (2 * R) * y) = L / 2 * y := by field_simp
    rw [← heq] at hly
    exact le_of_mul_le_mul_left (hly.le.trans hcy) (by linarith)
  have hm := mul_le_mul_of_nonneg_right hfy (Real.rpow_nonneg hyp.le (β - 4))
  have hp : y * y ^ (β - 4) = y ^ (β - 3) := by
    calc
      y * y ^ (β - 4) = y ^ (1 : ℝ) * y ^ (β - 4) := by simp
      _ = y ^ (1 + (β - 4)) := (Real.rpow_add hyp _ _).symm
      _ = y ^ (β - 3) := by congr 1; ring
  calc
    L / (2 * R) * y ^ (β - 3) =
        L / (2 * R) * y * y ^ (β - 4) := by rw [mul_assoc, hp]
    _ ≤ _ := hm

/-! # Moment inequalities on both sides of zero -/

section
variable {f : ℝ → ℝ}

section
variable (hf : ∀ᵐ z ∂volume, 0 ≤ f z) {y : ℝ} (hy : y ≤ 0)
include hf hy

/-- The oriented second moment is nonpositive on the negative half-line. -/
theorem bellmanAngularSecondMoment_nonpos_negative :
    bellmanAngularSecondMoment f y ≤ 0 := by
  rw [bellmanAngularSecondMoment, intervalIntegral.integral_symm]
  apply neg_nonpos.mpr
  apply intervalIntegral.integral_nonneg_of_ae hy
  filter_upwards [hf] with z hz
  exact mul_nonneg (sq_nonneg z) hz

end

/-- On the negative side minus the second moment is bounded by minus y times the first moment. -/
theorem bellmanAngularSecondMoment_negative_bound
    (hi : LocallyIntegrable f volume) (hf : ∀ᵐ z ∂volume, 0 ≤ f z)
    {y} (hy : y ≤ 0) :
    -bellmanAngularSecondMoment f y ≤ -y * bellmanAngularFirstMoment f y := by
  rw [bellmanAngularSecondMoment, bellmanAngularFirstMoment,
    intervalIntegral.integral_symm,
    intervalIntegral.integral_symm (a := y) (b := 0), neg_neg]
  have he : -y * (-(∫ z in y..0, z * f z)) = ∫ z in y..0, y * (z * f z) := by simp
  rw [he]
  have hfirst := by
    simpa using bellmanAngularMoment_intervalIntegrable hi y 0 1
  apply intervalIntegral.integral_mono_ae_restrict hy
    (bellmanAngularMoment_intervalIntegrable hi y 0 2) (hfirst.const_mul y)
  apply (ae_restrict_iff' measurableSet_Icc).mpr
  filter_upwards [hf] with z hz
  intro hzy
  nlinarith [mul_nonneg (sub_nonneg.mpr hzy.1) (mul_nonneg (neg_nonneg.mpr hzy.2) hz)]

end

/-! # Backward monotonicity and lower bounds for negative angular moments -/

/-! # Reflection of the finite angular tail -/

/-- Reflection preserves the two-sided density-tail integrability condition. -/
theorem bellmanAngularTail_reflect (β : ℝ) (f : ℝ → ℝ)
    (ht : IntegrableOn (fun y => f y * |y| ^ (β - 4)) {y : ℝ | 2 < |y|} volume) :
    IntegrableOn (fun y => f (-y) * |y| ^ (β - 4)) {y : ℝ | 2 < |y|} volume := by
  have hi := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (Homeomorph.neg ℝ).measurableEmbedding).mpr ht
  have he : (-·) ⁻¹' {y : ℝ | 2 < |y|} = {y : ℝ | 2 < |y|} := by simp
  rw [he] at hi
  apply hi.congr_fun _ (by measurability)
  intro y _
  simp

/-! # Vanishing of negative angular moments and densities -/

/-- A vanishing first moment on the negative half-line forces its density to vanish there. -/
theorem bellmanAngularDensity_negative_zero f
    (hf : LocallyIntegrable f volume)
    (hz : ∀ y, y < 0 → bellmanAngularFirstMoment f y = 0) :
    ∀ᵐ y ∂volume.restrict (Iio 0), f y = 0 := by
  filter_upwards [ae_restrict_of_ae (_root_.LocallyIntegrable.ae_hasDerivAt_integral (by
    simpa using bellman_polynomial_locallyIntegrable f hf 1)), ae_restrict_mem measurableSet_Iio] with y hdy hy
  have he : bellmanAngularFirstMoment f =ᶠ[𝓝 y] (fun _ => 0) := by
    filter_upwards [isOpen_Iio.mem_nhds hy] with z hz'
    exact hz z hz'
  have heder := he.deriv_eq
  rw [deriv_const] at heder
  have hder : deriv (bellmanAngularFirstMoment f) y = y * f y := (hdy 0).deriv
  rw [hder] at heder
  exact (mul_eq_zero.mp heder).resolve_left hy.ne

/-! # Finite positive first moments forced by the angular integrated identity -/

/-- A nonnegative angular solution of degree at least three has finite positive first moment. -/
theorem bellmanAngularFirstMoment_integrable β (f h J : ℝ → ℝ)
    (hβ : 3 ≤ β) (hi : LocallyIntegrable f volume)
    (hf : ∀ᵐ z ∂volume, 0 ≤ f z) (hh : ∀ y, 0 ≤ h y)
    (he : ∀ y, h y = h 0 + J 0 * y - ((β - 2) / 3) * y *
      bellmanAngularFirstMoment f y + ((β - 3) / 3) * bellmanAngularSecondMoment f y) :
    IntegrableOn (fun z => z * f z) (Ioi 0) volume := by
  apply integrableOn_Ioi_of_intervalIntegral_norm_bounded (3 * (h 0 + J 0)) 0
    (b := fun y => y) (l := atTop)
  · intro y
    simpa using (bellmanAngularMoment_intervalIntegrable hi 0 y 1).1
  · exact tendsto_id
  · filter_upwards [eventually_ge_atTop 1] with y hy
    have hyp : 0 < y := by linarith
    have hb : bellmanAngularFirstMoment f y ≤ 3 * (h 0 / y + J 0) := by
      have hp : 0 ≤ (β - 3) / 3 := by linarith
      have hb := mul_le_mul_of_nonneg_left (bellmanAngularSecondMoment_le hi hf hyp.le) hp
      have hn := hh y
      rw [he] at hn
      apply le_of_mul_le_mul_right (a := y) _ hyp
      have heq : 3 * (h 0 / y + J 0) * y = 3 * (h 0 + J 0 * y) := by
        field_simp [hyp.ne']
      nlinarith
    have hh0 := hh 0
    have hdiv : h 0 / y ≤ h 0 := by
      apply (div_le_iff₀ hyp).mpr
      nlinarith
    have hn : (∫ z in 0..y, ‖z * f z‖) = bellmanAngularFirstMoment f y := by
      apply intervalIntegral.integral_congr_ae_restrict
      rw [uIoc_of_le hyp.le]
      filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hf] with z hz hfz
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hz.1.le hfz)]
    linarith

/-- The first angular moment converges to the full positive first-moment integral. -/
theorem bellmanAngularFirstMoment_tendsto f
    (hi : IntegrableOn (fun z => z * f z) (Ioi 0) volume) :
    Tendsto (bellmanAngularFirstMoment f) atTop (𝓝 (∫ z in Ioi 0, z * f z)) :=
  intervalIntegral_tendsto_integral_Ioi 0 hi tendsto_id

/-! # Vanishing second moment divided by radius from finite first moment -/

/-- Finite positive first moment forces the second moment divided by y to vanish. -/
theorem bellmanAngularSecondMoment_div_tendsto f
    (_hf : LocallyIntegrable f volume)
    (hi : IntegrableOn (fun z => z * f z) (Ioi 0) volume) :
    Tendsto (fun y => bellmanAngularSecondMoment f y / y) atTop (𝓝 0) := by
  let G := fun y => (Iic y).indicator (fun z => z / y * (z * f z))
  have hbound : ∀ᶠ y : ℝ in atTop, ∀ᵐ z ∂volume.restrict (Ioi 0),
      ‖G y z‖ ≤ ‖z * f z‖ := by
    filter_upwards [eventually_ge_atTop 1] with y hy
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    by_cases hzy : z ≤ y
    · rw [show G y z = z / y * (z * f z) from indicator_of_mem (show z ∈ Iic y from hzy) _]
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hz.le (by linarith))]
      apply mul_le_of_le_one_left (norm_nonneg _)
      bound
    · rw [show G y z = 0 from indicator_of_notMem (show z ∉ Iic y from hzy) _]
      simpa using norm_nonneg (z * f z)
  have ht := tendsto_integral_filter_of_dominated_convergence
    (fun z => ‖z * f z‖) (by
      apply Eventually.of_forall
      intro y
      exact ((measurable_id.div_const y).aestronglyMeasurable.mul
        hi.aestronglyMeasurable).indicator measurableSet_Iic) hbound hi.norm (by
      apply ae_of_all
      intro z
      have he : (G · z) =ᶠ[atTop] (z / · * (z * f z)) := by
        filter_upwards [eventually_ge_atTop z] with y hy
        exact indicator_of_mem (show z ∈ Iic y from hy) _
      simpa using ((tendsto_const_nhds.div_atTop tendsto_id).mul_const (z * f z)).congr' he.symm)
  simp only [integral_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop 1] with y hy
  rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    show Iic y ∩ Ioi 0 = Ioc 0 y from
      Set.ext (fun z => by simp; tauto),
    bellmanAngularSecondMoment, intervalIntegral.integral_of_le (by linarith : 0 ≤ y)]
  rw [← integral_div]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro z _
  ring

/-! # The actual positive-tail limit and its flux normalization -/

/-- A nonnegative integrated angular solution has zero linear growth at positive infinity. -/
theorem bellmanAngularPositiveTail_limit R β (hR : 1 ≤ R) (hβ : 3 ≤ β)
    (f h J : ℝ → ℝ) (hf : LocallyIntegrable f volume)
    (hn : ∀ᵐ z ∂volume, 0 ≤ f z) (hh : ∀ y, 0 ≤ h y)
    (hcomp : ∀ᵐ y ∂volume, h y ≤ R * f y)
    (he : ∀ y, h y = h 0 + J 0 * y - ((β - 2) / 3) * y *
      bellmanAngularFirstMoment f y + ((β - 3) / 3) * bellmanAngularSecondMoment f y)
    (htail : IntegrableOn (fun y => f y * |y| ^ (β - 4)) {y : ℝ | 2 < |y|} volume) :
    ∃ L, 0 ≤ L ∧ Tendsto (bellmanAngularFirstMoment f) atTop (𝓝 L) ∧
      Tendsto (fun y => bellmanAngularSecondMoment f y / y) atTop (𝓝 0) ∧
      J 0 = ((β - 2) / 3) * L ∧ ∀ y, 0 < y → h 0 ≤ h y := by
  have hi := bellmanAngularFirstMoment_integrable β f h J hβ hf hn hh he
  let L := ∫ z in Ioi 0, z * f z
  have hI := bellmanAngularFirstMoment_tendsto f hi
  have hM := bellmanAngularSecondMoment_div_tendsto f hf hi
  have h0 : Tendsto (h 0 / ·) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hdiv : Tendsto (fun y => h y / y) atTop (𝓝 (J 0 - ((β - 2) / 3) * L)) := by
    have ht := ((h0.add (tendsto_const_nhds (x := J 0))).sub
      (hI.const_mul ((β - 2) / 3))).add (hM.const_mul ((β - 3) / 3))
    simp only [zero_add, mul_zero, add_zero] at ht
    apply ht.congr'
    filter_upwards [eventually_gt_atTop 0] with y hy
    rw [he y]
    field_simp
  have hlower := by
    apply ge_of_tendsto hdiv
    filter_upwards [eventually_ge_atTop 0] with y hy
    bound
  have hz : J 0 - (β - 2) / 3 * L = 0 := by
    by_contra hne
    exact bellmanAngularTail_no_positive_linear_limit R β hR hβ f h htail hcomp _
      (lt_of_le_of_ne hlower (Ne.symm hne)) hdiv
  have hj : J 0 = (β - 2) / 3 * L := by linarith
  refine ⟨L, by
      apply integral_nonneg_of_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae hn] with z hz hfz
      exact mul_nonneg hz.le hfz, hI, hM, hj, ?_⟩
  intro y hy
  have hIy : bellmanAngularFirstMoment f y ≤ L := by
    rw [bellmanAngularFirstMoment, intervalIntegral.integral_of_le hy.le]
    apply setIntegral_mono_set hi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae hn] with z hz hnz
      exact mul_nonneg hz.le hnz
    · exact Eventually.of_forall (fun z hz => hz.1)
  rw [he y, hj]
  have hc : 0 ≤ (β - 2) / 3 := by linarith
  have hd : 0 ≤ (β - 3) / 3 := by linarith
  have hp := mul_nonneg (mul_nonneg hc hy.le) (sub_nonneg.mpr hIy)
  have hq := mul_nonneg hd (bellmanAngularSecondMoment_nonneg hn hy.le)
  nlinarith

/-! # The integrated angular identity for the actual density and flux representatives -/

/-! # The positive-tail limit for actual angular densities -/

/-! # Vanishing angular value and flux at the origin -/

/-- The first moment tends to zero at the angular origin. -/
theorem bellmanAngularFirstMoment_tendsto_zero f
    (hf : LocallyIntegrable f volume) :
    Tendsto (bellmanAngularFirstMoment f) (𝓝 0) (𝓝 0) := by
  change Tendsto (fun y => ∫ z in 0..y, z * f z) _ (𝓝 0)
  simpa using (bellman_lebesguePrimitive_continuous _ (by
    simpa using bellman_polynomial_locallyIntegrable f hf 1)).tendsto 0

/-! # Vanishing of the actual angular densities on the positive half-line -/

/-! # Vanishing of both angular measures and the positive-position part -/

section
variable (R β : ℝ) (hR : 1 ≤ R) (hβ : 3 ≤ β)
include hR hβ

/-- At degree at least three every angular pair with actual densities and finite tails
vanishes. -/
theorem bellmanAngularMeasures_eq_zero
    (F H : Measure ℝ) f h J
    (hd :
    F = volume.withDensity (fun y => ENNReal.ofReal (f y)) ∧
    H = volume.withDensity (fun y => ENNReal.ofReal (h y)) ∧
    LocallyIntegrable f volume ∧ (∀ᵐ y ∂volume, 0 ≤ f y) ∧
    (∀ a b, a ≤ b → AbsolutelyContinuousOnInterval h a b) ∧
    (∀ a b, a ≤ b → AbsolutelyContinuousOnInterval J a b) ∧
    (∀ᵐ y ∂volume, f y ≤ h y ∧ h y ≤ R * f y) ∧
    (∀ᵐ y ∂volume, deriv h y = J y - y ^ 2 * f y / 3) ∧
    (∀ᵐ y ∂volume, deriv J y = -(β - 2) / 3 * y * f y))
    (he : ∀ y, h y = h 0 + J 0 * y - ((β - 2) / 3) * y *
      bellmanAngularFirstMoment f y + ((β - 3) / 3) * bellmanAngularSecondMoment f y)
    (htail : IntegrableOn (fun y => f y * |y| ^ (β - 4)) {y : ℝ | 2 < |y|} volume) :
    F = 0 ∧ H = 0 := by
  have hf := hd.2.2.1
  have hn := hd.2.2.2.1
  have hac := hd.2.2.2.2.1
  have hcomp := hd.2.2.2.2.2.2.1.mono (fun _ hx => hx.2)
  have hh := bellmanAngularDensity_nonneg hac hn (hd.2.2.2.2.2.2.1.mono (fun _ hx => hx.1))
  obtain ⟨L, _, hI, _, hj, hlower⟩ := by
    exact bellmanAngularPositiveTail_limit R β hR hβ f h J hd.2.2.1 hd.2.2.2.1
      (bellmanAngularDensity_nonneg hd.2.2.2.2.1 hd.2.2.2.1
        (hd.2.2.2.2.2.2.1.mono (fun _ hx => hx.1)))
      (hd.2.2.2.2.2.2.1.mono (fun _ hx => hx.2)) he htail
  have h0 : h 0 = 0 := by
    by_contra hn
    have hRp : 0 < R := by linarith
    apply bellmanAngularTail_not_power_lower_bound f β 2 (h 0 / R) (β - 4)
      htail le_rfl (div_pos (lt_of_le_of_ne (hh 0) (Ne.symm hn)) hRp) (by linarith)
    filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae hcomp] with y hy hc
    have hf := (div_le_iff₀ hRp).mpr (by simpa only [mul_comm] using
      (hlower y (by have : 2 < y := hy; linarith)).trans hc)
    exact mul_le_mul_of_nonneg_right hf (Real.rpow_nonneg (by have : 2 < y := hy; linarith) _)
  have hj0 := by
    have ht : Tendsto (fun y => J 0 - ((β - 2) / 3) * bellmanAngularFirstMoment f y +
        (β - 3) / 3 * (bellmanAngularSecondMoment f y / y)) (𝓝 0) (𝓝 (J 0)) := by
      simpa using
        (tendsto_const_nhds.sub ((bellmanAngularFirstMoment_tendsto_zero f hf).const_mul ((β - 2) / 3))).add
          ((show Tendsto (fun y => bellmanAngularSecondMoment f y / y) (𝓝 0) (𝓝 0) from by
              apply squeeze_zero_norm
                (fun y => by
                    rcases lt_trichotomy y 0 with hy | hy | hy
                    · have hb := bellmanAngularSecondMoment_negative_bound hf hn hy.le
                      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg_of_nonpos
                        (bellmanAngularSecondMoment_nonpos_negative hn hy.le) hy.le)]
                      apply (div_le_iff_of_neg hy).mpr
                      linarith
                    · subst y
                      simp only [div_zero, norm_zero, bellmanAngularFirstMoment, intervalIntegral.integral_same]
                      exact le_rfl
                    · rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (bellmanAngularSecondMoment_nonneg hn hy.le) hy.le)]
                      exact (div_le_iff₀ hy).mpr (by simpa [mul_comm] using bellmanAngularSecondMoment_le hf hn hy.le))
                (bellmanAngularFirstMoment_tendsto_zero f hf)).const_mul ((β - 3) / 3))
    have heq y (hy : y ≠ 0) : h y / y =
        J 0 - (β - 2) / 3 * bellmanAngularFirstMoment f y +
          (β - 3) / 3 * (bellmanAngularSecondMoment f y / y) := by
      rw [he, h0]
      field_simp
      ring
    have hm : J 0 ≤ 0 := by
      apply le_of_tendsto (ht.mono_left (nhdsWithin_le_nhds (s := Iio (0 : ℝ))))
      filter_upwards [self_mem_nhdsWithin] with y hy
      rw [← heq y hy.ne]
      exact div_nonpos_of_nonneg_of_nonpos (hh y) hy.le
    refine le_antisymm hm ?_
    apply ge_of_tendsto (ht.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [← heq y hy.ne']
    exact div_nonneg (hh y) hy.le
  have hL0 : L = 0 := by nlinarith
  have hi := bellmanAngularFirstMoment_integrable β f h J hβ hf hn hh he
  have hz := (integral_eq_zero_iff_of_nonneg_ae (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae hn] with z hz hnz
    exact mul_nonneg hz.le hnz) hi).mp (by
    have heq := tendsto_nhds_unique hI (bellmanAngularFirstMoment_tendsto f hi)
    linarith)
  have hpos : ∀ᵐ z ∂volume.restrict (Ioi 0), f z = 0 := by
    filter_upwards [hz, ae_restrict_mem measurableSet_Ioi] with z hz hpos'
    exact (mul_eq_zero.mp hz).resolve_left hpos'.ne'
  have hf := hd.2.2.1
  have hn := hd.2.2.2.1
  have hcomp := hd.2.2.2.2.2.2.1.mono (fun _ hx => hx.2)
  have bellmanAngularFirstMoment_negative_zero : ∀ a, a < 0 → bellmanAngularFirstMoment f a = 0 := by
    intro a ha
    by_contra hne
    let b := max 2 (-a)
    have hb : 2 ≤ b := le_max_left _ _
    apply bellmanAngularTail_not_power_lower_bound (fun y => f (-y)) β b
      (bellmanAngularFirstMoment f a / (3 * R)) (β - 3)
      (bellmanAngularTail_reflect β f htail) hb (div_pos (lt_of_le_of_ne
        (by
          rw [bellmanAngularFirstMoment, intervalIntegral.integral_of_ge ha.le]
          apply neg_nonneg.mpr
          apply integral_nonpos_of_ae
          filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hn] with z hz hfz
          exact mul_nonpos_of_nonpos_of_nonneg hz.2 hfz) (Ne.symm hne)) (by positivity)) (by linarith)
    filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae
      ((Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae hcomp)] with y hy hcy
    have hyp : 0 < y := by have : 2 < y := hb.trans_lt hy; linarith
    have hm : bellmanAngularFirstMoment f a ≤ bellmanAngularFirstMoment f (-y) := by
      let y₀ := -y
      have hya : y₀ ≤ a := by have := (le_max_right 2 (-a)).trans hy.le; linarith
      have hi u v := by
        simpa using bellmanAngularMoment_intervalIntegrable hf u v 1
      have he := intervalIntegral.integral_add_adjacent_intervals (hi y₀ a) (hi a 0)
      have hnon : (∫ z in y₀..a, z * f z) ≤ 0 := by
        rw [intervalIntegral.integral_of_le hya]
        apply integral_nonpos_of_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hn] with z hz hfz
        exact mul_nonpos_of_nonpos_of_nonneg (hz.2.trans ha.le) hfz
      rw [bellmanAngularFirstMoment, bellmanAngularFirstMoment,
        intervalIntegral.integral_symm,
        intervalIntegral.integral_symm (a := y₀) (b := 0)]
      linarith
    have hl : -(-y) / 3 * bellmanAngularFirstMoment f (-y) ≤ h (-y) := by
      have hy : (-y) ≤ 0 := by linarith
      have hd : 0 ≤ (β - 3) / 3 := by linarith
      have hm := mul_le_mul_of_nonneg_left (bellmanAngularSecondMoment_negative_bound hf hn hy) hd
      rw [he, h0, hj0]
      nlinarith
    have hfy : bellmanAngularFirstMoment f a / (3 * R) * y ≤ f (-y) := by
      have hm' := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ y / 3)
      simp only [neg_neg] at hl
      apply le_of_mul_le_mul_left (a := R) _ (by linarith)
      have heq : R * (bellmanAngularFirstMoment f a / (3 * R) * y) =
          y / 3 * bellmanAngularFirstMoment f a := by field_simp
      rw [heq]
      exact (hm'.trans hl).trans hcy
    have hm := mul_le_mul_of_nonneg_right hfy (Real.rpow_nonneg hyp.le (β - 4))
    have hp : y * y ^ (β - 4) = y ^ (β - 3) := by
      calc
        y * y ^ (β - 4) = y ^ (1 : ℝ) * y ^ (β - 4) := by simp
        _ = y ^ (1 + (β - 4)) := (Real.rpow_add hyp _ _).symm
        _ = y ^ (β - 3) := by congr 1; ring
    calc
      bellmanAngularFirstMoment f a / (3 * R) * y ^ (β - 3) =
          bellmanAngularFirstMoment f a / (3 * R) * y * y ^ (β - 4) := by
        rw [mul_assoc, hp]
      _ ≤ _ := hm
  have hneg := bellmanAngularDensity_negative_zero f hf
    bellmanAngularFirstMoment_negative_zero
  have hfn : ∀ᵐ y ∂volume, f y = 0 := by
    filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp hpos, (ae_restrict_iff' measurableSet_Iio).mp hneg, Measure.ae_ne volume 0] with y hypos hyneg hyne
    rcases lt_or_gt_of_ne hyne with hy | hy
    · exact hyneg hy
    · exact hypos hy
  constructor
  · rw [hd.1]
    calc
      _ = volume.withDensity (fun _ => 0) := by
        apply withDensity_congr_ae
        filter_upwards [hfn] with y hy
        rw [hy, ENNReal.ofReal_zero]
      _ = 0 := withDensity_zero
  · rw [hd.2.1]
    calc
      _ = volume.withDensity (fun _ => 0) := by
        apply withDensity_congr_ae
        filter_upwards [(by
          filter_upwards [hfn, hcomp] with y hy hc
          rw [hy, mul_zero] at hc
          exact le_antisymm hc ((bellmanAngularDensity_nonneg hd.2.2.2.2.1 hn
            (hd.2.2.2.2.2.2.1.mono (fun _ hx => hx.1))) y))] with y hy
        rw [hy, ENNReal.ofReal_zero]
      _ = 0 := withDensity_zero

/-- A homogeneous stationary pair of degree at least three has no mass on positive position. -/
theorem bellmanAdjointPair_positive_position_zero
    μ η (hp : IsBellmanAdjointPair 1 R β μ η) :
    μ {q | 0 < q.val.1} = 0 ∧ η {q | 0 < q.val.1} = 0 := by
  obtain ⟨F, H, f, h, J, hrep, hd, ht⟩ :
    ∃ (F H : Measure ℝ) (f h J : ℝ → ℝ),
    (μ.restrict {q | 0 < q.val.1} = bellmanAngularRep β F ∧
      η.restrict {q | 0 < q.val.1} = bellmanAngularRep β H) ∧
    (
    F = volume.withDensity (fun y => ENNReal.ofReal (f y)) ∧
    H = volume.withDensity (fun y => ENNReal.ofReal (h y)) ∧
    LocallyIntegrable f volume ∧ (∀ᵐ y ∂volume, 0 ≤ f y) ∧
    (∀ a b, a ≤ b → AbsolutelyContinuousOnInterval h a b) ∧
    (∀ a b, a ≤ b → AbsolutelyContinuousOnInterval J a b) ∧
    (∀ᵐ y ∂volume, f y ≤ h y ∧ h y ≤ R * f y) ∧
    (∀ᵐ y ∂volume, deriv h y = J y - y ^ 2 * f y / 3) ∧
    (∀ᵐ y ∂volume, deriv J y = -(β - 2) / 3 * y * f y)) ∧
    IntegrableOn (fun y => f y * |y| ^ (β - 4)) {y : ℝ | 2 < |y|} volume := by
    obtain ⟨F, H, hrep, hang⟩ := exists_angular_adjoint R β hR hβ μ η hp
    obtain ⟨f, h, J, hd⟩ := angular_has_densities R β hR F H hang
    let : IsFiniteMeasureOnCompacts μ := hp.1.1
    let : IsFiniteMeasureOnCompacts F := hang.1
    exact ⟨F, H, f, h, J, hrep, hd,
      bellmanAngularDensity_tail β μ F hrep.1 f hd.1 hd.2.2.1 hd.2.2.2.1⟩
  have angular_integrated :
    ∀ y, h y = h 0 + J 0 * y - (β - 2) / 3 * y * bellmanAngularFirstMoment f y +
    (β - 3) / 3 * bellmanAngularSecondMoment f y := by
    intro y
    have hJa := bellman_locallyAC_oriented hd.2.2.2.2.2.1 0 y
    have hid : AbsolutelyContinuousOnInterval (fun z => z) 0 y :=
      contDiff_id.contDiffOn.absolutelyContinuousOnInterval
    have hip := hJa.integral_mul_deriv_eq_deriv_mul hid
    simp only [deriv_id'', mul_one, mul_zero, sub_zero] at hip
    have hm : (∫ z in 0..y, deriv J z * z) =
        -((β - 2) / 3) * bellmanAngularSecondMoment f y := by
      calc
        _ = ∫ z in 0..y, -((β - 2) / 3) * (z ^ 2 * f z) := by
          apply intervalIntegral.integral_congr_ae
          filter_upwards [hd.2.2.2.2.2.2.2.2] with z hz
          intro _
          rw [hz]
          ring
        _ = _ := by rw [intervalIntegral.integral_const_mul]; rfl
    rw [hm, show J y = J 0 - (β - 2) / 3 * bellmanAngularFirstMoment f y from by
        have he := (bellman_locallyAC_oriented hd.2.2.2.2.2.1 0 y).integral_deriv_eq_sub
        have hc : (∫ z in 0..y, deriv J z) =
            -((β - 2) / 3) * bellmanAngularFirstMoment f y := by
          calc
            _ = ∫ z in 0..y, -((β - 2) / 3) * (z * f z) := by
              apply intervalIntegral.integral_congr_ae
              filter_upwards [hd.2.2.2.2.2.2.2.2] with z hz
              intro _
              rw [hz]
              ring
            _ = _ := by rw [intervalIntegral.integral_const_mul]; rfl
        linarith] at hip
    have hhe := (bellman_locallyAC_oriented hd.2.2.2.2.1 0 y).integral_deriv_eq_sub
    have hhInt : (∫ z in 0..y, deriv h z) =
        (∫ z in 0..y, J z) - bellmanAngularSecondMoment f y / 3 := by
      calc
        _ = ∫ z in 0..y, J z - z ^ 2 * f z / 3 := by
          apply intervalIntegral.integral_congr_ae
          filter_upwards [hd.2.2.2.2.2.2.2.1] with z hz
          intro _
          exact hz
        _ = _ := by
          rw [intervalIntegral.integral_sub hJa.continuousOn.intervalIntegrable ((bellmanAngularMoment_intervalIntegrable hd.2.2.1 0 y 2).div_const 3),
            intervalIntegral.integral_div]
          rfl
    rw [hhInt, hip] at hhe
    linear_combination -hhe
  obtain ⟨hF, hH⟩ := bellmanAngularMeasures_eq_zero R β hR hβ F H f h J hd
    angular_integrated ht
  have hμ : μ.restrict {q | 0 < q.val.1} = 0 := by
    rw [hrep.1, hF, bellmanAngularRep, Measure.prod_zero, Measure.map_zero]
  have hη : η.restrict {q | 0 < q.val.1} = 0 := by
    grind
  constructor
  · simpa using
      congrArg (· univ) hμ
  · simpa using
      congrArg (· univ) hη

end

/-! # Reflection of the actual punctured position–velocity plane -/

/-- Simultaneous reflection of position and velocity on the punctured plane. -/
def bellmanReflection : BellmanPuncturedPlane ≃ₜ BellmanPuncturedPlane where
  toFun q := ⟨-q.val, by
    change -q.val ≠ (0 : ℝ × ℝ)
    exact neg_ne_zero.mpr q.property⟩
  invFun q := ⟨-q.val, by
    change -q.val ≠ (0 : ℝ × ℝ)
    exact neg_ne_zero.mpr q.property⟩
  left_inv q := by apply Subtype.ext; exact neg_neg _
  right_inv q := by apply Subtype.ext; exact neg_neg _
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

section
variable (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
include hφ

/-- The first reflected test jet changes sign. -/
theorem bellman_reflected_fderiv
    q e :
    fderiv ℝ (fun z => φ (-z)) q e = -fderiv ℝ φ (-q) e := by
  change fderiv ℝ (φ ∘ Neg.neg) q e = _
  rw [((hφ.differentiable (by simp) (-q)).hasFDerivAt.comp q
    (hasFDerivAt_id q).neg).fderiv]
  simp

/-- The second velocity jet of a reflected test retains its sign. -/
theorem bellman_reflected_second_velocity q :
    fderiv ℝ (fun z => fderiv ℝ (fun w => φ (-w)) z (0, 1)) q (0, 1) =
      fderiv ℝ (fun z => fderiv ℝ φ z (0, 1)) (-q) (0, 1) := by
  have he := by
    funext z
    exact bellman_reflected_fderiv φ hφ z (0, 1)
  have hd := (((bellman_contDiff_direction hφ (0, 1)).differentiable (by simp) (-q)).hasFDerivAt.comp q
    (hasFDerivAt_id q).neg).neg
  rw [he]
  change fderiv ℝ (-((fun z => fderiv ℝ φ z (0, 1)) ∘ Neg.neg)) q (0, 1) = _
  rw [hd.fderiv]
  simp

end

/-! # Measure-level homogeneity and Radon properties under simultaneous reflection -/

/-- The pushforward homogeneity formula implies the source measurable-set density degree. -/
theorem bellman_densityDegree_of_map_dilation β μ
    (hm : ∀ r, ∀ hr, Measure.map (bellmanDilation r hr) μ =
      ENNReal.ofReal (r ^ (β - 4)) • μ) : HasBellmanDensityDegree β μ := by
  intro r hr E hE
  let D := bellmanDilationHomeomorph r hr
  have he := congrArg (· (D '' E)) (hm r hr)
  change (Measure.map D μ) (D '' E) = _ at he
  rw [Measure.map_apply D.measurable (D.measurableEmbedding.measurableSet_image.mpr hE), D.injective.preimage_image,
    Measure.smul_apply, smul_eq_mul] at he
  calc
    μ (bellmanDilation r hr '' E) =
        ENNReal.ofReal (r ^ (4 - β)) * ENNReal.ofReal (r ^ (β - 4)) * μ (D '' E) := by
      rw [mul_comm (ENNReal.ofReal (r ^ (4 - β))), bellmanRadial_degreeFactors_cancel β r hr, one_mul]
      rfl
    _ = ENNReal.ofReal (r ^ (4 - β)) * μ E := by rw [mul_assoc, ← he]

/-- Simultaneous reflection preserves every source density degree. -/
theorem HasBellmanDensityDegree.reflect {β} {μ}
    (hμ : HasBellmanDensityDegree β μ) :
    HasBellmanDensityDegree β (Measure.map bellmanReflection μ) := by
  apply bellman_densityDegree_of_map_dilation
  intro r hr
  have he : bellmanDilation r hr ∘ bellmanReflection =
      bellmanReflection ∘ bellmanDilation r hr := by
    funext q
    exact (show bellmanReflection (bellmanDilation r hr q) = bellmanDilation r hr (bellmanReflection q) from by
        apply Subtype.ext
        apply Prod.ext
        · change -(r ^ 3 * q.val.1) = r ^ 3 * (-q.val.1)
          ring
        · change -(r * q.val.2) = r * (-q.val.2)
          ring).symm
  rw [Measure.map_map (measurable_bellmanDilation r hr) bellmanReflection.measurable,
    he, ← Measure.map_map bellmanReflection.measurable (measurable_bellmanDilation r hr),
    hμ.map_dilation, Measure.map_smul _ bellmanReflection.measurable.aemeasurable]

/-- Simultaneous reflection preserves the positive Radon property on the punctured plane. -/
theorem IsBellmanRadon.reflect {μ} (hμ : IsBellmanRadon μ) :
    IsBellmanRadon (Measure.map bellmanReflection μ) := by
  let : IsFiniteMeasureOnCompacts μ := hμ.1
  let : Measure.InnerRegular μ := hμ.2
  exact ⟨bellman_map_homeomorph_finiteOnCompacts bellmanReflection μ,
    Measure.InnerRegular.map bellmanReflection⟩

/-! # Preservation of the stationary adjoint equation under simultaneous reflection -/

/-- Simultaneous position–velocity reflection preserves the stationary adjoint equation. -/
theorem IsBellmanStationaryAdjointPair.reflect {μ η}
    (hpair : IsBellmanStationaryAdjointPair μ η) :
    IsBellmanStationaryAdjointPair (Measure.map bellmanReflection μ)
      (Measure.map bellmanReflection η) := by
  intro φ hφ hc hs
  let ψ := fun q => φ (-q)
  have he := hpair ψ (hφ.comp contDiff_neg) (hc.comp_homeomorph (Homeomorph.neg (ℝ × ℝ))) (by
    intro q hq hzero
    apply hs ((tsupport_comp_subset_preimage φ continuous_neg) hq)
    rw [hzero]
    simp)
  rw [bellmanReflection.measurableEmbedding.integral_map,
    bellmanReflection.measurableEmbedding.integral_map]
  have htransport : (fun q =>
      (bellmanReflection q).val.2 * fderiv ℝ φ (bellmanReflection q).val (1, 0)) =
      (fun q => q.val.2 * fderiv ℝ ψ q.val (1, 0)) := by
    funext q
    change (-q.val.2) * fderiv ℝ φ (-q.val) (1, 0) =
      q.val.2 * fderiv ℝ (fun z => φ (-z)) q.val (1, 0)
    rw [bellman_reflected_fderiv φ hφ]
    ring
  have hvv : (fun q =>
      fderiv ℝ (fderiv ℝ φ · (0, 1)) (bellmanReflection q).val (0, 1)) =
      (fun q => fderiv ℝ (fderiv ℝ ψ · (0, 1)) q.val (0, 1)) := by
    funext q
    exact (bellman_reflected_second_velocity φ hφ q.val).symm
  rw [htransport, hvv]
  exact he

/-! # Vanishing off the position axis at degree at least three -/

/-- A genuine stationary homogeneous pair of degree at least three is supported on the
position axis. -/
theorem adjoint_vanishes_off_position_axis R β (hR : 1 ≤ R) (hβ : 3 ≤ β)
    μ η (hp : IsBellmanAdjointPair 1 R β μ η) :
    μ {q | q.val.1 ≠ 0} = 0 ∧ η {q | q.val.1 ≠ 0} = 0 := by
  have hpos := bellmanAdjointPair_positive_position_zero R β hR hβ μ η hp
  have hneg := bellmanAdjointPair_positive_position_zero R β hR hβ
    (Measure.map bellmanReflection μ) (Measure.map bellmanReflection η) (by
        refine ⟨hp.1.reflect, hp.2.1.reflect, Or.inl ?_, ?_, ?_, hp.2.2.2.2.2.1.reflect,
          hp.2.2.2.2.2.2.1.reflect, hp.2.2.2.2.2.2.2.reflect⟩
        · intro he
          apply hp.left_ne_zero
          apply bellmanReflection.measurableEmbedding.map_injective
          simpa using he
        · have he := Measure.map_mono hp.2.2.2.1 bellmanReflection.measurable
          rwa [Measure.map_smul _ bellmanReflection.measurable.aemeasurable] at he
        · have he := Measure.map_mono hp.2.2.2.2.1 bellmanReflection.measurable
          rwa [Measure.map_smul _ bellmanReflection.measurable.aemeasurable] at he)
  have hm : MeasurableSet {q : BellmanPuncturedPlane | 0 < q.val.1} := by measurability
  rw [Measure.map_apply bellmanReflection.measurable hm,
    Measure.map_apply bellmanReflection.measurable hm] at hneg
  have he : bellmanReflection ⁻¹' {q : BellmanPuncturedPlane | 0 < q.val.1} =
      {q : BellmanPuncturedPlane | q.val.1 < 0} := by
    ext q
    exact neg_pos
  rw [he] at hneg
  have hunion : {q : BellmanPuncturedPlane | q.val.1 ≠ 0} =
      {q | 0 < q.val.1} ∪ {q | q.val.1 < 0} := by
    ext q
    simp only [mem_ofPred_eq, mem_union]
    grind
  rw [hunion]
  exact ⟨measure_union_null hpos.1 hneg.1, measure_union_null hpos.2 hneg.2⟩

/-! # Normal-factor test jets on the position axis -/

section
variable (g : ℝ × ℝ → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
include hg

/-- Multiplication by position has the literal product-rule jet. -/
theorem bellman_position_mul_fderiv (q e : ℝ × ℝ) :
    fderiv ℝ (fun z => z.1 * g z) q e = q.1 * fderiv ℝ g q e + e.1 * g q := by
  have hd := (hasFDerivAt_fst (𝕜 := ℝ) (p := q)).smul
    (hg.differentiable (by simp) q).hasFDerivAt
  change HasFDerivAt (fun z => z.1 * g z) _ q at hd
  rw [hd.fderiv]
  rfl

/-- The second velocity jet retains the normal position factor. -/
theorem bellman_position_mul_second_velocity (q : ℝ × ℝ) :
    fderiv ℝ (fun z => fderiv ℝ (fun w => w.1 * g w) z (0, 1)) q (0, 1) =
      q.1 * fderiv ℝ (fun z => fderiv ℝ g z (0, 1)) q (0, 1) := by
  have he : (fun z => fderiv ℝ (fun w => w.1 * g w) z (0, 1)) =
      (fun z => z.1 * fderiv ℝ g z (0, 1)) := by
    funext z
    rw [bellman_position_mul_fderiv g hg z (0, 1)]
    simp
  rw [he, bellman_position_mul_fderiv _ (bellman_contDiff_direction hg (0, 1))]
  simp

end

/-! # Axis-supported stationarity tested with a normal position factor -/

/-! # An axis-supported stationary compared Radon pair vanishes -/

/-! # Spatial integration by parts for the explicit Kolmogorov Gaussian -/

section
variable {f g : ℝ × ℝ → ℝ}

/-- A continuous factor times a continuous compactly supported test is integrable. -/
theorem bellman_integrable_mul_test
    (hf : Continuous f) (hg : Continuous g) (hc : HasCompactSupport g) :
    Integrable (fun q => f q * g q) :=
  (hf.mul hg).integrable_of_hasCompactSupport hc.mul_left

/-- Integration by parts for smooth functions with a compactly supported right factor. -/
theorem bellman_integral_mul_direction
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hc : HasCompactSupport g) v :
    (∫ q, f q * fderiv ℝ g q v) = -(∫ q, fderiv ℝ f q v * g q) := by
  let : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
  · exact bellman_integrable_mul_test (bellman_contDiff_direction hf v).continuous
      hg.continuous hc
  · exact bellman_integrable_mul_test hf.continuous
      (bellman_contDiff_direction hg v).continuous (hc.fderiv_apply ℝ v)
  · exact bellman_integrable_mul_test hf.continuous hg.continuous hc
  · exact fun q _ => hf.differentiable (by simp) q
  · exact fun q _ => hg.differentiable (by simp) q

end

/-- Spatial transfer of the Kolmogorov generator from the test to the Gaussian. -/
theorem bellmanGaussianKernel_integral_generator t
    φ (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hc : HasCompactSupport φ) :
    (∫ q, bellmanGaussianKernel t q *
      (q.2 * fderiv ℝ φ q (1, 0) +
        fderiv ℝ (fun z => fderiv ℝ φ z (0, 1)) q (0, 1))) =
    ∫ q, (-q.2 * fderiv ℝ (bellmanGaussianKernel t) q (1, 0) +
      fderiv ℝ (fun z => fderiv ℝ (bellmanGaussianKernel t) z (0, 1)) q (0, 1)) *
        φ q := by
  have hk := contDiff_bellmanGaussianKernel t
  have hd q : fderiv ℝ (fun z => z.2 * φ z) q (1, 0) =
      q.2 * fderiv ℝ φ q (1, 0) := by
    rw [fderiv_fun_mul differentiableAt_snd (hφ.differentiable (by simp) q)]
    simp [fderiv_snd]
  have hx := bellman_integral_mul_direction hk (contDiff_snd.mul hφ) hc.mul_left (1, 0)
  simp only [hd] at hx
  have hv := bellman_integral_mul_direction hk (bellman_contDiff_direction hφ (0, 1))
    (hc.fderiv_apply ℝ (0, 1)) (0, 1)
  rw [bellman_integral_mul_direction (bellman_contDiff_direction hk (0, 1)) hφ
    hc (0, 1), neg_neg] at hv
  have hiX : Integrable (fun q => bellmanGaussianKernel t q *
      (q.2 * fderiv ℝ φ q (1, 0))) :=
    bellman_integrable_mul_test hk.continuous
      (continuous_snd.mul (bellman_contDiff_direction hφ (1, 0)).continuous)
      (hc.fderiv_apply ℝ (1, 0)).mul_left
  have hjX : Integrable (fun q => -q.2 * fderiv ℝ (bellmanGaussianKernel t) q (1, 0) *
      φ q) := bellman_integrable_mul_test
        (continuous_snd.neg.mul (bellman_contDiff_direction hk (1, 0)).continuous)
        hφ.continuous hc
  simp only [mul_add, add_mul]
  rw [integral_add hiX (bellman_integrable_mul_test hk.continuous
    (bellman_contDiff_direction (bellman_contDiff_direction hφ (0, 1)) (0, 1)).continuous
    ((hc.fderiv_apply ℝ (0, 1)).fderiv_apply ℝ (0, 1))), integral_add hjX (bellman_integrable_mul_test
    (bellman_contDiff_direction (bellman_contDiff_direction hk (0, 1)) (0, 1)).continuous
    hφ.continuous hc), hx, hv]
  congr 1
  rw [← integral_neg]
  congr 1
  funext q
  ring

/-! # The degree-two stationary adjoint witness from the explicit Kolmogorov Gaussian -/

/-- The actual fundamental measure solves the stationary adjoint identity on punctured tests. -/
theorem bellmanFundamentalMeasure_stationary :
    IsBellmanStationaryAdjointPair bellmanFundamentalMeasure bellmanFundamentalMeasure := by
  intro φ hφ hc hs
  let fx := fun q => q.2 * fderiv ℝ φ q (1, 0)
  let fv := fun q =>
    fderiv ℝ (fderiv ℝ φ · (0, 1)) q (0, 1)
  have hcx : HasCompactSupport fx := (hc.fderiv_apply ℝ (1, 0)).mul_left
  have hcv :=
    (hc.fderiv_apply ℝ (0, 1)).fderiv_apply ℝ (0, 1)
  have hx : Continuous fx := continuous_snd.mul
    (bellman_contDiff_direction hφ (1, 0)).continuous
  have hv :=
    (bellman_contDiff_direction (bellman_contDiff_direction hφ (0, 1)) (0, 1)).continuous
  have hsx : tsupport fx ⊆ {q | q ≠ (0, 0)} :=
    tsupport_mul_subset_right.trans ((tsupport_fderiv_apply_subset ℝ (1, 0)).trans hs)
  have hsv :=
    (tsupport_fderiv_apply_subset ℝ (0, 1)).trans
      ((tsupport_fderiv_apply_subset ℝ (0, 1)).trans hs)
  rw [← integral_add (bellman_integrable_fundamental_test hx hcx hsx) (bellman_integrable_fundamental_test hv hcv hsv)]
  rw [bellmanFundamentalMeasure_integral_test (f := fun q => fx q + fv q) (hx.add hv) (hcx.add hcv)
    ((tsupport_add fx fv).trans (union_subset hsx hsv))]
  have heq (t : BellmanPositiveTime) (q : ℝ × ℝ) :
      -q.2 * fderiv ℝ (bellmanGaussianKernel t) q (1, 0) +
        fderiv ℝ (fderiv ℝ (bellmanGaussianKernel t) · (0, 1)) q (0, 1) =
      bellmanGaussianTimeCoefficient t.val q * bellmanGaussianKernel t q := by
    rw [bellmanGaussianKernel_fderiv_position, bellmanGaussianKernel_fderiv_velocity_twice]
    dsimp [bellmanGaussianTimeCoefficient]
    field_simp [ne_of_gt t.property]
    ring
  change (∫ t : BellmanPositiveTime, (∫ q : ℝ × ℝ, bellmanGaussianKernel t q *
    (q.2 * fderiv ℝ φ q (1, 0) +
      fderiv ℝ (fderiv ℝ φ · (0, 1)) q (0, 1)))
    ∂bellmanPositiveTimeVolume) = 0
  simp_rw [bellmanGaussianKernel_integral_generator _ φ hφ hc, heq]
  have he : MeasurableEmbedding (Subtype.val : BellmanPuncturedPlane → ℝ × ℝ) :=
    MeasurableEmbedding.subtype_coe isOpen_compl_singleton.measurableSet
  have heq t :
      (∫ q : ℝ × ℝ, (bellmanGaussianTimeCoefficient t.val q *
        bellmanGaussianKernel t q) * φ q) =
      ∫ q : BellmanPuncturedPlane, (bellmanGaussianTimeCoefficient t.val q.val *
        bellmanGaussianKernel t q.val) * φ q.val ∂bellmanPuncturedVolume := by
    rw [← map_bellmanPuncturedVolume_coe, he.integral_map]
  simp_rw [heq]
  rw [integral_integral_swap (bellman_integrable_gaussian_timeDerivative_test hφ.continuous hc hs)]
  simp [integral_mul_const, integral_bellmanGaussianTimeDerivative_eq_zero, zero_mul,
    integral_zero]

/-- The explicit Gaussian fundamental measure supplies the degree-two witness at every ratio. -/
theorem two_mem_bellmanAdmissibleDegrees R (hR : 1 ≤ R) :
    2 ∈ bellmanAdmissibleDegrees R := by
  rw [mem_bellmanAdmissibleDegrees_iff]
  refine ⟨bellmanFundamentalMeasure, bellmanFundamentalMeasure,
    bellmanFundamentalMeasure_radon, bellmanFundamentalMeasure_radon,
    Or.inl (by
        intro h
        have hs : Function.support bellmanFundamentalDensity = univ := by
          apply eq_univ_of_forall
          intro q
          exact (bellmanFundamentalDensity_pos q).ne'
        refine ((lintegral_pos_iff_support measurable_bellmanFundamentalDensity).mpr
          (show 0 < bellmanPuncturedVolume (Function.support bellmanFundamentalDensity) by
            rw [hs, bellmanPuncturedVolume_univ]; exact ENNReal.zero_lt_top)).ne' ?_
        simpa [bellmanFundamentalMeasure] using
            congrArg (· univ) h), ?_, ?_,
    bellmanFundamentalMeasure_stationary, bellmanFundamentalMeasure_densityDegree,
    bellmanFundamentalMeasure_densityDegree⟩
  · simp
  · calc
      bellmanFundamentalMeasure = (1 : ENNReal) • bellmanFundamentalMeasure := by simp
      _ ≤ ENNReal.ofReal R • bellmanFundamentalMeasure := by
        gcongr
        simpa using ENNReal.ofReal_le_ofReal hR

/-! # Exclusion of every admissible density degree at least three -/

/-- Every degree of a genuine normalized stationary homogeneous Radon pair is below three. -/
theorem admissible_degree_lt_three R (hR : 1 ≤ R) β
    (hβ : β ∈ bellmanAdmissibleDegrees R) : β < 3 := by
  by_contra hn
  obtain ⟨μ, η, hp⟩ := (mem_bellmanAdmissibleDegrees_iff R β).mp hβ
  obtain ⟨hμ, _⟩ : μ = 0 ∧ η = 0 := by
    have haxis := (adjoint_vanishes_off_position_axis R β hR (le_of_not_gt hn) μ η hp).1
    let : IsFiniteMeasureOnCompacts μ := hp.1.1
    let : Measure.InnerRegular μ := hp.1.2
    have hηaxis := by
      have he := hp.2.2.2.2.1 {q | q.val.1 ≠ 0}
      rw [Measure.smul_apply, smul_eq_mul, haxis, mul_zero] at he
      exact le_antisymm he bot_le
    have hzero : μ = 0 := by
      apply Measure.support_eq_empty_iff.mp
      rw [eq_empty_iff_forall_notMem]
      intro q
      by_cases hqx : q.val.1 = 0
      · obtain ⟨χ, hsχ, hcχ, hχ, hrχ, hχq⟩ :=
          exists_contDiff_tsupport_subset (n := (⊤)) ((isClosed_singleton.isOpen_compl).mem_nhds q.property)
        let w := fun p => p.2 ^ 2 * χ p
        have hw := (continuous_snd.pow 2).mul hχ.continuous
        have ha := (integral_eq_zero_iff_of_nonneg_ae (by
          apply ae_of_all
          intro p
          exact mul_nonneg (sq_nonneg p.val.2) (hrχ ⟨p.val, rfl⟩).1)
          ((hw.comp continuous_subtype_val).integrable_of_hasCompactSupport
            (bellman_test_compact_subtype hcχ.mul_left (tsupport_mul_subset_right.trans hsχ)))).mp
          (by
            let g := fun q => q.2 * χ q
            let φ := fun q => q.1 * g q
            have hg := contDiff_snd.mul hχ
            have he := hp.2.2.2.2.2.1 φ (contDiff_fst.mul hg) (hcχ.mul_left).mul_left (tsupport_mul_subset_right.trans (tsupport_mul_subset_right.trans hsχ))
            have h1 : (∫ q : BellmanPuncturedPlane,
                q.val.2 * fderiv ℝ φ q.val (1, 0) ∂μ) =
                ∫ q : BellmanPuncturedPlane, q.val.2 ^ 2 * χ q.val ∂μ := by
              apply integral_congr_ae
              filter_upwards [haxis] with q hq
              rw [bellman_position_mul_fderiv g hg, hq]
              ring
            have h2 : (∫ q : BellmanPuncturedPlane,
                fderiv ℝ (fderiv ℝ φ · (0, 1)) q.val (0, 1) ∂η) = 0 := by
              calc
                _ = ∫ _q : BellmanPuncturedPlane, (0 : ℝ) ∂η := by
                  apply integral_congr_ae
                  filter_upwards [hηaxis] with q hq
                  rw [bellman_position_mul_second_velocity g hg, hq, zero_mul]
                _ = 0 := integral_zero _ _
            rw [h1, h2, add_zero] at he
            exact he)
        refine Measure.notMem_support_iff_exists.mpr ⟨({p | w p.val ≠ 0}),
          (isOpen_ne_fun (hw.comp continuous_subtype_val) continuous_const).mem_nhds ?_, (ae_iff.mp ha)⟩
        change q.val.2 ^ 2 * χ q.val ≠ 0
        rw [hχq, mul_one]
        exact pow_ne_zero 2 (by
          intro hv
          apply q.property
          exact Prod.ext hqx hv)
      · exact Measure.notMem_support_iff_exists.mpr
          ⟨{p | p.val.1 ≠ 0}, (isOpen_ne_fun (continuous_fst.comp continuous_subtype_val) continuous_const).mem_nhds hqx, haxis⟩
    refine ⟨hzero, le_antisymm ?_ bot_le⟩
    simpa [hzero] using hp.2.2.2.2.1
  exact hp.left_ne_zero hμ

/-! # The unique real supremum of genuine Bellman adjoint degrees -/

/-- Proof of the existence and uniqueness of the real least upper bound. -/
theorem existsUnique_bellmanAdjointExponent ratio (hRatio : 1 ≤ ratio) :
    ∃! β, IsLUB (bellmanAdmissibleDegrees ratio) β := by
  have hsup := isLUB_csSup ⟨2, two_mem_bellmanAdmissibleDegrees ratio hRatio⟩ ⟨3, fun β hβ => (admissible_degree_lt_three ratio hRatio β hβ).le⟩
  exact ⟨sSup (bellmanAdmissibleDegrees ratio), hsup, fun _ h => h.unique hsup⟩

end HypoellipticAleksandrov.KineticAleksandrov
