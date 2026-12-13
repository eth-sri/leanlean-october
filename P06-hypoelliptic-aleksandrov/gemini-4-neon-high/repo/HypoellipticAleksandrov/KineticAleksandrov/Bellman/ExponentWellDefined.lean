module

public import HypoellipticAleksandrov.KineticAleksandrov.Bellman.AngularTailDensity
public import HypoellipticAleksandrov.KineticAleksandrov.Bellman.AnnularNormalizationBounds
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import HypoellipticAleksandrov.KineticAleksandrov.Bellman.AngularDisintegrationLogFactorization
public import HypoellipticAleksandrov.KineticAleksandrov.Bellman.RadialMeasuresComparison
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Order.ConditionallyCompleteLattice.Basic

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov

variable (f : ℝ → ℝ)

section
open MeasureTheory Set
/-- A genuine homogeneous pair produces compatible angular measures, densities and finite
tails. -/
theorem exists_angular_densities_tail (R β : ℝ) (hR : 1 ≤ R) (hβ : 3 ≤ β)
    (μ η : Measure BellmanPuncturedPlane) (hp : IsBellmanAdjointPair 1 R β μ η) :
    ∃ (F H : Measure ℝ) (f h J : ℝ → ℝ),
      (μ.restrict {q | 0 < q.val.1} = bellmanAngularRep β F ∧
        η.restrict {q | 0 < q.val.1} = bellmanAngularRep β H) ∧
      (
      F = volume.withDensity (fun y => ENNReal.ofReal (f y)) ∧
      H = volume.withDensity (fun y => ENNReal.ofReal (h y)) ∧
      LocallyIntegrable f volume ∧ (∀ᵐ y ∂volume, 0 ≤ f y) ∧
      (∀ a b : ℝ, a ≤ b → AbsolutelyContinuousOnInterval h a b) ∧
      (∀ a b : ℝ, a ≤ b → AbsolutelyContinuousOnInterval J a b) ∧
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

/-- Reflection preserves the two-sided density-tail integrability condition. -/
theorem bellmanAngularTail_reflect (β : ℝ) (f : ℝ → ℝ)
    (ht : IntegrableOn (fun y => f y * |y| ^ (β - 4)) {y : ℝ | 2 < |y|} volume) :
    IntegrableOn (fun y => f (-y) * |y| ^ (β - 4)) {y : ℝ | 2 < |y|} volume := by
  have hi := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (Homeomorph.neg ℝ).measurableEmbedding).mpr ht
  have he : (fun y : ℝ => -y) ⁻¹' {y : ℝ | 2 < |y|} = {y : ℝ | 2 < |y|} := by
    ext y
    simp only [mem_preimage, mem_ofPred_eq, abs_neg]
  rw [he] at hi
  apply hi.congr_fun _ (by measurability)
  intro y _
  change f (-y) * |-y| ^ (β - 4) = f (-y) * |y| ^ (β - 4)
  rw [abs_neg]

/-- An almost everywhere comparison on the real line holds after reflection. -/
theorem bellmanAngularComparison_reflect (R : ℝ) (f h : ℝ → ℝ)
    (hc : ∀ᵐ y ∂volume, h y ≤ R * f y) :
    ∀ᵐ y ∂volume, h (-y) ≤ R * f (-y) :=
  (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae hc

/-- A finite angular tail cannot dominate a positive nonintegrable power on a positive half-
line. -/
theorem bellmanAngularTail_not_power_lower_bound (β a c p : ℝ)
    (htail : IntegrableOn (fun y => f y * |y| ^ (β - 4)) {y : ℝ | 2 < |y|} volume)
    (ha : 2 ≤ a) (hc : 0 < c) (hp : -1 ≤ p)
    (hlower : ∀ᵐ y ∂volume.restrict (Ioi a), c * y ^ p ≤ f y * y ^ (β - 4)) : False := by
  have hap : 0 < a := by linarith
  have hi : IntegrableOn (fun y => f y * y ^ (β - 4)) (Ioi a) volume := by
    apply (htail.mono_set (show Ioi a ⊆ {y : ℝ | 2 < |y|} by
      intro y hy; change a < y at hy
      change 2 < |y|
      rw [abs_of_pos (by linarith : 0 < y)]
      linarith)).congr_fun _ measurableSet_Ioi
    intro y hy
    change f y * |y| ^ (β - 4) = f y * y ^ (β - 4)
    rw [abs_of_pos (hap.trans hy)]
  have hpow : IntegrableOn (fun y : ℝ => c * y ^ p) (Ioi a) volume := by
    apply hi.mono' (by fun_prop)
    filter_upwards [hlower, ae_restrict_mem measurableSet_Ioi] with y hy hya
    have hn : 0 ≤ c * y ^ p := mul_nonneg hc.le (Real.rpow_nonneg (hap.trans hya).le _)
    rw [Real.norm_eq_abs, abs_of_nonneg hn]
    exact hy
  have hrpow : IntegrableOn (fun y : ℝ => y ^ p) (Ioi a) volume := by
    have hs := Integrable.const_mul hpow c⁻¹
    change Integrable (fun y : ℝ => y ^ p) (volume.restrict (Ioi a))
    convert! hs using 1
    funext y
    field_simp [hc.ne']
  have he := (integrableOn_Ioi_rpow_iff hap).mp hrpow
  linarith
end

section
open MeasureTheory Set Filter
open scoped Topology
/-- Ellipticity and the finite tail exclude a positive limit of h(y)/y. -/
theorem bellmanAngularTail_no_positive_linear_limit (R β : ℝ) (hR : 1 ≤ R) (hβ : 3 ≤ β)
    (f h : ℝ → ℝ)
    (htail : IntegrableOn (fun y => f y * |y| ^ (β - 4)) {y : ℝ | 2 < |y|} volume)
    (hcomp : ∀ᵐ y ∂volume, h y ≤ R * f y) (L : ℝ) (hL : 0 < L)
    (hlim : Tendsto (fun y => h y / y) atTop (𝓝 L)) : False := by
  have hRp : 0 < R := by linarith
  have he : ∀ᶠ y : ℝ in atTop, L / 2 < h y / y :=
    hlim.eventually (eventually_gt_nhds (by linarith : L / 2 < L))
  obtain ⟨a, ha⟩ := eventually_atTop.mp he
  let b := max 2 a
  have hb : 2 ≤ b := le_max_left _ _
  have hc : 0 < L / (2 * R) := div_pos hL (by positivity)
  apply bellmanAngularTail_not_power_lower_bound f β b (L / (2 * R)) (β - 3)
    htail hb hc (by linarith)
  filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae hcomp] with y hy hcy
  have hyp : 0 < y := by have := (le_max_left 2 a).trans hy.le; linarith
  have hg := ha y ((le_max_right 2 a).trans hy.le)
  have hly := (lt_div_iff₀ hyp).mp hg
  have hfy : (L / (2 * R)) * y ≤ f y := by
    have heq : R * ((L / (2 * R)) * y) = L / 2 * y := by field_simp
    rw [← heq] at hly
    exact le_of_mul_le_mul_left (hly.le.trans hcy) hRp
  have hm := mul_le_mul_of_nonneg_right hfy (Real.rpow_nonneg hyp.le (β - 4))
  have hp : y * y ^ (β - 4) = y ^ (β - 3) := by
    calc
      y * y ^ (β - 4) = y ^ (1 : ℝ) * y ^ (β - 4) := by rw [Real.rpow_one]
      _ = y ^ (1 + (β - 4)) := (Real.rpow_add hyp _ _).symm
      _ = y ^ (β - 3) := by congr 1; ring
  calc
    (L / (2 * R)) * y ^ (β - 3) =
        ((L / (2 * R)) * y) * y ^ (β - 4) := by rw [mul_assoc, hp]
    _ ≤ _ := hm

/-- Finite tails force every negative first moment to vanish once the value and flux at zero
vanish. -/
theorem bellmanAngularFirstMoment_negative_zero (R β : ℝ) (hR : 1 ≤ R) (hβ : 3 ≤ β)
    (f h J : ℝ → ℝ) (hf : LocallyIntegrable f volume)
    (hn : ∀ᵐ z ∂volume, 0 ≤ f z) (hcomp : ∀ᵐ y ∂volume, h y ≤ R * f y)
    (h0 : h 0 = 0) (hj0 : J 0 = 0)
    (he : ∀ y : ℝ, h y = h 0 + J 0 * y - ((β - 2) / 3) * y *
      bellmanAngularFirstMoment f y + ((β - 3) / 3) * bellmanAngularSecondMoment f y)
    (htail : IntegrableOn (fun y => f y * |y| ^ (β - 4)) {y : ℝ | 2 < |y|} volume) :
    ∀ a : ℝ, a < 0 → bellmanAngularFirstMoment f a = 0 := by
  intro a ha
  have hnI := bellmanAngularFirstMoment_nonneg_negative hn ha.le
  by_contra hne
  have hIp := lt_of_le_of_ne hnI (Ne.symm hne)
  have hRp : 0 < R := by linarith
  let b := max 2 (-a)
  have hb : 2 ≤ b := le_max_left _ _
  have hc : 0 < bellmanAngularFirstMoment f a / (3 * R) := div_pos hIp (by positivity)
  apply bellmanAngularTail_not_power_lower_bound (fun y => f (-y)) β b
    (bellmanAngularFirstMoment f a / (3 * R)) (β - 3)
    (bellmanAngularTail_reflect β f htail) hb hc (by linarith)
  have href := bellmanAngularComparison_reflect R f h hcomp
  filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae href] with y hy hcy
  have hyp : 0 < y := by have : 2 < y := hb.trans_lt hy; linarith
  have hya : -y ≤ a := by have := (le_max_right 2 (-a)).trans hy.le; linarith
  have hm := bellmanAngularFirstMoment_negative_mono hf hn (-y) a hya ha.le
  have hl := bellmanAngularDensity_negative_lower β f h J hβ hf hn h0 hj0 he (-y)
    (by linarith)
  have hfy : (bellmanAngularFirstMoment f a / (3 * R)) * y ≤ f (-y) := by
    have hm' := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ y / 3)
    simp only [neg_neg] at hl
    have hl' : (y / 3) * bellmanAngularFirstMoment f a ≤ h (-y) := by
      simpa only [neg_neg] using hm'.trans hl
    apply le_of_mul_le_mul_left (a := R) _ hRp
    have heq : R * ((bellmanAngularFirstMoment f a / (3 * R)) * y) =
        (y / 3) * bellmanAngularFirstMoment f a := by field_simp
    rw [heq]
    exact hl'.trans hcy
  have hm := mul_le_mul_of_nonneg_right hfy (Real.rpow_nonneg hyp.le (β - 4))
  have hp : y * y ^ (β - 4) = y ^ (β - 3) := by
    calc
      y * y ^ (β - 4) = y ^ (1 : ℝ) * y ^ (β - 4) := by rw [Real.rpow_one]
      _ = y ^ (1 + (β - 4)) := (Real.rpow_add hyp _ _).symm
      _ = y ^ (β - 3) := by congr 1; ring
  calc
    (bellmanAngularFirstMoment f a / (3 * R)) * y ^ (β - 3) =
        ((bellmanAngularFirstMoment f a / (3 * R)) * y) * y ^ (β - 4) := by
      rw [mul_assoc, hp]
    _ ≤ _ := hm

/-- A vanishing first moment on the negative half-line forces its density to vanish there. -/
theorem bellmanAngularDensity_negative_zero
    (hf : LocallyIntegrable f volume)
    (hz : ∀ y : ℝ, y < 0 → bellmanAngularFirstMoment f y = 0) :
    ∀ᵐ y ∂volume.restrict (Iio 0), f y = 0 := by
  have hi : LocallyIntegrable (fun z => z * f z) volume := by
    simpa only [pow_one] using bellman_polynomial_locallyIntegrable f hf 1
  have hd := _root_.LocallyIntegrable.ae_hasDerivAt_integral hi
  filter_upwards [ae_restrict_of_ae hd, ae_restrict_mem measurableSet_Iio] with y hdy hy
  have he : bellmanAngularFirstMoment f =ᶠ[𝓝 y] (fun _ => 0) := by
    filter_upwards [isOpen_Iio.mem_nhds hy] with z hz'
    exact hz z hz'
  have heder := he.deriv_eq
  rw [deriv_const] at heder
  have hder : deriv (bellmanAngularFirstMoment f) y = y * f y := (hdy 0).deriv
  rw [hder] at heder
  exact (mul_eq_zero.mp heder).resolve_left hy.ne

/-- A nonnegative angular density bounded below by its value at zero must vanish there. -/
theorem bellmanAngularDensity_zero_at_origin (R β : ℝ) (hR : 1 ≤ R) (hβ : 3 ≤ β)
    (f h : ℝ → ℝ) (hh : 0 ≤ h 0)
    (hcomp : ∀ᵐ y ∂volume, h y ≤ R * f y)
    (hlower : ∀ y : ℝ, 0 < y → h 0 ≤ h y)
    (htail : IntegrableOn (fun y => f y * |y| ^ (β - 4)) {y : ℝ | 2 < |y|} volume) :
    h 0 = 0 := by
  by_contra hn
  have hp := lt_of_le_of_ne hh (Ne.symm hn)
  have hRp : 0 < R := by linarith
  apply bellmanAngularTail_not_power_lower_bound f β 2 (h 0 / R) (β - 4)
    htail le_rfl (div_pos hp hRp) (by linarith)
  filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae hcomp] with y hy hc
  have h0y := hlower y (by have : 2 < y := hy; linarith)
  have hf : h 0 / R ≤ f y := (div_le_iff₀ hRp).mpr (by simpa only [mul_comm] using h0y.trans hc)
  exact mul_le_mul_of_nonneg_right hf (Real.rpow_nonneg (by have : 2 < y := hy; linarith) _)

/-- The first moment tends to zero at the angular origin. -/
theorem bellmanAngularFirstMoment_tendsto_zero
    (hf : LocallyIntegrable f volume) :
    Tendsto (bellmanAngularFirstMoment f) (𝓝 (0 : ℝ)) (𝓝 0) := by
  have hi : LocallyIntegrable (fun z => z * f z) volume := by
    simpa only [pow_one] using bellman_polynomial_locallyIntegrable f hf 1
  have hc := bellman_lebesguePrimitive_continuous _ hi
  change Tendsto (fun y => ∫ z in 0..y, z * f z) (𝓝 (0 : ℝ)) (𝓝 0)
  simpa only [intervalIntegral.integral_same] using hc.tendsto (0 : ℝ)

/-- The normalized second moment tends to zero at the origin without pointwise regularity of
f. -/
theorem bellmanAngularSecondMoment_div_tendsto_zero
    (hf : LocallyIntegrable f volume) (hn : ∀ᵐ z ∂volume, 0 ≤ f z) :
    Tendsto (fun y => bellmanAngularSecondMoment f y / y) (𝓝 (0 : ℝ)) (𝓝 0) := by
  apply squeeze_zero_norm
    (fun y => bellmanAngularSecondMoment_div_norm_le hf hn y)
    (bellmanAngularFirstMoment_tendsto_zero f hf)

/-- Nonnegativity on both sides and the integrated identity force the flux at zero to vanish. -/
theorem bellmanAngularFlux_zero_at_origin (β : ℝ) (f h J : ℝ → ℝ)
    (hf : LocallyIntegrable f volume) (hn : ∀ᵐ z ∂volume, 0 ≤ f z)
    (hh : ∀ y : ℝ, 0 ≤ h y) (h0 : h 0 = 0)
    (he : ∀ y : ℝ, h y = h 0 + J 0 * y - ((β - 2) / 3) * y *
      bellmanAngularFirstMoment f y + ((β - 3) / 3) * bellmanAngularSecondMoment f y) :
    J 0 = 0 := by
  have hI := bellmanAngularFirstMoment_tendsto_zero f hf
  have hM := bellmanAngularSecondMoment_div_tendsto_zero f hf hn
  have ht : Tendsto (fun y => J 0 - ((β - 2) / 3) * bellmanAngularFirstMoment f y +
      ((β - 3) / 3) * (bellmanAngularSecondMoment f y / y)) (𝓝 (0 : ℝ)) (𝓝 (J 0)) := by
    simpa using
      (tendsto_const_nhds.sub (hI.const_mul ((β - 2) / 3))).add
        (hM.const_mul ((β - 3) / 3))
  have heq (y : ℝ) (hy : y ≠ 0) : h y / y =
      J 0 - ((β - 2) / 3) * bellmanAngularFirstMoment f y +
        ((β - 3) / 3) * (bellmanAngularSecondMoment f y / y) := by
    rw [he y, h0]
    field_simp
    ring
  have hp : 0 ≤ J 0 := by
    apply ge_of_tendsto (ht.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [← heq y hy.ne']
    exact div_nonneg (hh y) hy.le
  have hm : J 0 ≤ 0 := by
    apply le_of_tendsto (ht.mono_left (nhdsWithin_le_nhds (s := Iio (0 : ℝ))))
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [← heq y hy.ne]
    exact div_nonpos_of_nonneg_of_nonpos (hh y) hy.le
  exact le_antisymm hm hp

/-- A nonnegative integrated angular solution has zero linear growth at positive infinity. -/
theorem bellmanAngularPositiveTail_limit (R β : ℝ) (hR : 1 ≤ R) (hβ : 3 ≤ β)
    (f h J : ℝ → ℝ) (hf : LocallyIntegrable f volume)
    (hn : ∀ᵐ z ∂volume, 0 ≤ f z) (hh : ∀ y : ℝ, 0 ≤ h y)
    (hcomp : ∀ᵐ y ∂volume, h y ≤ R * f y)
    (he : ∀ y : ℝ, h y = h 0 + J 0 * y - ((β - 2) / 3) * y *
      bellmanAngularFirstMoment f y + ((β - 3) / 3) * bellmanAngularSecondMoment f y)
    (htail : IntegrableOn (fun y => f y * |y| ^ (β - 4)) {y : ℝ | 2 < |y|} volume) :
    ∃ L : ℝ, 0 ≤ L ∧ Tendsto (bellmanAngularFirstMoment f) atTop (𝓝 L) ∧
      Tendsto (fun y => bellmanAngularSecondMoment f y / y) atTop (𝓝 0) ∧
      J 0 = ((β - 2) / 3) * L ∧ ∀ y : ℝ, 0 < y → h 0 ≤ h y := by
  have hi := bellmanAngularFirstMoment_integrable β f h J hβ hf hn hh he
  let L := ∫ z in Ioi 0, z * f z
  have hL := bellmanAngularFirstMoment_total_nonneg f hn
  have hI := bellmanAngularFirstMoment_tendsto f hi
  have hM := bellmanAngularSecondMoment_div_tendsto f hf hi
  have h0 : Tendsto (fun y : ℝ => h 0 / y) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hdiv : Tendsto (fun y => h y / y) atTop (𝓝 (J 0 - ((β - 2) / 3) * L)) := by
    have ht := ((h0.add (tendsto_const_nhds (x := J 0))).sub
      (hI.const_mul ((β - 2) / 3))).add (hM.const_mul ((β - 3) / 3))
    simp at ht
    apply ht.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    rw [he y]
    field_simp
  have hlower : 0 ≤ J 0 - ((β - 2) / 3) * L := by
    apply ge_of_tendsto hdiv
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy
    exact div_nonneg (hh y) hy
  have hz : J 0 - ((β - 2) / 3) * L = 0 := by
    by_contra hne
    have hp := lt_of_le_of_ne hlower (Ne.symm hne)
    exact bellmanAngularTail_no_positive_linear_limit R β hR hβ f h htail hcomp _ hp hdiv
  have hj : J 0 = ((β - 2) / 3) * L := by linarith
  refine ⟨L, hL, hI, hM, hj, ?_⟩
  intro y hy
  have hIy : bellmanAngularFirstMoment f y ≤ L := by
    rw [bellmanAngularFirstMoment, intervalIntegral.integral_of_le hy.le]
    apply setIntegral_mono_set hi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae hn] with z hz hnz
      exact mul_nonneg hz.le hnz
    · exact Eventually.of_forall (fun z hz => hz.1)
  have hMy := bellmanAngularSecondMoment_nonneg hn hy.le
  rw [he y, hj]
  have hc : 0 ≤ (β - 2) / 3 := by linarith
  have hd : 0 ≤ (β - 3) / 3 := by linarith
  have hp := mul_nonneg (mul_nonneg hc hy.le) (sub_nonneg.mpr hIy)
  have hq := mul_nonneg hd hMy
  nlinarith

/-- Actual angular densities of degree at least three satisfy the source positive-tail limit. -/
theorem angular_positive_tail_limit (R β : ℝ) (hR : 1 ≤ R) (hβ : 3 ≤ β)
    (F H : Measure ℝ) (f h J : ℝ → ℝ)
    (hd :
    F = volume.withDensity (fun y => ENNReal.ofReal (f y)) ∧
    H = volume.withDensity (fun y => ENNReal.ofReal (h y)) ∧
    LocallyIntegrable f volume ∧ (∀ᵐ y ∂volume, 0 ≤ f y) ∧
    (∀ a b : ℝ, a ≤ b → AbsolutelyContinuousOnInterval h a b) ∧
    (∀ a b : ℝ, a ≤ b → AbsolutelyContinuousOnInterval J a b) ∧
    (∀ᵐ y ∂volume, f y ≤ h y ∧ h y ≤ R * f y) ∧
    (∀ᵐ y ∂volume, deriv h y = J y - y ^ 2 * f y / 3) ∧
    (∀ᵐ y ∂volume, deriv J y = -(β - 2) / 3 * y * f y))
    (he : ∀ y : ℝ, h y = h 0 + J 0 * y - ((β - 2) / 3) * y *
      bellmanAngularFirstMoment f y + ((β - 3) / 3) * bellmanAngularSecondMoment f y)
    (htail : IntegrableOn (fun y => f y * |y| ^ (β - 4)) {y : ℝ | 2 < |y|} volume) :
    ∃ L : ℝ, 0 ≤ L ∧ Tendsto (bellmanAngularFirstMoment f) atTop (𝓝 L) ∧
      Tendsto (fun y => bellmanAngularSecondMoment f y / y) atTop (𝓝 0) ∧
      J 0 = ((β - 2) / 3) * L ∧ ∀ y : ℝ, 0 < y → h 0 ≤ h y := by
  have hh := bellmanAngularDensity_nonneg hd.2.2.2.2.1 hd.2.2.2.1
    (hd.2.2.2.2.2.2.1.mono (fun _ hx => hx.1))
  exact bellmanAngularPositiveTail_limit R β hR hβ f h J hd.2.2.1 hd.2.2.2.1 hh
    (hd.2.2.2.2.2.2.1.mono (fun _ hx => hx.2)) he htail

/-- At degree at least three, finite tails force the positive angular density and origin flux
to vanish. -/
theorem angular_positive_vanishes (R β : ℝ) (hR : 1 ≤ R) (hβ : 3 ≤ β)
    (F H : Measure ℝ) (f h J : ℝ → ℝ)
    (hd :
    F = volume.withDensity (fun y => ENNReal.ofReal (f y)) ∧
    H = volume.withDensity (fun y => ENNReal.ofReal (h y)) ∧
    LocallyIntegrable f volume ∧ (∀ᵐ y ∂volume, 0 ≤ f y) ∧
    (∀ a b : ℝ, a ≤ b → AbsolutelyContinuousOnInterval h a b) ∧
    (∀ a b : ℝ, a ≤ b → AbsolutelyContinuousOnInterval J a b) ∧
    (∀ᵐ y ∂volume, f y ≤ h y ∧ h y ≤ R * f y) ∧
    (∀ᵐ y ∂volume, deriv h y = J y - y ^ 2 * f y / 3) ∧
    (∀ᵐ y ∂volume, deriv J y = -(β - 2) / 3 * y * f y))
    (he : ∀ y : ℝ, h y = h 0 + J 0 * y - ((β - 2) / 3) * y *
      bellmanAngularFirstMoment f y + ((β - 3) / 3) * bellmanAngularSecondMoment f y)
    (htail : IntegrableOn (fun y => f y * |y| ^ (β - 4)) {y : ℝ | 2 < |y|} volume) :
    h 0 = 0 ∧ J 0 = 0 ∧ (∀ᵐ y ∂volume.restrict (Ioi 0), f y = 0) ∧
      (∀ y : ℝ, 0 < y → h y = 0) := by
  have hf := hd.2.2.1
  have hn := hd.2.2.2.1
  have hac := hd.2.2.2.2.1
  have hfh := hd.2.2.2.2.2.2.1.mono (fun _ hx => hx.1)
  have hcomp := hd.2.2.2.2.2.2.1.mono (fun _ hx => hx.2)
  have hh := bellmanAngularDensity_nonneg hac hn hfh
  obtain ⟨L, _, hI, _, hj, hlower⟩ :=
    angular_positive_tail_limit R β hR hβ F H f h J hd he htail
  have h0 := bellmanAngularDensity_zero_at_origin R β hR hβ f h (hh 0) hcomp hlower htail
  have hj0 := bellmanAngularFlux_zero_at_origin β f h J hf hn hh h0 he
  have hL0 : L = 0 := by
    have hc : 0 < (β - 2) / 3 := by linarith
    rw [hj0] at hj
    nlinarith
  have hi := bellmanAngularFirstMoment_integrable β f h J hβ hf hn hh he
  have htotal : (∫ z in Ioi 0, z * f z) = 0 := by
    have heq := tendsto_nhds_unique hI (bellmanAngularFirstMoment_tendsto f hi)
    linarith
  have hzn : ∀ᵐ z ∂volume.restrict (Ioi 0), 0 ≤ z * f z := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae hn] with z hz hnz
    exact mul_nonneg hz.le hnz
  have hz := (integral_eq_zero_iff_of_nonneg_ae hzn hi).mp htotal
  have hfzero : ∀ᵐ z ∂volume.restrict (Ioi 0), f z = 0 := by
    filter_upwards [hz, ae_restrict_mem measurableSet_Ioi] with z hz hpos
    exact (mul_eq_zero.mp hz).resolve_left hpos.ne'
  have hhzero : h =ᵐ[volume.restrict (Ioi 0)] (fun _ => 0) := by
    filter_upwards [hfzero, ae_restrict_of_ae hcomp] with z hz hc
    rw [hz, mul_zero] at hc
    exact le_antisymm hc (hh z)
  have heq := Measure.eqOn_open_of_ae_eq hhzero isOpen_Ioi
    (bellman_locallyAC_continuous hac).continuousOn continuous_const.continuousOn
  exact ⟨h0, hj0, hfzero, fun y hy => heq hy⟩
end

section
open MeasureTheory Set
/-- At degree at least three every angular pair with actual densities and finite tails
vanishes. -/
theorem bellmanAngularMeasures_eq_zero (R β : ℝ) (hR : 1 ≤ R) (hβ : 3 ≤ β)
    (F H : Measure ℝ) (f h J : ℝ → ℝ)
    (hd :
    F = volume.withDensity (fun y => ENNReal.ofReal (f y)) ∧
    H = volume.withDensity (fun y => ENNReal.ofReal (h y)) ∧
    LocallyIntegrable f volume ∧ (∀ᵐ y ∂volume, 0 ≤ f y) ∧
    (∀ a b : ℝ, a ≤ b → AbsolutelyContinuousOnInterval h a b) ∧
    (∀ a b : ℝ, a ≤ b → AbsolutelyContinuousOnInterval J a b) ∧
    (∀ᵐ y ∂volume, f y ≤ h y ∧ h y ≤ R * f y) ∧
    (∀ᵐ y ∂volume, deriv h y = J y - y ^ 2 * f y / 3) ∧
    (∀ᵐ y ∂volume, deriv J y = -(β - 2) / 3 * y * f y))
    (he : ∀ y : ℝ, h y = h 0 + J 0 * y - ((β - 2) / 3) * y *
      bellmanAngularFirstMoment f y + ((β - 3) / 3) * bellmanAngularSecondMoment f y)
    (htail : IntegrableOn (fun y => f y * |y| ^ (β - 4)) {y : ℝ | 2 < |y|} volume) :
    F = 0 ∧ H = 0 := by
  obtain ⟨h0, hj0, hpos, _⟩ := angular_positive_vanishes R β hR hβ F H f h J hd he htail
  have hf := hd.2.2.1
  have hn := hd.2.2.2.1
  have hcomp := hd.2.2.2.2.2.2.1.mono (fun _ hx => hx.2)
  have hIneg := bellmanAngularFirstMoment_negative_zero R β hR hβ f h J hf hn
    hcomp h0 hj0 he htail
  have hneg := bellmanAngularDensity_negative_zero f hf hIneg
  have hfn : ∀ᵐ y ∂volume, f y = 0 := by
    have hp := (ae_restrict_iff' measurableSet_Ioi).mp hpos
    have hm := (ae_restrict_iff' measurableSet_Iio).mp hneg
    have hne : ∀ᵐ y : ℝ ∂volume, y ≠ 0 := Measure.ae_ne volume 0
    filter_upwards [hp, hm, hne] with y hypos hyneg hyne
    rcases lt_or_gt_of_ne hyne with hy | hy
    · exact hyneg hy
    · exact hypos hy
  have hh := bellmanAngularDensity_nonneg hd.2.2.2.2.1 hn
    (hd.2.2.2.2.2.2.1.mono (fun _ hx => hx.1))
  have hhn : ∀ᵐ y ∂volume, h y = 0 := by
    filter_upwards [hfn, hcomp] with y hy hc
    rw [hy, mul_zero] at hc
    exact le_antisymm hc (hh y)
  constructor
  · rw [hd.1]
    calc
      _ = volume.withDensity (fun _ => (0 : ENNReal)) := by
        apply withDensity_congr_ae
        filter_upwards [hfn] with y hy
        rw [hy, ENNReal.ofReal_zero]
      _ = 0 := withDensity_zero
  · rw [hd.2.1]
    calc
      _ = volume.withDensity (fun _ => (0 : ENNReal)) := by
        apply withDensity_congr_ae
        filter_upwards [hhn] with y hy
        rw [hy, ENNReal.ofReal_zero]
      _ = 0 := withDensity_zero

/-- A homogeneous stationary pair of degree at least three has no mass on positive position. -/
theorem bellmanAdjointPair_positive_position_zero (R β : ℝ) (hR : 1 ≤ R) (hβ : 3 ≤ β)
    (μ η : Measure BellmanPuncturedPlane) (hp : IsBellmanAdjointPair 1 R β μ η) :
    μ {q | 0 < q.val.1} = 0 ∧ η {q | 0 < q.val.1} = 0 := by
  obtain ⟨F, H, f, h, J, hrep, hd, ht⟩ := exists_angular_densities_tail R β hR hβ μ η hp
  have he := angular_integrated R β F H f h J hd
  obtain ⟨hF, hH⟩ := bellmanAngularMeasures_eq_zero R β hR hβ F H f h J hd he ht
  have hμ : μ.restrict {q | 0 < q.val.1} = 0 := by
    rw [hrep.1, hF, bellmanAngularRep, Measure.prod_zero, Measure.map_zero]
  have hη : η.restrict {q | 0 < q.val.1} = 0 := by
    rw [hrep.2, hH, bellmanAngularRep, Measure.prod_zero, Measure.map_zero]
  constructor
  · simpa only [Measure.restrict_apply_univ, Measure.coe_zero, Pi.zero_apply] using
      congrArg (fun ν : Measure BellmanPuncturedPlane => ν univ) hμ
  · simpa only [Measure.restrict_apply_univ, Measure.coe_zero, Pi.zero_apply] using
      congrArg (fun ν : Measure BellmanPuncturedPlane => ν univ) hη

/-- A genuine stationary homogeneous pair of degree at least three is supported on the
position axis. -/
theorem adjoint_vanishes_off_position_axis (R β : ℝ) (hR : 1 ≤ R) (hβ : 3 ≤ β)
    (μ η : Measure BellmanPuncturedPlane) (hp : IsBellmanAdjointPair 1 R β μ η) :
    μ {q | q.val.1 ≠ 0} = 0 ∧ η {q | q.val.1 ≠ 0} = 0 := by
  have hpos := bellmanAdjointPair_positive_position_zero R β hR hβ μ η hp
  have hneg := bellmanAdjointPair_positive_position_zero R β hR hβ
    (Measure.map bellmanReflection μ) (Measure.map bellmanReflection η) hp.reflect
  have hm : MeasurableSet {q : BellmanPuncturedPlane | 0 < q.val.1} := by measurability
  rw [Measure.map_apply bellmanReflection.measurable hm,
    Measure.map_apply bellmanReflection.measurable hm] at hneg
  have he : bellmanReflection ⁻¹' {q : BellmanPuncturedPlane | 0 < q.val.1} =
      {q : BellmanPuncturedPlane | q.val.1 < 0} := by
    ext q
    change (0 < -q.val.1) ↔ q.val.1 < 0
    exact neg_pos
  rw [he] at hneg
  have hunion : {q : BellmanPuncturedPlane | q.val.1 ≠ 0} =
      {q | 0 < q.val.1} ∪ {q | q.val.1 < 0} := by
    ext q
    simp only [mem_ofPred_eq, mem_union]
    exact ⟨fun h => (lt_or_gt_of_ne h).symm, fun h => h.elim LT.lt.ne' LT.lt.ne⟩
  rw [hunion]
  exact ⟨measure_union_null hpos.1 hneg.1, measure_union_null hpos.2 hneg.2⟩

/-- Every degree of a genuine normalized stationary homogeneous Radon pair is below three. -/
theorem admissible_degree_lt_three (R : ℝ) (hR : 1 ≤ R) (β : ℝ)
    (hβ : β ∈ bellmanAdmissibleDegrees R) : β < 3 := by
  by_contra hn
  have hge := le_of_not_gt hn
  obtain ⟨μ, η, hp⟩ := (mem_bellmanAdmissibleDegrees_iff R β).mp hβ
  have haxis := adjoint_vanishes_off_position_axis R β hR hge μ η hp
  have hlo : μ ≤ η := by
    simpa using hp.2.2.2.1
  obtain ⟨hμ, _⟩ := stationary_axis_pair_eq_zero R hR μ η hp.1 hp.2.1 hlo
    hp.2.2.2.2.1 hp.2.2.2.2.2.1 haxis.1
  exact hp.left_ne_zero hμ
end

/-- Proof of the existence and uniqueness of the real least upper bound. -/
theorem existsUnique_bellmanAdjointExponent_aux (ratio : ℝ) (hRatio : 1 ≤ ratio) :
    ∃! β : ℝ, IsLUB (bellmanAdmissibleDegrees ratio) β := by
  have hn : (bellmanAdmissibleDegrees ratio).Nonempty :=
    ⟨2, two_mem_bellmanAdmissibleDegrees ratio hRatio⟩
  have hb : BddAbove (bellmanAdmissibleDegrees ratio) :=
    ⟨3, fun β hβ => (admissible_degree_lt_three ratio hRatio β hβ).le⟩
  have hsup := isLUB_csSup hn hb
  exact ⟨sSup (bellmanAdmissibleDegrees ratio), hsup, fun _ h => h.unique hsup⟩

end HypoellipticAleksandrov.KineticAleksandrov
