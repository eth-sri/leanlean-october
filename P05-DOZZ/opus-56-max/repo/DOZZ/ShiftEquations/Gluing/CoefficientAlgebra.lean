module

public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.GFFStructure.CirclePotential
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.RingTheory.Complex
import DOZZ.GMC.FieldGaussianCommonScalar
public import DOZZ.GFF.Potential
public import DOZZ.GMC.SharpMoments.SeibergWeight
import DOZZ.GFFStructure.CircleCovariance
import DOZZ.GFFStructure.AnnularWeakLimit
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import DOZZ.GFFStructure.AnnularCircleEnergy
public import DOZZ.GFFStructure.MarkovCommonEvents
import DOZZ.GFFStructure.GaussianClosure
import DOZZ.GMC.Moments.InversionMixedCovariance
import DOZZ.GMC.FieldChaosConstantTrick
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology Metric ProbabilityTheory
open scoped ENNReal NNReal

namespace DOZZ.Proofs

/-- The affine metric defect `d(y) = log|a y + b|₊ − log|y|₊ − ½ log|a|`. -/
def affineDefect (a b : ℂ) (y : ℂ) : ℝ :=
  Real.log (normPlus (a * y + b)) - Real.log (normPlus y) - Real.log ‖a‖ / 2

variable (c : ℂ) {a : ℂ} (b d : ℂ) (ha : a ≠ 0) (y : ℂ) {y' : ℂ} (z : ℂ) (r : ℝ)

include ha in
/-- The equator kernel changes by the defect at both points under an affine map. -/
theorem gffKernel_affine (hyy : y ≠ y') :
    gffKernel (a * y + b) (a * y' + b) =
      gffKernel y y' + affineDefect a b y + affineDefect a b y' := by
  unfold gffKernel affineDefect
  rw [show  a * y + b  - (a * y' + b) = a * (y - y') by ring, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr ha) (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hyy))]
  ring

/-- The affine metric defect is continuous. -/
theorem continuous_affineDefect : Continuous (affineDefect a b) := ((continuous_log_normPlus.comp (by fun_prop)).sub continuous_log_normPlus).sub continuous_const

/-- The pinning weight is at most multiplied by `‖c‖ + ‖d‖ + 1` under `z ↦ c z + d`. -/
theorem AffineKernel.normPlus_affine_le :
    normPlus (c * z + d) ≤ (‖c‖ + ‖d‖ + 1) * normPlus z := by
  have hz1 : 1 ≤ normPlus z := le_max_left ..
  have hz2 : _ ≤ normPlus z := le_max_right ..
  have hc := norm_nonneg c
  have hd := norm_nonneg d
  refine max_le ?_ ?_
  · nlinarith
  · calc _ ≤ ‖c‖ * ‖z‖ + ‖d‖ := (norm_add_le _ _).trans_eq (by simp)
      _ ≤ _ := by nlinarith

/-- Logarithmic form of `normPlus_affine_le`. -/
theorem AffineKernel.log_normPlus_affine_le :
    Real.log (normPlus (c * z + d)) ≤
      Real.log (‖c‖ + ‖d‖ + 1) + Real.log (normPlus z) := by
  have hz : 0 < normPlus z := lt_of_lt_of_le one_pos (le_max_left ..)
  have hK : 0 < ‖c‖ + ‖d‖ + 1 := by positivity
  rw [← Real.log_mul hK.ne' hz.ne']
  exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left ..)) (AffineKernel.normPlus_affine_le ..)

/-- The logarithmic growth constant of `z ↦ c z + d` is nonnegative. -/
theorem AffineKernel.log_affine_const_nonneg : 0 ≤ Real.log (‖c‖ + ‖d‖ + 1) :=
  Real.log_nonneg (by grind [norm_nonneg])

/-- Rotating the parameter of a `2π`-periodic map preserves the pushforward of arclength. -/
theorem AffineKernel.map_restrict_Ioc_add_periodic {β : Type*} [MeasurableSpace β] {g : ℝ → β} (hg : Measurable g) (hper : Function.Periodic g (2 * Real.pi)) {φ : ℝ} :
    (volume.restrict (Ioc 0 (2 * Real.pi))).map (fun θ => g (θ + φ)) =
      (volume.restrict (Ioc 0 (2 * Real.pi))).map g := by
  have hgφ : Measurable  fun θ => g _  := hg.comp (measurable_add_const φ)
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply hgφ hs, Measure.map_apply hg hs, Measure.restrict_apply (hgφ hs),
    Measure.restrict_apply (hg hs)]
  have : VAddInvariantMeasure (AddSubgroup.zmultiples (2 * Real.pi)) ℝ volume :=
    ⟨fun c s _ => measure_preimage_add ..⟩
  rw [show (fun θ => g _) ⁻¹' s ∩ Ioc 0 _ =
      (fun θ => θ + φ) ⁻¹' (g ⁻¹' s ∩ Ioc φ (φ + 2 * Real.pi)) by grind, measure_preimage_add_right]
  have h := (isAddFundamentalDomain_Ioc Real.two_pi_pos φ).measure_set_eq
    (isAddFundamentalDomain_Ioc Real.two_pi_pos 0) (hg hs) (by
      grind [hper.map_vadd_zmultiples])
  grind

include ha

/-- Affine images of circle measures are circle measures. -/
theorem circleMeasure_map_affine :
    (circleMeasure y r).map (fun u => a * u + b) =
      circleMeasure (a * y + b) (r - Real.log ‖a‖) := by
  have hmeas : Measurable  fun u  => a * u + b  := by fun_prop
  rw [circleMeasure, circleMeasure, Measure.map_smul _ hmeas.aemeasurable,
    Measure.map_map hmeas (by fun_prop), show Real.exp (-(r - Real.log ‖a‖)) = ‖a‖ * Real.exp (-r) by simp [sub_eq_add_neg, Real.exp_add, Real.exp_log (norm_pos_iff.mpr ha)]]
  congr 1
  rw [show (fun u  => a * u + b) ∘ circleMap y _ =
      fun θ => circleMap .. by
      funext θ
      show a * circleMap .. + b = circleMap (a * y + b) (‖a‖ *  Real.exp (-r) ) (θ + Complex.arg a)
      have h := Complex.norm_mul_exp_arg_mul_I a
      simp only [circleMap]
      push_cast
      grind [add_mul, Complex.exp_add]]
  exact AffineKernel.map_restrict_Ioc_add_periodic (by fun_prop) (periodic_circleMap _ _)

end DOZZ.Proofs

section

open MeasureTheory TopologicalSpace

open scoped Distributions ContDiff

namespace DOZZ.Proofs

/-- The affine homeomorphism `y ↦ a y + b` of the plane, for `a ≠ 0`. -/
def affinePushHomeo (a b : ℂ) (ha : a ≠ 0) : ℂ ≃ₜ ℂ where
  toFun y := a * y + b
  invFun x := (x - b) / a
  left_inv y := by field_simp; ring
  right_inv x := by field_simp; ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Change of variables for the affine map `y ↦ a y + b` on the plane, for every real function. -/
theorem affinePush_integral_comp (a b : ℂ) (ha : a ≠ 0) (G : ℂ → ℝ) :
    ∫ y, G (a * y + b) = (‖a‖ ^ 2)⁻¹ * ∫ x, G x := by
  have h := (affinePushHomeo a b ha).measurableEmbedding.integral_map (μ := volume) G
  have hφ : ⇑(affinePushHomeo a b ha) = fun y => _ + b := rfl
  rw [hφ, show Measure.map .. = ENNReal.ofReal (‖a‖ ^ 2)⁻¹ • volume by
      have hdet : LinearMap.det (Algebra.lmul ℝ ℂ a) = ‖a‖ ^ 2 := by
        rw [← Algebra.norm_apply, Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq]
      have hpos : 0 < ‖a‖ ^ 2 := by positivity
      have hcomp : (fun y  => _ + b) = (fun z  => z + b) ∘  fun y  => a * y  := rfl
      rw [hcomp, ← Measure.map_map (measurable_add_const b) (measurable_const_mul a), show Measure.map _ volume =
          ENNReal.ofReal _ • volume by
          have := Measure.map_linearMap_addHaar_eq_smul_addHaar volume
            (f := (Algebra.lmul ℝ ℂ a : ℂ →ₗ[ℝ] ℂ)) (by grind)
          rw [hdet, abs_of_nonneg (inv_nonneg.mpr hpos.le)] at this
          assumption,
        Measure.map_smul _ (by fun_prop),
        Measure.IsAddRightInvariant.map_add_right_eq_self  b], integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul] at h
  grind

/-- The `i`-th derivative of the pushforward `x ↦ ‖a‖⁻² f ((x - b) / a)` of a smooth function is
bounded by `‖a‖⁻² ‖a⁻¹‖ ^ i` times the `i`-th derivative of `f` at the pulled-back point. -/
theorem affinePush_norm_iteratedFDeriv_le (a b : ℂ) {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (i : ℕ)
    (x : ℂ) :
    ‖iteratedFDeriv ℝ i (fun x => (‖a‖ ^ 2)⁻¹ * f ((x - b) / a)) x‖ ≤
      (‖a‖ ^ 2)⁻¹ * ‖a⁻¹‖ ^ i * ‖iteratedFDeriv ℝ i f ((x - b) / a)‖ := by
  set L : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ a⁻¹ with hL
  have hLapp y : L y = y / a := by simp [hL, div_eq_inv_mul]
  have hfL  := hf.comp L.contDiff
  have hdiff : ContDiffAt ℝ i (fun z => (f ∘ L) (z - b)) x :=
    ((hfL.comp (contDiff_id.sub contDiff_const)).contDiffAt).of_le (by simp)
  rw [show (fun x  => (‖a‖ ^ 2)⁻¹ * f _) =
      fun x => (‖a‖ ^ 2)⁻¹ • (f ∘ L) (x - b) by
      funext x
      simp [hLapp], iteratedFDeriv_const_smul_apply' hdiff, iteratedFDeriv_comp_sub, L.iteratedFDeriv_comp_right hf (x - b)  (by simp), norm_smul,
    Real.norm_of_nonneg (by positivity), hLapp]
  calc
    _
        ≤ (‖a‖ ^ 2)⁻¹ * (‖iteratedFDeriv ℝ i f ((x - b) / a)‖ * ∏ _ : Fin i, ‖L‖) := by
          gcongr
          exact ContinuousMultilinearMap.norm_compContinuousLinearMap_le ..
    _ ≤ (‖a‖ ^ 2)⁻¹ * (‖iteratedFDeriv ℝ i f ((x - b) / a)‖ * ‖a⁻¹‖ ^ i) := by
          simp_all
    _ = _ := by ring

/-- The image of a compact set `K` under the affine map `y ↦ a y + b`, as a compact set. -/
def affinePushCompacts (a b : ℂ) (K : Compacts ℂ) : Compacts ℂ :=
  K.map (fun y : ℂ => a * y + b) (by fun_prop)

/-- The underlying set of `affinePushCompacts a b K` is the image of `K`. -/
theorem affinePushCompacts_coe (a b : ℂ) (K : Compacts ℂ) :
     affinePushCompacts a b K  = (fun y  => a * y + b) '' K :=
  Compacts.coe_map _ _

/-- A point outside the image of `K` has its pullback `(x - b) / a` outside `K`. -/
theorem affinePush_notMem_of_notMem_image (a b : ℂ) (ha : a ≠ 0) (K : Compacts ℂ) {x : ℂ}
    (hx : x ∉ (affinePushCompacts a b K : Set ℂ)) : (x - b) / a ∉ (K : Set ℂ) := by
  grind [affinePushCompacts_coe]

/-- Pushforward by `y ↦ a y + b` as a continuous linear map from the test functions supported in a
compact set `K` to those supported in the image of `K`. -/
def affinePushSupportedCLM (a b : ℂ) (ha : a ≠ 0) (K : Compacts ℂ) :
    𝓓_{K}(ℂ, ℝ) →L[ℝ] 𝓓_{affinePushCompacts a b K}(ℂ, ℝ) :=
  ContDiffMapSupportedIn.mkCLM ℝ (fun f x => (‖a‖ ^ 2)⁻¹ * f ((x - b) / a))
    (fun f g x => by simp [mul_add])
    (fun c f x => by simp [mul_left_comm])
    (fun f => contDiff_const.mul (f.contDiff.comp ((contDiff_id.sub contDiff_const).div_const a)))
    (fun f x hx => by
      have := f.zero_on_compl (affinePush_notMem_of_notMem_image a b ha K hx)
      simp [this])
    (fun i _ => ⟨{i}, (‖a‖ ^ 2)⁻¹ * ‖a⁻¹‖ ^ i, by positivity, fun f x _ => by
      refine (affinePush_norm_iteratedFDeriv_le a b f.contDiff i x).trans ?_
      rw [Finset.sup_singleton]
      gcongr
      exact ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℝ⟩)

/-- The pushforward `x ↦ ‖a‖⁻² f ((x - b) / a)` of a test function, as a test function, for
`a ≠ 0`. -/
def affinePushOfNeZero (a b : ℂ) (ha : a ≠ 0) (f : TestFn) : TestFn :=
  ⟨fun x => (‖a‖ ^ 2)⁻¹ * f ((x - b) / a),
    contDiff_const.mul (f.contDiff.comp ((contDiff_id.sub contDiff_const).div_const a)),
    (f.hasCompactSupport.comp_homeomorph (affinePushHomeo a b ha).symm).mul_left,
    fun _ _ => trivial⟩

/-- The pushforward by `y ↦ a y + b`, for `a ≠ 0`, as a continuous linear map of test functions. -/
def affinePushTestFnAux (a b : ℂ) (ha : a ≠ 0) : TestFn →L[ℝ] TestFn :=
  TestFunction.limitCLM ℝ (affinePushOfNeZero a b ha)
    (fun K _ => TestFunction.ofSupportedInCLM ℝ (fun _ _ => trivial) ∘L
      affinePushSupportedCLM a b ha K)
    (fun _ _ _ => by ext x; rfl)

open scoped Classical in
/-- Pushforward of a test function by `y ↦ a y + b`, normalized by the Jacobian:
`(affinePushTestFn a b f) x = ‖a‖⁻² f((x - b)/a)` for `a ≠ 0` (and `0` for `a = 0`). -/
def affinePushTestFn (a b : ℂ) : TestFn →L[ℝ] TestFn :=
  if ha : a = 0 then 0 else affinePushTestFnAux a b ha

/-- Change of variables: pairing the pushforward with `g` is pairing `f` with `g ∘ (a · + b)`. -/
theorem integral_affinePushTestFn_mul (a b : ℂ) (ha : a ≠ 0) (f : TestFn) (g : ℂ → ℝ) :
    ∫ x, affinePushTestFn a b f x * g x = ∫ y, f y * g (a * y + b) := by
  have hc : (‖a‖ ^ 2)⁻¹ ≠ 0 := by positivity
  have h := affinePush_integral_comp a b ha fun x => affinePushTestFn a b f x * g x
  have hy : ∀ y, affinePushTestFn a b f (a * y + b) * _ =
      _⁻¹ * (f y * g (a * y + b)) := fun y => by
    rw [show ∀ (f : TestFn) (x : ℂ), affinePushTestFn a b f x = (‖a‖ ^ 2)⁻¹ * f ((x - b) / a) by
        intro f x
        have h : affinePushTestFn a b = _ := dite_eq_right ha
        rw [h]
        rfl, add_sub_cancel_right, mul_div_cancel_left₀ _ ha, mul_assoc]
  simp_rw [hy, integral_const_mul] at h
  grind

end DOZZ.Proofs

end

namespace DOZZ.Proofs

/-- The potential `c(x) = ∫ G(x,u) dσ_{b,|a|}(u)` of the repinning circle. -/
def repinPotential (a b : ℂ) (x : ℂ) : ℝ :=
  ∫ u, gffKernel x u ∂circleMeasure b (-Real.log ‖a‖)

/-- The unit-circle average `κ` of the affine defect. -/
def repinKappa (a b : ℂ) : ℝ :=
  ∫ u, affineDefect a b u ∂circleMeasure 0 0

variable {Ω : Type*} {a : ℂ} (b : ℂ) (f : TestFn) (ha : a ≠ 0) (γ : ℝ) (y : ℂ) {y' : ℂ} (z x : ℂ)
  (r : ℝ) (ω : Ω)

include ha

/-- The repinning circle is the affine image of the unit circle. -/
theorem circleMeasure_repin :
    circleMeasure b (-Real.log ‖a‖) = (circleMeasure 0 0).map  fun u => a * u + b  := by
  simp [circleMeasure_map_affine b ha 0 0]

/-- The affine defect is integrable on every circle. -/
theorem integrable_affineDefect_circleMeasure :
    Integrable (affineDefect a b) (circleMeasure x r) := by
  have _ := circleMeasure_isProbability x r
  obtain ⟨C, hC⟩ :=  show ∃ C , ∀ y : ℂ, |affineDefect a b y| ≤ C by
      refine ⟨Real.log (‖a‖ + ‖b‖ + 1) + Real.log (‖a⁻¹‖ + ‖-(a⁻¹ * b)‖ + 1) +
        |Real.log ‖a‖| / 2, fun y => ?_⟩
      have h1 := AffineKernel.log_normPlus_affine_le a b y
      have h2 := AffineKernel.log_normPlus_affine_le a⁻¹ (-(a⁻¹ * b)) (a * y + b)
      rw [show a⁻¹ * (a * y + b) + -(a⁻¹ * b) = y by grind] at h2
      have h3 := AffineKernel.log_affine_const_nonneg a b
      have h4 := AffineKernel.log_affine_const_nonneg a⁻¹ (-(a⁻¹ * b))
      unfold affineDefect
      grind 
  exact Integrable.of_bound (continuous_affineDefect  b).aestronglyMeasurable C
    (ae_of_all _ fun y => by simp_all)

/-- **The repinning potential through the affine map** is the defect plus its unit average. -/
theorem repinPotential_affine :
    repinPotential a b (a * y + b) = affineDefect a b y + repinKappa a b := by
  have _ := circleMeasure_zero_isProbability
  unfold repinPotential
  rw [circleMeasure_repin b ha, integral_map (by fun_prop) (CirclePotential.measurable_gffKernel _).aestronglyMeasurable]
  have hG  :=
    integrable_gffKernel_circleMeasure 0 0 y
  have hGc : Integrable (fun u => _ + affineDefect a b y) _ :=
    hG.add (integrable_const _)
  rw [integral_congr_ae (by
      filter_upwards [(show ∀ᵐ u ∂circleMeasure 0 0, u ≠ y by
          rw [ae_iff]
          simpa using (by
              rw [circleMeasure, Measure.smul_apply, Measure.map_apply (measurable_circleMap _ _)
                (measurableSet_singleton y), Measure.restrict_apply' measurableSet_Ioc,
                measure_mono_null Set.inter_subset_left ((show (circleMap 0 (Real.exp (-0)) ⁻¹' {y}).Countable by
                  by_cases hne : (circleMap 0 (Real.exp (-0)) ⁻¹' {y}).Nonempty
                  · obtain ⟨θ₀, hθ₀⟩ := hne
                    refine (Set.countable_range fun n : ℤ => θ₀ + n * (2 * Real.pi)).mono ?_
                    intro θ hθ
                    simp only [Set.mem_preimage, Set.mem_singleton_iff, neg_zero, Real.exp_zero,
                      circleMap_zero, Complex.ofReal_one, one_mul] at hθ hθ₀
                    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (hθ.trans hθ₀.symm)
                    refine ⟨n, ?_⟩
                    have := congrArg Complex.im hn
                    simp at this
                    linarith
                  · rw [Set.not_nonempty_iff_eq_empty] at hne
                    rw [hne]
                    simp).measure_zero _), smul_zero]))] with u hu
      exact gffKernel_affine b ha _ (Ne.symm hu)), integral_add hGc (integrable_affineDefect_circleMeasure b ha 0 0),
    integral_add hG (integrable_const _), DOZZ.integral_gffKernel_circleMeasure, integral_const,
    probReal_univ, one_smul, zero_add]
  rfl

omit ha in
/-- The constant part of the repinning potential. -/
def repinConst (a b : ℂ) : ℝ :=
  ∫ w, Real.log (normPlus w) ∂circleMeasure b (-Real.log ‖a‖)

/-- Closed form of the repinning potential. -/
theorem repinPotential_eq :
    repinPotential a b x =
      -Real.log (max ‖a‖ ‖b - x‖) + Real.log (normPlus x) + repinConst a b := by
  unfold repinPotential repinConst
  simp [integral_gffKernel_circleMeasure .., Real.exp_log (norm_pos_iff.mpr ha)]

omit ha

/-- `log ∘ max m` is `1/m`-Lipschitz. -/
theorem abs_log_max_sub_log_max_le {m p q : ℝ} (hm : 0 < m) :
    |Real.log (max m p) - Real.log (max m q)| ≤ |p - q| / m := by
  have key p q : max m q ≤ max m p →
      |Real.log (max m p) - Real.log (max m q)| ≤ |p - q| / m := by
    intro hle
    have ht : 0 < max m q := lt_of_lt_of_le hm (by simp)
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log ht hle)), ← Real.log_div (lt_of_lt_of_le ht hle).ne' ht.ne']
    exact (((Real.log_le_sub_one_of_pos (by positivity)).trans (show max .. / max .. - 1 = (max .. - max m q) / max .. by field_simp).le).trans (div_le_div_of_nonneg_right (by grind) ht.le)).trans (div_le_div_of_nonneg_left (abs_nonneg _) hm (by simp))
  rcases le_total (max m q) (max m p) with h | h
  · grind
  grind

/-- The repinning potential is Lipschitz. -/
theorem abs_repinPotential_sub_le (a b : ℂ) (ha : a ≠ 0) (x x' : ℂ) :
    |repinPotential a b x - repinPotential a b x'| ≤ (‖a‖⁻¹ + 1) * ‖x - x'‖ := by
  have hapos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  rw [repinPotential_eq b ha, repinPotential_eq b ha]
  calc |(-Real.log (max ‖a‖ ‖b - x‖) + Real.log (max 1 ‖x‖) + repinConst a b) -
          (-Real.log (max ‖a‖ ‖b - x'‖) + Real.log (max 1 ‖x'‖) + repinConst a b)| ≤ ‖x - x'‖ / ‖a‖ + ‖x - x'‖ / 1 := (Eq.trans_le (by ring_nf) (abs_add_le _ _)).trans ((add_le_add (abs_log_max_sub_log_max_le (p := ‖b - x'‖) (q := ‖b - x‖) hapos) (abs_log_max_sub_log_max_le (p := ‖x‖) (q := ‖x'‖) one_pos)).trans (add_le_add (div_le_div_of_nonneg_right (by
      have := abs_norm_sub_norm_le (b - x') (b - x)
      simp_all) hapos.le)
(div_le_div_of_nonneg_right (abs_norm_sub_norm_le x x') one_pos.le)))
    _ = (‖a‖⁻¹ + 1) * ‖x - x'‖ := by field_simp

include ha

/-- The repinning potential is continuous. -/
theorem continuous_repinPotential : Continuous (repinPotential a b) := by
  refine (LipschitzWith.of_dist_le_mul (K := ⟨‖a‖⁻¹ + 1, by positivity⟩) fun x x' => ?_).continuous
  rw [Real.dist_eq, dist_eq_norm]
  apply abs_repinPotential_sub_le <;> assumption

/-- The repinning potential is bounded. -/
theorem exists_abs_repinPotential_le :
    ∃ C , ∀ x , |repinPotential a b x| ≤ C := by
  have hapos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  set K₁ : ℝ := (1 + ‖b‖) / ‖a‖ + 1 with hK₁
  set K₂ : ℝ := ‖a‖ + ‖b‖ + 1 with hK₂
  have hK₁1 : 1 ≤ K₁ := by
    bound
  have hK₂1 : 1 ≤ K₂ := by
    bound
  refine ⟨Real.log K₁ + Real.log K₂ + |repinConst a b|, fun x => ?_⟩
  rw [repinPotential_eq b ha]
  set A := max _ ‖b - x‖ with hA
  set N := normPlus x with hN
  have hApos : 0 < A := lt_of_lt_of_le hapos (le_max_left ..)
  have hNpos : 0 < N := lt_of_lt_of_le one_pos (le_max_left ..)
  have hNA : N ≤ K₁ * A := by
    have hx : ‖x‖ ≤ ‖b - x‖ + ‖b‖ := by
      have := norm_sub_le b (b - x)
      rw [show b - (b - x) = x by ring] at this
      linarith
    have h1 : 1 + ‖b‖ ≤ (1 + ‖b‖) / ‖a‖ * A := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hapos]
      bound
    rw [hN]
    unfold normPlus
    grind
  have hAN : A ≤ K₂ * N := by
    have h1 : ‖a‖ ≤ (‖a‖ + ‖b‖ + 1) * normPlus x := by
      have : 1 ≤ normPlus x := le_max_left ..
      nlinarith [norm_nonneg b]
    have h2 : ‖b - x‖ ≤ (‖a‖ + ‖b‖ + 1) * normPlus x := by
      have hx : _ ≤ normPlus x := le_max_right ..
      have h1x : 1 ≤ normPlus x := le_max_left ..
      have := norm_sub_le b x
      nlinarith
    grind
  have hl1 : Real.log N - Real.log A ≤ Real.log K₁ := by
    rw [← Real.log_div hNpos.ne' hApos.ne']
    exact Real.log_le_log (by positivity) ((div_le_iff₀ hApos).mpr hNA)
  have hl2 : Real.log A - Real.log N ≤ Real.log K₂ := by
    rw [← Real.log_div hApos.ne' hNpos.ne']
    exact Real.log_le_log (by positivity) ((div_le_iff₀ hNpos).mpr hAN)
  have hK₁0  := Real.log_nonneg hK₁1
  have hK₂0  := Real.log_nonneg hK₂1
  grind

/-- **Uniform convergence** of the circle averages of the repinning potential. -/
theorem tendstoUniformly_repinPotential :
    TendstoUniformly (fun r x => ∫ u, repinPotential a b u ∂circleMeasure x r)
      (repinPotential a b) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [(show Tendsto (fun r  => (‖a‖⁻¹ + 1) * Real.exp (-r)) atTop _ by simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul _)).eventually (gt_mem_nhds hε)] with r hr x
  rw [Real.dist_eq, abs_sub_comm]
  exact lt_of_le_of_lt (by
      have hg := (abs_repinPotential_sub_le a b ha)
      have hcont := (continuous_repinPotential b ha)
      have _ := circleMeasure_isProbability x r
      have hint : Integrable (repinPotential a b) (circleMeasure x r) := by
        refine Integrable.of_bound hcont.aestronglyMeasurable (|(repinPotential a b) x| + (‖a‖⁻¹ + 1) * Real.exp (-r)) ?_
        filter_upwards [ae_norm_sub_center_circleMeasure ..] with u hu
        rw [Real.norm_eq_abs]
        grind
      rw [show  ∫ u, (repinPotential a b) u ∂circleMeasure ..  - (repinPotential a b) x = ∫ u,  (repinPotential a b) u - (repinPotential a b) x  ∂circleMeasure x r by
        simp [integral_sub hint ..]]
      calc _
          ≤ ∫ u, |(repinPotential a b) u - (repinPotential a b) x| ∂circleMeasure x r := by
            rw [← Real.norm_eq_abs]
            exact (norm_integral_le_integral_norm _).trans_eq (by rfl)
        _ ≤ ∫ _u, (‖a‖⁻¹ + 1) * Real.exp (-r) ∂circleMeasure x r := by
            refine integral_mono_ae (by fun_prop) (integrable_const _) ?_
            filter_upwards [ae_norm_sub_center_circleMeasure ..] with u hu
            grind
        _ = _ := by simp) hr

/-- **The self-energy of the repinning circle** is `2κ`. -/
theorem repin_selfEnergy :
    ∫ u, ∫ v, gffKernel u v ∂circleMeasure b (-Real.log ‖a‖) ∂circleMeasure b (-Real.log ‖a‖) =
      2 * repinKappa a b := by
  have _ := circleMeasure_zero_isProbability
  change ∫ u, repinPotential .. ∂_ = _
  rw [circleMeasure_repin b ha, integral_map (by fun_prop) (continuous_repinPotential b ha).measurable.aestronglyMeasurable]
  simp_rw [repinPotential_affine b ha]
  rw [integral_add (integrable_affineDefect_circleMeasure b ha ..) (integrable_const _),
    integral_const, probReal_univ, one_smul]
  unfold repinKappa
  ring

omit ha in
/-- The inverse affine map `ψ⁻¹(x) = (x - b)/a`. -/
def affineInv (a b : ℂ) (x : ℂ) : ℂ := (x - b) / a

theorem affineInv_affine : affineInv a b (a * y + b) = y := by
  unfold affineInv
  grind

omit ha

theorem continuous_affineInv : Continuous (affineInv a b) := by
  unfold affineInv
  fun_prop

/-- The ratio of background densities `w(x) = |ψ⁻¹x|₊⁻⁴ / (|x|₊⁻⁴ |a|²)`. -/
def repinWeight (a b : ℂ) (x : ℂ) : ℝ :=
  normPlus (affineInv a b x) ^ (-4 : ℝ) / (normPlus x ^ (-4 : ℝ) * ‖a‖ ^ 2)

theorem continuous_normPlus' : Continuous normPlus := by
  unfold normPlus
  fun_prop

include ha

theorem repinWeight_pos : 0 < repinWeight a b x := by
  unfold repinWeight
  have := normPlus_pos (affineInv a b x)
  have := normPlus_pos x
  positivity

theorem continuous_repinWeight : Continuous (repinWeight a b) := ((continuous_normPlus'.comp (continuous_affineInv  b)).rpow_const
                                                                    fun x => Or.inl (normPlus_pos _).ne').div ((continuous_normPlus'.rpow_const fun x => Or.inl (normPlus_pos x).ne').mul
                                                                           continuous_const) fun x => by
                                                             have := normPlus_pos x
                                                             positivity

/-- The background ratio is bounded. -/
theorem repinWeight_le :
    repinWeight a b x ≤ (‖a‖ + ‖b‖ + 1) ^ (4 : ℝ) / ‖a‖ ^ 2 := by
  have hapos  := norm_pos_iff.mpr ha
  have hy := normPlus_pos (affineInv a b x)
  have hx := normPlus_pos x
  unfold repinWeight
  rw [div_le_div_iff₀ (by positivity) (by positivity), Real.rpow_neg hy.le, Real.rpow_neg hx.le]
  have h4 : _ ≤ ((‖a‖ + ‖b‖ + 1) * normPlus (affineInv a b x)) ^ (4 : ℝ) :=
    Real.rpow_le_rpow hx.le (by
      have := AffineKernel.normPlus_affine_le a b (affineInv a b x)
      grind [affineInv]) (by norm_num)
  rw [Real.mul_rpow (by positivity) hy.le] at h4
  have hy4 : 0 < normPlus _ ^ (4 : ℝ) := Real.rpow_pos_of_pos hy _
  have hx4 : 0 < normPlus x ^ (4 : ℝ) := Real.rpow_pos_of_pos hx _
  field_simp
  linarith

omit ha

/-- The repinned circle-average process `X̂_r(y) = X_{r - log|a|}(ψ y) - L`. -/
def repinCircle {Ω : Type*} (Xc : Ω → ℂ → ℝ → ℝ) (L : Ω → ℝ) (a b : ℂ) :
    Ω → ℂ → ℝ → ℝ :=
  fun ω y r => Xc ω (a * y + b) (r - Real.log ‖a‖) - L ω

/-- Second moment of a difference of square-integrable variables. -/
theorem integral_sub_sq_eq [MeasurableSpace Ω] {P : Measure Ω} {U V : Ω → ℝ} (hU : MemLp U 2 P) (hV : MemLp V 2 P) :
    ∫ ω, (U ω - V ω) ^ 2 ∂P =
      ∫ ω, U ω ^ 2 ∂P - 2 * ∫ ω, U ω * V ω ∂P + ∫ ω, V ω ^ 2 ∂P := by
  have h2 : Integrable (fun ω => _ * V ω) P := hU.integrable_mul hV
  have h3 := hV.integrable_sq
  have h2' : Integrable (fun ω => 2 * _ * V ω) P :=
    (h2.const_mul 2).congr (ae_of_all _ fun ω => by ring)
  have hA : Integrable (fun ω => _ - _ * V ω) P := hU.integrable_sq.sub h2'
  simp_rw [sub_sq]
  rw [integral_add hA h3, integral_sub hU.integrable_sq h2',
    show (fun ω => 2 * U ω * V ω) = fun ω => 2 * (U ω * V ω) by grind,
    integral_const_mul]

/-- A regularized chaos integral as a Lebesgue integral. -/
theorem integral_regularizedGMC_eq [MeasurableSpace Ω] (P : Measure Ω) [SFinite P] {Xc : Ω → ℂ → ℝ → ℝ} (hmeas : Measurable fun p : Ω × ℂ => Xc p.1 p.2 r) (f : ℂ → ℝ) :
    ∫ x, f x ∂regularizedGMC P Xc γ r ω =
      ∫ x, Real.exp (γ * Xc ω x r - γ ^ 2 / 2 * ∫ ω', Xc ω' x r ^ 2 ∂P) *
        normPlus x ^ (-4 : ℝ) * f x := by
  have hV : Measurable fun x => ∫ ω, (fun ω x => Xc ω x r) ω x ^ 2 ∂P := ((hmeas.comp measurable_swap).pow_const 2).stronglyMeasurable.integral_prod_right.measurable
  have hn  := continuous_normPlus'.measurable
  unfold regularizedGMC
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (by simp)]
  congr 1
  funext x
  rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity)
    (Real.rpow_nonneg (normPlus_pos x).le _)), smul_eq_mul]

/-- The repinned circle process is jointly measurable. -/
theorem measurable_repinCircle {Ω : Type*} [MeasurableSpace Ω] (Xc : Ω → ℂ → ℝ → ℝ)
    (L : Ω → ℝ) (hmeas : ∀ r, Measurable fun p : Ω × ℂ => Xc p.1 p.2 r) (hL : Measurable L)
    (a b : ℂ) (r : ℝ) : Measurable fun p : Ω × ℂ => repinCircle Xc L a b p.1 p.2 r :=
  ((hmeas _).comp (measurable_fst.prodMk
    ((measurable_const.mul measurable_snd).add measurable_const))).sub (hL.comp measurable_fst)

/-- **The repinned chaos** `ψ⁻¹_*(M e^{-γ L - γ² V/2 + γ² c} w)`. -/
def repinChaos {Ω : Type*} (M : Ω → Measure ℂ) (L : Ω → ℝ) (a b : ℂ) (γ V : ℝ)
    (ω : Ω) : Measure ℂ :=
  ((M ω).withDensity fun x => ENNReal.ofReal (Real.exp (-γ * L ω - γ ^ 2 / 2 * V +
    γ ^ 2 * repinPotential a b x) * repinWeight a b x)).map (affineInv a b)

include ha in
/-- Integrals against the repinned chaos. -/
theorem integral_repinChaos (M : Ω → Measure ℂ) (L : Ω → ℝ) (V : ℝ) {f : ℂ → ℝ} (hf : Continuous f) :
    ∫ y, f y ∂repinChaos M L a b γ V ω =
      Real.exp (-γ * L ω - γ ^ 2 / 2 * V) *
        ∫ x, f (affineInv a b x) * Real.exp (γ ^ 2 * repinPotential a b x) *
          repinWeight a b x ∂M ω := by
  have hc := continuous_repinPotential b ha
  have hw := continuous_repinWeight b ha
  unfold repinChaos
  rw [integral_map (continuous_affineInv (a := a) b).aemeasurable hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (by simp), ← integral_const_mul]
  congr 1
  funext x
  rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity) (repinWeight_pos b ha x).le),
    smul_eq_mul, Real.exp_add]
  ring

/-- A test function is integrable. -/
theorem RepinCovariance.integrable_testFn : Integrable f :=
  f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport

/-- A test function times a continuous function is integrable. -/
theorem RepinCovariance.integrable_testFn_mul {h : ℂ → ℝ} (hh : Continuous h) :
    Integrable  fun y => f y * h y  :=
  (f.continuous.mul hh).integrable_of_hasCompactSupport f.hasCompactSupport.mul_right

include ha

/-- The potential of an affinely pushed circle at an affine image point. -/
theorem RepinCovariance.integral_gffKernel_circleMeasure_affine :
    ∫ z, gffKernel (a * x + b) z ∂circleMeasure (a * y + b) (r - Real.log ‖a‖) =
       ∫ v, gffKernel x v ∂circleMeasure y r  + affineDefect a b x +
        ∫ v, affineDefect a b v ∂circleMeasure y r := by
  rw [← circleMeasure_map_affine b ha y r,
    integral_map (by fun_prop) (CirclePotential.measurable_gffKernel _).aestronglyMeasurable]
  have _ := circleMeasure_isProbability y r
  have hG  :=
    integrable_gffKernel_circleMeasure y r x
  have hGc : Integrable (fun v => _ + affineDefect a b x) _ :=
    hG.add (integrable_const _)
  rw [integral_congr_ae (by
      filter_upwards [(show ∀ᵐ u ∂circleMeasure .., u ≠ x by
          rw [ae_iff]
          simpa using (by
              rw [circleMeasure, Measure.smul_apply, Measure.map_apply (by fun_prop)
                (measurableSet_singleton x), Measure.restrict_apply' measurableSet_Ioc,
                measure_mono_null Set.inter_subset_left (((Set.countable_singleton x).preimage_circleMap y (by positivity)).measure_zero _), smul_zero]))] with v hv
      exact gffKernel_affine b ha _ (Ne.symm hv)), integral_add hGc (integrable_affineDefect_circleMeasure b ha y r),
    integral_add hG (integrable_const _), integral_const, probReal_univ, one_smul]

/-- Cross energy of a pushed test with the repinning circle. -/
theorem circleCross_repin_affinePush :
    circleCross b (-Real.log ‖a‖) (affinePushTestFn a b f) =
      (∫ y, f y * affineDefect a b y) + repinKappa a b * ∫ y, f y := by
  unfold circleCross
  change ∫ y, _ * repinPotential a b y = _
  rw [integral_affinePushTestFn_mul a b ha ..]
  simp_rw [repinPotential_affine b ha]
  simp_rw [(fun y => by ring : ∀ y, f y * (affineDefect a b y + repinKappa a b) =
      f y * affineDefect .. + repinKappa .. * f y)]
  rw [integral_add (RepinCovariance.integrable_testFn_mul f (continuous_affineDefect  b)) ((RepinCovariance.integrable_testFn f).const_mul _), integral_const_mul]

/-- Double circle energy of two pushed circles. -/
theorem circleEnergy_affine (r' : ℝ) :
    ∫ u, ∫ v, gffKernel u v ∂circleMeasure (a * y' + b) (r' - Real.log ‖a‖)
        ∂circleMeasure (a * y + b) (r - Real.log ‖a‖) =
       ∫ u, ∫ v, gffKernel u v ∂circleMeasure y' r' ∂circleMeasure y r  +
         ∫ u, affineDefect a b u ∂circleMeasure y r  +
        ∫ u, affineDefect a b u ∂circleMeasure y' r' := by
  have _ := circleMeasure_isProbability y r
  rw [← circleMeasure_map_affine b ha ..,
    integral_map (by fun_prop)
      (continuous_circleKernelPotential ..).aestronglyMeasurable]
  simp_rw [RepinCovariance.integral_gffKernel_circleMeasure_affine b ha ..]
  have h1 : Integrable (fun z => ∫ (w ), gffKernel z w ∂circleMeasure y' r') (circleMeasure y r) := by
      have hg := (continuous_circleKernelPotential y' r')
      have _ := circleMeasure_isProbability y r
      obtain ⟨C, hC⟩ :=
        (isCompact_sphere y (Real.exp (-r))).exists_bound_of_continuousOn hg.continuousOn
      exact Integrable.of_bound hg.aestronglyMeasurable C
        (by filter_upwards [ae_mem_sphere_circleMeasure y r] with u hu using hC u hu)
  have h2  :=
    integrable_affineDefect_circleMeasure b ha y r
  have h12 : Integrable (fun u => _ +
      affineDefect ..) _ := h1.add h2
  simp [integral_add h12 (integrable_const _), integral_add h1 h2]

end DOZZ.Proofs

section

open MeasureTheory ProbabilityTheory Filter Topology

open scoped ENNReal NNReal

namespace DOZZ.Proofs

/-- The repinned field as a continuous test functional. -/
def repinFieldCLM {Ω : Type*} (X : Ω → Distr) (L : Ω → ℝ) (a b : ℂ) (ω : Ω) :
    TestFn →L[ℝ] ℝ :=
  (distributionToTestCLM (X ω)).comp (affinePushTestFn a b) - L ω • testAreaIntegralCLM

/-- The repinned field `X̂ = X ∘ ψ - L`. -/
def repinField {Ω : Type*} (X : Ω → Distr) (L : Ω → ℝ) (a b : ℂ) : Ω → Distr :=
  repinFieldCLM X L a b

theorem repinField_apply {Ω : Type*} (X : Ω → Distr) (L : Ω → ℝ) (a b : ℂ) (ω : Ω)
    (f : TestFn) :
    repinField X L a b ω f = X ω (affinePushTestFn a b f) - L ω * ∫ z, f z := by
  change (distributionToTestCLM _) (affinePushTestFn a b f) - _ * testAreaIntegralCLM f = _
  rw [testAreaIntegralCLM_apply, distributionToTestCLM_apply]

section Covariances

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
  (Xc : Ω → ℂ → ℝ → ℝ)

/-- Centered covariance of two circle averages is their double circle energy. -/
theorem covariance_circleAverage_eq (hX : IsEquatorGFF P X) (hXc : IsCircleAverage P X Xc)
    (x y : ℂ) (r s : ℝ) :
    cov[fun ω => Xc ω x r, fun ω => Xc ω y s; P] =
      ∫ u, ∫ v, gffKernel u v ∂circleMeasure y s ∂circleMeasure x r := by
  obtain ⟨_, hMean⟩ := circleAverage_isGaussianProcess P X Xc hX hXc
  rw [← isCircleAverage_covariance hX x hXc ..]
  simp [covariance, gaussianCovariance, hMean]

/-- A circle average and the unit-circle average are uncorrelated (the equator pin). -/
theorem integral_integral_gffKernel_unit_right (y : ℂ) (r : ℝ) :
    ∫ u, ∫ v, gffKernel u v ∂circleMeasure 0 0 ∂circleMeasure y r = 0 := by
  simp_rw [DOZZ.integral_gffKernel_circleMeasure, integral_zero]

end Covariances

section Repin

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
  (Xc : Ω → ℂ → ℝ → ℝ) (a b : ℂ)

/-- The repinning circle average. -/
local notation "Lr" => fun ω => Xc ω b (-Real.log ‖a‖)

/-- The covariance of the repinning average with a pushed circle average. -/
theorem covariance_repin_circle (hX : IsEquatorGFF P X) (hXc : IsCircleAverage P X Xc)
    (ha : a ≠ 0) (y : ℂ) (r : ℝ) :
    cov[Lr, fun ω => Xc ω (a * y + b) (r - Real.log ‖a‖); P] =
      repinKappa a b + ∫ u, affineDefect a b u ∂circleMeasure y r := by
  rw [covariance_circleAverage_eq P X Xc hX hXc]
  have h := circleEnergy_affine (y' := y) b ha 0 0 r
  simp at h
  rw [h, show ∫ u, ∫ v, gffKernel .. ∂circleMeasure .. ∂circleMeasure .. = 0 by
      rw [← covariance_circleAverage_eq P X Xc hX hXc .., covariance_comm,
        covariance_circleAverage_eq P X Xc hX hXc ..,
        integral_integral_gffKernel_unit_right], zero_add]
  rfl

/-- **The variance of the repinned field.** -/
theorem variance_repinField (hX : IsEquatorGFF P X) (hXc : IsCircleAverage P X Xc)
    (ha : a ≠ 0) (f : TestFn) :
    Var[fun ω => repinField X (Lr) a b ω f; P] = gffCov f f := by
  have _ := hX.1
  have hXm := equatorGFF_test_memLp X hX (affinePushTestFn a b f)
  have hLm : MemLp  Lr  2 P := hXc.2.1 b _
  have hmY : AEMeasurable (fun ω => _ -
      (∫ z, f z) * _) P :=
    hXm.aestronglyMeasurable.aemeasurable.sub (hLm.aestronglyMeasurable.aemeasurable.const_mul _)
  rw [show (fun ω => repinField X  Lr  a b ω f) =
      fun ω => X ω (affinePushTestFn a b f) - (∫ z, f z) * Xc ω b (-Real.log ‖a‖) by
      grind [repinField_apply], ← covariance_self hmY,
    covariance_fun_sub_fun_sub hXm (hLm.const_mul _) hXm (hLm.const_mul _),
    covariance_const_mul_right, covariance_const_mul_left, covariance_const_mul_left,
    covariance_const_mul_right, equatorGFF_test_covariance X hX,
    covariance_comm ,
    circleAverage_test_covariance b hX _ hXc (affinePushTestFn a b f),
    covariance_circleAverage_eq P X Xc hX hXc, repin_selfEnergy b ha,
    show gffCov (affinePushTestFn a b f) (affinePushTestFn a b f) = gffCov f f + (∫ y, f y) * (∫ y, f y * affineDefect a b y) + (∫ y, f y) *  ∫ y, f y * affineDefect a b y  by
      rw [gffCov_eq_integral_testKernel ..,
        gffCov_eq_integral_testKernel ..,
        integral_affinePushTestFn_mul a b ha ..]
      simp_rw [show ∀ (z : ℂ), ∫ w, gffKernel (a * z + b) w * affinePushTestFn a b f w = (∫ w, gffKernel z w * f w) + affineDefect a b z * (∫ w, f w) + ∫ w, f w * affineDefect a b w by
          intro z
          have hcomm : ∀ w, _ * _ =
              affinePushTestFn a b f w * gffKernel (a * z + b) w := fun w => mul_comm ..
          simp_rw [hcomm]
          rw [integral_affinePushTestFn_mul a b ha ..]
          have hae : (fun y => f y * gffKernel (a * z + b) (a * y + b)) =ᵐ[volume]
              fun y => gffKernel z y * f y + affineDefect a b z * f y + f y * affineDefect a b y := by
            filter_upwards [Measure.ae_ne volume z] with y hy
            rw [gffKernel_affine b ha _ (Ne.symm hy)]
            ring
          have h1  := integrable_testKernel_section f z
          have h2 : Integrable  fun y => affineDefect a b z * f y  := (DOZZ.Proofs.RepinCovariance.integrable_testFn f).const_mul _
          have h3   :=
            DOZZ.Proofs.RepinCovariance.integrable_testFn_mul f (continuous_affineDefect (a := a) b)
          have h12 : Integrable  fun y => _ + _ * f y  := h1.add h2
          rw [integral_congr_ae hae, integral_add h12 h3, integral_add h1 h2, integral_const_mul]]
      have h1   :=
        RepinCovariance.integrable_testFn_mul f (continuous_testKernelPotential f)
      have h2 : Integrable  fun y => (∫ w, f w) * (_ * affineDefect a b y)  :=
        (RepinCovariance.integrable_testFn_mul f (continuous_affineDefect (a := a) b)).const_mul _
      have h3 : Integrable  fun y => (∫ w, f w * affineDefect a b w) * f y  :=
        (RepinCovariance.integrable_testFn f).const_mul _
      have h12 : Integrable  fun y => _ +
          _ * (_ * affineDefect a b y)  := h1.add h2
      have e : ∀ y, f y * ((∫ w, _ * f w) + affineDefect a b y * (∫ w, f w) +
          ∫ w, _ * affineDefect a b w) = _ * (∫ w, gffKernel y w * _) +
          (∫ w, f w) * (_ * affineDefect ..) + (∫ w, f w * _) * _ :=
        fun y => by ring
      simp_rw [e]
      rw [integral_add h12 h3, integral_add h1 h2, integral_const_mul, integral_const_mul]
      ring, circleCross_repin_affinePush b f ha]
  ring

/-- **The repinned field is an equator GFF.** -/
theorem isEquatorGFF_repinField (hX : IsEquatorGFF P X) (hXc : IsCircleAverage P X Xc)
    (ha : a ≠ 0) :
    IsEquatorGFF P (repinField X (Lr) a b) := by
  have hLmeas : Measurable  Lr  :=
    (hXc.1 (-Real.log ‖a‖)).comp (measurable_id.prodMk measurable_const)
  refine ⟨hX.1, fun f => ⟨?_, ?_⟩⟩
  · simp_rw [repinField_apply]
    exact (hX.2 _).1.sub (hLmeas.mul measurable_const)
  · obtain ⟨-, v, hv⟩ := (equatorGFF_finite_evaluations_with_L_jointly_gaussian hX (fun _ : Unit => affinePushTestFn a b f) (isCircleAverage_isGaussianL2Limit hX hXc b (-Real.log ‖a‖))).2.2 fun i => match i with
     | none => - ∫ z, f z 
     | some _ => 1
    have hv' : P.map (fun ω => repinField X  Lr  a b ω f) = gaussianReal 0 v := by
      rw [← hv]
      congr 1
      funext ω
      rw [Fintype.sum_option, Fintype.sum_unique, repinField_apply]
      ring
    refine ⟨v, ?_, hv'⟩
    rw [← variance_repinField P X Xc a b hX hXc ha f, ← variance_id_map (by
        simp_rw [repinField_apply]
        exact ((hX.2 _).1.sub (hLmeas.mul measurable_const)).aemeasurable), hv',
      variance_id_gaussianReal]

/-- **The repinned circle averages are a circle-average process for the repinned field.** -/
theorem isCircleAverage_repinField (hX : IsEquatorGFF P X) (hXc : IsCircleAverage P X Xc)
    (ha : a ≠ 0) :
    IsCircleAverage P (repinField X (Lr) a b) (repinCircle Xc (Lr) a b) := by
  have _ := hX.1
  have hLm : MemLp (Lr) 2 P := hXc.2.1 b _
  obtain ⟨_, hMean⟩ := circleAverage_isGaussianProcess P X Xc hX hXc
  refine ⟨(measurable_repinCircle Xc _ hXc.1 ((hXc.1 _).comp (measurable_id.prodMk measurable_const)) a b),
    fun y r => (hXc.2.1 _ _).sub hLm, fun y r f hf => ?_⟩
  -- the L² distance is the energy gap
  have hFm : ∀ g : TestFn, MemLp (fun ω => repinField X (Lr) a b ω g) 2 P := fun g => by
    simp_rw [repinField_apply]
    exact (equatorGFF_test_memLp X hX _).sub (hLm.mul_const _)
  have hCm : MemLp (fun ω => repinCircle Xc (Lr) a b ω y r) 2 P := (hXc.2.1 _ _).sub hLm
  have hgap g : ∫ ω, (repinField X (Lr) a b ω g - repinCircle Xc (Lr) a b ω y r) ^ 2 ∂P =
        circleEnergyGap y r g := by
    have hm : AEMeasurable (fun ω => repinField X (Lr) a b ω g -
        repinCircle Xc (Lr) a b ω y r) P := ((hFm g).sub hCm).aestronglyMeasurable.aemeasurable
    rw [← variance_of_integral_eq_zero hm (by
        simp only [repinField_apply, repinCircle]
        have i1 : Integrable (fun ω => X ω (affinePushTestFn a b g)) P :=
          (equatorGFF_test_memLp X hX _).integrable one_le_two
        have i2 : Integrable (fun ω => _ * ∫ z, g z) P :=
          (hLm.integrable one_le_two).mul_const _
        have i3 : Integrable (fun ω => Xc ω (a * y + b) (r - Real.log ‖a‖)) P :=
          (hXc.2.1 _ _).integrable one_le_two
        have i4  := hLm.integrable one_le_two
        have i12 : Integrable (fun ω => _ -
            _ * ∫ z, g z) P := i1.sub i2
        have i34 : Integrable (fun ω => _ -
            Xc ..) P := i3.sub i4
        simp [integral_sub i12 i34, integral_sub i1 i2, integral_sub i3 i4, integral_mul_const, equatorGFF_test_integral X hX, hMean]), ← covariance_self hm,
      covariance_fun_sub_fun_sub (hFm g) hCm (hFm g) hCm,
      covariance_self (hFm g).aestronglyMeasurable.aemeasurable,
      covariance_self hCm.aestronglyMeasurable.aemeasurable,
      covariance_comm (X := fun ω => repinCircle Xc (Lr) a b ω y r),
      variance_repinField P X Xc a b hX hXc ha g,
      show cov[fun ω => repinField X (Lr) a b ω g, fun ω => repinCircle Xc (Lr) a b ω y r; P] = circleCross y r g by
        have _ := hX.1
        have hLm : MemLp  Lr  2 P := hXc.2.1 b _
        rw [show (fun ω => repinField X  Lr  a b ω g) =
            fun ω => X ω (affinePushTestFn a b g) - (∫ z, g z) * Xc ω b (-Real.log ‖a‖) by
            grind [repinField_apply]]
        simp only [repinCircle]
        rw [covariance_fun_sub_fun_sub (equatorGFF_test_memLp X hX _) (hLm.const_mul _) (hXc.2.1 _ _) hLm,
          covariance_const_mul_left, covariance_const_mul_left,
          covariance_comm ,
          circleAverage_test_covariance _ hX _ hXc _,
          covariance_comm ,
          circleAverage_test_covariance b hX _ hXc _,
          covariance_repin_circle P X Xc a b hX hXc ha y r,
          covariance_circleAverage_eq P X Xc hX hXc, repin_selfEnergy b ha,
          show circleCross _ _ _ = circleCross y r g + (∫ v, g v * affineDefect a b v) + (∫ v, g v) * ∫ u, affineDefect a b u ∂circleMeasure y r by
            unfold circleCross
            rw [integral_affinePushTestFn_mul a b ha ..]
            simp_rw [RepinCovariance.integral_gffKernel_circleMeasure_affine b ha ..]
            have h1  :=
              RepinCovariance.integrable_testFn_mul g (continuous_circleKernelPotential y r)
            have h2   :=
              RepinCovariance.integrable_testFn_mul g (continuous_affineDefect (a := a) b)
            have h3 : Integrable  fun v => (∫ u, affineDefect a b u ∂circleMeasure y r) * g v  :=
              (RepinCovariance.integrable_testFn g).const_mul _
            have h12 : Integrable  fun v => _ +
                _ * affineDefect a b v  := h1.add h2
            have e : ∀ v, g v * ( ∫ u, gffKernel v u ∂_  + affineDefect a b v +
                ∫ u, affineDefect a b u ∂_) =
                _ *  ∫ u, _ ∂circleMeasure y r  + _ * affineDefect .. +
                  (∫ u, affineDefect .. ∂circleMeasure y r) * _ := fun v => by ring
            simp_rw [e]
            rw [integral_add h12 h3, integral_add h1 h2, integral_const_mul]
            ring, circleCross_repin_affinePush b g ha]
        ring,
      show Var[fun ω => repinCircle Xc (Lr) a b ω y r; P] = circleSelfEnergy y r by
        have _ := hX.1
        have hLm : MemLp (Lr) 2 P := hXc.2.1 b _
        have hCm := hXc.2.1 (a * y + b) (r - Real.log ‖a‖)
        have hm : AEMeasurable (fun ω => repinCircle Xc (Lr) a b ω y r) P :=
          (hCm.sub hLm).aestronglyMeasurable.aemeasurable
        rw [← covariance_self hm]
        simp only [repinCircle]
        rw [covariance_fun_sub_fun_sub hCm hLm hCm hLm,
          covariance_comm 
            (Y := fun ω => Xc ω b _),
          covariance_repin_circle P X Xc a b hX hXc ha ..,
          covariance_circleAverage_eq P X Xc hX hXc ..,
          covariance_circleAverage_eq P X Xc hX hXc ..,
          repin_selfEnergy b ha, circleEnergy_affine (y' := y) b ha ..]
        unfold circleSelfEnergy
        ring]
    unfold circleEnergyGap
    ring
  simp_rw [show ∀ n, eLpNorm (fun ω => repinField X (Lr) a b ω (f n) -
      repinCircle Xc (Lr) a b ω y r) 2 P =
        ENNReal.ofReal (circleEnergyGap y r (f n) ^ (1 / 2 : ℝ)) by
      intro n
      have hW : MemLp (fun ω => repinField X (Lr) a b ω (f n) -
          repinCircle Xc (Lr) a b ω y r) 2 P := (hFm (f n)).sub hCm
      simp [hW.eLpNorm_eq_integral_rpow_norm .., ← hgap _]]
  have h1 := (ENNReal.continuous_ofReal.tendsto 0).comp (by
      have hc := (Real.continuousAt_rpow_const 0 (1 / 2) (by simp)).tendsto
      rw [Real.zero_rpow (by positivity)] at hc
      exact hc.comp hf)
  rw [ENNReal.ofReal_zero] at h1
  assumption

end Repin

end DOZZ.Proofs

end

section

namespace DOZZ.Proofs

/-- The real-variable `l` function `Γ(x) / Γ(1 - x)` (literal quotient, no nonvanishing
hypotheses). -/
def gaussRatio_l (x : ℝ) : ℝ := Real.Gamma x / Real.Gamma (1 - x)

section Parameters

variable {γ χ z : ℝ}

/-- `c = χ z - χ²`. -/
theorem gaussRatio_param_c (hχ : χ ≠ 0) (hQ : Q γ = χ + 1 / χ) :
    gaussParameterC γ χ z = χ * z - χ ^ 2 := by
  unfold gaussParameterC
  grind

end Parameters

/-- The real form of the identity: for `c ≠ 1` and arbitrary real factors `L₁, L₂`. -/
theorem gaussRatio_real_identity {a b c : ℝ} (hc : c ≠ 1) (L₁ L₂ : ℝ) :
    gaussCoefficientRatio a b c * (L₁ * L₂ * gaussRatio_l (2 - c)) =
      L₁ * L₂ * gaussRatio_l c * gaussRatio_l (a - c + 1) /
        (gaussRatio_l a * gaussRatio_l b * gaussRatio_l (c - b)) := by
  rw [← show -(Real.Gamma c / Real.Gamma (2 - c)) ^ 2 * gaussRatio_l (2 - c) = gaussRatio_l c by
      have h1 : Real.Gamma c = (c - 1) * Real.Gamma (c - 1) := by
        have := Real.Gamma_add_one (sub_ne_zero.mpr hc)
        grind
      have h2 : Real.Gamma (2 - c) = (1 - c) * Real.Gamma (1 - c) := by
        have := Real.Gamma_add_one (sub_ne_zero.mpr hc.symm)
        grind
      rw [show gaussRatio_l _ = Real.Gamma _ / Real.Gamma (c - 1) by
          unfold gaussRatio_l
          ring_nf]
      unfold gaussRatio_l
      grind, show gaussRatio_l (a - c + 1) = Real.Gamma (a - c + 1) / Real.Gamma (c - a) by
      unfold gaussRatio_l
      simp, show gaussRatio_l (c - b) = Real.Gamma (c - b) / Real.Gamma (b - c + 1) by
      unfold gaussRatio_l
      ring_nf]
  unfold gaussCoefficientRatio
  generalize gaussRatio_l _ = T
  unfold gaussRatio_l
  grind

/-- `lFun` at a complex number equal to a real cast. -/
theorem gaussRatio_lFun_of_eq {x : ℂ} {r : ℝ} (h : x = r) :
    lFun x =  gaussRatio_l r  := by
  rw [h]
  unfold lFun gaussRatio_l
  rw [show (1 : ℂ) - r = (1 - r : ℝ) by simp, Complex.Gamma_ofReal, Complex.Gamma_ofReal]
  simp

/-- **The diagonal Gauss coefficient ratio is the shift coefficient** divided by the three
`l`-factors of the corresponding reflection shift, whenever `Q = χ + 1/χ` and `c ≠ 1`. -/
theorem gaussCoefficientRatio_mul_eq_shiftCoeffA {γ χ z α₂ α₃ : ℝ} (hχ : χ ≠ 0)
    (hQ : Q γ = χ + 1 / χ) (hc : gaussParameterC γ χ z ≠ 1) :
     gaussCoefficientRatio (gaussParameterA γ χ z α₂ α₃) (gaussParameterB γ χ z α₂ α₃)
        (gaussParameterC γ χ z)  *
      (lFun (-χ ^ 2) * lFun (χ * z) * lFun (2 + χ ^ 2 - χ * z)) =
      shiftCoeffA γ χ z α₂ α₃ := by
  have hreal := gaussRatio_real_identity (a := gaussParameterA γ χ z α₂ α₃)
    (b := gaussParameterB γ χ z α₂ α₃) hc (gaussRatio_l (-χ ^ 2)) (gaussRatio_l (χ * z))
  have e1 : lFun (-χ ^ 2) =  gaussRatio_l (-χ ^ 2)  :=
    gaussRatio_lFun_of_eq (by simp)
  have e2 : lFun (χ * z) =  gaussRatio_l (χ * z)  :=
    gaussRatio_lFun_of_eq (by simp)
  have e3 : lFun (2 + χ ^ 2 - χ * z) =
       gaussRatio_l (2 - _)  :=
    gaussRatio_lFun_of_eq (by rw [show 2 - gaussParameterC γ χ z = 2 + χ ^ 2 - χ * z by
                                  grind [gaussRatio_param_c]]; simp)
  have e4 : lFun (χ * z - χ ^ 2) =  gaussRatio_l (gaussParameterC γ χ z)  :=
    gaussRatio_lFun_of_eq (by simp [gaussRatio_param_c hχ hQ])
  have e5 : lFun (χ / 2 * ( z + α₂ + α₃  - 2 * z - χ)) =
       gaussRatio_l (_ + 1)  :=
    gaussRatio_lFun_of_eq (by rw [show gaussParameterA γ χ z α₂ α₃ - gaussParameterC γ χ z + 1 = χ / 2 * ( z + α₂ + α₃  - 2 * z - χ) by
                                  unfold gaussParameterA gaussParameterC
                                  grind]; simp)
  have e6 : lFun (χ / 2 * ( z + α₂ + α₃  - χ - 2 *  Q γ )) =
       gaussRatio_l (gaussParameterA ..)  :=
    gaussRatio_lFun_of_eq (by rw [show gaussParameterA γ χ z α₂ α₃ = χ / 2 * ( z + α₂ + α₃  - χ - 2 * Q γ) by
                                  unfold gaussParameterA
                                  grind]; simp)
  have e7 : lFun (χ / 2 * ( z + α₂ + α₃  - 2 * α₃ - χ)) =
       gaussRatio_l (gaussParameterB γ χ z α₂ α₃)  :=
    gaussRatio_lFun_of_eq (by rw [show gaussParameterB .. = χ / 2 * ( z + α₂ + α₃  - 2 * α₃ - χ) by
                                  unfold gaussParameterB
                                  grind]; simp)
  have e8 : lFun (χ / 2 * ( z + α₂ + α₃  - 2 * α₂ - χ)) =
       gaussRatio_l (_ - _)  :=
    gaussRatio_lFun_of_eq (by rw [show gaussParameterC γ χ z - gaussParameterB γ χ z α₂ α₃ = χ / 2 * ( z + α₂ + α₃  - 2 * α₂ - χ) by
                                  unfold gaussParameterB gaussParameterC
                                  grind]; simp)
  unfold shiftCoeffA
  rw [e1, e2, e3, e4, e5, e6, e7, e8]
  exact_mod_cast hreal

/-- The instance `χ = γ/2` of `gaussCoefficientRatio_mul_eq_shiftCoeffA`. -/
theorem gaussCoefficientRatio_mul_eq_shiftCoeffA_half {γ z α₂ α₃ : ℝ} (hγ : 0 < γ)
    (hc : gaussParameterC γ (γ / 2) z ≠ 1) :
     gaussCoefficientRatio (gaussParameterA γ (γ / 2) z α₂ α₃)
        (gaussParameterB γ (γ / 2) z α₂ α₃) (gaussParameterC γ (γ / 2) z)  *
      (lFun (-(γ / 2 : ℝ) ^ 2) * lFun ((γ / 2 : ℝ) * z) *
        lFun (2 + (γ / 2 : ℝ) ^ 2 - (γ / 2 : ℝ) * z)) =
      shiftCoeffA γ (γ / 2 : ℝ) z α₂ α₃ := by
  grind [Q, gaussCoefficientRatio_mul_eq_shiftCoeffA]

end DOZZ.Proofs

end
