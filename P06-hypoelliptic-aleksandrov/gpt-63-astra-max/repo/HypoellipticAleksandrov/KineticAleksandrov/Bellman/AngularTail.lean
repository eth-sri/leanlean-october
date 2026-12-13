module

public import HypoellipticAleksandrov.KineticAleksandrov.Bellman.AngularDensities
public import HypoellipticAleksandrov.KineticAleksandrov.Bellman.AngularDisintegration
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic
import Mathlib.Topology.Algebra.Support
import Mathlib.Topology.Compactness.Compact

/-! # Differentiating the literal source angular coordinates -/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov

open Set

/-- The real-valued radius used in a separated test on positive position. -/
def bellmanTestRadius (q : ℝ × ℝ) : ℝ := q.1 ^ ((3 : ℝ)⁻¹)

/-- The angular coordinate used in a separated test on positive position. -/
def bellmanTestAngle (q : ℝ × ℝ) : ℝ := q.2 / bellmanTestRadius q

/-- The literal separated expression, before extension across the position axis. -/
def bellmanSeparatedExpression (ζ φ : ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  ζ (bellmanTestRadius q) * φ (bellmanTestAngle q)

/-- The radial coordinate equals s at the source coordinate point. -/
theorem bellmanTestRadius_angularPoint w :
    bellmanTestRadius (bellmanAngularPoint w).val = w.1.val := Real.pow_rpow_inv_natCast w.1.property.le (by norm_num : 3 ≠ 0)

/-- The angular coordinate equals y at the source coordinate point. -/
theorem bellmanTestAngle_angularPoint w :
    bellmanTestAngle (bellmanAngularPoint w).val = w.2 := by
  rw [bellmanTestAngle, bellmanTestRadius_angularPoint]
  change w.1.val * w.2 / w.1.val = w.2
  field_simp [w.1.property.ne']

/-- The radial coordinate has derivative dX/(3s²) on positive position. -/
theorem bellmanTestRadius_hasFDerivAt w :
    HasFDerivAt bellmanTestRadius
      ((1 / (3 * w.1.val ^ 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ)
      (bellmanAngularPoint w).val := by
  have hd := (hasFDerivAt_fst (𝕜 := ℝ) (p := (bellmanAngularPoint w).val)).rpow_const
    (p := (3 : ℝ)⁻¹) (Or.inl (pow_pos w.1.property 3).ne')
  have he : (bellmanAngularPoint w).val.1 ^ ((3 : ℝ)⁻¹ - 1) =
      (w.1.val ^ 2)⁻¹ := by
    change (w.1.val ^ 3) ^ ((3 : ℝ)⁻¹ - 1) = _
    rw [← Real.rpow_natCast_mul w.1.property.le]
    norm_num
  rw [he] at hd
  convert hd using 1
  congr 1
  ring

/-- The angular coordinate has the chain-rule differential dv/s-y dX/(3s³). -/
theorem bellmanTestAngle_hasFDerivAt w :
    HasFDerivAt bellmanTestAngle
      (w.1.val⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ -
        (w.2 / (3 * w.1.val ^ 3)) • ContinuousLinearMap.fst ℝ ℝ ℝ)
      (bellmanAngularPoint w).val := by
  have hd := (hasFDerivAt_snd (𝕜 := ℝ) (p := (bellmanAngularPoint w).val)).mul ((hasDerivAt_inv (by
    rw [bellmanTestRadius_angularPoint]
    exact w.1.property.ne')).comp_hasFDerivAt (bellmanAngularPoint w).val
    (bellmanTestRadius_hasFDerivAt w))
  rw [bellmanTestRadius_angularPoint] at hd
  convert! hd using 1
  rw [Function.comp_apply, bellmanTestRadius_angularPoint]
  apply ContinuousLinearMap.ext
  intro z
  change w.1.val⁻¹ * z.2 - w.2 / (3 * w.1.val ^ 3) * z.1 =
    w.1.val * w.2 * (-(w.1.val ^ 2)⁻¹ *
      (1 / (3 * w.1.val ^ 2) * z.1)) + w.1.val⁻¹ * z.2
  field_simp [w.1.property.ne']
  ring

/-! # The first derivatives of separated angular tests -/

section
variable (ζ φ : ℝ → ℝ) (w : BellmanPositiveTime × ℝ) (hζ : DifferentiableAt ℝ ζ w.1.val)
  (hφ : DifferentiableAt ℝ φ w.2)
include hζ hφ

/-- The chain rule for a separated expression in the actual angular coordinates. -/
theorem bellmanSeparatedExpression_hasFDerivAt :
    HasFDerivAt (bellmanSeparatedExpression ζ φ)
      ((ζ w.1.val * deriv φ w.2) •
        (w.1.val⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ -
          (w.2 / (3 * w.1.val ^ 3)) • ContinuousLinearMap.fst ℝ ℝ ℝ) +
        (φ w.2 * deriv ζ w.1.val) •
          ((1 / (3 * w.1.val ^ 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ))
      (bellmanAngularPoint w).val := by
  have hz : HasDerivAt ζ (deriv ζ w.1.val)
      (bellmanTestRadius (bellmanAngularPoint w).val) := by
    rw [bellmanTestRadius_angularPoint]
    exact hζ.hasDerivAt
  have hp : HasDerivAt φ (deriv φ w.2)
      (bellmanTestAngle (bellmanAngularPoint w).val) := by
    rw [bellmanTestAngle_angularPoint]
    exact hφ.hasDerivAt
  have hd := (hz.comp_hasFDerivAt (bellmanAngularPoint w).val
    (bellmanTestRadius_hasFDerivAt w)).mul
    (hp.comp_hasFDerivAt (bellmanAngularPoint w).val (bellmanTestAngle_hasFDerivAt w))
  convert! hd using 1
  simp [Function.comp_apply, bellmanTestRadius_angularPoint, bellmanTestAngle_angularPoint,
    smul_smul, mul_assoc]

/-- The transport derivative has exactly the source factors y/(3s) and -y²/(3s²). -/
theorem bellmanSeparatedExpression_transport :
    (bellmanAngularPoint w).val.2 *
      fderiv ℝ (bellmanSeparatedExpression ζ φ) (bellmanAngularPoint w).val (1, 0) =
      w.2 / (3 * w.1.val) * deriv ζ w.1.val * φ w.2 -
        w.2 ^ 2 / (3 * w.1.val ^ 2) * ζ w.1.val * deriv φ w.2 := by
  rw [(bellmanSeparatedExpression_hasFDerivAt ζ φ w hζ hφ).fderiv]
  change w.1.val * w.2 *
    (ζ w.1.val * deriv φ w.2 * (w.1.val⁻¹ * 0 - w.2 / (3 * w.1.val ^ 3) * 1) +
      φ w.2 * deriv ζ w.1.val * (1 / (3 * w.1.val ^ 2) * 1)) = _
  field_simp [w.1.property.ne']
  ring

/-- The first velocity derivative is ζ(s)φ'(y)/s. -/
theorem bellmanSeparatedExpression_velocity :
    fderiv ℝ (bellmanSeparatedExpression ζ φ) (bellmanAngularPoint w).val (0, 1) =
      ζ w.1.val * deriv φ w.2 / w.1.val := by
  rw [(bellmanSeparatedExpression_hasFDerivAt ζ φ w hζ hφ).fderiv]
  change ζ w.1.val * deriv φ w.2 *
    (w.1.val⁻¹ * 1 - w.2 / (3 * w.1.val ^ 3) * 0) +
      φ w.2 * deriv ζ w.1.val * (1 / (3 * w.1.val ^ 2) * 0) = _
  simp [mul_one, mul_zero, sub_zero, add_zero, div_eq_mul_inv]

end

open Filter
open scoped Topology

/-! # The second velocity derivative of the literal angular separated test -/

/-- Every positive-position point is the literal angular point of its inverse coordinates. -/
theorem bellmanAngularPoint_inverse q hq :
    (bellmanAngularPoint (bellmanAngularHomeomorph.symm ⟨q, hq⟩)).val = q := congrArg Subtype.val (bellmanAngularHomeomorph.apply_symm_apply ⟨q, hq⟩)

/-! # Smooth extension of a separated test across the position axis -/

/-- A separated angular test, extended by zero to nonpositive position. -/
def bellmanAngularTest (ζ φ : ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  if 0 < q.1 then bellmanSeparatedExpression ζ φ q else 0

/-- On positive position, the zero extension agrees locally with the separated expression. -/
theorem bellmanAngularTest_eventuallyEq_positive ζ φ
    q (hq : 0 < q.1) :
    bellmanAngularTest ζ φ =ᶠ[𝓝 q] bellmanSeparatedExpression ζ φ := by
  filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hq] with z hz
  exact ite_eq_left hz

/-! # Compact support of the zero-extended source angular tests -/

section
variable (ζ φ : ℝ → ℝ) (hcζ : HasCompactSupport ζ) (hcφ : HasCompactSupport φ)
  (hs : tsupport ζ ⊆ Ioi (0 : ℝ))
include hcζ hcφ hs

/-- A compact positive radial support times a compact angular support stays away from the
origin. -/
theorem bellmanAngularTest_support_data :
    HasCompactSupport (bellmanAngularTest ζ φ) ∧
      tsupport (bellmanAngularTest ζ φ) ⊆ {q : ℝ × ℝ | 0 < q.1} := by
  let K : Set (BellmanPositiveTime × ℝ) :=
    (Subtype.val ⁻¹' tsupport ζ) ×ˢ tsupport φ
  have hk : IsCompact K := by
    apply IsCompact.prod _ hcφ
    apply Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hcζ
    intro s hsζ
    exact ⟨⟨s, hs hsζ⟩, rfl⟩
  have hPK := hk.image (continuous_subtype_val.comp continuous_bellmanAngularPoint)
  have hin : Function.support (bellmanAngularTest ζ φ) ⊆ (fun w => (bellmanAngularPoint w).val) '' K := by
    intro q hq
    have hx : 0 < q.1 := by
      by_contra hn
      exact hq (ite_eq_right hn)
    have hm : ζ (bellmanTestRadius q) * φ (bellmanTestAngle q) ≠ 0 := by
      change _ ≠ 0 at hq
      simpa [bellmanAngularTest, ite_eq_left hx, bellmanSeparatedExpression] using hq
    refine ⟨(bellmanAngularHomeomorph.symm ⟨q, hx⟩), ?_, (bellmanAngularPoint_inverse q hx)⟩
    constructor
    · exact subset_tsupport ζ (mul_ne_zero_iff.mp hm).1
    · exact subset_tsupport φ (mul_ne_zero_iff.mp hm).2
  have hts :=
    closure_minimal hin hPK.isClosed
  refine ⟨hPK.of_isClosed_subset (isClosed_tsupport _) hts, hts.trans ?_⟩
  rintro q ⟨w, _, rfl⟩
  exact pow_pos w.1.property 3

end

open MeasureTheory Measure

/-! # Local finiteness of the literal degree-dependent radial measure -/

/-- The literal radial weight is finite on compact subsets of positive radius. -/
instance bellmanRadialWeight_finiteOnCompacts (β : ℝ) :
    IsFiniteMeasureOnCompacts (bellmanRadialWeight β) := by
  apply bellman_withDensity_finiteOnCompacts
  apply Continuous.rpow_const continuous_subtype_val
  intro s
  exact Or.inl s.property.ne'

/-- The literal radial weight is sigma finite. -/
instance bellmanRadialWeight_sigmaFinite (β : ℝ) : SigmaFinite (bellmanRadialWeight β) := by
  let : LocallyCompactSpace BellmanPositiveTime := isOpen_Ioi.locallyCompactSpace
  infer_instance

/-- Positive radial Lebesgue measure gives positive mass to every nonempty open radial set. -/
instance bellmanPositiveTimeVolume_isOpenPosMeasure :
    IsOpenPosMeasure bellmanPositiveTimeVolume := by
  constructor
  intro U hU hUne
  have he : Topology.IsOpenEmbedding (Subtype.val : BellmanPositiveTime → ℝ) :=
    isOpen_Ioi.isOpenEmbedding_subtypeVal
  have ho : IsOpen (Subtype.val '' U : Set ℝ) := he.isOpen_iff_image_isOpen.mp hU
  rw [bellmanPositiveTimeVolume, he.measurableEmbedding.comap_apply,
    Measure.restrict_apply ho.measurableSet]
  have hs : (Subtype.val '' U : Set ℝ) ⊆ Ioi (0 : ℝ) := by
    rintro s ⟨t, _, rfl⟩
    exact t.property
  rw [inter_eq_left.mpr hs]
  exact (ho.measure_pos volume (hUne.image Subtype.val)).ne'

/-- The source radial measure is positive on every nonempty open radial set. -/
instance bellmanRadialWeight_isOpenPosMeasure (β : ℝ) :
    IsOpenPosMeasure (bellmanRadialWeight β) := by
  have hm : Measurable (fun s : BellmanPositiveTime =>
      ENNReal.ofReal (s.val ^ (3 - β))) := by fun_prop
  have hn : ∀ᵐ s ∂bellmanPositiveTimeVolume,
      ENNReal.ofReal (s.val ^ (3 - β)) ≠ 0 :=
    ae_of_all _ fun s => (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos s.property _)).ne'
  have hac := withDensity_absolutelyContinuous' hm.aemeasurable hn
  constructor
  intro U hU hUne hz
  exact (hU.measure_pos bellmanPositiveTimeVolume hUne).ne'
    (hac hz)

/-! # Integrating the actual homogeneous angular representation -/

/-- The literal radial integral is the positive Lebesgue integral with s^(3-β). -/
theorem bellmanRadialWeight_integral β (f : ℝ → ℝ) :
    (∫ s, f s.val ∂bellmanRadialWeight β) =
      ∫ s in Ioi 0, s ^ (3 - β) * f s := by
  have hm : Measurable (fun s : BellmanPositiveTime =>
      ENNReal.ofReal (s.val ^ (3 - β))) := by fun_prop
  rw [bellmanRadialWeight, integral_withDensity_eq_integral_toReal_smul hm]
  · have hw (s : BellmanPositiveTime) :
        (ENNReal.ofReal (s.val ^ (3 - β))).toReal = s.val ^ (3 - β) :=
      ENNReal.toReal_ofReal (Real.rpow_nonneg s.property.le _)
    simp [hw]
    have hem : MeasurableEmbedding (Subtype.val : BellmanPositiveTime → ℝ) :=
      MeasurableEmbedding.subtype_coe measurableSet_Ioi
    have he := hem.integral_map
      (fun s => s ^ (3 - β) * f s) (μ := bellmanPositiveTimeVolume)
    rw [map_bellmanPositiveTimeVolume_coe] at he
    exact he.symm
  · exact ae_of_all _ fun _ => ENNReal.ofReal_lt_top

/-- A test supported in positive position integrates against precisely that restriction. -/
theorem bellman_integral_positive_restrict (μ : Measure BellmanPuncturedPlane)
    (f : ℝ × ℝ → ℝ) (hs : tsupport f ⊆ {q : ℝ × ℝ | 0 < q.1}) :
    (∫ q, f q.val ∂μ.restrict {q | 0 < q.val.1}) = ∫ q, f q.val ∂μ := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro q hq
  apply image_eq_zero_of_notMem_tsupport
  exact fun h => hq (hs h)

/-! # Integrability of the literal separated radial and angular test factors -/

/-- A compact positive-radius test has compact support on the positive radial subtype. -/
theorem bellmanRadialTest_compact (ψ : ℝ → ℝ) (hc : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ Ioi 0) :
    HasCompactSupport (fun s : BellmanPositiveTime => ψ s.val) := by
  have hk : IsCompact ((Subtype.val : BellmanPositiveTime → ℝ) ⁻¹' tsupport ψ) := by
    apply Topology.IsInducing.subtypeVal.isCompact_preimage' hc
    intro s hsψ
    exact ⟨⟨s, hs hsψ⟩, rfl⟩
  exact hk.of_isClosed_subset (isClosed_tsupport _)
    (tsupport_comp_subset_preimage ψ continuous_subtype_val)

/-- Dividing a positive-radius compact test by a power of s is integrable for every degree. -/
theorem bellmanRadialTest_integrable β ψ (hψ : Continuous ψ)
    (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ Ioi 0) n :
    Integrable (fun s => ψ s.val / s.val ^ n)
      (bellmanRadialWeight β) := by
  apply ((hψ.comp continuous_subtype_val).div (continuous_subtype_val.pow n)
    (pow_ne_zero n ·.property.ne')).integrable_of_hasCompactSupport
  convert! (bellmanRadialTest_compact ψ hc hs).mul_right using 1

/-- Multiplying a compact angular test by a polynomial is integrable for any Radon angular
measure. -/
theorem bellmanAngularTestFactor_integrable (F : Measure ℝ) [IsFiniteMeasureOnCompacts F]
    ψ (hψ : Continuous ψ) (hc : HasCompactSupport ψ) n :
    Integrable (fun y => y ^ n * ψ y) F := ((continuous_id.pow n).mul hψ).integrable_of_hasCompactSupport hc.mul_left

/-! # Exact derivatives of the smooth zero-extended source tests -/

section
variable (ζ φ : ℝ → ℝ) (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
include hζ hφ

/-- The zero extension has the exact source transport derivative at every angular point. -/
theorem bellmanAngularTest_transport
    w :
    (bellmanAngularPoint w).val.2 *
      fderiv ℝ (bellmanAngularTest ζ φ) (bellmanAngularPoint w).val (1, 0) =
      w.2 / (3 * w.1.val) * deriv ζ w.1.val * φ w.2 -
        w.2 ^ 2 / (3 * w.1.val ^ 2) * ζ w.1.val * deriv φ w.2 := by
  rw [(bellmanAngularTest_eventuallyEq_positive ζ φ (bellmanAngularPoint w).val
    (pow_pos w.1.property 3)).fderiv_eq]
  exact bellmanSeparatedExpression_transport ζ φ w
    (hζ.differentiable (by simp) _) (hφ.differentiable (by simp) _)

/-- The second velocity derivative of the zero extension is exactly ζ(s)φ''(y)/s². -/
theorem bellmanAngularTest_velocity_second
    w :
    fderiv ℝ (fun q => fderiv ℝ (bellmanAngularTest ζ φ) q (0, 1))
      (bellmanAngularPoint w).val (0, 1) =
      ζ w.1.val * deriv (deriv φ) w.2 / w.1.val ^ 2 := by
  have hf : (fderiv ℝ (bellmanAngularTest ζ φ) · (0, 1)) =ᶠ[
      𝓝 (bellmanAngularPoint w).val]
      (fderiv ℝ (bellmanSeparatedExpression ζ φ) · (0, 1)) := by
    filter_upwards [(bellmanAngularTest_eventuallyEq_positive ζ φ (bellmanAngularPoint w).val
      (pow_pos w.1.property 3)).fderiv (𝕜 := ℝ)] with q hq
    congr 1
  rw [hf.fderiv_eq]
  have hd := (bellmanSeparatedExpression_hasFDerivAt ζ (deriv φ) w
    (hζ.differentiable (by simp) _) ((contDiff_infty_iff_deriv.mp hφ).2.differentiable (by simp) _)).mul ((hasDerivAt_inv (by
    rw [bellmanTestRadius_angularPoint]
    exact w.1.property.ne')).comp_hasFDerivAt (bellmanAngularPoint w).val
    (bellmanTestRadius_hasFDerivAt w))
  have he : (fderiv ℝ (bellmanSeparatedExpression ζ φ) · (0, 1)) =ᶠ[
      𝓝 (bellmanAngularPoint w).val]
      (bellmanSeparatedExpression ζ (deriv φ) * (·⁻¹) ∘ bellmanTestRadius) := by
    filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds (pow_pos w.1.property 3)] with q hqp
    rw [show fderiv ℝ (bellmanSeparatedExpression ζ φ) q (0, 1) = bellmanSeparatedExpression ζ (deriv φ) q / bellmanTestRadius q from by
        rw [← bellmanAngularPoint_inverse q hqp]
        rw [bellmanSeparatedExpression_velocity ζ φ (bellmanAngularHomeomorph.symm ⟨q, hqp⟩) ((hζ.differentiable (by simp)) _) ((hφ.differentiable (by simp)) _)]
        rw [bellmanSeparatedExpression, bellmanTestRadius_angularPoint,
          bellmanTestAngle_angularPoint]]
    rfl
  rw [(hd.congr_of_eventuallyEq he).fderiv]
  simp only [bellmanSeparatedExpression, bellmanTestRadius_angularPoint,
    bellmanTestAngle_angularPoint, Function.comp_apply]
  change ζ w.1.val * deriv φ w.2 *
      (-(w.1.val ^ 2)⁻¹ * (1 / (3 * w.1.val ^ 2) * 0)) +
    w.1.val⁻¹ * (ζ w.1.val * deriv (deriv φ) w.2 *
      (w.1.val⁻¹ * 1 - w.2 / (3 * w.1.val ^ 3) * 0) +
      deriv φ w.2 * deriv ζ w.1.val * (1 / (3 * w.1.val ^ 2) * 0)) = _
  field_simp [w.1.property.ne']
  ring

end

/-! # Separated generator integrals for the actual angular product measures -/

/-- The second velocity integral factors with the same radial multiplier as the angular
equation. -/
theorem bellmanAngularRep_velocity_integral β H [SFinite H]
    ζ φ (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    (∫ q, fderiv ℝ (fun z => fderiv ℝ (bellmanAngularTest ζ φ) z (0, 1))
      q.val (0, 1) ∂bellmanAngularRep β H) =
      (∫ s, ζ s.val / s.val ^ 2 ∂bellmanRadialWeight β) *
        (∫ y, deriv (deriv φ) y ∂H) := by
  rw [bellmanAngularRep,
    isOpenEmbedding_bellmanAngularPoint.measurableEmbedding.integral_map]
  have hfun : (fun w =>
      fderiv ℝ (fderiv ℝ (bellmanAngularTest ζ φ) · (0, 1))
        (bellmanAngularPoint w).val (0, 1)) =
      (fun w : BellmanPositiveTime × ℝ =>
        ζ w.1.val / w.1.val ^ 2 * deriv (deriv φ) w.2) := by
    funext w
    rw [bellmanAngularTest_velocity_second ζ φ hζ hφ w]
    ring
  rw [hfun]
  exact integral_prod_mul (fun s : BellmanPositiveTime => ζ s.val / s.val ^ 2)
    (deriv (deriv φ))

/-! # Radial integration by parts with the exact homogeneous exponent -/

/-! # The radial coefficients in the actual homogeneous product representation -/

/-- Dividing a radial test by s^n reduces the literal radial exponent by n. -/
theorem bellmanRadialWeight_integral_div β (ψ : ℝ → ℝ) (n : ℕ) :
    (∫ s, ψ s.val / s.val ^ n ∂bellmanRadialWeight β) =
      ∫ s in Ioi 0, s ^ ((3 - β) - n) * ψ s := by
  rw [bellmanRadialWeight_integral β (fun s => ψ s / s ^ n)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s hs
  change _ = s ^ (3 - β - n) * ψ s
  rw [Real.rpow_sub hs (3 - β) n, Real.rpow_natCast]
  ring

/-- A positive-position supported integrand has the same positive and full real integral. -/
theorem bellman_positiveIntegral_eq_full {ψ : ℝ → ℝ}
    (hs : Function.support ψ ⊆ Ioi 0) :
    (∫ s in Ioi 0, ψ s) = ∫ s, ψ s := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro s hn
  by_contra h
  exact hn (hs h)

/-- The two radial factors satisfy the exact relation required by the angular equation. -/
theorem bellmanRadialWeight_deriv_relation β a b (ha : 0 < a) (hab : a ≤ b)
    ζ (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ)
    (hs : tsupport ζ ⊆ Ioo a b) :
    (∫ s, deriv ζ s.val / s.val ∂bellmanRadialWeight β) =
      (β - 2) * (∫ s, ζ s.val / s.val ^ 2 ∂bellmanRadialWeight β) := by
  have hd := tsupport_deriv_subset.trans hs
  have hs1 : Function.support (fun s => s ^ (2 - β) * deriv ζ s) ⊆ Ioc a b := by
    intro s h
    have hz := (mul_ne_zero_iff.mp h).2
    exact ⟨(hd (subset_tsupport _ hz)).1, (hd (subset_tsupport _ hz)).2.le⟩
  have hs2 : Function.support (fun s => s ^ (1 - β) * ζ s) ⊆ Ioc a b := by
    intro s h
    have hz := (mul_ne_zero_iff.mp h).2
    exact ⟨(hs (subset_tsupport _ hz)).1, (hs (subset_tsupport _ hz)).2.le⟩
  have h1 := bellmanRadialWeight_integral_div β (deriv ζ) 1
  simp only [pow_one, Nat.cast_one] at h1
  rw [h1, bellmanRadialWeight_integral_div]
  norm_num only [Nat.cast_ofNat]
  have he1 : 3 - β - 1 = 2 - β := by ring
  have he2 : 3 - β - 2 = 1 - β := by ring
  rw [he1, he2, bellman_positiveIntegral_eq_full (fun s h => ha.trans (hs1 h).1),
    bellman_positiveIntegral_eq_full (fun s h => ha.trans (hs2 h).1),
    ← intervalIntegral.integral_eq_integral_of_support_subset hs1,
    ← intervalIntegral.integral_eq_integral_of_support_subset hs2]
  have hp : ∀ s ∈ uIcc a b, 0 < s := by
    intro s hs
    rw [uIcc_of_le hab] at hs
    exact ha.trans_le hs.1
  have hw : ContDiffOn ℝ 1 (· ^ (2 - β)) (uIcc a b) :=
    contDiffOn_id.rpow_const_of_ne fun s hs => (hp s hs).ne'
  have he := (hw.absolutelyContinuousOnInterval).integral_mul_deriv_eq_deriv_mul (ContDiffOn.absolutelyContinuousOnInterval
    (hζ.of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).contDiffOn)
  rw [image_eq_zero_of_notMem_tsupport (fun h => (lt_irrefl a) (hs h).1), image_eq_zero_of_notMem_tsupport (fun h => (lt_irrefl b) (hs h).2), mul_zero, mul_zero, sub_self, zero_sub] at he
  have hd := by
    calc
      _ = ∫ s in a..b, (2 - β) * (s ^ (1 - β) * ζ s) := by
        apply intervalIntegral.integral_congr
        intro s hs
        change deriv (· ^ (2 - β)) s * ζ s =
          _
        rw [(Real.hasDerivAt_rpow_const (p := 2 - β) (Or.inl (hp s hs).ne')).deriv]
        ring
      _ = _ := intervalIntegral.integral_const_mul _ _
  rw [hd] at he
  linear_combination he

/-! # A genuine nonzero radial multiplier for the separated adjoint test -/

/-! # Derivation of the source angular weak equation from the actual adjoint pair -/

/-- The actual homogeneous stationary pair has angular measures satisfying the source
equation. -/
theorem exists_angular_adjoint R β (hR : 1 ≤ R) (hβ : 3 ≤ β)
    μ η (hp : IsBellmanAdjointPair 1 R β μ η) :
    ∃ F H,
      (μ.restrict {q | 0 < q.val.1} = bellmanAngularRep β F ∧
        η.restrict {q | 0 < q.val.1} = bellmanAngularRep β H) ∧
      IsBellmanAngularAdjointPair 1 R β F H := by
  let F := bellmanAngularMeasure β μ
  let H := bellmanAngularMeasure β η
  have hrep : μ.restrict {q | 0 < q.val.1} = bellmanAngularRep β F ∧ η.restrict {q | 0 < q.val.1} = bellmanAngularRep β H := by
    exact ⟨bellmanAngularMeasure_representation β μ hp.1.1 hp.2.2.2.2.2.2.1,
      bellmanAngularMeasure_representation β η hp.2.1.1 hp.2.2.2.2.2.2.2⟩
  have hF := bellmanAngularMeasure_finiteOnCompacts β μ hp.1.1
  have hFi := bellmanAngularMeasure_innerRegular β μ hp.1.1
  have hH := bellmanAngularMeasure_finiteOnCompacts β η hp.2.1.1
  have hHi := bellmanAngularMeasure_innerRegular β η hp.2.1.1
  have hlo : F ≤ H := by
    apply bellmanAngularMeasure_mono
    simpa using hp.2.2.2.1
  let : IsFiniteMeasureOnCompacts F := hF
  let : IsFiniteMeasureOnCompacts H := hH
  refine ⟨F, H, hrep, hF, hFi, hH, hHi, ?_, (by
    rw [← bellmanAngularMeasure_smul]
    exact bellmanAngularMeasure_mono β hp.2.2.2.2.1), ?_⟩
  · simpa using hlo
  intro φ hφ hcφ
  let ζ : ContDiffBump (2 : ℝ) :=
    { rIn := 1 / 4
      rOut := 1 / 2
      rIn_pos := by norm_num
      rIn_lt_rOut := by norm_num }
  have hsζ : tsupport ζ ⊆ Ioo 1 3 := by
    rw [ζ.tsupport_eq]
    intro s hsζ
    rw [Metric.mem_closedBall, Real.dist_eq] at hsζ
    grind
  have hsp : tsupport ζ ⊆ Ioi 0 :=
    fun s hsζ' => lt_trans (by norm_num : (0 : ℝ) < 1) (hsζ hsζ').1
  have hζ : ContDiff ℝ (⊤ : ℕ∞) ζ := ζ.contDiff
  have hcζ := ζ.hasCompactSupport
  have hK : 0 < (∫ s, ζ s.val / s.val ^ 2 ∂bellmanRadialWeight β) := by
    apply ((ζ.continuous.comp continuous_subtype_val).div (continuous_subtype_val.pow 2)
      (pow_ne_zero 2 ·.property.ne')).integral_pos_of_hasCompactSupport_nonneg_nonzero (by
        convert! (bellmanRadialTest_compact ζ ζ.hasCompactSupport hsp).mul_right using 1)
      (fun s => div_nonneg ζ.nonneg (sq_nonneg _))
      (x := ⟨2, by norm_num⟩)
    change ζ 2 / 2 ^ 2 ≠ 0
    rw [ζ.one_of_mem_closedBall (Metric.mem_closedBall_self
      (by norm_num : (0 : ℝ) ≤ 1 / 4))]
    norm_num
  have hrel :=
    bellmanRadialWeight_deriv_relation β 1 3 (by norm_num) (by norm_num) ζ ζ.contDiff hsζ
  have hsζp : tsupport ζ ⊆ Ioi 0 :=
    fun s hs => lt_trans (by norm_num : (0 : ℝ) < 1) (hsζ hs).1
  have he := hp.2.2.2.2.2.1 (bellmanAngularTest ζ φ) (by
      apply contDiff_iff_contDiffAt.mpr
      intro q
      by_cases hq : 0 < q.1
      · exact ContDiffAt.congr_of_eventuallyEq
          (by
            have hr : ContDiffAt ℝ (⊤ : ℕ∞) bellmanTestRadius q :=
              contDiffAt_fst.rpow_const_of_ne hq.ne'
            exact (hζ.contDiffAt.comp q hr).mul (hφ.contDiffAt.comp q
              (contDiffAt_snd.div hr (Real.rpow_pos_of_pos hq _).ne')))
          (bellmanAngularTest_eventuallyEq_positive ζ φ q hq)
      · by_cases hn : q.1 = 0
        · have hz := fun h => (lt_irrefl 0) (hsζp h)
          have he := notMem_tsupport_iff_eventuallyEq.mp hz
          have hr : ContinuousAt bellmanTestRadius q :=
            continuousAt_fst.rpow_const (Or.inr (by norm_num : 0 ≤ (3 : ℝ)⁻¹))
          have hr0 : bellmanTestRadius q = 0 := by simp [bellmanTestRadius, hn]
          have hec := by
            have ht : Tendsto bellmanTestRadius (𝓝 q) (𝓝 0) := hr0 ▸ hr
            exact ht.eventually he
          apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
          filter_upwards [hec] with z hz
          simp [bellmanAngularTest, bellmanSeparatedExpression, hz]
        · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
          filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds (lt_of_le_of_ne (le_of_not_gt hq) hn)] with z hz
          exact ite_eq_right (not_lt_of_gt hz))
    (bellmanAngularTest_support_data ζ φ hcζ hcφ hsζp).1
    (by
      intro q hq he
      have hx := (bellmanAngularTest_support_data ζ φ hcζ hcφ hsζp).2 hq
      rw [he] at hx
      change _ < 0 at hx
      exact lt_irrefl 0 hx)
  let fx :=
    fun q => q.2 * fderiv ℝ (bellmanAngularTest ζ φ) q (1, 0)
  let fv :=
    fun q => fderiv ℝ (fderiv ℝ (bellmanAngularTest ζ φ) · (0, 1)) q (0, 1)
  have hts := (bellmanAngularTest_support_data ζ φ hcζ hcφ hsζp).2
  change _ = 0 at he
  rw [← bellman_integral_positive_restrict μ fx
    (tsupport_mul_subset_right.trans ((tsupport_fderiv_apply_subset ℝ (1, 0)).trans hts)),
    ← bellman_integral_positive_restrict η fv ((tsupport_fderiv_apply_subset ℝ (0, 1)).trans
      ((tsupport_fderiv_apply_subset ℝ (0, 1)).trans hts)), hrep.1, hrep.2] at he
  have bellmanAngularRep_transport_integral :
    (∫ q, q.val.2 * fderiv ℝ (bellmanAngularTest ζ φ) q.val (1, 0)
    ∂bellmanAngularRep β F) =
    1 / 3 * (∫ s, deriv ζ s.val / s.val ∂bellmanRadialWeight β) *
      (∫ y, y * φ y ∂F) -
    1 / 3 * (∫ s, ζ s.val / s.val ^ 2 ∂bellmanRadialWeight β) *
      (∫ y, y ^ 2 * deriv φ y ∂F) := by
    have hr1 := by
      simpa using bellmanRadialTest_integrable β (deriv ζ)
        (contDiff_infty_iff_deriv.mp hζ).2.continuous hcζ.deriv (tsupport_deriv_subset.trans hsζp) 1
    have ha1 := by
      simpa using bellmanAngularTestFactor_integrable F φ
        hφ.continuous hcφ 1
    have ha2 := bellmanAngularTestFactor_integrable F (deriv φ) (contDiff_infty_iff_deriv.mp hφ).2.continuous hcφ.deriv 2
    rw [bellmanAngularRep,
      isOpenEmbedding_bellmanAngularPoint.measurableEmbedding.integral_map]
    have hfun : (fun w => (bellmanAngularPoint w).val.2 *
        fderiv ℝ (bellmanAngularTest ζ φ) (bellmanAngularPoint w).val (1, 0)) =
        (fun w : BellmanPositiveTime × ℝ =>
          (1 / 3) * (deriv ζ w.1.val / w.1.val * (w.2 * φ w.2)) -
          (1 / 3) * (ζ w.1.val / w.1.val ^ 2 * (w.2 ^ 2 * deriv φ w.2))) := by
      funext w
      rw [bellmanAngularTest_transport ζ φ hζ hφ w]
      ring
    rw [hfun, integral_sub ((hr1.mul_prod ha1).const_mul (1 / 3))
      (((bellmanRadialTest_integrable β ζ hζ.continuous hcζ hsζp 2).mul_prod ha2).const_mul (1 / 3)), integral_const_mul, integral_const_mul,
      integral_prod_mul (fun s : BellmanPositiveTime => deriv ζ s.val / s.val)
        (fun y : ℝ => y * φ y),
      integral_prod_mul (fun s : BellmanPositiveTime => ζ s.val / s.val ^ 2)
        (fun y : ℝ => y ^ 2 * deriv φ y)]
    ring
  rw [bellmanAngularRep_transport_integral,
    bellmanAngularRep_velocity_integral β H ζ φ hζ hφ, hrel] at he
  exact (mul_eq_zero.mp (by
    linear_combination he)).resolve_left hK.ne'

/-! # Radial scaling used in the angular tail estimate -/

/-- The degree-dependent radial measure transforms with exponent beta minus four. -/
theorem bellmanRadialWeight_map_scale β r hr :
    Measure.map (bellmanRadialScale r hr) (bellmanRadialWeight β) =
      ENNReal.ofReal (r ^ (β - 4)) • bellmanRadialWeight β := by
  rw [bellmanRadialWeight, bellman_map_withDensity _ _ _ (by fun_prop),
    map_bellmanPositiveTimeVolume_radialScale, withDensity_smul_measure]
  have he : (fun s =>
      ENNReal.ofReal (((bellmanRadialScale r hr).symm s).val ^ (3 - β))) =
      ENNReal.ofReal (r ^ (β - 3)) •
        (fun s : BellmanPositiveTime => ENNReal.ofReal (s.val ^ (3 - β))) := by
    funext s
    change ENNReal.ofReal ((r⁻¹ * s.val) ^ (3 - β)) = _
    rw [Real.mul_rpow (inv_nonneg.mpr hr.le) s.property.le,
      ENNReal.ofReal_mul (Real.rpow_nonneg (inv_nonneg.mpr hr.le) _)]
    have hp : (r⁻¹) ^ (3 - β) = r ^ (β - 3) := by
      rw [← Real.rpow_neg_eq_inv_rpow]
      congr 1
      ring
    rw [hp]
    rfl
  rw [he, withDensity_smul _ (by fun_prop), smul_smul,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hr.le)]
  have hp : r⁻¹ * r ^ (β - 3) = r ^ (β - 4) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hr]
    congr 1
    ring
  rw [hp]

/-! # A compact rectangle meeting the position axis but avoiding the origin -/

/-- The source rectangle combines both velocity signs while avoiding zero velocity. -/
def bellmanAngularTailRectangle : Set BellmanPuncturedPlane :=
  {q | 0 ≤ q.val.1 ∧ q.val.1 ≤ 1 ∧ 1 ≤ |q.val.2| ∧ |q.val.2| ≤ 2}

/-- The rectangle stays compact on the punctured plane because its velocities avoid zero. -/
theorem bellmanAngularTailRectangle_isCompact : IsCompact bellmanAngularTailRectangle := by
  have he : bellmanAngularTailRectangle =
      (Subtype.val : BellmanPuncturedPlane → ℝ × ℝ) ⁻¹'
        (Icc (0 : ℝ) 1 ×ˢ {v : ℝ | 1 ≤ |v| ∧ |v| ≤ 2}) := by
    ext q
    simp [bellmanAngularTailRectangle, mem_ofPred_eq, mem_preimage, mem_prod, mem_Icc, and_assoc]
  rw [he]
  apply Topology.IsInducing.subtypeVal.isCompact_preimage'
    (isCompact_Icc.prod (by
        apply isCompact_Icc.of_isClosed_subset
          ((isClosed_le continuous_const continuous_abs).inter
            (isClosed_le continuous_abs continuous_const))
        intro v hv
        exact abs_le.mp hv.2))
  intro q hq
  refine ⟨⟨q, ?_⟩, rfl⟩
  intro hz
  have hv := hq.2.1
  rw [hz] at hv
  norm_num at hv

/-! # Tonelli evaluation of the angular tail weight -/

/-- Integrating the two-sided velocity strips gives the literal angular tail factor. -/
theorem bellmanAngularTail_strip_mass β F
    [IsFiniteMeasureOnCompacts F] :
    (bellmanRadialWeight β).prod F
      {w : BellmanPositiveTime × ℝ | 2 < |w.2| ∧
        1 ≤ |w.1.val * w.2| ∧ |w.1.val * w.2| ≤ 2} =
      bellmanRadialWeight β {s | 1 ≤ s.val ∧ s.val ≤ 2} *
        (∫⁻ y in {y : ℝ | 2 < |y|}, ENNReal.ofReal (|y| ^ (β - 4)) ∂F) := by
  have hm : MeasurableSet {w : BellmanPositiveTime × ℝ | 2 < |w.2| ∧
      1 ≤ |w.1.val * w.2| ∧ |w.1.val * w.2| ≤ 2} := by measurability
  rw [Measure.prod_apply_symm hm]
  have hf : (fun y => bellmanRadialWeight β
      ((fun s => (s, y)) ⁻¹' {w : BellmanPositiveTime × ℝ | 2 < |w.2| ∧
        1 ≤ |w.1.val * w.2| ∧ |w.1.val * w.2| ≤ 2})) =
      {y : ℝ | 2 < |y|}.indicator (fun y =>
        ENNReal.ofReal (|y| ^ (β - 4)) *
          bellmanRadialWeight β {s | 1 ≤ s.val ∧ s.val ≤ 2}) := by
    funext y
    by_cases hy : 2 < |y|
    · rw [indicator_of_mem (show y ∈ {y : ℝ | 2 < |y|} from hy)]
      have he : ((fun s => (s, y)) ⁻¹'
          {w : BellmanPositiveTime × ℝ | 2 < |w.2| ∧
            1 ≤ |w.1.val * w.2| ∧ |w.1.val * w.2| ≤ 2}) =
          {s : BellmanPositiveTime | 1 ≤ |y| * s.val ∧ |y| * s.val ≤ 2} := by
        ext s
        simp [mem_preimage, mem_ofPred_eq, hy, true_and, abs_mul, abs_of_pos s.property,
          mul_comm]
      rw [he]
      have hy : 0 < (|y|) := by linarith
      have hm : MeasurableSet {s : BellmanPositiveTime | 1 ≤ s.val ∧ s.val ≤ 2} := by
        measurability
      have he := congrArg (· {s | 1 ≤ s.val ∧ s.val ≤ 2}) (bellmanRadialWeight_map_scale β (|y|) hy)
      rw [Measure.map_apply (bellmanRadialScale (|y|) hy).measurable hm,
        Measure.smul_apply, smul_eq_mul] at he
      exact he
    · rw [indicator_of_notMem (show y ∉ {y : ℝ | 2 < |y|} from hy)]
      have he : ((fun s => (s, y)) ⁻¹'
          {w : BellmanPositiveTime × ℝ | 2 < |w.2| ∧
            1 ≤ |w.1.val * w.2| ∧ |w.1.val * w.2| ≤ 2}) = ∅ := by simp [*]
      rw [he, measure_empty]
  rw [hf, lintegral_indicator (by measurability), lintegral_mul_const _ (by fun_prop)]
  exact mul_comm _ _

/-! # The literal angular density tail estimate -/

/-- The finite weighted angular mass is the source tail integrability for its actual density. -/
theorem bellmanAngularDensity_tail β μ
    [IsFiniteMeasureOnCompacts μ] F [IsFiniteMeasureOnCompacts F]
    (hrep : μ.restrict {q | 0 < q.val.1} = bellmanAngularRep β F)
    f (hF : F = volume.withDensity (fun x => ENNReal.ofReal (f x)))
    (hf : LocallyIntegrable f volume) (hn : ∀ᵐ x ∂volume, 0 ≤ f x) :
    IntegrableOn (fun y => f y * |y| ^ (β - 4)) {y : ℝ | 2 < |y|} volume := by
  let S : Set ℝ := {y | 2 < |y|}
  have hS : MeasurableSet S := by measurability
  have hm : Measurable (fun y : ℝ => |y| ^ (β - 4)) := by fun_prop
  have hi : IntegrableOn (|·| ^ (β - 4)) S F := by
    apply (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable
      (ae_of_all _ fun y => Real.rpow_nonneg (abs_nonneg y) _)).mp
    have bellmanAngularTail_lintegral_finite : (∫⁻ y in {y : ℝ | 2 < |y|}, ENNReal.ofReal (|y| ^ (β - 4)) ∂F) < ⊤ := by
      have hm :
        (bellmanRadialWeight β).prod F
        {w : BellmanPositiveTime × ℝ | 2 < |w.2| ∧
          1 ≤ |w.1.val * w.2| ∧ |w.1.val * w.2| ≤ 2} < ⊤ := by
        have he : (bellmanRadialWeight β).prod F
            (bellmanAngularPoint ⁻¹' bellmanAngularTailRectangle) =
            μ.restrict {q | 0 < q.val.1} bellmanAngularTailRectangle := by
          rw [hrep, bellmanAngularRep, Measure.map_apply continuous_bellmanAngularPoint.measurable
            bellmanAngularTailRectangle_isCompact.measurableSet]
        calc
          _ ≤ (bellmanRadialWeight β).prod F
              (bellmanAngularPoint ⁻¹' bellmanAngularTailRectangle) :=
            measure_mono (by
                intro w hw
                refine ⟨pow_nonneg w.1.property.le 3,
                  (pow_le_pow_left₀ w.1.property.le ?_ 3).trans_eq (one_pow 3), hw.2.1, hw.2.2⟩
                have hv := hw.2.2
                rw [abs_mul, abs_of_pos w.1.property] at hv
                nlinarith [w.1.property, hw.1])
          _ = _ := he
          _ ≤ μ bellmanAngularTailRectangle := Measure.restrict_le_self _
          _ < ⊤ := bellmanAngularTailRectangle_isCompact.measure_lt_top
      rw [bellmanAngularTail_strip_mass] at hm
      exact ENNReal.lt_top_of_mul_ne_top_right hm.ne (by
          have ho : IsOpen {s : BellmanPositiveTime | 1 < s.val ∧ s.val < 2} :=
            (isOpen_lt continuous_const continuous_subtype_val).inter
              (isOpen_lt continuous_subtype_val continuous_const)
          have hm := ho.measure_pos (bellmanRadialWeight β) (by
            refine ⟨⟨3 / 2, by norm_num⟩, ?_⟩
            norm_num)
          apply ne_of_gt
          exact hm.trans_le (measure_mono (fun s hs => ⟨hs.1.le, hs.2.le⟩)))
    exact (bellmanAngularTail_lintegral_finite).ne
  rw [hF, IntegrableOn, restrict_withDensity hS] at hi
  apply ((integrable_withDensity_iff_integrable_smul₀'
    (hf.aestronglyMeasurable.aemeasurable.ennreal_ofReal).restrict
    (ae_of_all _ fun x => ENNReal.ofReal_lt_top)).mp hi).congr
  filter_upwards [ae_restrict_of_ae hn] with x hx
  rw [ENNReal.toReal_ofReal hx, smul_eq_mul]

/-! # Compatible angular representations, densities and tail estimates -/

end HypoellipticAleksandrov.KineticAleksandrov
