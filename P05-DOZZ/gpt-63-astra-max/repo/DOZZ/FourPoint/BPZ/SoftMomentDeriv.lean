/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.FourPoint.BPZ.SoftCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

@[expose] public noncomputable section

section

/-! # Differentiating the softened mass under the integral

For `a ε : ℝ` with `ε > 0`, a nonnegative measurable weight `w` and a measure `m` on `ℂ`, the
softened mass
`z ↦ ∫ (|x − z|² + ε²)^a w(x) dm(x)`
is twice differentiable (as a function of `z ∈ ℂ ≅ ℝ²`) as soon as it is finite at one point
`z₀`, with derivatives obtained by differentiating under the integral sign.

The key point is the comparison `N(z') ≤ 2 (1 + |z − z'|²/ε²) N(z)` between the softened bases
`N(z) = |x − z|² + ε²`, which gives the same integrability at every `z` and a dominating
function for the derivatives on the unit ball about `z₀`. The derivative bounds
`‖D_z N^a‖ ≤ (2|a|/ε) N^a` and `‖D_z² N^a‖ ≤ ((4|a(a−1)| + 2|a|)/ε²) N^a` (from `N ≥ ε²` and
`|x − z| ≤ N^{1/2}`) then show that the derivatives are also bounded by multiples of the mass. -/

open MeasureTheory Filter Topology

namespace DOZZ.Proofs

/-- The softened mass `∫ (|x − z|² + ε²)^a w(x) dm(x)`. -/
def bpzSoftMassReal (a ε : ℝ) (w : ℂ → ℝ) (m : Measure ℂ) (z : ℂ) : ℝ :=
  ∫ x, (Complex.normSq (x - z) + ε ^ 2) ^ a * w x ∂m

/-- The first derivative `∫ w(x) D_z (|x − z|² + ε²)^a dm(x)` of the softened mass, as a
continuous linear functional on `ℂ`. -/
def bpzSoftMassDeriv (a ε : ℝ) (w : ℂ → ℝ) (m : Measure ℂ) (z : ℂ) : ℂ →L[ℝ] ℝ :=
  ∫ x, w x • bpzSoftDeriv a ε x z ∂m

/-- The second derivative `∫ w(x) D_z² (|x − z|² + ε²)^a dm(x)` of the softened mass, as a
continuous bilinear form on `ℂ`. -/
def bpzSoftMassDeriv2 (a ε : ℝ) (w : ℂ → ℝ) (m : Measure ℂ) (z : ℂ) :
    ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
  ∫ x, w x • bpzSoftDeriv2 a ε x z ∂m

/-! ### Instance shortcuts

Instance search for the second-level space `ℂ →L[ℝ] ℂ →L[ℝ] ℝ` of bilinear forms does not find
`ContinuousENorm`, `PseudoMetrizableSpace` or `NormSMulClass`: the nested search for the inner
space `ℂ →L[ℝ] ℝ` exceeds the default `maxSynthPendingDepth`. The following low-priority local
shortcuts (definitionally the generic instances) repair this without changing the instances used
to elaborate norms, integrals and the statements below. Only the private lemma
`bpzSoftMassDeriv2_integrable_integrand`, which states `Integrable` for a bilinear-form-valued
function, has a type that mentions them. -/

local instance (priority := low) bpzNormedAddCommGroupBilin :
    NormedAddCommGroup (ℂ →L[ℝ] ℂ →L[ℝ] ℝ) := inferInstance

local instance (priority := low) bpzNormedSpaceBilin :
    NormedSpace ℝ (ℂ →L[ℝ] ℂ →L[ℝ] ℝ) := inferInstance

/-! ### Comparison of softened bases at two parameters -/

/-- The softened base `|x − z|² + ε²` is positive when `ε > 0`. -/
theorem bpzSoft_base_pos {ε : ℝ} (hε : 0 < ε) (x z : ℂ) :
    0 < Complex.normSq (x - z) + ε ^ 2 :=
  add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) (pow_pos hε 2)

/-- Comparison of the softened bases at two parameters `z, z'`. -/
theorem bpzSoft_comp_le {ε : ℝ} (hε : 0 < ε) (z z' x : ℂ) :
    Complex.normSq (x - z') + ε ^ 2 ≤
      2 * (1 + ‖z - z'‖ ^ 2 / ε ^ 2) * (Complex.normSq (x - z) + ε ^ 2) := by
  have hε2 := pow_pos hε 2
  have htri : ‖x - z'‖ ≤ ‖x - z‖ + ‖z - z'‖ := by
    refine le_of_eq_of_le ?_ (norm_add_le _ _)
    ring
  have hsq : ‖x - z'‖ ^ 2 ≤ 2 * ‖x - z‖ ^ 2 + 2 * ‖z - z'‖ ^ 2 := by
    nlinarith [norm_nonneg (x - z'), norm_nonneg (x - z), norm_nonneg (z - z'),
      sq_nonneg (‖x - z‖ - ‖z - z'‖)]
  set q : ℝ := ‖z - z'‖ ^ 2 / ε ^ 2 with hq
  have hq0 : 0 ≤ q := by positivity
  have hDq : ‖z - z'‖ ^ 2 = q * ε ^ 2 := by rw [hq]; field_simp
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  nlinarith

/-- For `‖z − z'‖ ≤ 1` the softened bases at `z` and `z'` are comparable with the constant
`2 (1 + 1/ε²)`. -/
theorem bpzSoft_ratio_le {ε : ℝ} (hε : 0 < ε) {z z' : ℂ} (hzz : ‖z - z'‖ ≤ 1) (x : ℂ) :
    Complex.normSq (x - z') + ε ^ 2 ≤
      2 * (1 + 1 / ε ^ 2) * (Complex.normSq (x - z) + ε ^ 2) := by
  refine (bpzSoft_comp_le hε z z' x).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (bpzSoft_base_pos hε x z).le
  bound

/-- A two-sided multiplicative comparison of positive reals gives one for every real power. -/
theorem bpzSoft_rpow_le_aux {P Q C : ℝ} (hP : 0 < P) (hQ : 0 < Q) (hC : 0 < C)
    (h1 : P ≤ C * Q) (h2 : Q ≤ C * P) (a : ℝ) : P ^ a ≤ C ^ |a| * Q ^ a := by
  rcases le_total 0 a with ha | ha
  · rw [abs_of_nonneg ha]
    exact le_of_le_of_eq (Real.rpow_le_rpow hP.le h1 ha) (Real.mul_rpow hC.le hQ.le)
  · rw [abs_of_nonpos ha]
    refine le_of_le_of_eq (Real.rpow_le_rpow_of_nonpos (div_pos hQ hC) (by
      rw [div_le_iff₀ hC]
      linarith [mul_comm C P]) ha) ?_
    rw [Real.div_rpow hQ.le hC.le a, Real.rpow_neg hC.le]; ring

/-- Comparison of the `a`-th powers of the softened bases at two parameters `z, z'`. -/
theorem bpzSoft_rpow_le {ε : ℝ} (hε : 0 < ε) (a : ℝ) (z z' x : ℂ) :
    (Complex.normSq (x - z') + ε ^ 2) ^ a ≤
      (2 * (1 + ‖z - z'‖ ^ 2 / ε ^ 2)) ^ |a| * (Complex.normSq (x - z) + ε ^ 2) ^ a := by
  refine bpzSoft_rpow_le_aux (bpzSoft_base_pos hε x z') (bpzSoft_base_pos hε x z)
    (by positivity) (bpzSoft_comp_le hε z z' x) ?_ a
  have h := bpzSoft_comp_le hε z' z x
  rwa [norm_sub_rev z' z] at h

/-- For `‖z − z'‖ ≤ 1`: `N(z')^a ≤ (2 (1 + 1/ε²))^|a| N(z)^a` for every real `a`. -/
theorem bpzSoft_rpow_le_of_norm_le_one {ε : ℝ} (hε : 0 < ε) (a : ℝ) {z z' : ℂ}
    (hzz : ‖z - z'‖ ≤ 1) (x : ℂ) :
    (Complex.normSq (x - z') + ε ^ 2) ^ a ≤
      (2 * (1 + 1 / ε ^ 2)) ^ |a| * (Complex.normSq (x - z) + ε ^ 2) ^ a := by
  refine bpzSoft_rpow_le_aux (bpzSoft_base_pos hε x z') (bpzSoft_base_pos hε x z)
    (by positivity) (bpzSoft_ratio_le hε hzz x) ?_ a
  exact bpzSoft_ratio_le hε (by rwa [norm_sub_rev]) x

/-! ### Pointwise bounds by `N^a` -/

/-- `N^{a-1} |u| ≤ N^a / ε` for `N = |u|² + ε²`. -/
theorem bpzSoft_rpow_pred_mul_norm_le {ε : ℝ} (hε : 0 < ε) (a : ℝ) (u : ℂ) :
    (Complex.normSq u + ε ^ 2) ^ (a - 1) * ‖u‖ ≤ (Complex.normSq u + ε ^ 2) ^ a / ε := by
  have hN : 0 < Complex.normSq u + ε ^ 2 := add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _)
    (pow_pos hε 2)
  rw [Real.rpow_sub_one hN.ne', div_mul_eq_mul_div, div_le_div_iff₀ hN hε]
  refine le_of_eq_of_le (b := (Complex.normSq u + ε ^ 2) ^ a * (‖u‖ * ε)) ?_ ?_
  · ring
  exact mul_le_mul_of_nonneg_left (by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [sq_nonneg (‖u‖ - ε), sq_nonneg ‖u‖, sq_nonneg ε]) (Real.rpow_nonneg hN.le a)

/-- `N^{a-1} ≤ N^a / ε²` for `N = |u|² + ε²`. -/
theorem bpzSoft_rpow_pred_le {ε : ℝ} (hε : 0 < ε) (a : ℝ) (u : ℂ) :
    (Complex.normSq u + ε ^ 2) ^ (a - 1) ≤ (Complex.normSq u + ε ^ 2) ^ a / ε ^ 2 := by
  have hN : 0 < Complex.normSq u + ε ^ 2 := add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _)
    (pow_pos hε 2)
  rw [Real.rpow_sub_one hN.ne']
  exact div_le_div_of_nonneg_left (Real.rpow_nonneg hN.le a) (pow_pos hε 2)
    (le_add_of_nonneg_left (Complex.normSq_nonneg u))

/-- The second derivative is bounded by `((4|a(a−1)| + 2|a|)/ε²) N^a`. -/
theorem bpzSoftDeriv2_norm_le_rpow (a : ℝ) {ε : ℝ} (hε : 0 < ε) (x z : ℂ) :
    ‖bpzSoftDeriv2 a ε x z‖ ≤
      (4 * |a * (a - 1)| + 2 * |a|) / ε ^ 2 * (Complex.normSq (x - z) + ε ^ 2) ^ a := by
  refine (norm_bpzSoftDeriv2_le a ε x z (bpzSoft_base_pos hε x z)).trans ?_
  refine le_of_le_of_eq (mul_le_mul_of_nonneg_left (bpzSoft_rpow_pred_le hε a _) (by positivity)) ?_
  ring

/-! ### Measurability and continuity in `x` -/

/-- Measurability of the softened power in `x`. -/
theorem bpzSoft_measurable_rpow (a ε : ℝ) (z : ℂ) :
    Measurable (fun x => (Complex.normSq (x - z) + ε ^ 2) ^ a) := by
  fun_prop

/-- Continuity of the first derivative in the integration variable `x`. -/
theorem bpzSoftDeriv_continuous_left (a : ℝ) {ε : ℝ} (hε : 0 < ε) (z : ℂ) :
    Continuous (bpzSoftDeriv a ε · z) := by
  refine (continuous_const.mul (Continuous.rpow_const ?_ fun x => Or.inl (bpzSoft_base_pos hε x z).ne')).smul ((innerSL ℝ).continuous.comp (continuous_id.sub continuous_const))
  fun_prop

/-- Continuity of the second derivative in the integration variable `x`. -/
theorem bpzSoftDeriv2_continuous_left (a : ℝ) {ε : ℝ} (hε : 0 < ε) (z : ℂ) :
    Continuous (bpzSoftDeriv2 a ε · z) := by
  have hbase : Continuous (fun x => Complex.normSq (x - z) + ε ^ 2) := by fun_prop
  have hc2 : Continuous
      (fun x => 4 * a * (a - 1) * (Complex.normSq (x - z) + ε ^ 2) ^ (a - 2)) :=
    continuous_const.mul (hbase.rpow_const fun x => Or.inl (bpzSoft_base_pos hε x z).ne')
  have hc1 : Continuous
      (fun x => 2 * a * (Complex.normSq (x - z) + ε ^ 2) ^ (a - 1)) :=
    continuous_const.mul (hbase.rpow_const fun x => Or.inl (bpzSoft_base_pos hε x z).ne')
  have hL : Continuous (fun x => innerSL ℝ (x - z)) :=
    (innerSL ℝ).continuous.comp (continuous_id.sub continuous_const)
  exact (hc2.smul ((ContinuousLinearMap.smulRightL ℝ ℂ (ℂ →L[ℝ] ℝ)).continuous₂.comp₂ hL hL)).add (hc1.smul continuous_const)

/-! ### Integrability -/

/-- If the softened mass is finite at one point `z₀`, it is finite at every point. -/
theorem integrable_bpzSoftMass_of {a ε : ℝ} (hε : 0 < ε) {w : ℂ → ℝ} (hw : Measurable w)
    (hw0 : ∀ x, 0 ≤ w x) {m : Measure ℂ} {z₀ : ℂ}
    (hint : Integrable (fun x => (Complex.normSq (x - z₀) + ε ^ 2) ^ a * w x) m) :
    ∀ z, Integrable (fun x => (Complex.normSq (x - z) + ε ^ 2) ^ a * w x) m := by
  intro z
  refine Integrable.mono' (hint.const_mul ((2 * (1 + ‖z₀ - z‖ ^ 2 / ε ^ 2)) ^ |a|)) ?_ ?_
  · exact ((bpzSoft_measurable_rpow a ε z).mul hw).aestronglyMeasurable
  · refine Eventually.of_forall fun x => ?_
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (bpzSoft_base_pos hε x z).le a) (hw0 x)), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (bpzSoft_rpow_le hε a z₀ z x) (hw0 x)

/-- Pointwise bound for the first-derivative integrand at the same point. -/
theorem bpzSoftDeriv_norm_smul_le_self {a ε : ℝ} (hε : 0 < ε) {w : ℂ → ℝ}
    (hw0 : ∀ x, 0 ≤ w x) (x z : ℂ) :
    ‖w x • bpzSoftDeriv a ε x z‖ ≤
      2 * |a| / ε * ((Complex.normSq (x - z) + ε ^ 2) ^ a * w x) := by
  /- The first derivative is bounded by `(2|a|/ε) N^a`. -/
  have bpzSoftDeriv_norm_le_rpow :
      ‖bpzSoftDeriv a ε x z‖ ≤ 2 * |a| / ε * (Complex.normSq (x - z) + ε ^ 2) ^ a := by
    refine (norm_bpzSoftDeriv_le a ε x z).trans ?_
    refine le_of_le_of_eq (b := 2 * |a| * ((Complex.normSq (x - z) + ε ^ 2) ^ a / ε)) ?_ ?_
    · refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (bpzSoft_rpow_pred_mul_norm_le hε a _) (by positivity))
      ring
    ring
  rw [norm_smul, Real.norm_of_nonneg (hw0 x)]
  refine le_of_le_of_eq (mul_le_mul_of_nonneg_left (bpzSoftDeriv_norm_le_rpow) (hw0 x)) ?_
  ring

/-- Pointwise bound for the second-derivative integrand at the same point. -/
theorem bpzSoftDeriv2_norm_smul_le_self {a ε : ℝ} (hε : 0 < ε) {w : ℂ → ℝ}
    (hw0 : ∀ x, 0 ≤ w x) (x z : ℂ) :
    ‖w x • bpzSoftDeriv2 a ε x z‖ ≤
      (4 * |a * (a - 1)| + 2 * |a|) / ε ^ 2 *
        ((Complex.normSq (x - z) + ε ^ 2) ^ a * w x) := by
  rw [norm_smul, Real.norm_of_nonneg (hw0 x)]
  calc w x * ‖bpzSoftDeriv2 a ε x z‖
      ≤ w x * ((4 * |a * (a - 1)| + 2 * |a|) / ε ^ 2 *
          (Complex.normSq (x - z) + ε ^ 2) ^ a) :=
        mul_le_mul_of_nonneg_left (bpzSoftDeriv2_norm_le_rpow a hε x z) (hw0 x)
    _ = (4 * |a * (a - 1)| + 2 * |a|) / ε ^ 2 *
        ((Complex.normSq (x - z) + ε ^ 2) ^ a * w x) := by ring

/-- The first-derivative integrand is integrable. -/
theorem bpzSoftMassDeriv_integrable_integrand {a ε : ℝ} (hε : 0 < ε) {w : ℂ → ℝ}
    (hw : Measurable w) (hw0 : ∀ x, 0 ≤ w x) {m : Measure ℂ} {z₀ : ℂ}
    (hint : Integrable (fun x => (Complex.normSq (x - z₀) + ε ^ 2) ^ a * w x) m) :
    Integrable (fun x => w x • bpzSoftDeriv a ε x z₀) m := by
  refine Integrable.mono' (hint.const_mul _) ?_
    (Eventually.of_forall (bpzSoftDeriv_norm_smul_le_self hε hw0 · z₀))
  exact hw.aestronglyMeasurable.smul (bpzSoftDeriv_continuous_left a hε z₀).aestronglyMeasurable

/-- The second-derivative integrand is integrable. (Private: its statement involves the local
instance shortcuts above.) -/
private theorem bpzSoftMassDeriv2_integrable_integrand {a ε : ℝ} (hε : 0 < ε) {w : ℂ → ℝ}
    (hw : Measurable w) (hw0 : ∀ x, 0 ≤ w x) {m : Measure ℂ} {z₀ : ℂ}
    (hint : Integrable (fun x => (Complex.normSq (x - z₀) + ε ^ 2) ^ a * w x) m) :
    Integrable (fun x => w x • bpzSoftDeriv2 a ε x z₀) m := by
  refine Integrable.mono' (hint.const_mul ((4 * |a * (a - 1)| + 2 * |a|) / ε ^ 2)) ?_
    (Eventually.of_forall fun x => bpzSoftDeriv2_norm_smul_le_self hε hw0 x z₀)
  exact hw.aestronglyMeasurable.smul (bpzSoftDeriv2_continuous_left a hε z₀).aestronglyMeasurable

/-! ### Differentiation under the integral sign -/

/-- The softened mass is differentiable, with derivative `bpzSoftMassDeriv`. -/
theorem hasFDerivAt_bpzSoftMassReal {a ε : ℝ} (hε : 0 < ε) {w : ℂ → ℝ} (hw : Measurable w)
    (hw0 : ∀ x, 0 ≤ w x) {m : Measure ℂ} {z₀ : ℂ}
    (hint : Integrable (fun x => (Complex.normSq (x - z₀) + ε ^ 2) ^ a * w x) m) :
    HasFDerivAt (bpzSoftMassReal a ε w m) (bpzSoftMassDeriv a ε w m z₀) z₀ := by
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := m)
    (F := fun z x => (Complex.normSq (x - z) + ε ^ 2) ^ a * w x)
    (F' := fun z x => w x • bpzSoftDeriv a ε x z)
    (bound := fun x => 2 * |a| / ε * (2 * (1 + 1 / ε ^ 2)) ^ |a| *
      ((Complex.normSq (x - z₀) + ε ^ 2) ^ a * w x))
    (Metric.ball_mem_nhds z₀ one_pos) ?_ hint ?_ ?_ (hint.const_mul _) ?_
  · exact Eventually.of_forall fun z =>
      ((bpzSoft_measurable_rpow a ε z).mul hw).aestronglyMeasurable
  · exact hw.aestronglyMeasurable.smul (bpzSoftDeriv_continuous_left a hε z₀).aestronglyMeasurable
  · refine Eventually.of_forall fun x z hz => ?_
    rw [Metric.mem_ball', dist_eq_norm] at hz
    /- Domination of the first-derivative integrand for `‖z₀ − z‖ ≤ 1`. -/
    refine (bpzSoftDeriv_norm_smul_le_self hε hw0 x z).trans ?_
    refine le_of_le_of_eq (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (bpzSoft_rpow_le_of_norm_le_one hε a hz.le x) (hw0 x)) (by positivity)) ?_
    ring
  · refine Eventually.of_forall fun x z _ => ?_
    exact (hasFDerivAt_bpzSoft a ε x z (bpzSoft_base_pos hε x z)).mul_const _

/-- The first derivative of the softened mass is differentiable, with derivative
`bpzSoftMassDeriv2`. -/
theorem hasFDerivAt_bpzSoftMassDeriv {a ε : ℝ} (hε : 0 < ε) {w : ℂ → ℝ} (hw : Measurable w)
    (hw0 : ∀ x, 0 ≤ w x) {m : Measure ℂ} {z₀ : ℂ}
    (hint : Integrable (fun x => (Complex.normSq (x - z₀) + ε ^ 2) ^ a * w x) m) :
    HasFDerivAt (bpzSoftMassDeriv a ε w m) (bpzSoftMassDeriv2 a ε w m z₀) z₀ := by
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := m)
    (F := fun z x => w x • bpzSoftDeriv a ε x z)
    (F' := fun z x => w x • bpzSoftDeriv2 a ε x z)
    (bound := fun x => (4 * |a * (a - 1)| + 2 * |a|) / ε ^ 2 * (2 * (1 + 1 / ε ^ 2)) ^ |a| *
      ((Complex.normSq (x - z₀) + ε ^ 2) ^ a * w x))
    (Metric.ball_mem_nhds z₀ one_pos) ?_ ?_ ?_ ?_ (hint.const_mul _) ?_
  · exact Eventually.of_forall fun z =>
      hw.aestronglyMeasurable.smul (bpzSoftDeriv_continuous_left a hε z).aestronglyMeasurable
  · exact bpzSoftMassDeriv_integrable_integrand hε hw hw0 hint
  · exact hw.aestronglyMeasurable.smul (bpzSoftDeriv2_continuous_left a hε z₀).aestronglyMeasurable
  · refine Eventually.of_forall fun x z hz => ?_
    rw [Metric.mem_ball', dist_eq_norm] at hz
    /- Domination of the second-derivative integrand for `‖z₀ − z‖ ≤ 1`. -/
    refine (bpzSoftDeriv2_norm_smul_le_self hε hw0 x z).trans ?_
    refine le_of_le_of_eq (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (bpzSoft_rpow_le_of_norm_le_one hε a hz.le x) (hw0 x)) (by positivity)) ?_
    ring
  · refine Eventually.of_forall fun x z _ => ?_
    exact (hasFDerivAt_bpzSoftDeriv a ε x z (bpzSoft_base_pos hε x z)).const_smul (w x)

/-! ### Bounds on the derivatives of the mass -/

/-- The first derivative of the softened mass is bounded by `(2|a|/ε)` times the mass. -/
theorem norm_bpzSoftMassDeriv_le {a ε : ℝ} (hε : 0 < ε) {w : ℂ → ℝ} (hw : Measurable w)
    (hw0 : ∀ x, 0 ≤ w x) {m : Measure ℂ} {z₀ : ℂ}
    (hint : Integrable (fun x => (Complex.normSq (x - z₀) + ε ^ 2) ^ a * w x) m) :
    ‖bpzSoftMassDeriv a ε w m z₀‖ ≤ 2 * |a| / ε * bpzSoftMassReal a ε w m z₀ := by
  trans ∫ x, ‖w x • bpzSoftDeriv a ε x z₀‖ ∂m
  · exact le_of_eq_of_le rfl (norm_integral_le_integral_norm _)
  exact le_of_le_of_eq (integral_mono (bpzSoftMassDeriv_integrable_integrand hε hw hw0 hint).norm (hint.const_mul _) (bpzSoftDeriv_norm_smul_le_self hε hw0 · z₀)) (integral_const_mul _ _)

/-- The second derivative of the softened mass is bounded by `(4|a(a−1)| + 2|a|)/ε²` times the
mass. -/
theorem norm_bpzSoftMassDeriv2_le {a ε : ℝ} (hε : 0 < ε) {w : ℂ → ℝ} (hw : Measurable w)
    (hw0 : ∀ x, 0 ≤ w x) {m : Measure ℂ} {z₀ : ℂ}
    (hint : Integrable (fun x => (Complex.normSq (x - z₀) + ε ^ 2) ^ a * w x) m) :
    ‖bpzSoftMassDeriv2 a ε w m z₀‖ ≤
      (4 * |a * (a - 1)| + 2 * |a|) / ε ^ 2 * bpzSoftMassReal a ε w m z₀ := by
  have hI := bpzSoftMassDeriv2_integrable_integrand hε hw hw0 hint
  have hg := hint.const_mul ((4 * |a * (a - 1)| + 2 * |a|) / ε ^ 2)
  calc ‖bpzSoftMassDeriv2 a ε w m z₀‖
      = ‖∫ x, w x • bpzSoftDeriv2 a ε x z₀ ∂m‖ := rfl
    _ ≤ ∫ x, ‖w x • bpzSoftDeriv2 a ε x z₀‖ ∂m := norm_integral_le_integral_norm _
    _ ≤ ∫ x, (4 * |a * (a - 1)| + 2 * |a|) / ε ^ 2 *
          ((Complex.normSq (x - z₀) + ε ^ 2) ^ a * w x) ∂m :=
        integral_mono hI.norm hg fun x => bpzSoftDeriv2_norm_smul_le_self hε hw0 x z₀
    _ = (4 * |a * (a - 1)| + 2 * |a|) / ε ^ 2 * bpzSoftMassReal a ε w m z₀ :=
        integral_const_mul _ _

/-! ### The derivatives in coordinates -/

end DOZZ.Proofs

end

section

/-! # Differentiating a negative moment of the random softened mass

Let `m : Ω → Measure ℂ` be a random measure, and write `I(ω, z) = bpzSoftMassReal a ε w (m ω) z`
for the softened mass of `m ω` at `z`, with `DI(ω, z) = bpzSoftMassDeriv a ε w (m ω) z` and
`D²I(ω, z) = bpzSoftMassDeriv2 a ε w (m ω) z` its first and second derivatives in `z`. Suppose
that almost surely `I(ω, z) ≥ Y(ω) > 0` for `z` in the unit ball about `z₀`, with `Y^{-s}`
integrable. Then the negative moment `z ↦ ∫ I(ω, z)^{-s} dP(ω)` is differentiable at `z₀`
(`hasFDerivAt_bpzSoftMoment`), with derivative `∫ (−s I^{-s-1}) • DI dP`, and this derivative
is itself differentiable at `z₀` (`hasFDerivAt_bpzSoftMomentDeriv`), with derivative
`∫ (s (s+1) I^{-s-2}) • (DI ⊗ DI) + (−s I^{-s-1}) • D²I dP`, where `(DI ⊗ DI) h = (DI h) • DI` is
written `DI.smulRight DI`. The scalar evaluations of the two integrals on test vectors are
`bpzSoftMoment_deriv_apply` and `bpzSoftMoment_deriv2_apply`.

The proofs differentiate under the integral sign (`hasFDerivAt_integral_of_dominated_of_fderiv_le`)
on the unit ball about `z₀`. The dominating function is a multiple of `Y^{-s}`: by
`‖DI‖ ≤ (2|a|/ε) I` and `‖D²I‖ ≤ ((4|a(a−1)| + 2|a|)/ε²) I`, the derivatives of `I^{-s}` and of
`I^{-s-1} DI` are bounded by constants times `I^{-s} ≤ Y^{-s}`.

The file is organised as follows: real-power algebra and pointwise calculus for a positive
differentiable function `J` on `ℂ`; their specialization to the softened mass of a fixed measure
(derivative formulas and norm bounds); measurability and integrability for the random mass; the
two differentiation theorems; and the evaluations on vectors. -/

open MeasureTheory Filter Topology

namespace DOZZ.Proofs

/-! ### Instance shortcuts

As in `SoftMassDeriv`, instance search for norms, `Integrable` and scalar multiplication on the
space `ℂ →L[ℝ] ℂ →L[ℝ] ℝ` of bilinear forms needs the low-priority shortcuts defined there
(`bpzNormedAddCommGroupBilin`, `bpzNormedSpaceBilin`, definitionally the generic instances). We
re-activate them locally. They are used in proofs, and in the statement of the private lemma
`integrable_bpzSoftMomentField2`; no public statement below mentions them. -/

attribute [local instance low] bpzNormedAddCommGroupBilin bpzNormedSpaceBilin

/-! ### Real-power algebra -/

/-- `J^(r-1) * J = J^r` for `J > 0`. -/
theorem bpzRpow_pred_mul {J : ℝ} (hJ : 0 < J) (r : ℝ) : J ^ (r - 1) * J = J ^ r := by
  rw [Real.rpow_sub_one hJ.ne', div_mul_cancel₀ _ hJ.ne']

/-- `J^(r-2) * (J * J) = J^r` for `J > 0`. -/
theorem bpzRpow_sub_two_mul_mul {J : ℝ} (hJ : 0 < J) (r : ℝ) : J ^ (r - 2) * (J * J) = J ^ r := by
  have h1 := bpzRpow_pred_mul hJ (r - 1)
  conv at h1 => lhs; lhs; rhs; equals r - 2 => ring
  rw [← mul_assoc, h1, bpzRpow_pred_mul hJ r]

/-- The negative power is antitone: `J^(-s) ≤ Y^(-s)` for `0 < Y ≤ J` and `0 ≤ s`. -/
theorem bpzRpow_neg_le {s J Y : ℝ} (hs : 0 ≤ s) (hY : 0 < Y) (hYJ : Y ≤ J) :
    J ^ (-s) ≤ Y ^ (-s) :=
  Real.rpow_le_rpow_of_nonpos hY hYJ (by linarith)

/-! ### Pointwise calculus -/

/-- The derivative of the vector field `y ↦ (−s J(y)^(−s−1)) • DJ(y)`, where `J` is a positive
differentiable function with derivative `DJ`, and `DJ` is differentiable with derivative `DDJ`. -/
theorem hasFDerivAt_bpzMomentField {J : ℂ → ℝ} {DJ : ℂ → ℂ →L[ℝ] ℝ}
    {DDJ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ} {z : ℂ} (s : ℝ)
    (hJ : HasFDerivAt J (DJ z) z) (hDJ : HasFDerivAt DJ DDJ z) (hpos : 0 < J z) :
    HasFDerivAt (fun y => (-s * J y ^ (-s - 1)) • DJ y)
      ((s * (s + 1) * J z ^ (-s - 2)) • (DJ z).smulRight (DJ z) +
        (-s * J z ^ (-s - 1)) • DDJ) z := by
  have h1 : HasFDerivAt (fun y => J y ^ (-s - 1)) (((-s - 1) * J z ^ (-s - 2)) • DJ z) z := by
    have h := hJ.rpow_const (p := -s - 1) (Or.inl hpos.ne')
    rwa [show -s - 1 - 1 = -s - 2 by ring] at h
  have h3 := (h1.const_mul (-s)).fun_smul hDJ
  conv at h3 => arg 2; rhs; equals (s * (s + 1) * J z ^ (-s - 2)) • (DJ z).smulRight (DJ z) =>
    ext h
    simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul, smul_smul]
    congr 1
    ring
  rw [add_comm] at h3
  exact h3

/-- Norm bound for the first-moment vector field `(−s J^(−s−1)) • D`: if `‖D‖ ≤ A J` and
`0 < Y ≤ J`, the norm is at most `s A Y^(−s)`. -/
theorem norm_bpzMomentField_le {s J Y A : ℝ} {D : ℂ →L[ℝ] ℝ} (hs : 0 ≤ s) (hY : 0 < Y)
    (hYJ : Y ≤ J) (hA : 0 ≤ A) (hD : ‖D‖ ≤ A * J) :
    ‖(-s * J ^ (-s - 1)) • D‖ ≤ s * A * Y ^ (-s) := by
  have hJ : 0 < J := hY.trans_le hYJ
  have h1 : 0 ≤ J ^ (-s - 1) := Real.rpow_nonneg hJ.le _
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg hs, abs_of_nonneg h1]
  refine le_trans (mul_le_mul_of_nonneg_left hD (mul_nonneg hs h1)) ?_
  refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (bpzRpow_neg_le hs hY hYJ) (mul_nonneg hs hA))
  rw [← bpzRpow_pred_mul hJ (-s)]; ring

/-- Norm bound for the derivative of the first-moment vector field: if `‖D‖ ≤ A J`, `‖DD‖ ≤ B J`
and `0 < Y ≤ J`, the norm is at most `(s (s+1) A² + s B) Y^(−s)`. -/
theorem norm_bpzMomentField2_le {s J Y A B : ℝ} {D : ℂ →L[ℝ] ℝ} {DD : ℂ →L[ℝ] ℂ →L[ℝ] ℝ}
    (hs : 0 ≤ s) (hY : 0 < Y) (hYJ : Y ≤ J) (hA : 0 ≤ A)
    (hD : ‖D‖ ≤ A * J) (hDD : ‖DD‖ ≤ B * J) :
    ‖(s * (s + 1) * J ^ (-s - 2)) • D.smulRight D + (-s * J ^ (-s - 1)) • DD‖ ≤
      (s * (s + 1) * A ^ 2 + s * B) * Y ^ (-s) := by
  have hJ : 0 < J := hY.trans_le hYJ
  have h1 : 0 ≤ J ^ (-s - 1) := Real.rpow_nonneg hJ.le _
  have h2 : 0 ≤ J ^ (-s - 2) := Real.rpow_nonneg hJ.le _
  have hk : 0 ≤ s * (s + 1) * J ^ (-s - 2) := mul_nonneg (mul_nonneg hs (by linarith)) h2
  have hT1 : ‖(s * (s + 1) * J ^ (-s - 2)) • D.smulRight D‖ ≤ s * (s + 1) * A ^ 2 * J ^ (-s) := by
    rw [norm_smul, Real.norm_of_nonneg hk, ContinuousLinearMap.norm_smulRight_apply]
    refine le_of_le_of_eq (b := s * (s + 1) * J ^ (-s - 2) * ((A * J) * (A * J))) ?_ ?_
    · exact mul_le_mul_of_nonneg_left (mul_le_mul hD hD (norm_nonneg _) (mul_nonneg hA hJ.le)) hk
    trans s * (s + 1) * A ^ 2 * (J ^ (-s - 2) * (J * J))
    · ring
    rw [bpzRpow_sub_two_mul_mul hJ]
  have hT2 : ‖(-s * J ^ (-s - 1)) • DD‖ ≤ s * B * J ^ (-s) := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg hs, abs_of_nonneg h1]
    refine le_of_le_of_eq (mul_le_mul_of_nonneg_left hDD (mul_nonneg hs h1)) ?_
    rw [← bpzRpow_pred_mul hJ (-s)]; ring
  refine le_trans (norm_add_le _ _) ?_
  trans (s * (s + 1) * A ^ 2 + s * B) * J ^ (-s)
  · refine le_of_le_of_eq (add_le_add hT1 hT2) ?_
    ring
  refine mul_le_mul_of_nonneg_left (bpzRpow_neg_le hs hY hYJ) ?_
  refine add_nonneg (mul_nonneg (mul_nonneg hs (by linarith)) (sq_nonneg A)) (mul_nonneg hs ?_)
  have := (norm_nonneg DD).trans hDD
  exact nonneg_of_mul_nonneg_left this hJ

/-! ### Fixed measure

For a single measure `μ` on `ℂ` with finite softened mass at `z`, the negative power of the mass
and the first-moment vector field are differentiable at `z` wherever the mass is positive, with the
derivatives obtained from `bpzSoftMassDeriv` and `bpzSoftMassDeriv2`; their norms are bounded by
constants times `Y^(−s)` for every lower bound `0 < Y ≤ I(z)`. -/

/-- Domination of the first-moment vector field by `s (2|a|/ε) Y^(−s)`. -/
theorem norm_bpzSoftMassField_le {a ε s : ℝ} (hε : 0 < ε) (hs : 0 ≤ s) {w : ℂ → ℝ}
    (hw : Measurable w) (hw0 : ∀ x, 0 ≤ w x) {μ : Measure ℂ} {z : ℂ}
    (hint : Integrable (fun x => (Complex.normSq (x - z) + ε ^ 2) ^ a * w x) μ)
    {Y : ℝ} (hY : 0 < Y) (hYI : Y ≤ bpzSoftMassReal a ε w μ z) :
    ‖(-s * bpzSoftMassReal a ε w μ z ^ (-s - 1)) • bpzSoftMassDeriv a ε w μ z‖ ≤
      s * (2 * |a| / ε) * Y ^ (-s) :=
  norm_bpzMomentField_le hs hY hYI (by positivity) (norm_bpzSoftMassDeriv_le hε hw hw0 hint)

/-! ### Random mass: measurability and integrability -/

/-! ### Differentiation under the integral sign -/

/-- **Differentiation of the negative moment of the random softened mass.** If almost surely
`I(ω, z) ≥ Y(ω) > 0` for `z` in the unit ball about `z₀`, with `Y^(−s)` integrable, then
`z ↦ ∫ I(ω, z)^(−s) dP(ω)` is differentiable at `z₀`, with derivative
`∫ (−s I(ω, z₀)^(−s−1)) • DI(ω, z₀) dP(ω)`. -/
theorem hasFDerivAt_bpzSoftMoment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (m : Ω → Measure ℂ) {a ε s : ℝ} (hε : 0 < ε) (hs : 0 < s) {w : ℂ → ℝ} (hw : Measurable w)
    (hw0 : ∀ x, 0 ≤ w x) {z₀ : ℂ}
    (hmeasI : ∀ z, AEStronglyMeasurable (fun ω => bpzSoftMassReal a ε w (m ω) z) P)
    (hmeasD : AEStronglyMeasurable (fun ω => bpzSoftMassDeriv a ε w (m ω) z₀) P)
    (hint : ∀ᵐ ω ∂P, Integrable (fun x => (Complex.normSq (x - z₀) + ε ^ 2) ^ a * w x) (m ω))
    {Y : Ω → ℝ} (hYpos : ∀ᵐ ω ∂P, 0 < Y ω)
    (hlow : ∀ᵐ ω ∂P, ∀ z ∈ Metric.ball z₀ 1, Y ω ≤ bpzSoftMassReal a ε w (m ω) z)
    (hYint : Integrable (Y · ^ (-s)) P) :
    HasFDerivAt (fun z => ∫ ω, bpzSoftMassReal a ε w (m ω) z ^ (-s) ∂P)
      (∫ ω, (-s * bpzSoftMassReal a ε w (m ω) z₀ ^ (-s - 1)) •
        bpzSoftMassDeriv a ε w (m ω) z₀ ∂P) z₀ := by
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := P)
    (F := fun z ω => bpzSoftMassReal a ε w (m ω) z ^ (-s))
    (F' := fun z ω => (-s * bpzSoftMassReal a ε w (m ω) z ^ (-s - 1)) •
      bpzSoftMassDeriv a ε w (m ω) z)
    (bound := (s * (2 * |a| / ε) * Y · ^ (-s)))
    (Metric.ball_mem_nhds z₀ one_pos) ?_ ?_ ?_ ?_ (hYint.const_mul _) ?_
  · exact Eventually.of_forall fun z =>
      ((hmeasI z).aemeasurable.pow_const (-s)).aestronglyMeasurable
  · refine Integrable.mono' hYint ((hmeasI z₀).aemeasurable.pow_const (-s)).aestronglyMeasurable ?_
    filter_upwards [hYpos, hlow] with ω hY hl
    have h1 := hl z₀ (Metric.mem_ball_self one_pos)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hY.trans_le h1).le _)]
    exact bpzRpow_neg_le hs.le hY h1
  · exact (((hmeasI z₀).aemeasurable.pow_const (-s - 1)).const_mul (-s)).aestronglyMeasurable.smul
      hmeasD
  · filter_upwards [hint, hYpos, hlow] with ω hω hY hl z hz
    exact norm_bpzSoftMassField_le hε hs.le hw hw0 (integrable_bpzSoftMass_of hε hw hw0 hω z) hY
      (hl z hz)
  · filter_upwards [hint, hYpos, hlow] with ω hω hY hl z hz
    /- The negative power of the softened mass is differentiable where the mass is positive. -/
    exact (hasFDerivAt_bpzSoftMassReal hε hw hw0 (integrable_bpzSoftMass_of hε hw hw0 hω z)).rpow_const (Or.inl (hY.trans_le (hl z hz)).ne')

/-- **Differentiation of the derivative of the negative moment.** Under the hypotheses of
`hasFDerivAt_bpzSoftMoment`, with measurability of `DI(·, z)` on the unit ball about `z₀` and of
`D²I(·, z₀)`, the map `z ↦ ∫ (−s I(ω, z)^(−s−1)) • DI(ω, z) dP(ω)` is differentiable at `z₀`, with
derivative
`∫ (s (s+1) I(ω, z₀)^(−s−2)) • (DI(ω, z₀) ⊗ DI(ω, z₀)) + (−s I(ω, z₀)^(−s−1)) • D²I(ω, z₀) dP(ω)`
where `(DI.smulRight DI) h = (DI h) • DI`. -/
theorem hasFDerivAt_bpzSoftMomentDeriv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (m : Ω → Measure ℂ) {a ε s : ℝ} (hε : 0 < ε) (hs : 0 < s) {w : ℂ → ℝ} (hw : Measurable w)
    (hw0 : ∀ x, 0 ≤ w x) {z₀ : ℂ}
    (hmeasI : ∀ z, AEStronglyMeasurable (fun ω => bpzSoftMassReal a ε w (m ω) z) P)
    (hmeasD : ∀ z ∈ Metric.ball z₀ 1,
      AEStronglyMeasurable (fun ω => bpzSoftMassDeriv a ε w (m ω) z) P)
    (hmeasD2 : AEStronglyMeasurable (fun ω => bpzSoftMassDeriv2 a ε w (m ω) z₀) P)
    (hint : ∀ᵐ ω ∂P, Integrable (fun x => (Complex.normSq (x - z₀) + ε ^ 2) ^ a * w x) (m ω))
    {Y : Ω → ℝ} (hYpos : ∀ᵐ ω ∂P, 0 < Y ω)
    (hlow : ∀ᵐ ω ∂P, ∀ z ∈ Metric.ball z₀ 1, Y ω ≤ bpzSoftMassReal a ε w (m ω) z)
    (hYint : Integrable (Y · ^ (-s)) P) :
    HasFDerivAt
      (fun z => ∫ ω, (-s * bpzSoftMassReal a ε w (m ω) z ^ (-s - 1)) •
        bpzSoftMassDeriv a ε w (m ω) z ∂P)
      (∫ ω, ((s * (s + 1) * bpzSoftMassReal a ε w (m ω) z₀ ^ (-s - 2)) •
          (bpzSoftMassDeriv a ε w (m ω) z₀).smulRight (bpzSoftMassDeriv a ε w (m ω) z₀) +
        (-s * bpzSoftMassReal a ε w (m ω) z₀ ^ (-s - 1)) • bpzSoftMassDeriv2 a ε w (m ω) z₀)
        ∂P) z₀ := by
  have hz₀ : z₀ ∈ Metric.ball z₀ 1 := Metric.mem_ball_self one_pos
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := P)
    (F := fun z ω => (-s * bpzSoftMassReal a ε w (m ω) z ^ (-s - 1)) •
      bpzSoftMassDeriv a ε w (m ω) z)
    (F' := fun z ω => (s * (s + 1) * bpzSoftMassReal a ε w (m ω) z ^ (-s - 2)) •
          (bpzSoftMassDeriv a ε w (m ω) z).smulRight (bpzSoftMassDeriv a ε w (m ω) z) +
        (-s * bpzSoftMassReal a ε w (m ω) z ^ (-s - 1)) • bpzSoftMassDeriv2 a ε w (m ω) z)
    (bound := fun ω => (s * (s + 1) * (2 * |a| / ε) ^ 2 +
      s * ((4 * |a * (a - 1)| + 2 * |a|) / ε ^ 2)) * Y ω ^ (-s))
    (Metric.ball_mem_nhds z₀ one_pos) ?_ ?_ ?_ ?_ (hYint.const_mul _) ?_
  · exact eventually_of_mem (Metric.ball_mem_nhds z₀ one_pos) fun z hz =>
      (((hmeasI z).aemeasurable.pow_const (-s - 1)).const_mul (-s)).aestronglyMeasurable.smul
        (hmeasD z hz)
  · refine Integrable.mono' (hYint.const_mul (s * (2 * |a| / ε))) ?_ ?_
    · exact ((((hmeasI z₀).aemeasurable.pow_const (-s - 1)).const_mul (-s)).aestronglyMeasurable).smul
        (hmeasD z₀ hz₀)
    · filter_upwards [hint, hYpos, hlow] with ω hω hY hl
      exact norm_bpzSoftMassField_le hε hs.le hw hw0 hω hY (hl z₀ (Metric.mem_ball_self one_pos))
  · exact ((((hmeasI z₀).aemeasurable.pow_const (-s - 2)).const_mul (s * (s + 1))).aestronglyMeasurable.smul ((ContinuousLinearMap.smulRightL ℝ ℂ (ℂ →L[ℝ] ℝ)).aestronglyMeasurable_comp₂ (hmeasD z₀ hz₀) (hmeasD z₀ hz₀))).add ((((hmeasI z₀).aemeasurable.pow_const (-s - 1)).const_mul (-s)).aestronglyMeasurable.smul hmeasD2)
  · filter_upwards [hint, hYpos, hlow] with ω hω hY hl z hz
    /- Domination of the derivative of the first-moment vector field by
`(s (s+1) (2|a|/ε)² + s (4|a(a−1)| + 2|a|)/ε²) Y^(−s)`. -/
    exact norm_bpzMomentField2_le hs.le hY (hl z hz) (by positivity) (norm_bpzSoftMassDeriv_le hε hw hw0 (integrable_bpzSoftMass_of hε hw hw0 hω z))
      (norm_bpzSoftMassDeriv2_le hε hw hw0 (integrable_bpzSoftMass_of hε hw hw0 hω z))
  · filter_upwards [hint, hYpos, hlow] with ω hω hY hl z hz
    /- The first-moment vector field `y ↦ (−s I(y)^(−s−1)) • DI(y)` of the softened mass is
differentiable where the mass is positive. -/
    exact hasFDerivAt_bpzMomentField s (hasFDerivAt_bpzSoftMassReal hε hw hw0 (integrable_bpzSoftMass_of hε hw hw0 hω z))
      (hasFDerivAt_bpzSoftMassDeriv hε hw hw0 (integrable_bpzSoftMass_of hε hw hw0 hω z)) (hY.trans_le (hl z hz))

/-! ### The derivatives evaluated on vectors -/

end DOZZ.Proofs

end

namespace DOZZ.Proofs

open Filter Topology

/-! # Hypergeometric basis functions near the origin

Elementary properties of a Gauss hypergeometric family `H` that are used when the two zero-basis
functions `F₋ = H a b c` and `F₊ = z ^ (1 - c) * H (a - c + 1) (b - c + 1) (2 - c)` are evaluated
on the real axis near `0`.

* `bpzHG_eq_one_at_zero`: `H a b c 0 = 1`, since `H a b c` agrees with the series on the unit disc.
* `bpzHG_contDiffOn_normSq`: `u ↦ ‖H a b c u‖²` is smooth on the real interval `(-1, 1)`, because
  `H a b c` is holomorphic on the open slit plane, which contains this interval.
* `bpzHG_normSq_gaussFPlus`, `bpzHG_normSq_gaussFMinus`: the squared moduli of `F₊` and `F₋` at
  real points, the former with the real power `u ^ (2 * (1 - c))` for `u > 0`.
* `bpzHG_norm_sq_eq_normSq`: the `‖·‖ ^ 2` form of `Complex.normSq`, as used in the statements. -/

/-- The hypergeometric function is `1` at the origin. -/
theorem bpzHG_eq_one_at_zero {H : ℂ → ℂ → ℂ → ℂ → ℂ} (hH : IsGaussHypergeometricFamily H)
    {a b c : ℂ} (hc : ∀ n : ℕ, c ≠ -n) : H a b c 0 = 1 := by
  exact (hH a b c hc).2 0 (by simp) ▸ ordinaryHypergeometric_zero a b c

/-- The slit plane `ℂ \ [1, ∞)` is open. -/
theorem bpzHG_isOpen_gaussSlitPlane : IsOpen gaussSlitPlane := by
  exact (isOpen_compl_singleton.preimage Complex.continuous_im).union
    (isOpen_Iio.preimage Complex.continuous_re)

/-- On the real interval `(-1, 1)`, `u ↦ ‖H a b c u‖²` is smooth. -/
theorem bpzHG_contDiffOn_normSq {H : ℂ → ℂ → ℂ → ℂ → ℂ} (hH : IsGaussHypergeometricFamily H)
    {a b c : ℂ} (hc : ∀ n : ℕ, c ≠ -n) :
    ContDiffOn ℝ 2 (fun u : ℝ => Complex.normSq (H a b c u)) (Set.Ioo (-1) 1) := by
  simpa [Complex.normSq_eq_norm_sq] using ((((hH a b c hc).1.contDiffOn bpzHG_isOpen_gaussSlitPlane).restrict_scalars ℝ).comp Complex.ofRealCLM.contDiff.contDiffOn
    (fun u hu =>
      Or.inr (by exact hu.2))).norm_sq ℂ

/-- The norm square of `F₊` at a positive real point. -/
theorem bpzHG_normSq_gaussFPlus (H : ℂ → ℂ → ℂ → ℂ → ℂ) (a b c : ℝ) {u : ℝ} (hu : 0 < u) :
    Complex.normSq (gaussFPlus H a b c u) =
      u ^ (2 * (1 - c)) *
        Complex.normSq (H (a - c + 1) (b - c + 1) (2 - c) u) := by
  unfold gaussFPlus
  rw [map_mul]
  congr 1
  conv_lhs => rhs; equals ((u ^ (1 - c) : ℝ) : ℂ) =>
    conv_lhs => arg 2; equals ((1 - c : ℝ) : ℂ) => push_cast; ring
    exact (Complex.ofReal_cpow hu.le _).symm
  rw [Complex.normSq_ofReal, ← Real.rpow_add hu]
  ring_nf

/-- The norm square of `F₋` is `‖H a b c u‖²`. -/
theorem bpzHG_normSq_gaussFMinus (H : ℂ → ℂ → ℂ → ℂ → ℂ) (a b c : ℝ) (u : ℝ) :
    Complex.normSq (gaussFMinus H a b c u) = Complex.normSq (H a b c u) :=
  rfl

/-- `‖x‖ ^ 2 = Complex.normSq x`, restated for the `‖·‖ ^ 2` form used in the statements. -/
theorem bpzHG_norm_sq_eq_normSq (w : ℂ) : ‖w‖ ^ 2 = Complex.normSq w :=
  (Complex.normSq_eq_norm_sq w).symm

end DOZZ.Proofs

section

/-! # Derivatives of limits, Wirtinger derivatives, and a `C²` criterion

* `bpz_hasFDerivAt_of_tendsto_deriv`: a pointwise limit of differentiable maps `f n` of one
  complex (= two real) variable whose derivatives `f' n` converge pointwise, with locally
  uniform bounds, to a continuous limit `g'`, is differentiable with derivative `g'`. The
  proof integrates along segments: `f n (z + h) - f n z = ∫₀¹ f' n (z + t h) h dt`, passes to the
  limit by dominated convergence, and then uses continuity of `g'`. No continuity of the
  individual `f' n` is needed (only that they are derivatives, hence measurable and bounded).
* `bpz_wirtingerZ_ofReal`, `bpz_wirtingerZ_wirtingerZ_ofReal`: the first and second Wirtinger
  derivatives `∂_z` of a real function, in terms of its real derivatives.
* `bpz_contDiffOn_two_of`: a `C²` criterion on an open set. -/

open MeasureTheory Filter Topology

namespace DOZZ.Proofs

/-! ### Segments -/

/-- The point `z + t h` of a segment lies in the ball of radius `r` about `z` for `t ∈ [0, 1]`
when `‖h‖ < r`. -/
theorem bpz_segment_mem_ball {z h : ℂ} {r t : ℝ} (hh : ‖h‖ < r) (ht : t ∈ Set.uIcc 0 1) :
    z + t • h ∈ Metric.ball z r := by
  rw [Set.uIcc_of_le zero_le_one] at ht
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg ht.1]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg h)) ?_
  rwa [one_mul]

/-- The derivative of `t ↦ f (z + t h)` along a segment inside a ball of differentiability. -/
theorem bpz_hasDerivAt_segment {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℂ → F} {f' : ℂ → ℂ →L[ℝ] F} {z h : ℂ} {r : ℝ}
    (hf : ∀ w ∈ Metric.ball z r, HasFDerivAt f (f' w) w) (hh : ‖h‖ < r) {t : ℝ}
    (ht : t ∈ Set.uIcc 0 1) :
    HasDerivAt (fun s : ℝ => f (z + s • h)) (f' (z + t • h) h) t := by
  exact (hf _ (bpz_segment_mem_ball hh ht)).comp_hasDerivAt t (by
    simpa using ((hasDerivAt_id t).smul_const h).const_add z)

/-- Along a segment the derivative of a differentiable function is a.e. strongly measurable. -/
theorem bpz_aestronglyMeasurable_segment {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {f : ℂ → F} {f' : ℂ → ℂ →L[ℝ] F} {z h : ℂ} {r : ℝ}
    (hf : ∀ w ∈ Metric.ball z r, HasFDerivAt f (f' w) w) (hh : ‖h‖ < r) :
    AEStronglyMeasurable (fun t : ℝ => f' (z + t • h) h)
      (volume.restrict (Set.uIoc (0 : ℝ) 1)) := by
  refine ((stronglyMeasurable_deriv (fun s => f (z + s • h))).aestronglyMeasurable).congr ?_
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
  refine Eventually.of_forall fun t ht => ?_
  exact (bpz_hasDerivAt_segment hf hh (Set.uIoc_subset_uIcc ht)).deriv

/-! ### Passing to the limit -/

/-- The segment formula for the limit: if `f n` are differentiable with derivatives `f' n`
bounded by `C` on a ball inside `U`, `f n → g` and `f' n → g'` pointwise on `U`, then
`g (z + h) - g z = ∫₀¹ g' (z + t h) h dt`. -/
theorem bpz_sub_eq_integral_of_tendsto_deriv {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {f : ℕ → ℂ → F} {f' : ℕ → ℂ → (ℂ →L[ℝ] F)} {g : ℂ → F}
    {g' : ℂ → (ℂ →L[ℝ] F)} {U : Set ℂ} {z h : ℂ} {r C : ℝ}
    (hf : ∀ n, ∀ w ∈ U, HasFDerivAt (f n) (f' n w) w)
    (hlim : ∀ w ∈ U, Tendsto (fun n => f n w) atTop (𝓝 (g w)))
    (hlim' : ∀ w ∈ U, Tendsto (f' · w) atTop (𝓝 (g' w)))
    (hrU : Metric.ball z r ⊆ U) (hC : ∀ n, ∀ w ∈ Metric.ball z r, ‖f' n w‖ ≤ C)
    (hh : ‖h‖ < r) :
    g (z + h) - g z = ∫ t in (0 : ℝ)..1, g' (z + t • h) h := by
  have hfb : ∀ n, ∀ w ∈ Metric.ball z r, HasFDerivAt (f n) (f' n w) w :=
    fun n w hw => hf n w (hrU hw)
  have hzh : z + h ∈ U := by
    refine hrU ?_
    simpa using bpz_segment_mem_ball (z := z) (t := 1) hh (by simp)
  have hL1 : Tendsto (fun n => ∫ t in (0 : ℝ)..1, f' n (z + t • h) h) atTop
      (𝓝 (∫ t in (0 : ℝ)..1, g' (z + t • h) h)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => C * ‖h‖) (Eventually.of_forall fun n => ?_) (Eventually.of_forall fun n => ?_)
      intervalIntegrable_const (Eventually.of_forall fun t ht => ?_)
    · exact bpz_aestronglyMeasurable_segment (hfb n) hh
    · refine Eventually.of_forall fun t ht => ?_
      exact le_trans ((f' n (z + t • h)).le_opNorm h) (mul_le_mul_of_nonneg_right (hC n _ (bpz_segment_mem_ball (z := z) hh (Set.uIoc_subset_uIcc ht))) (norm_nonneg h))
    · exact ((ContinuousLinearMap.apply ℝ F h).continuous.tendsto _).comp (hlim' _ (hrU (bpz_segment_mem_ball hh (Set.uIoc_subset_uIcc ht))))
  exact tendsto_nhds_unique (by
    refine ((hlim _ hzh).sub (hlim _ (hrU (Metric.mem_ball_self (lt_of_le_of_lt (norm_nonneg h) hh))))).congr fun n => ?_
    /- The fundamental theorem of calculus along a segment, for a function that is differentiable
with bounded (not necessarily continuous) derivative on a ball. -/
    have bpz_intervalIntegrable_segment : IntervalIntegrable (fun t : ℝ => (f' n) (z + t • h) h) volume 0 1 := by
      rw [intervalIntegrable_iff]
      refine Integrable.mono' (g := fun _ => C * ‖h‖) ?_ (bpz_aestronglyMeasurable_segment (hfb n) hh) ?_
      · exact integrableOn_const (by simp)
      · rw [ae_restrict_iff' measurableSet_uIoc]
        refine Eventually.of_forall fun t ht => ?_
        exact le_trans (((f' n) (z + t • h)).le_opNorm h) (mul_le_mul_of_nonneg_right ((hC n) _ (bpz_segment_mem_ball (z := z) hh (Set.uIoc_subset_uIcc ht))) (norm_nonneg h))
    simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t => bpz_hasDerivAt_segment (hfb n) hh) (bpz_intervalIntegrable_segment)).symm) hL1

/-- A pointwise limit of differentiable functions whose derivatives converge pointwise, with
local uniform bounds, to a continuous limit, is differentiable with the limit derivative. -/
theorem bpz_hasFDerivAt_of_tendsto_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {f : ℕ → ℂ → F} {f' : ℕ → ℂ → (ℂ →L[ℝ] F)} {g : ℂ → F}
    {g' : ℂ → (ℂ →L[ℝ] F)} {U : Set ℂ} (hU : IsOpen U)
    (hf : ∀ n, ∀ z ∈ U, HasFDerivAt (f n) (f' n z) z)
    (hlim : ∀ z ∈ U, Tendsto (fun n => f n z) atTop (𝓝 (g z)))
    (hlim' : ∀ z ∈ U, Tendsto (f' · z) atTop (𝓝 (g' z)))
    (hbd : ∀ z ∈ U, ∃ r > 0, ∃ C : ℝ, ∀ n, ∀ w ∈ Metric.ball z r, ‖f' n w‖ ≤ C)
    (hcont : ContinuousOn g' U) :
    ∀ z ∈ U, HasFDerivAt g (g' z) z := by
  intro z hz
  obtain ⟨r₀, hr₀, hr₀U⟩ := Metric.isOpen_iff.mp hU z hz
  obtain ⟨r₁, hr₁, C, hC⟩ := hbd z hz
  set r : ℝ := min r₀ r₁ with hr
  have hrpos := lt_min hr₀ hr₁
  have hrU : Metric.ball z r ⊆ U :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans hr₀U
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ρ hρ
  obtain ⟨δ, hδ, hδg⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (hU.mem_nhds hz)) ρ hρ
  filter_upwards [Metric.ball_mem_nhds 0 (lt_min hδ hrpos)] with h hh
  rw [mem_ball_zero_iff, lt_min_iff] at hh
  obtain ⟨hhδ, hhr⟩ := hh
  have hform := bpz_sub_eq_integral_of_tendsto_deriv hf hlim hlim' hrU (fun n w hw =>
    hC n w (Metric.ball_subset_ball (min_le_right _ _) hw)) hhr
  conv_lhs => rhs; equals ∫ t in (0 : ℝ)..1, (g' (z + t • h) h - g' z h) =>
    rw [intervalIntegral.integral_sub (ContinuousOn.intervalIntegrable (by
      have hγ : Continuous fun t : ℝ => z + t • h := by fun_prop
      exact (ContinuousLinearMap.apply ℝ F h).continuous.comp_continuousOn
        (hcont.comp hγ.continuousOn (fun t ht =>
          hrU (bpz_segment_mem_ball hhr ht))))) intervalIntegrable_const,
      intervalIntegral.integral_const, ← hform]
    simp
  have hbound : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖g' (z + t • h) h - g' z h‖ ≤ ρ * ‖h‖ := by
    intro t ht
    have hg := hδg (by
      have := bpz_segment_mem_ball (z := z) hhδ (Set.uIoc_subset_uIcc ht)
      rwa [Metric.mem_ball] at this)
    rw [dist_eq_norm] at hg
    exact le_trans ((g' (z + t • h) - g' z).le_opNorm h) (mul_le_mul_of_nonneg_right hg.le (norm_nonneg h))
  have := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  simpa using this

/-! ### Wirtinger derivatives of real functions -/

/-- The Wirtinger derivative of a real differentiable function. -/
theorem bpz_wirtingerZ_ofReal {T : ℂ → ℝ} {DT : ℂ →L[ℝ] ℝ} {z : ℂ} (h : HasFDerivAt T DT z) :
    wirtingerZ (fun w => T w) z = (DT 1 - Complex.I * DT Complex.I) / 2 := by
  have h' : HasFDerivAt (fun w => (T w : ℂ)) (Complex.ofRealCLM.comp DT) z :=
    Complex.ofRealCLM.hasFDerivAt.comp z h
  simp [wirtingerZ, h'.fderiv]

/-- The second Wirtinger derivative of a real twice differentiable function. -/
theorem bpz_wirtingerZ_wirtingerZ_ofReal {T : ℂ → ℝ} {DT : ℂ → ℂ →L[ℝ] ℝ}
    {D2T : ℂ →L[ℝ] ℂ →L[ℝ] ℝ} {U : Set ℂ} (hU : IsOpen U) {z : ℂ} (hz : z ∈ U)
    (h1 : ∀ w ∈ U, HasFDerivAt T (DT w) w) (h2 : HasFDerivAt DT D2T z) :
    wirtingerZ (wirtingerZ (fun w => T w)) z =
      (D2T 1 1 - Complex.I * D2T 1 Complex.I - Complex.I * D2T Complex.I 1 -
        D2T Complex.I Complex.I) / 4 := by
  have hev : wirtingerZ (fun w => T w) =ᶠ[𝓝 z]
      fun w => (DT w 1 - Complex.I * DT w Complex.I) / 2 := by
    filter_upwards [hU.mem_nhds hz] with w hw
    exact bpz_wirtingerZ_ofReal (h1 w hw)
  have hA : ∀ v : ℂ, HasFDerivAt (fun w => (DT w v : ℂ))
      (Complex.ofRealCLM.comp ((ContinuousLinearMap.apply ℝ ℝ v).comp D2T)) z := fun v =>
    Complex.ofRealCLM.hasFDerivAt.comp z ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp z h2)
  have hG' : HasFDerivAt (fun w => (DT w 1 - Complex.I * DT w Complex.I) / 2)
      ((2⁻¹ : ℂ) • (Complex.ofRealCLM.comp ((ContinuousLinearMap.apply ℝ ℝ 1).comp D2T) -
        Complex.I • Complex.ofRealCLM.comp
          ((ContinuousLinearMap.apply ℝ ℝ Complex.I).comp D2T))) z := by
    convert ((hA 1).sub ((hA Complex.I).const_mul Complex.I)).const_mul (2⁻¹ : ℂ) using 2 with w
    simp [div_eq_inv_mul]
  simp [wirtingerZ, hev.fderiv_eq, hG'.fderiv]
  linear_combination ((D2T Complex.I Complex.I : ℂ) / 4) * Complex.I_sq

/-! ### A `C²` criterion -/

/-- A C² criterion on an open set. -/
theorem bpz_contDiffOn_two_of {T : ℂ → ℝ} {DT : ℂ → ℂ →L[ℝ] ℝ}
    {D2T : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ} {U : Set ℂ} (hU : IsOpen U)
    (h1 : ∀ w ∈ U, HasFDerivAt T (DT w) w) (h2 : ∀ w ∈ U, HasFDerivAt DT (D2T w) w)
    (h3 : ContinuousOn D2T U) : ContDiffOn ℝ 2 T U := by
  have hev : ∀ w ∈ U, fderiv ℝ T =ᶠ[𝓝 w] DT := fun w hw => by
    filter_upwards [hU.mem_nhds hw] with y hy using (h1 y hy).fderiv
  have hd2 : ∀ w ∈ U, HasFDerivAt (fderiv ℝ T) (D2T w) w := fun w hw =>
    (h2 w hw).congr_of_eventuallyEq (hev w hw)
  have h2' : ContDiffOn ℝ (1 + 1) T U := by
    rw [contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨fun w hw => (h1 w hw).differentiableAt.differentiableWithinAt,
      (absurd · (by simp)), ?_⟩
    have h0 : ContDiffOn ℝ (0 + 1) (fderiv ℝ T) U := by
      rw [contDiffOn_succ_iff_fderiv_of_isOpen hU]
      refine ⟨fun w hw => (hd2 w hw).differentiableAt.differentiableWithinAt,
        (absurd · (by simp)), ?_⟩
      simpa using h3.congr fun w hw => (hd2 w hw).fderiv
    simpa using h0
  assumption

end DOZZ.Proofs

end

namespace DOZZ.Proofs

/-! # Analyticity of the Gamma-function expressions in the BPZ equation

* `bpz_analyticAt_complex_Gamma`, `bpz_analyticAt_real_Gamma`: `Γ` is analytic away from the
  poles `0, -1, -2, …`. In the complex case `Γ` is the pointwise inverse of the entire function
  `1 / Γ`, which does not vanish off the poles. The real case composes with `ofReal` and `re`.
* `bpz_analyticAt_gaussCoefficientRatio`: if `a`, `b`, `c` are real analytic at `x₀` and the ten
  Gamma arguments of `gaussCoefficientRatio` are positive at `x₀`, then
  `x ↦ gaussCoefficientRatio (a x) (b x) (c x)` is real analytic at `x₀`.
* `bpz_analyticAt_re_planarGaussConstant`: if `k`, `β` are real analytic at `x₀` and the three
  arguments of `lFun` in `planarGaussConstant` avoid the integers at `x₀`, then the real part of
  `x ↦ planarGaussConstant (k x) (β x)` is real analytic at `x₀`. Every `lFun` factor is finite
  and nonzero there, so the quotient is analytic. -/

/-- The complex Gamma function is analytic away from the poles `-m`, `m : ℕ`. -/
theorem bpz_analyticAt_complex_Gamma {s : ℂ} (hs : ∀ m : ℕ, s ≠ -m) :
    AnalyticAt ℂ Complex.Gamma s := by
  simpa using (Complex.differentiable_one_div_Gamma.analyticAt s).fun_inv (inv_ne_zero (Complex.Gamma_ne_zero hs))

/-- The real Gamma function is real analytic away from the poles `-m`, `m : ℕ`. -/
theorem bpz_analyticAt_real_Gamma {x : ℝ} (hx : ∀ m : ℕ, x ≠ -m) :
    AnalyticAt ℝ Real.Gamma x := by
  have hc : ∀ m : ℕ, (x : ℂ) ≠ -m := fun m h => hx m (by exact_mod_cast h)
  have h2 :=
    (Complex.reCLM.analyticAt _).comp ((bpz_analyticAt_complex_Gamma hc).restrictScalars.comp (Complex.ofRealCLM.analyticAt x))
  assumption

/-- `Real.Gamma ∘ f` is real analytic at a point where `f` is analytic with positive value. -/
theorem bpzGA_analyticAt_real_Gamma_comp {f : ℝ → ℝ} {x₀ : ℝ} (hf : AnalyticAt ℝ f x₀)
    (h : 0 < f x₀) : AnalyticAt ℝ (fun x => Real.Gamma (f x)) x₀ :=
  (bpz_analyticAt_real_Gamma fun m =>
    (lt_of_le_of_lt (neg_nonpos.2 (Nat.cast_nonneg m)) h).ne').fun_comp hf

/-- The Gauss coefficient ratio is real analytic in the parameters where all ten Gamma arguments
are positive. -/
theorem bpz_analyticAt_gaussCoefficientRatio {a b c : ℝ → ℝ} {x₀ : ℝ}
    (ha : AnalyticAt ℝ a x₀) (hb : AnalyticAt ℝ b x₀) (hc : AnalyticAt ℝ c x₀)
    (h1 : 0 < c x₀) (h2 : 0 < 1 - a x₀) (h3 : 0 < 1 - b x₀) (h4 : 0 < a x₀ - c x₀ + 1)
    (h5 : 0 < b x₀ - c x₀ + 1) (h6 : 0 < 2 - c x₀) (h7 : 0 < c x₀ - a x₀)
    (h8 : 0 < c x₀ - b x₀) (h9 : 0 < a x₀) (h10 : 0 < b x₀) :
    AnalyticAt ℝ (fun x => gaussCoefficientRatio (a x) (b x) (c x)) x₀ := by
  have k1 := bpzGA_analyticAt_real_Gamma_comp hc h1
  have k2 := bpzGA_analyticAt_real_Gamma_comp (analyticAt_const.fun_sub ha) h2
  have k3 := bpzGA_analyticAt_real_Gamma_comp (analyticAt_const.fun_sub hb) h3
  have k4 := bpzGA_analyticAt_real_Gamma_comp
    ((ha.fun_sub hc).fun_add (analyticAt_const)) h4
  have k5 := bpzGA_analyticAt_real_Gamma_comp
    ((hb.fun_sub hc).fun_add (analyticAt_const)) h5
  have k6 := bpzGA_analyticAt_real_Gamma_comp (analyticAt_const.fun_sub hc) h6
  have k7 := bpzGA_analyticAt_real_Gamma_comp (hc.fun_sub ha) h7
  have k8 := bpzGA_analyticAt_real_Gamma_comp (hc.fun_sub hb) h8
  have k9 := bpzGA_analyticAt_real_Gamma_comp ha h9
  have k10 := bpzGA_analyticAt_real_Gamma_comp hb h10
  have hden :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (pow_ne_zero 2 (Real.Gamma_pos_of_pos h6).ne') (Real.Gamma_pos_of_pos h7).ne')
      (Real.Gamma_pos_of_pos h8).ne') (Real.Gamma_pos_of_pos h9).ne')
      (Real.Gamma_pos_of_pos h10).ne'
  unfold gaussCoefficientRatio
  fun_prop

/-- A real number that is not an integer is not a pole `-m` of `Γ`. -/
theorem bpzGA_ne_neg_nat {y : ℝ} (h : ∀ n : ℤ, y ≠ n) (m : ℕ) : (y : ℂ) ≠ -m :=
  fun hm => h (-m) (by exact_mod_cast hm)

/-- For a real number `y` that is not an integer, `1 - y` is not a pole `-m` of `Γ`. -/
theorem bpzGA_one_sub_ne_neg_nat {y : ℝ} (h : ∀ n : ℤ, y ≠ n) (m : ℕ) :
    1 - (y : ℂ) ≠ -m := fun hm =>
  h (1 + m) (by
    have : (y : ℂ) = 1 + m := by linear_combination -hm
    exact_mod_cast this)

/-- `lFun` is nonzero at a real point that is not an integer. -/
theorem bpzGA_lFun_ne_zero {y : ℝ} (h : ∀ n : ℤ, y ≠ n) : lFun y ≠ 0 :=
  div_ne_zero (Complex.Gamma_ne_zero (bpzGA_ne_neg_nat h))
    (Complex.Gamma_ne_zero (bpzGA_one_sub_ne_neg_nat h))

/-- `Complex.Gamma ∘ g` is real analytic where `g : ℝ → ℂ` is real analytic and avoids the
poles of `Γ`. -/
theorem bpzGA_analyticAt_Gamma_comp {g : ℝ → ℂ} {x₀ : ℝ} (hg : AnalyticAt ℝ g x₀)
    (h : ∀ m : ℕ, g x₀ ≠ -m) : AnalyticAt ℝ (fun x => Complex.Gamma (g x)) x₀ :=
  (bpz_analyticAt_complex_Gamma h).restrictScalars.fun_comp hg

/-- `x ↦ lFun (f x)` is real analytic where `f` is real analytic and avoids the integers. -/
theorem bpzGA_analyticAt_lFun {f : ℝ → ℝ} {x₀ : ℝ} (hf : AnalyticAt ℝ f x₀)
    (h : ∀ n : ℤ, f x₀ ≠ n) : AnalyticAt ℝ (fun x => lFun (f x)) x₀ := by
  have hg := (Complex.ofRealCLM.analyticAt _).comp hf
  exact (bpzGA_analyticAt_Gamma_comp hg (bpzGA_ne_neg_nat h)).fun_div (bpzGA_analyticAt_Gamma_comp (analyticAt_const.fun_sub hg) (bpzGA_one_sub_ne_neg_nat h)) (Complex.Gamma_ne_zero (bpzGA_one_sub_ne_neg_nat h))

/-- The real part of the planar Gauss constant is real analytic in the parameters where the three
arguments of `lFun` avoid the integers. -/
theorem bpz_analyticAt_re_planarGaussConstant {k β : ℝ → ℝ} {x₀ : ℝ}
    (hk : AnalyticAt ℝ k x₀) (hβ : AnalyticAt ℝ β x₀)
    (h1 : ∀ n : ℤ, β x₀ / 2 ≠ n) (h2 : ∀ n : ℤ, -k x₀ / 2 ≠ n)
    (h3 : ∀ n : ℤ, 2 - β x₀ / 2 + k x₀ / 2 ≠ n) :
    AnalyticAt ℝ (fun x => (planarGaussConstant (k x) (β x)).re) x₀ := by
  have a1 : AnalyticAt ℝ (fun x => lFun (β x / 2 : ℝ)) x₀ :=
    bpzGA_analyticAt_lFun (by fun_prop) h1
  have a2 : AnalyticAt ℝ (fun x => lFun (-k x / 2 : ℝ)) x₀ :=
    bpzGA_analyticAt_lFun (by fun_prop) h2
  have a3 : AnalyticAt ℝ (fun x => lFun (2 - β x / 2 + k x / 2 : ℝ)) x₀ :=
    bpzGA_analyticAt_lFun (by fun_prop) h3
  have hne : lFun ((β x₀ / 2 : ℝ) : ℂ) * lFun ((-k x₀ / 2 : ℝ) : ℂ) *
      lFun ((2 - β x₀ / 2 + k x₀ / 2 : ℝ) : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (bpzGA_lFun_ne_zero h1) (bpzGA_lFun_ne_zero h2))
      (bpzGA_lFun_ne_zero h3)
  have hP : AnalyticAt ℝ (fun x => planarGaussConstant (k x) (β x)) x₀ :=
    analyticAt_const.fun_div ((a1.fun_mul a2).fun_mul a3) hne
  exact (Complex.reCLM.analyticAt _).comp hP

end DOZZ.Proofs
