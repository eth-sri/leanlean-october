module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# One-dimensional interval primitives

This file records the honest primitive half of the one-dimensional Sobolev
foundation.  It deliberately does **not** identify a distributional weak
derivative with the derivative of this primitive; that is a separate theorem.

The public estimates use the Lebesgue representative `t ↦ ∫_a^t g`.  Thus
they are available before any choice of a Sobolev representative.
-/

@[expose] public noncomputable section

namespace PDE

open scoped ENNReal Topology Interval
open MeasureTheory Set

/-- The interval primitive of a scalar function, based at `a`. -/
def intervalPrimitive (a : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in a..t, g x

/-!
# Scalar weak identity for one-dimensional interval primitives

This file proves the bounded scalar distributional identity underlying the
one-dimensional Sobolev bridge.  It is deliberately scalar: transport to the
native `Vec 1` weak-derivative interface belongs in a separate foundational
measure-equivalence file.
-/

/-- On an oriented interval with ordered endpoints, the interval primitive is
the corresponding closed-interval set integral. -/
theorem intervalPrimitive_eq_setIntegral_Icc
    {r x} (hrx : r ≤ x) g :
    intervalPrimitive r g x = ∫ y in Icc r x, g y := by
  rw [intervalPrimitive, intervalIntegral.integral_of_le hrx,
    ← integral_Icc_eq_integral_Ioc]

/-- Triangular Fubini on a closed real interval. -/
theorem setIntegral_setIntegral_Icc_swap
    {r R} {g ψ : ℝ → ℝ}
    (hg : IntegrableOn g (Icc r R) volume)
    (hψ : ContinuousOn ψ (Icc r R)) :
    ∫ x in Icc r R, (∫ y in Icc r x, g y * ψ x) =
      ∫ y in Icc r R, (∫ x in Icc y R, g y * ψ x) := by
  let I := Icc r R
  let μ := volume.restrict I
  let T : Set (ℝ × ℝ) := {z | z.1 ≤ z.2}
  have hgμ : Integrable g μ := by
    simpa only [μ, I] using! hg
  have htriangle : Integrable (T.indicator (fun z => g z.1 * ψ z.2))
      (μ.prod μ) :=
    (hgμ.mul_prod (by
      simpa only [μ, I] using! hψ.integrableOn_Icc)).indicator (isClosed_le continuous_fst continuous_snd).measurableSet
  have hleft :
      (∫ x, ∫ y, T.indicator (fun z => g z.1 * ψ z.2) (y, x) ∂μ ∂μ) =
        ∫ x in Icc r R, (∫ y in Icc r x, g y * ψ x) := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro x hx
    change (∫ y, T.indicator (fun z => g z.1 * ψ z.2) (y, x) ∂μ) = _
    have hsection :
        (fun y => T.indicator (fun z => g z.1 * ψ z.2) (y, x)) =
          (Iic x).indicator (g · * ψ x) := by
      funext y
      by_cases hyx : y ≤ x
      · rfl
      · rw [Set.indicator_of_notMem (show (y, x) ∉ T by exact hyx),
          Set.indicator_of_notMem (show y ∉ Iic x by exact hyx)]
    rw [hsection, integral_indicator measurableSet_Iic]
    change (∫ y, g y * ψ x ∂(volume.restrict I).restrict (Iic x)) = _
    rw [Measure.restrict_restrict measurableSet_Iic]
    have hIx : Iic x ∩ I = Icc r x := by
      grind
    rw [hIx]
  have hright :
      (∫ y, ∫ x, T.indicator (fun z => g z.1 * ψ z.2) (y, x) ∂μ ∂μ) =
        ∫ y in Icc r R, (∫ x in Icc y R, g y * ψ x) := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro y hy
    change (∫ x, T.indicator (fun z => g z.1 * ψ z.2) (y, x) ∂μ) = _
    have hsection :
        (fun x => T.indicator (fun z => g z.1 * ψ z.2) (y, x)) =
          (Ici y).indicator (g y * ψ ·) := by
      funext x
      by_cases hyx : y ≤ x
      · rfl
      · rw [Set.indicator_of_notMem (show (y, x) ∉ T by exact hyx),
          Set.indicator_of_notMem (show x ∉ Ici y by exact hyx)]
    rw [hsection, integral_indicator measurableSet_Ici]
    change (∫ x, g y * ψ x ∂(volume.restrict I).restrict (Ici y)) = _
    rw [Measure.restrict_restrict measurableSet_Ici]
    have hIy : Ici y ∩ I = Icc y R := by
      grind
    rw [hIy]
  calc
    ∫ x in Icc r R, (∫ y in Icc r x, g y * ψ x) =
        ∫ x, ∫ y, T.indicator (fun z => g z.1 * ψ z.2) (y, x) ∂μ ∂μ :=
      hleft.symm
    _ = ∫ y, ∫ x, T.indicator (fun z => g z.1 * ψ z.2) (y, x) ∂μ ∂μ :=
      integral_integral_swap htriangle.swap
    _ = ∫ y in Icc r R, (∫ x in Icc y R, g y * ψ x) := hright

/-- A compactly supported `C¹` test function has the expected derivative
tail integral on a collar containing its support. -/
theorem setIntegral_deriv_tail_eq_neg
    {r R y} (hy : y ∈ Icc r R) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hsupp : tsupport φ ⊆ Ioo r R) :
    ∫ x in Icc y R, deriv φ x = -φ y := by
  have hRzero : φ R = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hR
    grind
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hy.2,
    intervalIntegral.integral_deriv_of_contDiffOn_Icc hφ.contDiffOn hy.2,
    hRzero]
  ring

/-- The bounded scalar distributional identity for an interval primitive.
This is intentionally not yet the native-vector weak-derivative theorem. -/
theorem intervalPrimitive_scalar_weak_identity_Icc
    {r R} {g}
    (hg : IntegrableOn g (Icc r R) volume) {φ}
    (hφ : ContDiff ℝ 1 φ) (hsupp : tsupport φ ⊆ Ioo r R) :
    ∫ x in Icc r R, intervalPrimitive r g x * deriv φ x =
      -∫ x in Icc r R, g x * φ x := by
  rw [show (∫ x in Icc r R, intervalPrimitive r g x * deriv φ x) =
      ∫ x in Icc r R, ∫ y in Icc r x, g y * deriv φ x by
        apply setIntegral_congr_fun measurableSet_Icc
        intro x hx
        change intervalPrimitive r g x * deriv φ x =
          (∫ y in Icc r x, g y * deriv φ x)
        rw [intervalPrimitive_eq_setIntegral_Icc hx.1]
        rw [integral_mul_const]
    , setIntegral_setIntegral_Icc_swap hg
      (hφ.continuous_deriv (by simp)).continuousOn]
  have htail : ∀ y ∈ Icc r R, ∫ x in Icc y R, g y * deriv φ x = - (g y * φ y) := by
    intro y hy
    rw [integral_const_mul, setIntegral_deriv_tail_eq_neg hy hφ hsupp]
    ring
  rw [show (∫ y in Icc r R, ∫ x in Icc y R, g y * deriv φ x) =
      ∫ y in Icc r R, -(g y * φ y) by
        apply setIntegral_congr_fun measurableSet_Icc
        exact htail]
  rw [integral_neg]

end PDE
