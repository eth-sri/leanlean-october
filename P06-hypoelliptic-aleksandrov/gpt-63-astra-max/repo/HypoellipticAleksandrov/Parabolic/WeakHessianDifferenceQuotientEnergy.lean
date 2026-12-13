module

public import HypoellipticAleksandrov.LinearAlgebra.LoewnerEntryBound
public import HypoellipticAleksandrov.Parabolic.WeakJetCutoff
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Weak Hessian difference-quotient energy foundations

This module records the integrability foundations for the fixed-cylinder weak
Hessian energy argument.  In particular, it keeps the ordered convention
`QH z j i` and the literal residual orientation
`QW + principal + drift + scalar = R`.
-/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.Parabolic

open Function MeasureTheory Set Topology
open scoped ENNReal BigOperators MatrixOrder

/-- The square integral of an arbitrary-measure `L²` function is its squared
real `eLpNorm`.  No finiteness assumption on the ambient measure is needed. -/
theorem integral_sq_eq_toReal_eLpNorm_sq
    {α} [MeasurableSpace α] {μ : Measure α} f
    (hf : MemLp f 2 μ) :
    (∫ x, f x ^ 2 ∂μ) = (eLpNorm f 2 μ).toReal ^ 2 := by
  rw [hf.eLpNorm_eq_integral_rpow_norm (by norm_num) ENNReal.ofNat_ne_top]
  simp [ENNReal.toReal_ofReal (Real.rpow_nonneg
    (integral_nonneg fun _ => sq_nonneg _) _),
    ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two, sq_abs]
  exact (Real.rpow_inv_natCast_pow
    (integral_nonneg fun _ => sq_nonneg _) (by norm_num)).symm

end HypoellipticAleksandrov.Parabolic
