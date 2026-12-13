/-
Copyright (c) 2026 Yongxi Lin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yongxi Lin
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.WithDensity

/-! # Bergman projections and their weak type constants -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace BergmanWeakType

def disk : Set ℂ := Metric.ball 0 1

def area : Measure ℂ := ENNReal.ofReal Real.pi⁻¹ • volume

def diskArea : Measure ℂ := area.restrict disk

def weightedArea (α : ℝ) : Measure ℂ :=
  diskArea.withDensity (fun z ↦ ENNReal.ofReal ((α + 1) * (1 - ‖z‖ ^ 2) ^ α))

def kernel (z w : ℂ) : ℂ := (1 - z * star w)⁻¹ ^ 2

def projection (f : ℂ → ℂ) (z : ℂ) : ℂ := ∫ w, kernel z w * f w ∂diskArea

def positiveProjection (f : ℂ → ℂ) (z : ℂ) : ℝ≥0∞ :=
  ∫⁻ w, ENNReal.ofReal ‖kernel z w‖ * ‖f w‖ₑ ∂diskArea

def weightedKernel (α : ℝ) (z w : ℂ) : ℂ := (1 - z * star w) ^ (-(α + 2) : ℂ)

def weightedProjection (α : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∫ w, weightedKernel α z w * f w ∂weightedArea α

def weightedPositiveProjection (α : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℝ≥0∞ :=
  ∫⁻ w, ENNReal.ofReal ‖weightedKernel α z w‖ * ‖f w‖ₑ ∂weightedArea α

def IsWeakTypeBound (μ : Measure ℂ) (T : (ℂ → ℂ) → ℂ → ℝ≥0∞) (C : ℝ≥0∞) : Prop :=
  ∀ f : ℂ → ℂ, Integrable f μ → ∀ t : ℝ, 0 < t →
    ENNReal.ofReal t * μ {z | ENNReal.ofReal t < T f z} ≤ C * ∫⁻ z, ‖f z‖ₑ ∂μ

def weakTypeConstant (μ : Measure ℂ) (T : (ℂ → ℂ) → ℂ → ℝ≥0∞) : ℝ≥0∞ :=
  sInf {C | IsWeakTypeBound μ T C}

def gammaConstant (α : ℝ) : ℝ := Real.Gamma (α + 1) / Real.Gamma (1 + α / 2) ^ 2

def boundaryConstant (α : ℝ) : ℝ := (α + 1) / (α + 2) * gammaConstant α

structure IsBergmanKernel (Ω : Set ℂ) (K : ℂ → ℂ → ℂ) : Prop where
  holomorphic : ∀ w ∈ Ω, DifferentiableOn ℂ (fun z ↦ K z w) Ω
  hermitian : ∀ z ∈ Ω, ∀ w ∈ Ω, K z w = star (K w z)
  squareIntegrable : ∀ z ∈ Ω, MemLp (fun w ↦ K z w) 2 (area.restrict Ω)
  reproduces : ∀ f : ℂ → ℂ, DifferentiableOn ℂ f Ω → MemLp f 2 (area.restrict Ω) →
    ∀ z ∈ Ω, (∫ w, K z w * f w ∂area.restrict Ω) = f z

def domainPositiveProjection (Ω : Set ℂ) (K : ℂ → ℂ → ℂ) (f : ℂ → ℂ)
    (z : ℂ) : ℝ≥0∞ := ∫⁻ w, ENNReal.ofReal ‖K z w‖ * ‖f w‖ₑ ∂area.restrict Ω

end BergmanWeakType
