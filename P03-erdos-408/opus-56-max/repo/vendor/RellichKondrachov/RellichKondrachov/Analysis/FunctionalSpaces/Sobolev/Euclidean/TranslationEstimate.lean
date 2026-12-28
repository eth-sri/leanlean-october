/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Benenson
-/

module

public import RellichKondrachov.Analysis.FunctionalSpaces.Sobolev.Euclidean.H1
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add

@[expose] public section

namespace RellichKondrachov.Analysis.FunctionalSpaces.Sobolev.Euclidean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Borel σ-algebra on the model space `E`. -/
local instance instMeasurableSpaceTranslationEstimate :
    MeasurableSpace E := borel E

local instance instBorelSpaceTranslationEstimate :
    BorelSpace E := ⟨rfl⟩

local instance instOpensMeasurableSpaceTranslationEstimate :
    OpensMeasurableSpace E := by
  infer_instance

/-- The affine line `t ↦ x + t • a`. -/
def line (x a : E) (t : ℝ)  :=
  x + t • a

section

variable [CompleteSpace E]

lemma enorm_fderiv_apply_le_enorm_grad_mul (f : E → ℝ) (x a : E) :
    ‖fderiv ℝ f x a‖ₑ ≤ ‖grad (E := E) f x‖ₑ * ‖a‖ₑ := by
  -- Use the operator norm bound, then identify `‖fderiv‖` with `‖grad‖` via the Riesz isometry.
  have h₁ :
      ‖fderiv ℝ f x a‖ₑ ≤ ‖fderiv ℝ f x‖ₑ * ‖a‖ₑ :=
    (ContinuousLinearMap.le_opENorm (f := fderiv ℝ f x) a)
  have h₂ : ‖grad (E := E) f x‖ₑ = ‖fderiv ℝ f x‖ₑ := by
    -- `grad f x = (toDual).symm (fderiv f x)` and `toDual.symm` is an isometry.
    exact
      LinearIsometry.enorm_map
        (f := (InnerProductSpace.toDual ℝ E).symm.toLinearIsometry)
        (fderiv ℝ f x)
  -- Replace the operator norm by the gradient norm.
  grind
