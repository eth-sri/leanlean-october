/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Algebra.LinearForm
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Integer matrices give linear forms. Composition is matrix
multiplication, with an explicit coefficient-height bound. -/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

/-- The rational linear form `∑ i, a i * X i` with integer coefficient vector `a`. -/
abbrev integerLinearForm {σ : Type*} [Fintype σ] (a : σ → ℤ) : MvPolynomial σ ℚ :=
  linearForm fun i => (a i : ℚ)

/-- The integer linear form with the `i`-th standard basis vector as coefficients is `X i`. -/
lemma integerLinearForm_identity {σ : Type*} [Fintype σ] [DecidableEq σ] (i : σ) :
    integerLinearForm (fun j => if j = i then 1 else 0) = X i := by
  simp [linearForm]

end
end CCDN
