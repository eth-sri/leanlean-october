/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Height.PrimitiveIntegerPolynomial
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import CCDN.ForMathlib.MvPolynomial
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! Primitive models preserve the equation's degree and homogeneous grading,
and integer content removal does not increase coefficient height. -/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

/-- If a nonzero integer polynomial factors as `f = C c * g` with `c ≠ 0`, then `g` has the
same total degree as `f`. -/
lemma integer_scalar_factor_degree {σ : Type*} {f g : MvPolynomial σ ℤ} {c : ℤ}
    (hf : f ≠ 0) (hc : c ≠ 0) (he : f = C c * g) : g.totalDegree = f.totalDegree := by
  rw [he, totalDegree_mul_of_isDomain (C_eq_zero.not.mpr hc) (fun hg => hf (by rw [he, hg, mul_zero])),
    totalDegree_C, zero_add]

/-- Every nonzero rational multivariate polynomial has a primitive integer
model differing by a nonzero rational scalar. -/
theorem exists_primitive_integer_model {σ : Type*} (f : MvPolynomial σ ℚ) (hf : f ≠ 0) :
    ∃ (g : MvPolynomial σ ℤ) (a : ℚ), PrimitiveIntegerPolynomial g ∧ a ≠ 0 ∧
      MvPolynomial.map (Int.castRingHom ℚ) g = C a * f := by
  obtain ⟨b, u, hb, hu⟩ := mvPolynomial_integer_multiple f
  have hbQ : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  obtain ⟨c, g, hc, hg, he⟩ := exists_primitive_integer_factor u fun h =>
    mul_ne_zero (C_eq_zero.not.mpr hbQ) hf (by simpa [h] using hu.symm)
  have hcQ : (c : ℚ) ≠ 0 := by exact_mod_cast hc
  refine ⟨g, (b : ℚ) / c, hg, div_ne_zero hbQ hcQ, mul_left_cancel₀ (C_eq_zero.not.mpr hcQ) ?_⟩
  rw [← mul_assoc, ← C_mul, mul_div_cancel₀ _ hcQ]
  simpa [hu] using (congrArg (MvPolynomial.map (Int.castRingHom ℚ)) he).symm

/-- An integer polynomial `g` whose image over `ℚ` is a nonzero rational multiple `C a * f` of
a nonzero polynomial `f` has the same total degree as `f`. -/
lemma rational_scalar_model_degree {σ : Type*} {f : MvPolynomial σ ℚ}
    {g : MvPolynomial σ ℤ} {a : ℚ} (ha : a ≠ 0) (hf : f ≠ 0)
    (he : MvPolynomial.map (Int.castRingHom ℚ) g = C a * f) : g.totalDegree = f.totalDegree := by
  have hd := totalDegree_map_of_injective (f := Int.castRingHom ℚ) Int.cast_injective g
  rw [he, totalDegree_mul_of_isDomain (C_eq_zero.not.mpr ha) hf, totalDegree_C, zero_add] at hd
  exact hd.symm

/-- If the image over `ℚ` of an integer polynomial `g` is `C a * f` for a homogeneous
polynomial `f` of degree `d`, then `g` is homogeneous of degree `d`. -/
lemma rational_scalar_model_homogeneous {σ : Type*} {f : MvPolynomial σ ℚ}
    {g : MvPolynomial σ ℤ} {a : ℚ} {d : ℕ}
    (he : MvPolynomial.map (Int.castRingHom ℚ) g = C a * f) (hf : f.IsHomogeneous d) :
    g.IsHomogeneous d :=
  IsHomogeneous.of_map (f := Int.castRingHom ℚ) Int.cast_injective (by rw [he]; exact hf.C_mul a)

/-- If the image over `ℚ` of an integer polynomial `g` is `C a * f` with `a ≠ 0`, then `g` and
`f` have the same rational zeros. -/
lemma rational_scalar_model_zero_iff {σ : Type*} {f : MvPolynomial σ ℚ}
    {g : MvPolynomial σ ℤ} {a : ℚ} (ha : a ≠ 0)
    (he : MvPolynomial.map (Int.castRingHom ℚ) g = C a * f) (x : σ → ℚ) :
    eval x (MvPolynomial.map (Int.castRingHom ℚ) g) = 0 ↔ eval x f = 0 := by
  rw [he, eval_mul, eval_C]
  exact mul_eq_zero_iff_left ha

end
end CCDN
