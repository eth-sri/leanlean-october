/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Algebra.PolynomialLinearDescent
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import CCDN.ForMathlib.MvPolynomial
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Homogeneous coefficient descent and homogeneous top factors. -/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

/-- Applying a linear map `φ : K → k` to the coefficients of a homogeneous polynomial of
degree `d` gives a homogeneous polynomial of degree `d`. -/
lemma polynomialCoefficientLinear_homogeneous {k K : Type*}
    [Field k] [Field K] [Algebra k K] {n d : ℕ}
    (φ : K →ₗ[k] k) (f : MvPolynomial (Fin n) K) (hf : f.IsHomogeneous d) :
    (polynomialCoefficientLinear φ f).IsHomogeneous d := fun m hm =>
  hf fun h0 => hm (by rw [polynomialCoefficientLinear_coeff, h0, map_zero])

/-- A nonzero homogeneous polynomial `f` of degree `d` over an extension field `K` of `k` yields
a nonzero homogeneous polynomial `g` of degree `d` over `k` that vanishes at every `k`-point
where `f` vanishes. -/
theorem exists_nonzero_homogeneous_linear_descent {k K : Type*}
    [Field k] [Field K] [Algebra k K] {n d : ℕ}
    (f : MvPolynomial (Fin n) K) (hf : f ≠ 0) (hhom : f.IsHomogeneous d) :
    ∃ g : MvPolynomial (Fin n) k, g ≠ 0 ∧ g.IsHomogeneous d ∧
      ∀ x : Fin n → k, eval (algebraMap k K ∘ x) f = 0 → eval x g = 0 := by
  obtain ⟨m, hm⟩ := exists_coeff_ne_zero hf
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero k hm
  refine ⟨polynomialCoefficientLinear φ f,
    fun he => hφ (by simpa [he] using (polynomialCoefficientLinear_coeff φ f m).symm),
    polynomialCoefficientLinear_homogeneous φ f hhom,
    fun x hx => by rw [polynomialCoefficientLinear_eval, hx, map_zero]⟩

/-- The homogeneous component of `g * h` in degree `g.totalDegree + h.totalDegree` is the
product of the top-degree homogeneous components of `g` and `h`. -/
lemma top_homogeneousComponent_mul {K σ : Type*} [CommRing K]
    (g h : MvPolynomial σ K) :
    homogeneousComponent (g.totalDegree + h.totalDegree) (g * h) =
      homogeneousComponent g.totalDegree g * homogeneousComponent h.totalDegree h := by
  classical
  calc _ = ∑ i ∈ Finset.range (g.totalDegree + 1),
          homogeneousComponent (g.totalDegree + h.totalDegree) (homogeneousComponent i g * h) := by
        rw [← map_sum, ← Finset.sum_mul, sum_homogeneousComponent]
    _ = homogeneousComponent (g.totalDegree + h.totalDegree) (homogeneousComponent g.totalDegree g * h) :=
        Finset.sum_eq_single g.totalDegree (fun i hi hne => by
          have := Finset.mem_range.mp hi
          have := totalDegree_mul (homogeneousComponent i g) h
          have := (homogeneousComponent_isHomogeneous i g).totalDegree_le
          exact homogeneousComponent_eq_zero _ _ (by omega)) (by simp)
    _ = _ := homogeneousComponent_mul_of_isHomogeneous_left (homogeneousComponent_isHomogeneous _ _) h _

/-- A factorization of a homogeneous equation can be replaced by homogeneous
factors of the same respective total degrees. -/
theorem homogeneous_factorization_top {K σ : Type*} [Field K]
    {f g h : MvPolynomial σ K} {d : ℕ}
    (hf : f.IsHomogeneous d) (hf0 : f ≠ 0) (hg : g ≠ 0) (hh : h ≠ 0)
    (he : f = g * h) :
    g.totalDegree + h.totalDegree = d ∧
      f = homogeneousComponent g.totalDegree g * homogeneousComponent h.totalDegree h := by
  have hd : g.totalDegree + h.totalDegree = d := by
    rw [← totalDegree_mul_of_isDomain hg hh, ← he, hf.totalDegree hf0]
  exact ⟨hd, by rw [← top_homogeneousComponent_mul, ← he, hd, homogeneousComponent_eq_self hf]⟩

end
end CCDN
