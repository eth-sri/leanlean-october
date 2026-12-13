/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Hypersurface.GraphHyperplaneRestriction
import CCDN.Algebra.PrimitiveNormalization
import CCDN.ForMathlib.MvPolynomial
import CCDN.Surface.TopFormIrreducibility
import Mathlib.Algebra.BigOperators.Field

/-! Integer equations for every parallel level of a constructed good
hyperplane. Degrees and geometric irreducibility of the leading forms are
preserved, and deleting the solved coordinate does not enlarge the box. -/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial
local notation "Qbar" => AlgebraicClosure ℚ

/-- A rational polynomial whose top-degree form is absolutely irreducible has an integer model of
the same total degree, also with absolutely irreducible top-degree form, that has the same
integer zeros. -/
theorem exists_integer_model_absolute_top {n : ℕ} (f : MvPolynomial (Fin n) ℚ)
    (hir : Irreducible (map (algebraMap ℚ Qbar) (homogeneousComponent f.totalDegree f))) :
    ∃ g : MvPolynomial (Fin n) ℤ,
      g.totalDegree = f.totalDegree ∧
      Irreducible (map (Int.castRingHom Qbar) (homogeneousComponent g.totalDegree g)) ∧
      ∀ x : Fin n → ℤ, eval x g = 0 ↔ eval (fun i => (x i : ℚ)) f = 0 := by
  have hf : f ≠ 0 := by aesop
  obtain ⟨g, r, _, hr, he⟩ := exists_primitive_integer_model f hf
  have hdegree := rational_scalar_model_degree hr hf he
  let φ := algebraMap ℚ Qbar
  have hφ : φ.comp (Int.castRingHom ℚ) = Int.castRingHom Qbar := by
    ext z
    simp
  have hmodel : map (Int.castRingHom Qbar) g = C (φ r) * map φ f := by
    simpa [map_mul, map_C, map_map, hφ] using congrArg (map φ) he
  have htop : map (Int.castRingHom Qbar) (homogeneousComponent g.totalDegree g) =
      C (φ r) * map φ (homogeneousComponent f.totalDegree f) := by
    rw [map_homogeneousComponent, hmodel, homogeneousComponent_C_mul,
      hdegree, ← map_homogeneousComponent]
  refine ⟨g, hdegree, ?_, ?_⟩
  · rw [htop]
    exact (irreducible_isUnit_mul
      ((isUnit_iff_ne_zero.mpr ((map_ne_zero_iff φ φ.injective).mpr hr)).map C)).mpr hir
  · intro x
    have hh := rational_scalar_model_zero_iff hr he (fun i => (x i : ℚ))
    constructor
    · intro hx
      apply hh.mp
      have hxQ := congrArg (Int.castRingHom ℚ) hx
      rw [map_eval, map_zero] at hxQ
      exact hxQ
    · intro hx
      apply Int.cast_injective (α := ℚ)
      change (Int.castRingHom ℚ) (eval x g) = (Int.castRingHom ℚ) 0
      rw [map_eval, map_zero]
      exact hh.mpr hx

end
end CCDN
