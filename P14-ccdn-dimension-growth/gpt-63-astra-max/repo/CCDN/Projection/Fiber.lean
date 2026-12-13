/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module
import Mathlib.Data.Nat.Choose.Bounds
import CCDN.ForMathlib.MvPolynomial
public import CCDN.Algebra.IdealZeroLocus
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

public import CCDN.Projection.Reduction
import CCDN.Algebra.PointSeparation
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Algebra.Algebra.Pi

/-! On a fiber, the projected coordinates are constants. Hence the
module generators span *all* functions on every finite subset. -/

@[expose] public section
namespace CCDN
open MvPolynomial Submodule

theorem Reduces.fiber {n r D : ℕ} {I : Ideal (CoordinatePolynomial n)}
    {a : Fin r → CoordinatePolynomial n} (h : Reduces I a D)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → Fin n → ℚ) (hx : Function.Injective x)
    (hI : ∀ i, x i ∈ idealZeroLocus I) (y : Fin r → ℚ)
    (hy : ∀ i j, eval (x i) (a j) = y j) : Fintype.card ι ≤ (n+D)^n := by
  let φ := AlgHom.pi fun i => coordinatePoint I (x i) (hI i)
  let U := generators (projectionCoordinateMap I a)
  let V t := (filteredCoordinateSpace I t).map φ.toLinearMap
  have hu : U.map φ.toLinearMap ≤ 1 := by
    rw [map_le_iff_le_comap]
    apply generators_mono
    · exact one_le.mpr (by simp [mem_comap]; exact ⟨1,map_one _⟩)
    · intro j
      refine mem_one.mpr ⟨y j,?_⟩
      funext i
      simp [φ,projectionCoordinateMap,hy]
  have hv (t : ℕ) : V t ≤ V D := by
    refine (map_mono (h t)).trans ?_
    rw [Submodule.map_mul, Submodule.map_pow]
    simpa using mul_le_mul' (pow_le_pow_left' hu t) (le_refl (V D))
  obtain ⟨p,hp⟩ := exists_point_separators x hx
  have ht : V D = ⊤ := by
    apply top_unique
    rw [← (Pi.basisFun ℚ ι).span_eq, span_le]
    rintro _ ⟨i, rfl⟩
    apply hv (p i).totalDegree
    refine ⟨_, ⟨p i, (mem_restrictTotalDegree ..).mpr le_rfl,rfl⟩,?_⟩
    funext j
    simp [φ, Pi.basisFun_apply, Pi.single_apply,hp]
  have hh := (Submodule.finrank_map_le φ.toLinearMap (filteredCoordinateSpace I D)).trans
    (Submodule.finrank_map_le ..)
  change Module.finrank ℚ (V D) ≤ Module.finrank ℚ (restrictTotalDegree (Fin n) ℚ D) at hh
  rw [ht, finrank_top, Module.finrank_pi, finrank_restrictTotalDegree, Fintype.card_fin,
    ← Nat.choose_symm_add] at hh
  exact hh.trans (Nat.choose_le_pow ..)

end CCDN
