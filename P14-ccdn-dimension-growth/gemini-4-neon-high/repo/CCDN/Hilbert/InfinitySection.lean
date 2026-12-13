/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Algebra.ProjectiveFiltration
import CCDN.Algebra.CoordinatePowerGeneration
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The quotient by the infinity coordinate. -/

@[expose] public section
namespace CCDN
noncomputable section

def projectiveMonomialMap {K σ : Type*} [Field K]
    (I : Ideal (MvPolynomial σ K)) (n : ℕ) :
    filteredCoordinateSpace I n →ₗ[K] projectiveCoordinateAlgebra I where
  toFun a := ⟨Polynomial.monomial n (a : MvPolynomial σ K ⧸ I), (projective_monomial_mem I n a).mpr a.2⟩
  map_add' _ _ := Subtype.ext (by simp)
  map_smul' _ _ := Subtype.ext (by simp)

@[simp] lemma projectiveMonomialMap_val {K σ : Type*} [Field K]
    (I : Ideal (MvPolynomial σ K)) (n : ℕ) (a : filteredCoordinateSpace I n) :
    (projectiveMonomialMap I n a : Polynomial (MvPolynomial σ K ⧸ I)) =
      Polynomial.monomial n (a : MvPolynomial σ K ⧸ I) := rfl

def projectiveInfinityIdeal {K σ : Type*} [Field K]
    (I : Ideal (MvPolynomial σ K)) : Ideal (projectiveCoordinateAlgebra I) :=
  Ideal.span {projectiveInfinityCoordinate I}

instance projectiveInfinityIdeal_twoSided {K σ : Type*} [Field K]
    (I : Ideal (MvPolynomial σ K)) : (projectiveInfinityIdeal I).IsTwoSided :=
  ⟨fun {a} b ha => by simpa only [smul_eq_mul, mul_comm a b] using (projectiveInfinityIdeal I).smul_mem b ha⟩

theorem projectiveMonomial_mem_infinityIdeal {K σ : Type*} [Field K]
    (I : Ideal (MvPolynomial σ K)) (n : ℕ) (a : filteredCoordinateSpace I (n + 1)) :
    projectiveMonomialMap I (n + 1) a ∈ projectiveInfinityIdeal I ↔
      (a : MvPolynomial σ K ⧸ I) ∈ filteredCoordinateSpace I n := by
  rw [projectiveInfinityIdeal, Ideal.mem_span_singleton (α := projectiveCoordinateAlgebra I)]
  constructor
  · rintro ⟨g, hg⟩
    have hc : (Polynomial.monomial (n + 1) (a : MvPolynomial σ K ⧸ I)).coeff (n + 1) =
        (Polynomial.X * (g : Polynomial (MvPolynomial σ K ⧸ I))).coeff (n + 1) :=
      congrArg (fun p : projectiveCoordinateAlgebra I =>
        (p : Polynomial (MvPolynomial σ K ⧸ I)).coeff (n + 1)) hg
    simp only [Polynomial.coeff_monomial_same, Polynomial.coeff_X_mul] at hc
    exact hc ▸ g.2 n
  · intro ha
    exact ⟨projectiveMonomialMap I n ⟨a, ha⟩, Subtype.ext (Polynomial.X_mul_monomial n _).symm⟩

def projectivePieceToInfinity {K σ : Type*} [Field K]
    (I : Ideal (MvPolynomial σ K)) (n : ℕ) :
    filteredCoordinateSpace I (n + 1) →ₗ[K]
      projectiveCoordinateAlgebra I ⧸ projectiveInfinityIdeal I :=
  (Ideal.Quotient.mkₐ K (projectiveInfinityIdeal I)).toLinearMap.comp (projectiveMonomialMap I (n + 1))

def infinityGradedSpace {K σ : Type*} [Field K]
    (I : Ideal (MvPolynomial σ K)) (n : ℕ) :
    Submodule K (projectiveCoordinateAlgebra I ⧸ projectiveInfinityIdeal I) :=
  (projectivePieceToInfinity I n).range

instance infinityGradedSpace_finite {K σ : Type*} [Field K] [Finite σ]
    (I : Ideal (MvPolynomial σ K)) (n : ℕ) : Module.Finite K (infinityGradedSpace I n) := by
  unfold infinityGradedSpace; infer_instance

theorem infinityGradedSpace_eventually_degree {K σ : Type*} [Field K] [Finite σ]
    (I : Ideal (MvPolynomial σ K)) {d N : ℕ} {b : ℤ}
    (hdegree : ∀ n ≥ N,
      (Module.finrank K (filteredCoordinateSpace I n) : ℤ) = (d : ℤ) * n + b) :
    ∀ n ≥ N, Module.finrank K (infinityGradedSpace I n) = d := fun n hn => by
  have hker : (projectivePieceToInfinity I n).ker =
      (filteredCoordinateSpace I n).comap (filteredCoordinateSpace I (n + 1)).subtype := by
    ext a
    change Ideal.Quotient.mk (projectiveInfinityIdeal I) (projectiveMonomialMap I (n + 1) a) = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem, projectiveMonomial_mem_infinityIdeal]; rfl
  have hs := LinearMap.finrank_range_add_finrank_ker (projectivePieceToInfinity I n)
  rw [hker] at hs
  have hk := Submodule.finrank_map_subtype_eq (filteredCoordinateSpace I (n + 1))
    ((filteredCoordinateSpace I n).comap (filteredCoordinateSpace I (n + 1)).subtype)
  rw [Submodule.map_comap_subtype, inf_eq_right.mpr (filteredCoordinateSpace_mono I (by omega))] at hk
  rw [← hk] at hs
  have h0 := hdegree n hn; have h1 := hdegree (n + 1) (by omega); push_cast at h1
  change Module.finrank K (infinityGradedSpace I n) + _ = _ at hs
  nlinarith

end
end CCDN
