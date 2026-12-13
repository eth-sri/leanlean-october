/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Algebra.ProjectiveAffineChart
public import CCDN.Algebra.ProjectiveChartDegree

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

theorem affineChart_mem_coordinate_kernel_iff {K F : Type*} [Field K] [Field F]
    [Algebra K F] {n M : ℕ} (I : Ideal (MvPolynomial (Fin (n + 1)) K))
    (q : (MvPolynomial (Fin (n + 1)) K ⧸ I) →ₐ[K] F) (hq : Function.Injective q)
    (h0 : q ((Ideal.Quotient.mk I) (X 0)) ≠ 0) (f : MvPolynomial (Fin (n + 1)) K) (hf : f.IsHomogeneous M) :
    affineChart n f ∈ RingHom.ker (projectiveChartCoordinateMap I q) ↔ f ∈ I := by
  rw [RingHom.mem_ker, projectiveChartCoordinateMap_chart I q h0 f hf,
    mul_eq_zero_iff_left (pow_ne_zero _ (inv_ne_zero h0)),
    show q ((Ideal.Quotient.mk I) f) = 0 ↔ (Ideal.Quotient.mk I) f = 0 from
      ⟨fun h => hq (by simpa using h), fun h => by rw [h, map_zero]⟩]
  exact Ideal.Quotient.eq_zero_iff_mem

theorem coordinate_kernel_mem_iff_homogenize {K F : Type*} [Field K] [Field F]
    [Algebra K F] {n M : ℕ} (I : Ideal (MvPolynomial (Fin (n + 1)) K))
    (q : (MvPolynomial (Fin (n + 1)) K ⧸ I) →ₐ[K] F) (hq : Function.Injective q)
    (h0 : q ((Ideal.Quotient.mk I) (X 0)) ≠ 0) (f : MvPolynomial (Fin n) K) (hf : f.totalDegree ≤ M) :
    f ∈ RingHom.ker (projectiveChartCoordinateMap I q) ↔ scaledHomogenize M 1 f ∈ I := by
  simpa only [affineChart_scaledHomogenize_one] using
    affineChart_mem_coordinate_kernel_iff I q hq h0 (scaledHomogenize M 1 f) (scaledHomogenize_homogeneous 1 f hf)

def projectiveChartIdeal {K : Type*} [Field K] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin (n + 1)) K)) [I.IsPrime] : Ideal (MvPolynomial (Fin n) K) :=
  RingHom.ker (projectiveChartCoordinateMap I
    (IsScalarTower.toAlgHom K (MvPolynomial (Fin (n + 1)) K ⧸ I) (FractionRing (MvPolynomial (Fin (n + 1)) K ⧸ I))))

instance projectiveChartIdeal_isPrime {K : Type*} [Field K] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin (n + 1)) K)) [I.IsPrime] : (projectiveChartIdeal I).IsPrime :=
  RingHom.ker_isPrime _

theorem projectiveChartIdeal_degree {n d : ℕ}
    (I : Ideal (MvPolynomial (Fin (n + 1)) ℚ)) [I.IsPrime] (hX : X 0 ∉ I)
    (hdegree : HasProjectiveCurveDegree I d) : HasAffineCurveDegree (projectiveChartIdeal I) d :=
  projective_chart_degree I _ (IsFractionRing.injective _ _)
    (fun h => hX (Ideal.Quotient.eq_zero_iff_mem.mp (by simpa using h))) hdegree

theorem projectiveChartIdeal_point {n : ℕ}
    (I : Ideal (MvPolynomial (Fin (n + 1)) ℚ)) [I.IsPrime] (hX : X 0 ∉ I)
    (x : ProjectivePoint n) (hx : x ∈ projectiveIdealZeroLocus I) (hx0 : x.rep 0 ≠ 0) :
    projectiveAffineCoordinates x ∈ idealZeroLocus (projectiveChartIdeal I) := fun f hf => by
  have hh := (coordinate_kernel_mem_iff_homogenize I _ (IsFractionRing.injective _ _)
    (fun h => hX (Ideal.Quotient.eq_zero_iff_mem.mp (by simpa using h))) f le_rfl).mp hf
  simpa only [affineChart_scaledHomogenize_one] using
    projectiveAffineCoordinates_zero (scaledHomogenize f.totalDegree 1 f)
      (scaledHomogenize_homogeneous 1 f le_rfl) x hx0 (projectiveIdealZeroLocus_rep hx _ hh)

end
end CCDN
