/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Algebra.IdealZeroLocus
public import CCDN.ForMathlib.KrullHeight
public import CCDN.Hilbert.FilteredIntersection
import CCDN.Hilbert.FilteredHilbertLinearity
import Mathlib.FieldTheory.Minpoly.Basic

/-! A point on a prime component forces a transcendental coordinate and positive eventual Hilbert slope. -/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

def partialCoordinateEval {K : Type*} [CommRing K] (c : Fin 3 → K) (n : ℕ) :
    MvPolynomial (Fin 3) K →+* MvPolynomial (Fin 3) K :=
  eval₂Hom C (fun j => if j.val < n then C (c j) else X j)

@[simp] lemma partialCoordinateEval_C {K : Type*} [CommRing K] (c : Fin 3 → K) (n : ℕ) (a : K) :
    partialCoordinateEval c n (C a) = C a := by simp [partialCoordinateEval]

@[simp] lemma partialCoordinateEval_X {K : Type*} [CommRing K] (c : Fin 3 → K) (n : ℕ) (j : Fin 3) :
    partialCoordinateEval c n (X j) = if j.val < n then C (c j) else X j := by
  simp [partialCoordinateEval]

private lemma partialCoordinateEval_ker_lt {K : Type*} [Field K] (c : Fin 3 → K)
    {n : ℕ} (hn : n < 3) :
    RingHom.ker (partialCoordinateEval c n) < RingHom.ker (partialCoordinateEval c (n + 1)) := by
  have hcomp : (partialCoordinateEval c (n + 1)).comp (partialCoordinateEval c n) =
      partialCoordinateEval c (n + 1) := MvPolynomial.ringHom_ext (fun _ => by simp) fun j => by
    by_cases hj : j.val < n
    · simp [hj, show j.val < n + 1 by omega]
    · simp [hj]
  refine lt_of_le_of_ne (fun f hf => by
    have h := congrArg (fun φ : MvPolynomial (Fin 3) K →+* _ => φ f) hcomp
    change partialCoordinateEval c (n + 1) (partialCoordinateEval c n f) = _ at h
    rw [show partialCoordinateEval c n f = 0 from hf, map_zero] at h; exact h.symm) fun heq => ?_
  let j : Fin 3 := ⟨n, hn⟩
  have hmem : X j - C (c j) ∈ RingHom.ker (partialCoordinateEval c (n + 1)) := by
    simp [RingHom.mem_ker, j]
  rw [← heq] at hmem
  have hzero : (X j - C (c j) : MvPolynomial (Fin 3) K) = 0 := by simpa [RingHom.mem_ker, j] using hmem
  have hc := congrArg (fun p : MvPolynomial (Fin 3) K => p.coeff (Finsupp.single j 1)) hzero
  have hne : (0 : Fin 3 →₀ ℕ) ≠ Finsupp.single j 1 := (Finsupp.single_ne_zero.mpr one_ne_zero).symm
  simp [hne] at hc

lemma algebraic_eq_scalar_of_point {K A : Type*} [Field K] [CommRing A]
    [IsDomain A] [Algebra K A] (φ : A →ₐ[K] K) {y : A} (hy : IsAlgebraic K y) :
    algebraMap K A (φ y) = y := by
  have hroot : (minpoly K y).IsRoot (φ y) := by
    have he := Polynomial.aeval_algHom_apply φ y (minpoly K y)
    rw [minpoly.aeval, map_zero] at he
    simpa only [Polynomial.IsRoot, Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id] using he
  obtain ⟨r, hr⟩ := ((Polynomial.irreducible_X_sub_C (φ y)).associated_of_dvd
    (minpoly.irreducible hy.isIntegral) (Polynomial.dvd_iff_isRoot.mpr hroot)).symm.dvd
  have he : Polynomial.aeval y (Polynomial.X - Polynomial.C (φ y)) = 0 := by
    rw [hr, map_mul, minpoly.aeval, zero_mul]
  simpa using (sub_eq_zero.mp (by simpa using he)).symm

def coordinatePoint {K σ : Type*} [Field K]
    (p : Ideal (MvPolynomial σ K)) (z : σ → K) (hz : z ∈ idealZeroLocus p) :
    (MvPolynomial σ K ⧸ p) →ₐ[K] K :=
  Ideal.Quotient.liftₐ p (MvPolynomial.aeval z) fun f hf => by
    simpa only [MvPolynomial.aeval_eq_eval] using hz f hf

@[simp] lemma coordinatePoint_mk {K σ : Type*} [Field K]
    (p : Ideal (MvPolynomial σ K)) (z : σ → K) (hz : z ∈ idealZeroLocus p) (f : MvPolynomial σ K) :
    coordinatePoint p z hz ((Ideal.Quotient.mk p) f) = MvPolynomial.eval z f := by
  simp [coordinatePoint, Ideal.Quotient.liftₐ_apply]

theorem height_two_transcendental_coordinate_of_point {K : Type*} [Field K]
    (p : Ideal (MvPolynomial (Fin 3) K)) [p.IsPrime] (hp : p.height = 2)
    (z : Fin 3 → K) (hz : z ∈ idealZeroLocus p) :
    ∃ j : Fin 3, Transcendental K ((Ideal.Quotient.mk p) (X j)) := by
  classical
  by_contra h; push Not at h
  have hc (j : Fin 3) : algebraMap K (MvPolynomial (Fin 3) K ⧸ p) (z j) = (Ideal.Quotient.mk p) (X j) := by
    simpa only [coordinatePoint_mk, eval_X] using
      algebraic_eq_scalar_of_point (coordinatePoint p z hz)
        (show IsAlgebraic K ((Ideal.Quotient.mk p) (X j)) by simpa only [Transcendental, not_not] using h j)
  have hcomp : (Ideal.Quotient.mk p).comp (partialCoordinateEval z 3) = Ideal.Quotient.mk p :=
    MvPolynomial.ringHom_ext (fun _ => by simp) fun j => by
      simp only [RingHom.comp_apply, partialCoordinateEval_X, ite_eq_left j.isLt]; exact hc j
  have hle : RingHom.ker (partialCoordinateEval z 3) ≤ p := fun f hf => by
    have he := congrArg (fun φ : MvPolynomial (Fin 3) K →+* _ => φ f) hcomp
    change (Ideal.Quotient.mk p) (partialCoordinateEval z 3 f) = _ at he
    rw [show partialCoordinateEval z 3 f = 0 from hf, map_zero] at he
    exact Ideal.Quotient.eq_zero_iff_mem.mp he.symm
  let inst (n : ℕ) : (RingHom.ker (partialCoordinateEval z n)).IsPrime := RingHom.ker_isPrime _
  have hs (n : ℕ) (hn : n < 3) := Ideal.height_add_one_le_of_lt_of_isPrime (partialCoordinateEval_ker_lt z hn)
  have h01 : (1 : ℕ∞) ≤ (RingHom.ker (partialCoordinateEval z 1)).height :=
    (show (1 : ℕ∞) = 0 + 1 by norm_num).trans_le ((add_le_add bot_le le_rfl).trans (hs 0 (by omega)))
  have h12 : (2 : ℕ∞) ≤ (RingHom.ker (partialCoordinateEval z 2)).height :=
    (show (2 : ℕ∞) = 1 + 1 by norm_num).trans_le ((add_le_add h01 le_rfl).trans (hs 1 (by omega)))
  have h3 : (3 : ℕ∞) ≤ (RingHom.ker (partialCoordinateEval z 3)).height :=
    (show (3 : ℕ∞) = 2 + 1 by norm_num).trans_le ((add_le_add h12 le_rfl).trans (hs 2 (by omega)))
  have hd := h3.trans (Ideal.height_mono hle); rw [hp] at hd; norm_num at hd

theorem height_two_eventual_slope_pos_of_point {K : Type*} [Field K]
    (p : Ideal (MvPolynomial (Fin 3) K)) [p.IsPrime] (hp : p.height = 2)
    (z : Fin 3 → K) (hz : z ∈ idealZeroLocus p) {d : ℕ}
    (hlinear : HasFilteredCurveDegree p d) : 0 < d := by
  obtain ⟨N, c, hlinear⟩ := hlinear
  obtain ⟨j, hj⟩ := height_two_transcendental_coordinate_of_point p hp z hz
  by_contra h
  have hhi := hlinear (N + c.natAbs) (by omega)
  rw [show d = 0 by omega] at hhi; simp only [Nat.cast_zero, zero_mul, zero_add] at hhi
  have hlo' : (N : ℤ) + c.natAbs + 1 ≤ Module.finrank K (filteredCoordinateSpace p (N + c.natAbs)) := by
    exact_mod_cast transcendental_coordinate_filtered_lower p hj (N + c.natAbs)
  have := Int.le_natAbs (a := c); omega

end
end CCDN
