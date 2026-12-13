/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Algebra.HomogeneousSlice
public import CCDN.AuxiliaryPolynomial.AbsoluteAuxiliary
public import CCDN.AuxiliaryPolynomial.HypersurfaceBadPrimeFactor
import CCDN.Algebra.IntegerRationalIrreducibility
import CCDN.Algebra.ScaledHypersurfaceModel
import CCDN.AuxiliaryPolynomial.HypersurfaceAuxiliaryTheorem
import CCDN.AuxiliaryPolynomial.HypersurfaceCoefficientDichotomy
import CCDN.ForMathlib.MvPolynomial
import CCDN.Height.ProjectiveIntegerHeight
import CCDN.Plane.UnscaledModelCount

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

lemma integerCoefficientHeight_scaledHomogenize_one {n : ℕ} (d : ℕ)
    (f : MvPolynomial (Fin n) ℤ) :
    integerCoefficientHeight (scaledHomogenize d 1 f) = integerCoefficientHeight f := by
  classical
  refine Nat.cast_injective (R := ℝ) (le_antisymm
    (integerCoefficientHeight_le _ (Nat.cast_nonneg _) fun m => by
      by_cases hm : ∃ k, homogenizedExponent d k = m
      · obtain ⟨k, rfl⟩ := hm
        simpa only [scaledHomogenize_coefficient, one_pow, one_mul] using coefficient_abs_le_integerCoefficientHeight f k
      · have hz : (scaledHomogenize d 1 f).coeff m = 0 := by
          simp only [scaledHomogenize, coeff_sum]
          exact Finset.sum_eq_zero fun k _ => by simp only [coeff_monomial, ite_eq_right fun h => hm ⟨k, h⟩]
        rw [hz, Int.cast_zero, abs_zero]; positivity)
    (integerCoefficientHeight_le _ (Nat.cast_nonneg _) fun m => by
      simpa only [scaledHomogenize_coefficient, one_pow, one_mul] using
        coefficient_abs_le_integerCoefficientHeight (scaledHomogenize d 1 f) (homogenizedExponent d m)))

lemma unscaled_auxiliary_not_dvd {n M : ℕ}
    (f : MvPolynomial (Fin n) ℤ) (hf0 : f ≠ 0) (hprim : PrimitiveIntegerPolynomial f)
    (G : MvPolynomial (Fin (n + 1)) ℤ) (hGhom : G.IsHomogeneous M)
    (hGnd : ¬ scaledHomogenize f.totalDegree 1 f ∣ G) :
    ¬ f ∣ homogeneousSlice n 1 G := by
  have hslice : homogeneousSlice n 1 (scaledHomogenize f.totalDegree 1 f) = f := by
    simp only [homogeneousSlice_scaledHomogenize 1 f le_rfl, one_pow, map_one, one_mul]
  have hndQ := rational_homogeneousSlice_not_dvd one_ne_zero (scaledHomogenize_homogeneous 1 f le_rfl)
    (scaledHomogenize_ne_zero _ one_ne_zero hf0) hGhom (hprim.scaledHomogenize_one _) (by rw [hslice]) hGnd
  rw [hslice] at hndQ
  exact fun h => hndQ (map_dvd (map (Int.castRingHom ℚ)) h)

private lemma unscaled_aux_vanishes {n M : ℕ}
    (f : MvPolynomial (Fin n) ℤ) (G : MvPolynomial (Fin (n + 1)) ℤ)
    (hGhom : G.IsHomogeneous M) {B : ℝ} (hB : 1 ≤ B)
    (hGzero : ∀ P : ProjectivePoint n, P.mulHeight ≤ B →
      P ∈ projectiveZeroLocus (map (Int.castRingHom ℚ) (scaledHomogenize f.totalDegree 1 f)) →
      P ∈ projectiveZeroLocus (map (Int.castRingHom ℚ) G))
    (x : IntPoint n) (hx : InBox x B) (hxf : eval x f = 0) :
    eval x (homogeneousSlice n 1 G) = 0 := by
  let v : IntPoint (n + 1) := Fin.cons 1 x
  have hv0 : v ≠ 0 := fun hz => one_ne_zero (congrFun hz 0)
  let P := Projectivization.mk ℚ (rationalPoint v) (rationalPoint_ne_zero hv0)
  have hPB : P.mulHeight ≤ B := projective_integer_height_le v hv0 fun j =>
    Fin.cases (by simpa [v] using hB) (fun k => hx k) j
  have hPF : P ∈ projectiveZeroLocus (map (Int.castRingHom ℚ) (scaledHomogenize f.totalDegree 1 f)) := by
    refine (mem_projectiveZeroLocus_mk ((scaledHomogenize_homogeneous 1 f le_rfl).map _) _ _).mpr ?_
    have hvF : eval v (scaledHomogenize f.totalDegree 1 f) = 0 := by rw [scaledHomogenize_eval _ _ le_rfl, hxf, mul_zero]
    have hh := congrArg (Int.castRingHom ℚ) hvF; rwa [map_eval, map_zero] at hh
  have hcast := (mem_projectiveZeroLocus_mk (hGhom.map _) _ _).mp (hGzero P hPB hPF)
  rw [homogeneousSlice_eval]
  exact Int.cast_injective (α := ℚ) (by change (Int.castRingHom ℚ) (eval v G) = (Int.castRingHom ℚ) 0; rwa [map_eval, map_zero])

theorem unscaled_affine_auxiliary {n : ℕ}
    (f : MvPolynomial (Fin (n + 2)) ℤ) (hprim : PrimitiveIntegerPolynomial f)
    (hir : Irreducible f) (hd : 0 < f.totalDegree) {B : ℝ} (hB : 1 ≤ B) :
    ∃ g, IsBoxAuxiliary f g B ∧
      (g.totalDegree : ℝ) ≤ hypersurfaceAuxiliaryDegreeBound n f.totalDegree B
        (hypersurfaceBadPrimeFactor (scaledHomogenize f.totalDegree 1 f))
        (integerCoefficientHeight f : ℝ) := by
  have hFir : Irreducible (scaledHomogenize f.totalDegree 1 f) := by
    refine (hprim.scaledHomogenize_one _).irreducible_of_rational_map ?_
    rw [scaledHomogenize_map, ← totalDegree_map_of_injective (RingHom.injective_int (Int.castRingHom ℚ)) f]
    exact scaledHomogenize_irreducible _ (rational_map_irreducible_of_integer f hir hd) (by simp)
  obtain ⟨M, hM, G, _, hGhom, hGzero, hGnd⟩ :=
    hypersurface_projective_auxiliary _ (scaledHomogenize_homogeneous _ _ le_rfl) hd hFir hB
  have hgnd := unscaled_auxiliary_not_dvd f hir.ne_zero hprim G hGhom hGnd
  refine ⟨homogeneousSlice (n + 2) 1 G, ⟨fun h => hgnd (by rw [h]; exact dvd_zero _), hgnd,
    unscaled_aux_vanishes f G hGhom hB hGzero⟩, ?_⟩
  have hgM : ((homogeneousSlice (n + 2) 1 G).totalDegree : ℝ) ≤ M := by exact_mod_cast homogeneousSlice_degree_le (1 : ℤ) hGhom
  simpa only [integerCoefficientHeight_scaledHomogenize_one, hypersurfaceAuxiliaryDegreeBound, auxDegreeBound, auxMainTerm] using hgM.trans hM

theorem affine_coefficient_height_dichotomy {n : ℕ}
    (f : MvPolynomial (Fin n) ℤ) (hf0 : f ≠ 0) (hprim : PrimitiveIntegerPolynomial f)
    {B : ℝ} (hB : 1 ≤ B) :
    Real.log (integerCoefficientHeight f : ℝ) ≤
      ((n + f.totalDegree).choose f.totalDegree : ℝ) *
        Real.log ((n + f.totalDegree).choose f.totalDegree) +
      ((n + f.totalDegree).choose f.totalDegree : ℝ) * f.totalDegree * Real.log B ∨
    ∃ g, IsBoxAuxiliary f g B ∧ g.totalDegree ≤ f.totalDegree := by
  rcases projective_coefficient_height_dichotomy (scaledHomogenize f.totalDegree 1 f)
      (scaledHomogenize_homogeneous 1 f le_rfl) (scaledHomogenize_ne_zero _ one_ne_zero hf0) hB with
    hheight | ⟨G, _, hGhom, hGzero, hGnd⟩
  · exact Or.inl (by simpa only [integerCoefficientHeight_scaledHomogenize_one] using hheight)
  · have hgnd := unscaled_auxiliary_not_dvd f hf0 hprim G hGhom hGnd
    exact Or.inr ⟨homogeneousSlice n 1 G, ⟨fun h => hgnd (by rw [h]; exact dvd_zero _), hgnd,
      unscaled_aux_vanishes f G hGhom hB hGzero⟩, homogeneousSlice_degree_le (1 : ℤ) hGhom⟩

end
end CCDN
