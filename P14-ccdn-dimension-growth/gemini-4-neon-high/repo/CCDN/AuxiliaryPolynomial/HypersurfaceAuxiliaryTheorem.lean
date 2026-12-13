/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.AuxiliaryPolynomial.AbsoluteAuxiliary
public import CCDN.AuxiliaryPolynomial.HypersurfaceBadPrimeFactor
import CCDN.Algebra.HomogeneousLinearDescent
import CCDN.Algebra.IntegerRationalIrreducibility
import CCDN.Algebra.PrimitiveNormalization
import CCDN.ForMathlib.MvPolynomial
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

theorem hypersurface_projective_auxiliary
    {n d : ℕ} (f : MvPolynomial (Fin (n + 3)) ℤ)
    (hf : f.IsHomogeneous d) (hd : 0 < d) (hir : Irreducible f)
    {B : ℝ} (hB : 1 ≤ B) :
    ∃ M : ℕ,
      (M : ℝ) ≤ hypersurfaceAuxiliaryDegreeBound n d B (hypersurfaceBadPrimeFactor f)
        (integerCoefficientHeight f) ∧
      ∃ g : MvPolynomial (Fin (n + 3)) ℤ, g ≠ 0 ∧ g.IsHomogeneous M ∧
        (∀ x : ProjectivePoint (n + 2), x.mulHeight ≤ B →
          x ∈ projectiveZeroLocus (map (Int.castRingHom ℚ) f) →
          x ∈ projectiveZeroLocus (map (Int.castRingHom ℚ) g)) ∧ ¬ f ∣ g := by
  classical
  by_cases habs : AbsolutelyIrreducible f
  · let S := projectivePoints (projectiveZeroLocus (map (Int.castRingHom ℚ) f)) B
    let e := (Fintype.equivFin S).symm
    obtain ⟨bad, M, hbad, hdegree, g, hg0, hgh, hgz, hgnd⟩ :=
      hypersurface_absolute_auxiliary_degree f hf hd habs
        (fun i => primitiveProjectiveRep (e i).val) (fun i => primitiveProjectiveRep_gcd _)
        (fun i => (mem_integer_projectiveZeroLocus hf _).mp (mem_projectivePoints.mp (e i).property).2)
        hB (fun i j => (primitiveProjectiveRep_bound _ j).trans (mem_projectivePoints.mp (e i).property).1)
    refine ⟨M, hdegree.trans_eq (by rw [hypersurfaceBadPrimeFactor_eq_exp f habs (hf.totalDegree hir.ne_zero) bad hbad]),
      g, hg0, hgh, fun x hxB hxf => ?_, hgnd⟩
    obtain ⟨i, hi⟩ := e.surjective ⟨x, mem_projectivePoints.mpr ⟨hxB, hxf⟩⟩
    exact (mem_integer_projectiveZeroLocus hgh x).mpr (by simpa [hi] using hgz i)
  · let fQ := map (Int.castRingHom ℚ) f
    have hfQ : fQ.IsHomogeneous d := hf.map _
    have hirQ : Irreducible fQ := rational_map_irreducible_of_integer f hir (by rwa [hf.totalDegree hir.ne_zero])
    have hred : ¬ Irreducible (map (algebraMap ℚ (AlgebraicClosure ℚ)) fQ) :=
      (absolutelyIrreducibleRat_map_iff f).not.mpr habs
    have hmap0 : map (algebraMap ℚ (AlgebraicClosure ℚ)) fQ ≠ 0 :=
      fun he => hirQ.ne_zero (map_injective _ (algebraMap ℚ (AlgebraicClosure ℚ)).injective (by simpa using he))
    have hmapu : ¬ IsUnit (map (algebraMap ℚ (AlgebraicClosure ℚ)) fQ) := fun hu => by
      have := (isUnit_iff_totalDegree_of_isReduced.mp hu).2
      rw [(hfQ.map _).totalDegree hmap0] at this; omega
    obtain ⟨g, h, hfac, hgu, hhu⟩ : ∃ g h : MvPolynomial (Fin (n + 3)) (AlgebraicClosure ℚ),
        map (algebraMap ℚ (AlgebraicClosure ℚ)) fQ = g * h ∧ ¬ IsUnit g ∧ ¬ IsUnit h := by
      by_contra! hn
      exact hred ⟨hmapu, fun g h he => by by_cases hu : IsUnit g; exact Or.inl hu; exact Or.inr (hn g h he hu)⟩
    have hg0 : g ≠ 0 := fun he => hmap0 (by simp [hfac, he])
    have hh0 : h ≠ 0 := fun he => hmap0 (by simp [hfac, he])
    have hgd := totalDegree_pos_of_ne_zero_of_not_isUnit hg0 hgu
    have hhd := totalDegree_pos_of_ne_zero_of_not_isUnit hh0 hhu
    obtain ⟨hdegrees, htop⟩ := homogeneous_factorization_top (hfQ.map _) hmap0 hg0 hh0 hfac
    obtain ⟨g₀, hg₀, hg₀hom, hgz⟩ := exists_nonzero_homogeneous_linear_descent (k := ℚ)
      (homogeneousComponent g.totalDegree g) (homogeneousComponent_totalDegree_ne_zero hg0)
      (homogeneousComponent_isHomogeneous _ _)
    obtain ⟨h₀, hh₀, hh₀hom, hhz⟩ := exists_nonzero_homogeneous_linear_descent (k := ℚ)
      (homogeneousComponent h.totalDegree h) (homogeneousComponent_totalDegree_ne_zero hh0)
      (homogeneousComponent_isHomogeneous _ _)
    have hq0 : g₀ * h₀ ≠ 0 := mul_ne_zero hg₀ hh₀
    have hqh : (g₀ * h₀).IsHomogeneous d := hdegrees ▸ hg₀hom.mul hh₀hom
    obtain ⟨m, a, _, ha, he⟩ := exists_primitive_integer_model (g₀ * h₀) hq0
    refine ⟨d, ?_, m, fun hz => mul_ne_zero (C_eq_zero.not.mpr ha) hq0 (by simpa only [hz, map_zero] using he.symm),
      rational_scalar_model_homogeneous he hqh, fun x _ hx => (rational_scalar_model_zero_iff ha he x.rep).mpr ?_,
      fun hdiv => ?_⟩
    · unfold hypersurfaceAuxiliaryDegreeBound auxDegreeBound auxMainTerm
      rw [hypersurfaceBadPrimeFactor_eq_zero f habs, mul_zero, zero_mul, zero_div, zero_add]
      have := Real.log_nonneg hB
      exact ((le_rpow_four_sub_inv hd).trans (le_add_of_nonneg_left (by positivity))).trans
        (le_mul_of_one_le_left (by positivity) (hypersurfaceAbsoluteAuxiliaryConstant_one_le n))
    · have hxK := congrArg (algebraMap ℚ (AlgebraicClosure ℚ)) hx
      rw [map_eval, htop, eval_mul, map_zero] at hxK
      rw [eval_mul]
      rcases mul_eq_zero.mp hxK with h0 | h0
      · rw [hgz x.rep h0, zero_mul]
      · rw [hhz x.rep h0, mul_zero]
    · have hqnd : fQ ∣ g₀ * h₀ := by
        simpa only [he, ← mul_assoc, ← C_mul, inv_mul_cancel₀ ha, C_1, one_mul] using
          dvd_mul_of_dvd_right (map_dvd (map (Int.castRingHom ℚ)) hdiv) (C a⁻¹)
      rcases hirQ.prime.dvd_or_dvd hqnd with hdvd | hdvd
      · have := totalDegree_le_of_dvd_of_isDomain hdvd hg₀; rw [hfQ.totalDegree hirQ.ne_zero, hg₀hom.totalDegree hg₀] at this; omega
      · have := totalDegree_le_of_dvd_of_isDomain hdvd hh₀; rw [hfQ.totalDegree hirQ.ne_zero, hh₀hom.totalDegree hh₀] at this; omega

end
end CCDN
