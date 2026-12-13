/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Height.ProjectiveZeroLocus
import CCDN.Algebra.HomogeneousLinearDescent
import CCDN.Algebra.PrimitiveNormalization
import CCDN.ForMathlib.MvPolynomial
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! A degree-d auxiliary equation for nonabsolute irreducible hypersurfaces.
Linear descent of the two homogeneous factors suffices over any extension. -/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

/-- Over an arbitrary field extension, descent of a proper factorization
produces a degree-d nonmultiple vanishing at all base-field zeros. -/
private theorem nonabsolute_homogeneous_auxiliary {k K : Type*}
    [Field k] [Field K] [Algebra k K] {n d : ℕ}
    (f : MvPolynomial (Fin n) k) (hf : f.IsHomogeneous d) (hd : 0 < d)
    (hir : Irreducible f) (hred : ¬ Irreducible (map (algebraMap k K) f)) :
    ∃ q : MvPolynomial (Fin n) k, q ≠ 0 ∧ q.IsHomogeneous d ∧ ¬ f ∣ q ∧
      ∀ x : Fin n → k, eval x f = 0 → eval x q = 0 := by
  have hmap0 : map (algebraMap k K) f ≠ 0 := by
    exact fun he => hir.ne_zero ((map_injective (algebraMap k K) (algebraMap k K).injective)
      (by simpa using he))
  have hmapu : ¬ IsUnit (map (algebraMap k K) f) := by
    intro hu
    have he := (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp hu).2
    rw [(hf.map _).totalDegree hmap0] at he
    omega
  have hfac : ∃ g h : MvPolynomial (Fin n) K,
      map (algebraMap k K) f = g * h ∧ ¬ IsUnit g ∧ ¬ IsUnit h := by
    by_contra! hn
    apply hred
    refine ⟨hmapu, ?_⟩
    grind
  obtain ⟨g, h, hfac, hgu, hhu⟩ := hfac
  have hg0 : g ≠ 0 := fun he => hmap0 (by simp_all)
  have hh0 : h ≠ 0 := fun he => hmap0 (by simp_all)
  have hgd := totalDegree_pos_of_ne_zero_of_not_isUnit hg0 hgu
  have hhd := totalDegree_pos_of_ne_zero_of_not_isUnit hh0 hhu
  obtain ⟨hdegrees, htop⟩ := homogeneous_factorization_top (hf.map _) hmap0 hg0 hh0 hfac
  obtain ⟨g₀, hg₀, hg₀hom, hgz⟩ := exists_nonzero_homogeneous_linear_descent (k := k)
    (homogeneousComponent g.totalDegree g) (homogeneousComponent_totalDegree_ne_zero hg0)
    (homogeneousComponent_isHomogeneous _ _)
  obtain ⟨h₀, hh₀, hh₀hom, hhz⟩ := exists_nonzero_homogeneous_linear_descent (k := k)
    (homogeneousComponent h.totalDegree h) (homogeneousComponent_totalDegree_ne_zero hh0)
    (homogeneousComponent_isHomogeneous _ _)
  refine ⟨g₀ * h₀, mul_ne_zero hg₀ hh₀, hdegrees ▸ hg₀hom.mul hh₀hom, ?_, ?_⟩
  · intro hdiv
    rcases hir.prime.dvd_or_dvd hdiv with hgdiv | hhdiv
    · have he := totalDegree_le_of_dvd_of_isDomain hgdiv hg₀
      rw [hf.totalDegree hir.ne_zero, hg₀hom.totalDegree hg₀] at he
      omega
    · have he := totalDegree_le_of_dvd_of_isDomain hhdiv hh₀
      rw [hf.totalDegree hir.ne_zero, hh₀hom.totalDegree hh₀] at he
      omega
  · intro x hx
    have he := congrArg (algebraMap k K) hx
    rw [map_eval, htop, eval_mul, map_zero] at he
    rw [eval_mul]
    rcases mul_eq_zero.mp he with hgzero | hhzero
    · simp_all
    · simp_all

/-- Integer denominator clearing preserves the exact degree and all rational
zeros. Irreducibility is stated over Q, and splitting may occur over any extension. -/
theorem integer_nonabsolute_homogeneous_auxiliary {K : Type*}
    [Field K] [Algebra ℚ K] {n d : ℕ}
    (f : MvPolynomial (Fin n) ℤ) (hf : f.IsHomogeneous d) (hd : 0 < d)
    (hir : Irreducible (map (Int.castRingHom ℚ) f))
    (hred : ¬ Irreducible (map (algebraMap ℚ K) (map (Int.castRingHom ℚ) f))) :
    ∃ g : MvPolynomial (Fin n) ℤ, g ≠ 0 ∧ g.IsHomogeneous d ∧ ¬ f ∣ g ∧
      ∀ x : Fin n → ℚ, eval x (map (Int.castRingHom ℚ) f) = 0 →
        eval x (map (Int.castRingHom ℚ) g) = 0 := by
  obtain ⟨q, hq0, hqh, hqnd, hqzero⟩ := nonabsolute_homogeneous_auxiliary
    (map (Int.castRingHom ℚ) f) (hf.map _) hd hir hred
  obtain ⟨g, a, _, ha, he⟩ := exists_primitive_integer_model q hq0
  have hg0 : g ≠ 0 := by aesop
  refine ⟨g, hg0, rational_scalar_model_homogeneous he hqh, ?_, ?_⟩
  · intro hdiv
    apply hqnd
    have hh := dvd_mul_of_dvd_right (map_dvd (map (Int.castRingHom ℚ)) hdiv) (C a⁻¹)
    simp_all
  · simp_all

end
end CCDN
