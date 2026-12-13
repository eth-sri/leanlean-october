/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Algebra.HomogeneousChart
import CCDN.ForMathlib.MvPolynomial
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

theorem irreducible_of_affineChart_irreducible {K : Type*} [Field K] {n : ℕ}
    (f : MvPolynomial (Fin (n + 1)) K)
    (hdeg : (affineChart n f).totalDegree = f.totalDegree)
    (hir : Irreducible (affineChart n f)) : Irreducible f := by
  have hf0 : f ≠ 0 := fun h => hir.ne_zero (by rw [h, map_zero])
  have hunit (a : MvPolynomial (Fin (n + 1)) K) (ha : a ≠ 0)
      (hda : a.totalDegree = (affineChart n a).totalDegree) (hu : IsUnit (affineChart n a)) : IsUnit a := by
    have he := totalDegree_eq_zero_iff_eq_C.mp (hda.trans (isUnit_iff_totalDegree_of_isReduced.mp hu).2)
    rw [he]; exact (isUnit_iff_ne_zero.mpr fun hc => ha (by rw [he, hc, map_zero])).map C
  refine ⟨fun h => hir.not_isUnit (h.map (affineChart n)), fun a b hab => ?_⟩
  have ha : a ≠ 0 := fun h => hf0 (by rw [hab, h, zero_mul])
  have hb : b ≠ 0 := fun h => hf0 (by rw [hab, h, mul_zero])
  have hc : affineChart n f = affineChart n a * affineChart n b := by rw [hab, map_mul]
  have hac : affineChart n a ≠ 0 := fun h => hir.ne_zero (by rw [hc, h, zero_mul])
  have hbc : affineChart n b ≠ 0 := fun h => hir.ne_zero (by rw [hc, h, mul_zero])
  have hsum := totalDegree_mul_of_isDomain ha hb; rw [← hab] at hsum
  have hsumc := totalDegree_mul_of_isDomain hac hbc; rw [← hc, hdeg, hsum] at hsumc
  have := affineChart_totalDegree_le a; have := affineChart_totalDegree_le b
  exact (hir.isUnit_or_isUnit hc).imp (hunit a ha (by omega)) (hunit b hb (by omega))

theorem variable_not_dvd_irreducible_homogeneous {K : Type*} [Field K] {n d : ℕ}
    (f : MvPolynomial (Fin (n + 1)) K) (hf : f.IsHomogeneous d)
    (hir : Irreducible f) (hd : 2 ≤ d) (j : Fin (n + 1)) : ¬ X j ∣ f := by
  rintro ⟨g, hg⟩
  have hu := (hir.isUnit_or_isUnit hg).resolve_left fun hu => by
    have := (isUnit_iff_totalDegree_of_isReduced.mp hu).2; simp at this
  have h := totalDegree_mul (X j) g
  rw [← hg, hf.totalDegree hir.ne_zero, totalDegree_X, (isUnit_iff_totalDegree_of_isReduced.mp hu).2] at h
  omega

theorem irreducible_homogeneous_not_dvd_variable {K : Type*} [Field K] {n d : ℕ}
    (f : MvPolynomial (Fin (n + 1)) K) (hf : f.IsHomogeneous d)
    (hir : Irreducible f) (hd : 2 ≤ d) (j : Fin (n + 1)) : ¬ f ∣ X j := by
  rintro ⟨g, hg⟩
  have hg0 : g ≠ 0 := fun h => X_ne_zero j (by simpa only [h, mul_zero] using hg)
  have hh := congrArg totalDegree hg
  rw [totalDegree_X, totalDegree_mul_of_isDomain hir.ne_zero hg0, hf.totalDegree hir.ne_zero] at hh
  omega

theorem affineChart_degree_of_not_variable_dvd {K : Type*} [Field K] {n d : ℕ}
    (f : MvPolynomial (Fin (n + 1)) K) (hf : f.IsHomogeneous d) (hX : ¬ X 0 ∣ f) :
    (affineChart n f).totalDegree = d := by
  have hle := (affineChart_totalDegree_le f).trans hf.totalDegree_le
  by_contra hne
  let g := scaledHomogenize (d - 1) 1 (affineChart n f)
  have hxg : (X 0 * g).IsHomogeneous d := by
    convert (isHomogeneous_X K (0 : Fin (n + 1))).mul (scaledHomogenize_homogeneous 1 _ (show (affineChart n f).totalDegree ≤ d - 1 by omega)) using 1; omega
  exact hX ⟨g, affineChart_injective_on_homogeneous hf hxg (by
    rw [map_mul, show affineChart n (X 0) = 1 by simp [affineChart], one_mul, affineChart_scaledHomogenize_one])⟩

theorem affineChart_irreducible_of_not_variable_dvd {K : Type*} [Field K] {n d : ℕ}
    (f : MvPolynomial (Fin (n + 1)) K) (hf : f.IsHomogeneous d)
    (hir : Irreducible f) (hX : ¬ X 0 ∣ f) : Irreducible (affineChart n f) := by
  have hdeg := affineChart_degree_of_not_variable_dvd f hf hX
  have hd : 0 < d := hf.totalDegree hir.ne_zero ▸ MvPolynomial.totalDegree_pos_of_irreducible hir
  have hc0 : affineChart n f ≠ 0 := fun he => by rw [he, totalDegree_zero] at hdeg; omega
  refine ⟨fun hu => by have := (isUnit_iff_totalDegree_of_isReduced.mp hu).2; rw [hdeg] at this; omega, fun a b hab => ?_⟩
  have ha0 : a ≠ 0 := fun ha => hc0 (by simpa [ha] using hab)
  have hb0 : b ≠ 0 := fun hb => hc0 (by simpa [hb] using hab)
  have hsum : a.totalDegree + b.totalDegree = d := by rw [← totalDegree_mul_of_isDomain ha0 hb0, ← hab, hdeg]
  have he : f = scaledHomogenize a.totalDegree 1 a * scaledHomogenize b.totalDegree 1 b :=
    affineChart_injective_on_homogeneous hf
      (by simpa only [hsum] using (scaledHomogenize_homogeneous 1 a le_rfl).mul (scaledHomogenize_homogeneous 1 b le_rfl))
      (by rw [map_mul, affineChart_scaledHomogenize_one, affineChart_scaledHomogenize_one]; exact hab)
  exact (hir.isUnit_or_isUnit he).imp
    (fun h => by simpa only [affineChart_scaledHomogenize_one] using h.map (affineChart n))
    (fun h => by simpa only [affineChart_scaledHomogenize_one] using h.map (affineChart n))

end
end CCDN
