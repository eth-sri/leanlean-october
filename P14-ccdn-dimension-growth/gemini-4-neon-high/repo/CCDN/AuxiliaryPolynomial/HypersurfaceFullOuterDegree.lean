/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Algebra.AffineLineLeading
public import CCDN.AuxiliaryPolynomial.HypersurfaceAffineCoordinates

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

theorem hypersurfaceAffineCoordinates_top_coefficient {K σ : Type*} [Field K]
    (a b : Option σ → K) (hb : b none ≠ 0) (f : MvPolynomial (Option σ) K) :
    (optionEquivLeft K σ (hypersurfaceAffineCoordinates a b hb f)).coeff f.totalDegree =
      C (eval b (homogeneousComponent f.totalDegree f)) := by
  have hconst : (optionEquivLeft K σ (hypersurfaceAffineCoordinates a b hb f)).coeff f.totalDegree =
      C (eval (0 : σ → K) ((optionEquivLeft K σ (hypersurfaceAffineCoordinates a b hb f)).coeff f.totalDegree)) := by
    have hd := hypersurfaceAffineCoordinates_totalDegree_le a b hb f
    by_cases h : f.totalDegree ≤ (hypersurfaceAffineCoordinates a b hb f).totalDegree
    · have := totalDegree_coeff_optionEquivLeft_add_le K σ (hypersurfaceAffineCoordinates a b hb f) f.totalDegree h
      simpa only [eval_zero, constantCoeff_eq] using totalDegree_eq_zero_iff_eq_C.mp (by omega)
    · have hn : (optionEquivLeft K σ (hypersurfaceAffineCoordinates a b hb f)).natDegree < f.totalDegree := by
        rw [natDegree_optionEquivLeft]; exact (degreeOf_le_totalDegree _ none).trans_lt (by omega)
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hn, map_zero, map_zero]
  rw [hconst]; congr 1
  have haxis : Polynomial.map (eval (0 : σ → K)) (optionEquivLeft K σ (hypersurfaceAffineCoordinates a b hb f)) =
      affineLinePolynomial a b f :=
    RingHom.congr_fun (MvPolynomial.ringHom_ext
      (f := (Polynomial.mapRingHom (eval (0 : σ → K))).comp ((optionEquivLeft K σ).toRingHom.comp (hypersurfaceAffineCoordinates a b hb).toRingHom))
      (g := affineLinePolynomial a b)
      (fun r => by
        change Polynomial.map _ (optionEquivLeft K σ (hypersurfaceAffineCoordinates a b hb (C r))) = _
        rw [← algebraMap_eq, (hypersurfaceAffineCoordinates a b hb).commutes]; simp [affineLinePolynomial])
      (fun i => by
        change Polynomial.map _ (optionEquivLeft K σ (hypersurfaceAffineCoordinates a b hb (X i))) = _
        rw [hypersurfaceAffineCoordinates_X]; cases i <;> simp [affineLinePolynomial])) f
  have h := congrArg (fun q : Polynomial K => q.coeff f.totalDegree) haxis
  rwa [Polynomial.coeff_map, affineLinePolynomial_top_coefficient a b f _ le_rfl] at h

theorem hypersurfaceAffineCoordinates_full_outer_degree {K σ : Type*} [Field K]
    (a b : Option σ → K) (hb : b none ≠ 0) (f : MvPolynomial (Option σ) K)
    (hdir : eval b (homogeneousComponent f.totalDegree f) ≠ 0) :
    (optionEquivLeft K σ (hypersurfaceAffineCoordinates a b hb f)).natDegree = f.totalDegree :=
  le_antisymm
    (by rw [natDegree_optionEquivLeft]; exact (degreeOf_le_totalDegree _ none).trans (hypersurfaceAffineCoordinates_totalDegree_le a b hb f))
    (Polynomial.le_natDegree_of_ne_zero (by rw [hypersurfaceAffineCoordinates_top_coefficient]; exact (map_ne_zero_iff _ (C_injective σ K)).mpr hdir))

end
end CCDN
