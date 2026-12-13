/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Algebra.ScaledHomogenization
import CCDN.ForMathlib.MvPolynomial

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

def firstCoordinateScaleHom (R : Type*) [CommRing R] {n : ℕ} (h : R) :
    MvPolynomial (Fin (n + 1)) R →ₐ[R] MvPolynomial (Fin (n + 1)) R :=
  aeval (Fin.cons (C h * X 0) (fun j => X j.succ))

lemma firstCoordinateScaleHom_comp {R : Type*} [CommRing R] {n : ℕ} (h k : R) :
    (firstCoordinateScaleHom R (n := n) h).comp (firstCoordinateScaleHom R k) = firstCoordinateScaleHom R (k * h) :=
  MvPolynomial.algHom_ext fun i => by refine Fin.cases ?_ (fun _ => ?_) i <;> simp [firstCoordinateScaleHom, mul_assoc]

@[simp] lemma firstCoordinateScaleHom_one (R : Type*) [CommRing R] (n : ℕ) :
    firstCoordinateScaleHom R (n := n) 1 = AlgHom.id R _ :=
  MvPolynomial.algHom_ext fun i => by refine Fin.cases ?_ (fun _ => ?_) i <;> simp [firstCoordinateScaleHom]

def firstCoordinateScale (K : Type*) [Field K] {n : ℕ} (h : K) (hh : h ≠ 0) :
    MvPolynomial (Fin (n + 1)) K ≃ₐ[K] MvPolynomial (Fin (n + 1)) K :=
  AlgEquiv.ofAlgHom (firstCoordinateScaleHom K h) (firstCoordinateScaleHom K h⁻¹)
    (by rw [firstCoordinateScaleHom_comp, inv_mul_cancel₀ hh, firstCoordinateScaleHom_one])
    (by rw [firstCoordinateScaleHom_comp, mul_inv_cancel₀ hh, firstCoordinateScaleHom_one])

lemma firstCoordinateScaleHom_homogeneous {R : Type*} [CommRing R] {n d : ℕ}
    (h : R) {f : MvPolynomial (Fin (n + 1)) R} (hf : f.IsHomogeneous d) :
    (firstCoordinateScaleHom R h f).IsHomogeneous d := by
  change (aeval (Fin.cons (C h * X 0) (fun j => X j.succ)) f).IsHomogeneous d
  simpa only [one_mul] using hf.aeval (Fin.cons (C h * X 0) (fun j => X j.succ))
    (Fin.cases ((isHomogeneous_X R (0 : Fin (n + 1))).C_mul h) (fun j => isHomogeneous_X R j.succ))

def homogeneousSlice {R : Type*} [CommRing R] (n : ℕ) (h : R) :
    MvPolynomial (Fin (n + 1)) R →+* MvPolynomial (Fin n) R :=
  eval₂Hom C (Fin.cons (C h) X)

lemma homogeneousSlice_eq_chart_scale {R : Type*} [CommRing R] {n : ℕ}
    (h : R) (f : MvPolynomial (Fin (n + 1)) R) :
    homogeneousSlice n h f = affineChart n (firstCoordinateScaleHom R h f) :=
  RingHom.congr_fun (show homogeneousSlice n h = (affineChart n).comp (firstCoordinateScaleHom R h).toRingHom from
    MvPolynomial.ringHom_ext (fun _ => by simp [homogeneousSlice, affineChart, firstCoordinateScaleHom])
      (fun i => by refine Fin.cases ?_ (fun _ => ?_) i <;> simp [homogeneousSlice, affineChart, firstCoordinateScaleHom])) f

lemma homogeneousSlice_eval {R : Type*} [CommRing R] {n : ℕ}
    (h : R) (f : MvPolynomial (Fin (n + 1)) R) (x : Fin n → R) :
    eval x (homogeneousSlice n h f) = eval (Fin.cons h x) f := by
  change eval x (eval₂ C (Fin.cons (C h) X) f) = _; rw [← eval_assoc]
  congr 2; funext i; refine Fin.cases ?_ (fun _ => ?_) i <;> simp

lemma homogeneousSlice_degree_le {R : Type*} [CommRing R] {n d : ℕ}
    (h : R) {f : MvPolynomial (Fin (n + 1)) R} (hf : f.IsHomogeneous d) :
    (homogeneousSlice n h f).totalDegree ≤ d := by
  rw [homogeneousSlice_eq_chart_scale]
  exact (affineChart_totalDegree_le _).trans (firstCoordinateScaleHom_homogeneous h hf).totalDegree_le

lemma homogeneousSlice_monomial {R : Type*} [CommRing R] {n : ℕ}
    (h : R) (m : Fin (n + 1) →₀ ℕ) (c : R) :
    homogeneousSlice n h (monomial m c) = monomial (chartExponent m) (c * h ^ m 0) := by
  change eval₂ C (Fin.cons (C h) X) (monomial m c) = _
  rw [eval₂_monomial, monomial_eq, Finsupp.prod_fintype _ _ (by simp), Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, map_mul, map_pow, chartExponent_apply]; ring

lemma homogeneousSlice_scaledHomogenize {R : Type*} [CommRing R] {n d : ℕ}
    (h : R) (f : MvPolynomial (Fin n) R) (hf : f.totalDegree ≤ d) :
    homogeneousSlice n h (scaledHomogenize d h f) = C (h ^ d) * f := by
  classical
  rw [scaledHomogenize, map_sum]
  conv_rhs => rw [f.as_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [homogeneousSlice_monomial, chartExponent_homogenizedExponent, C_mul_monomial]
  congr 1
  change (h ^ m.sum (fun _ e => e) * f.coeff m) * h ^ (d - m.sum (fun _ e => e)) = h ^ d * f.coeff m
  rw [mul_right_comm, ← pow_add, Nat.add_sub_of_le ((le_totalDegree hm).trans hf)]

theorem rational_homogeneousSlice_not_dvd {n d M : ℕ}
    {f g : MvPolynomial (Fin (n + 1)) ℤ} {h : ℤ} (hh : h ≠ 0)
    (hf : f.IsHomogeneous d) (hf0 : f ≠ 0) (hg : g.IsHomogeneous M)
    (hprim : PrimitiveIntegerPolynomial f) (hd : (homogeneousSlice n h f).totalDegree = d)
    (hnd : ¬ f ∣ g) :
    ¬ MvPolynomial.map (Int.castRingHom ℚ) (homogeneousSlice n h f) ∣
      MvPolynomial.map (Int.castRingHom ℚ) (homogeneousSlice n h g) := fun hdiv => by
  have hmap (p : MvPolynomial (Fin (n + 1)) ℤ) :
      MvPolynomial.map (Int.castRingHom ℚ) (homogeneousSlice n h p) =
        homogeneousSlice n (h : ℚ) (MvPolynomial.map (Int.castRingHom ℚ) p) :=
    RingHom.congr_fun (show (MvPolynomial.map (Int.castRingHom ℚ)).comp (homogeneousSlice n h) =
        (homogeneousSlice n (h : ℚ)).comp (MvPolynomial.map (Int.castRingHom ℚ)) from
      MvPolynomial.ringHom_ext (fun _ => by simp [homogeneousSlice])
        (fun i => by refine Fin.cases ?_ (fun _ => ?_) i <;> simp [homogeneousSlice])) p
  rw [hmap, hmap, homogeneousSlice_eq_chart_scale, homogeneousSlice_eq_chart_scale] at hdiv
  have hhQ : (h : ℚ) ≠ 0 := by exact_mod_cast hh
  have hfQ : MvPolynomial.map (Int.castRingHom ℚ) f ≠ 0 :=
    fun he => hf0 ((map_injective (Int.castRingHom ℚ) Int.cast_injective) (by simpa using he))
  have hd' : (affineChart n (firstCoordinateScaleHom ℚ (h : ℚ) (MvPolynomial.map (Int.castRingHom ℚ) f))).totalDegree = d := by
    rw [← homogeneousSlice_eq_chart_scale, ← hmap]; exact (totalDegree_map_of_injective Int.cast_injective _).trans hd
  have hdiv' := homogeneous_dvd_of_affineChart_dvd (firstCoordinateScaleHom_homogeneous (h : ℚ) (hf.map _))
    ((map_ne_zero_iff _ (firstCoordinateScale ℚ (h : ℚ) hhQ).injective).mpr hfQ)
    (firstCoordinateScaleHom_homogeneous (h : ℚ) (hg.map _)) hd' hdiv
  have he := map_dvd (firstCoordinateScale ℚ (h : ℚ) hhQ).symm.toRingHom hdiv'
  change (firstCoordinateScale ℚ (h : ℚ) hhQ).symm (firstCoordinateScale ℚ (h : ℚ) hhQ _) ∣
    (firstCoordinateScale ℚ (h : ℚ) hhQ).symm (firstCoordinateScale ℚ (h : ℚ) hhQ _) at he
  exact hnd (hprim.rational_map_dvd_iff.mp (by simpa only [AlgEquiv.symm_apply_apply] using he))

end
end CCDN
