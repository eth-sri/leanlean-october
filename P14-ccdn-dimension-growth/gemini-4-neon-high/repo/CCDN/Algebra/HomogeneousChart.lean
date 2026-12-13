/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Algebra.HomogeneousMonomials
public import CCDN.Height.PrimitiveIntegerPolynomial
import CCDN.Algebra.HomogeneousEvaluation
import CCDN.ForMathlib.MvPolynomial
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

def affineChart {K : Type*} [CommRing K] (n : ℕ) :
    MvPolynomial (Fin (n + 1)) K →+* MvPolynomial (Fin n) K :=
  eval₂Hom C (Fin.cons 1 X)

def chartExponent {n : ℕ} (m : Fin (n + 1) →₀ ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => m i.succ)

@[simp] lemma chartExponent_apply {n : ℕ} (m : Fin (n + 1) →₀ ℕ) (i : Fin n) :
    chartExponent m i = m i.succ := rfl

lemma exponent_degree_split {n : ℕ} (m : Fin (n + 1) →₀ ℕ) :
    m.sum (fun _ e => e) = m 0 + (chartExponent m).sum (fun _ e => e) := by
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_succ, Finsupp.sum_fintype _ _ (by simp)]; rfl

lemma affineChart_monomial {K : Type*} [CommRing K] {n : ℕ} (m : Fin (n + 1) →₀ ℕ) (c : K) :
    affineChart n (monomial m c) = monomial (chartExponent m) c := by
  change eval₂ C (Fin.cons 1 X) (monomial m c) = _
  rw [eval₂_monomial, monomial_eq, Finsupp.prod_fintype _ _ (by simp), Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_succ]
  simp

lemma affineChart_homogeneous_coefficient {K : Type*} [CommRing K] {n M : ℕ}
    (f : MvPolynomial (Fin (n + 1)) K) (hf : f.IsHomogeneous M) (j : Fin ((n + M).choose M)) :
    (affineChart n f).coeff (chartExponent (homogeneousMonomials n M j)) = f.coeff (homogeneousMonomials n M j) := by
  classical
  have hinj : Function.Injective (fun j => chartExponent (homogeneousMonomials n M j)) := fun j k he =>
    homogeneousMonomials_injective n M (by
      have hm := homogeneousMonomials_degree n M j; have hk := homogeneousMonomials_degree n M k
      change (homogeneousMonomials n M j).sum (fun _ e => e) = M at hm
      change (homogeneousMonomials n M k).sum (fun _ e => e) = M at hk
      rw [exponent_degree_split] at hm hk; dsimp only at he; rw [he] at hm
      exact Finsupp.ext (Fin.cases (by omega) fun i => congrArg (fun t => t i) he))
  conv_lhs => rw [homogeneous_eq_sum_coeff f hf]
  simp [map_sum, affineChart_monomial, coeff_monomial, hinj.eq_iff]

lemma affineChart_injective_on_homogeneous {K : Type*} [CommRing K] {n M : ℕ}
    {f g : MvPolynomial (Fin (n + 1)) K} (hf : f.IsHomogeneous M) (hg : g.IsHomogeneous M)
    (he : affineChart n f = affineChart n g) : f = g := by
  rw [homogeneous_eq_sum_coeff f hf, homogeneous_eq_sum_coeff g hg]
  simp only [show ∀ j, f.coeff (homogeneousMonomials n M j) = g.coeff (homogeneousMonomials n M j) from fun j => by
    rw [← affineChart_homogeneous_coefficient f hf j, ← affineChart_homogeneous_coefficient g hg j, he]]

lemma affineChart_totalDegree_le {K : Type*} [CommRing K] {n : ℕ} (f : MvPolynomial (Fin (n + 1)) K) :
    (affineChart n f).totalDegree ≤ f.totalDegree := by
  classical
  conv_lhs => rw [f.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun m hm => ?_
  rw [affineChart_monomial]
  have h := le_totalDegree hm; rw [exponent_degree_split] at h
  exact (totalDegree_monomial_le _ _).trans (by change (chartExponent m).sum (fun _ e => e) ≤ _; omega)

def homogenizedExponent {n : ℕ} (M : ℕ) (m : Fin n →₀ ℕ) : Fin (n + 1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Fin.cons (M - m.sum (fun _ e => e)) m)

@[simp] lemma chartExponent_homogenizedExponent {n : ℕ} (M : ℕ) (m : Fin n →₀ ℕ) :
    chartExponent (homogenizedExponent M m) = m := Finsupp.ext fun _ => rfl

def scaledHomogenize {R : Type*} [CommRing R] {n : ℕ} (d : ℕ) (h : R) (f : MvPolynomial (Fin n) R) :
    MvPolynomial (Fin (n + 1)) R :=
  ∑ m ∈ f.support, monomial (homogenizedExponent d m) (h ^ m.sum (fun _ e => e) * f.coeff m)

lemma scaledHomogenize_coefficient {R : Type*} [CommRing R] {n : ℕ}
    (d : ℕ) (h : R) (f : MvPolynomial (Fin n) R) (m : Fin n →₀ ℕ) :
    (scaledHomogenize d h f).coeff (homogenizedExponent d m) = h ^ m.sum (fun _ e => e) * f.coeff m := by
  classical
  have hinj : Function.Injective (homogenizedExponent (n := n) d) := fun _ _ he => by
    simpa only [chartExponent_homogenizedExponent] using congrArg chartExponent he
  by_cases hm : m ∈ f.support
  · simp [scaledHomogenize, coeff_monomial, hinj.eq_iff, hm]
  · simp [scaledHomogenize, coeff_monomial, hinj.eq_iff, hm, notMem_support_iff.mp hm]

lemma scaledHomogenize_homogeneous {R : Type*} [CommRing R] {n d : ℕ}
    (h : R) (f : MvPolynomial (Fin n) R) (hf : f.totalDegree ≤ d) :
    (scaledHomogenize d h f).IsHomogeneous d :=
  IsHomogeneous.sum _ _ _ fun m hm => isHomogeneous_monomial _ (by
    change (homogenizedExponent d m).sum (fun _ e => e) = d
    rw [exponent_degree_split, chartExponent_homogenizedExponent]
    have := (le_totalDegree hm).trans hf
    change d - m.sum (fun _ e => e) + m.sum (fun _ e => e) = d; omega)

lemma affineChart_scaledHomogenize_one {R : Type*} [CommRing R] {n : ℕ}
    (d : ℕ) (f : MvPolynomial (Fin n) R) : affineChart n (scaledHomogenize d 1 f) = f := by
  classical
  simp only [scaledHomogenize, map_sum, affineChart_monomial, chartExponent_homogenizedExponent, one_pow, one_mul]
  exact f.as_sum.symm

lemma affineChart_map {K L : Type*} [CommRing K] [CommRing L] {n : ℕ}
    (φ : K →+* L) (f : MvPolynomial (Fin (n + 1)) K) :
    affineChart n (MvPolynomial.map φ f) = MvPolynomial.map φ (affineChart n f) :=
  RingHom.congr_fun (show (affineChart n).comp (MvPolynomial.map φ) = (MvPolynomial.map φ).comp (affineChart n) from
    MvPolynomial.ringHom_ext (fun _ => by simp [affineChart]) (fun i => by refine Fin.cases ?_ (fun _ => ?_) i <;> simp [affineChart])) f

lemma affineChart_eval {K : Type*} [CommRing K] {n : ℕ} (f : MvPolynomial (Fin (n + 1)) K) (x : Fin n → K) :
    eval x (affineChart n f) = eval (Fin.cons 1 x) f := by
  change eval x (eval₂ C (Fin.cons 1 X) f) = _; rw [← eval_assoc]
  congr 2; funext i; refine Fin.cases ?_ (fun _ => ?_) i <;> simp

lemma eval₂_affineChart {K R : Type*} [CommRing K] [CommRing R] {n : ℕ} (φ : K →+* R)
    (a : Fin n → R) (f : MvPolynomial (Fin (n + 1)) K) :
    eval₂ φ a (affineChart n f) = eval₂ φ (Fin.cons 1 a) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp only [affineChart, eval₂Hom_C, eval₂_C]
  | add _ _ hf hg => simp only [map_add, eval₂_add, hf, hg]
  | mul_X _ j hf => rw [map_mul, eval₂_mul, eval₂_mul, hf]; congr 1; refine Fin.cases ?_ (fun _ => ?_) j <;> simp [affineChart]

theorem homogeneous_dvd_of_affineChart_dvd {K : Type*} [CommRing K] [IsDomain K]
    {n d M : ℕ} {f g : MvPolynomial (Fin (n + 1)) K}
    (hf : f.IsHomogeneous d) (hf0 : f ≠ 0) (hg : g.IsHomogeneous M)
    (hdchart : (affineChart n f).totalDegree = d) (hdiv : affineChart n f ∣ affineChart n g) : f ∣ g := by
  have hcf : affineChart n f ≠ 0 := fun hz =>
    hf0 (affineChart_injective_on_homogeneous hf (isHomogeneous_zero _ _ d) (by simpa only [map_zero] using hz))
  by_cases hcg : affineChart n g = 0
  · rw [affineChart_injective_on_homogeneous hg (isHomogeneous_zero _ _ M) (by simpa only [map_zero] using hcg)]
    exact dvd_zero f
  obtain ⟨q, hq⟩ := hdiv
  have hq0 : q ≠ 0 := fun hz => hcg (by rw [hq, hz, mul_zero])
  have hdeg := (affineChart_totalDegree_le g).trans hg.totalDegree_le
  rw [hq, totalDegree_mul_of_isDomain hcf hq0, hdchart] at hdeg
  exact ⟨scaledHomogenize (M - d) 1 q, affineChart_injective_on_homogeneous hg
    (by simpa only [Nat.add_sub_of_le (show d ≤ M by omega)] using
      hf.mul (scaledHomogenize_homogeneous (d := M - d) 1 q (by omega)))
    (by rw [map_mul, affineChart_scaledHomogenize_one]; exact hq)⟩

theorem rational_affineChart_not_dvd {n d M : ℕ} {f g : MvPolynomial (Fin (n + 1)) ℤ}
    (hf : f.IsHomogeneous d) (hf0 : f ≠ 0) (hg : g.IsHomogeneous M)
    (hprim : PrimitiveIntegerPolynomial f) (hdchart : (affineChart n f).totalDegree = d)
    (hnd : ¬ f ∣ g) :
    ¬ MvPolynomial.map (Int.castRingHom ℚ) (affineChart n f) ∣
      MvPolynomial.map (Int.castRingHom ℚ) (affineChart n g) := fun hdiv => by
  rw [← affineChart_map, ← affineChart_map] at hdiv
  exact hnd (hprim.rational_map_dvd_iff.mp (homogeneous_dvd_of_affineChart_dvd (hf.map _)
    (fun he => hf0 ((map_injective (Int.castRingHom ℚ) Int.cast_injective) (by simpa using he))) (hg.map _)
    (by rw [affineChart_map]; exact (totalDegree_map_of_injective (RingHom.injective_int _) _).trans hdchart) hdiv))

end
end CCDN
