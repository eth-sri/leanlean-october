/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Algebra.CharZeroOrGT
public import CCDN.Noether.BivariateTotalDegree
import CCDN.Noether.BivariateFactorForms
import Mathlib.RingTheory.PowerSeries.Inverse
import CCDN.Noether.FormalBranchFaithful
import CCDN.Noether.FormalBranchOrder
import CCDN.Noether.FormalPlaneDifferentiation
public import CCDN.ForMathlib.Matrix

/-! # Rank at a smooth point

Restrict the numerator of a closed form to the formal branch at a smooth
point. Its ratio to the first partial derivative has zero derivative.
Thus if its constant term is zero, Bézout for jets forces the numerator
to vanish on the entire curve. The first coefficient therefore embeds
the kernel into the base field, even without algebraic closure. -/

@[expose] public section
namespace CCDN
noncomputable section
open Polynomial

variable {K : Type*} [Field K]

private lemma nested_pderiv (g : MvPolynomial (Fin 2) K) :
    bivariatePolynomialEquiv K (MvPolynomial.pderiv 0 g) = (bivariatePolynomialEquiv K g).derivative ∧
    bivariatePolynomialEquiv K (MvPolynomial.pderiv 1 g) =
      bivariateCoefficientDerivative K (bivariatePolynomialEquiv K g) := by
  have hC (p : K[X]) : bivariateCoefficientDerivative K (C p) = C p.derivative := by
    ext i; simp [coeff_C]; split <;> simp
  have hX : bivariateCoefficientDerivative K X = 0 := by ext i; simp [coeff_X]; split <;> simp
  induction g using MvPolynomial.induction_on with
  | C a => simp [bivariatePolynomialEquiv_C, hC]
  | add a b ha hb => simp [ha.1, ha.2, hb.1, hb.2]
  | mul_X a i ha =>
    fin_cases i <;> simp [ha.1, ha.2, bivariatePolynomialEquiv_X_zero, bivariatePolynomialEquiv_X_one,
      hX, hC, Derivation.leibniz, smul_eq_mul] <;> ring

/-- The derivative of `p/f'` vanishes along the branch. -/
private lemma residue_vanishes (ψ : K[X][X] →ₐ[K] PowerSeries K)
    (f p q : K[X][X]) (hf : ψ f = 0) (hu : IsUnit (ψ f.derivative))
    (ht : ∀ g, ψ f.derivative * PowerSeries.derivative (ψ g) =
      ψ f.derivative * ψ (bivariateCoefficientDerivative K g) -
        ψ (bivariateCoefficientDerivative K f) * ψ g.derivative)
    (h : closedFormOperator f (p,q) = 0) (hp : PowerSeries.constantCoeff (ψ p) = 0)
    {N : ℕ} (hc : CharZeroOrGT K N) : PowerSeries.X ^ (N+1) ∣ ψ p := by
  let D := bivariateCoefficientDerivative K
  change D p * f - p * D f - q.derivative * f + q * f.derivative = 0 at h
  have h1 := congrArg ψ h
  have h2 := congrArg ψ (congrArg Polynomial.derivative h)
  simp only [map_add, map_sub, map_mul, derivative_mul, hf, map_zero, mul_zero, zero_sub,
    sub_zero, D, derivative_bivariateCoefficientDerivative] at h1 h2
  obtain ⟨b, hb⟩ := (hu.dvd : ψ f.derivative ∣ ψ p)
  have hq : ψ q = ψ (D f) * b := by
    apply mul_left_cancel₀ hu.ne_zero
    linear_combination h1 + ψ (D f) * hb
  have hd : PowerSeries.derivative b = 0 := by
    have H := ht p
    rw [hb, Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_add] at H
    rw [hb, hq] at h2
    apply mul_left_cancel₀ (mul_ne_zero hu.ne_zero hu.ne_zero)
    rw [mul_zero]
    linear_combination H - b * ht f.derivative + h2
  rw [hb, map_mul] at hp
  rw [hb]
  apply dvd_mul_of_dvd_right
  apply PowerSeries.X_pow_dvd_iff.mpr
  rintro (_|i) hi
  · rw [PowerSeries.coeff_zero_eq_constantCoeff]
    exact (mul_eq_zero.mp hp).resolve_left (hu.map _).ne_zero
  have he := congrArg (PowerSeries.coeff i) hd
  rw [PowerSeries.coeff_derivative, map_zero] at he
  exact (mul_eq_zero.mp he).resolve_right (by simpa using hc (i+1) (by omega) (by omega))

theorem nonzero_minor_of_branch (d : ℕ) (f : MvPolynomial (Fin 2) K) (hf : Irreducible f)
    (hz : MvPolynomial.eval 0 f = 0)
    (hs : MvPolynomial.eval 0 (MvPolynomial.pderiv 0 f) ≠ 0)
    (hdeg : (bivariatePolynomialEquiv K f).natDegree = d)
    (htotal : f.totalDegree ≤ d) (hc : CharZeroOrGT K (2 * d^2)) :
    (closedFormCoefficientMatrix d (bivariatePolynomialEquiv K f)).HasNonzeroMinor (2*d^2 - 1) := by
  let e := bivariatePolynomialEquiv K
  obtain ⟨φ, h0, hparam, hφ⟩ := exists_faithful_formal_plane_branch f hf _ 0 hz hs
  let ψ := φ.comp e.symm.toAlgHom
  have he (g) : ψ (e g) = φ g := by simp [ψ]
  have hF := (hφ f).mpr dvd_rfl
  have hu : IsUnit (ψ (e f).derivative) := by
    rw [← (nested_pderiv f).1, he, PowerSeries.isUnit_iff_constantCoeff, h0]
    exact isUnit_iff_ne_zero.mpr hs
  have ht (g) : ψ (e f).derivative * PowerSeries.derivative (ψ g) =
      ψ (e f).derivative * ψ (bivariateCoefficientDerivative K g) -
        ψ (bivariateCoefficientDerivative K (e f)) * ψ g.derivative := by
    obtain ⟨r,rfl⟩ := e.surjective g
    rw [← (nested_pderiv f).1, ← (nested_pderiv f).2, ← (nested_pderiv r).1,
      ← (nested_pderiv r).2, he, he, he, he, he]
    simpa [planeTangent_apply,show (1:Fin 2).rev = 0 from rfl] using (formal_plane_tangent f φ hF 1 0 hparam r).symm

  have hgrid (v : BivariateGrid d → K)
      (h : PowerSeries.X ^ (2*d^2+1) ∣ ψ (bivariateGridPolynomial K d v)) :
      bivariateGridPolynomial K d v = 0 := by
    have hd : bivariateTotalDegree (bivariateGridPolynomial K d v) ≤ 2*d := by
      apply (bivariateTotalDegree_le_iff _ _).mpr
      intro i j hij
      by_contra! hh
      exact hij (bivariateGridPolynomial_coeff_zero _ _ _ _ (by omega))
    have hdvd : f ∣ e.symm (bivariateGridPolynomial K d v) := by
      by_contra hn
      have hl := formal_plane_vanishing_order_bound f hf φ hF 1 0 hparam _ hn h
      exact (Nat.not_succ_le_self _ (hl.trans ((Nat.mul_le_mul htotal hd).trans (by nlinarith))))
    by_contra hv
    have hh := degree_le_of_dvd (map_dvd e hdvd)
    rw [AlgEquiv.apply_symm_apply, degree_eq_natDegree
      ((map_ne_zero_iff e e.injective).mpr hf.ne_zero), hdeg] at hh
    exact (bivariateGridPolynomial_degree_lt v).not_ge (hh hv)
  let A := closedFormCoefficientMatrix d (e f)
  let U := A.mulVecLin.ker
  let l := ((PowerSeries.coeff 0).comp (ψ.toLinearMap.comp
    ((LinearMap.fst K _ _).comp (closedFormPair K d)))).domRestrict U
  have hi : Function.Injective l := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    let p := (closedFormPair K d v.val).1
    let q := (closedFormPair K d v.val).2
    have h : closedFormOperator (e f) (p,q) = 0 :=
      (closedFormCoefficientMatrix_kernel _ _ _).mp (LinearMap.mem_ker.mp v.property)
    have hz' : ψ (e f) = 0 := (he f).trans hF
    have hp : p = 0 := hgrid _ (residue_vanishes ψ _ _ _ hz' hu ht h (by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff]; exact hv) hc)
    have hq : q = 0 := by
      have H := congrArg ψ h
      rw [hp] at H
      change ψ (_ * e f - 0 * _ - _ * e f + q * (e f).derivative) = ψ 0 at H
      simp only [map_add, map_sub, map_mul, map_zero, zero_mul, hz', mul_zero, sub_zero, zero_add] at H
      apply hgrid
      change _ ∣ ψ q
      rw [(mul_eq_zero.mp H).resolve_right hu.ne_zero]
      exact dvd_zero _
    apply Subtype.ext
    apply closedFormPair_injective d
    exact (Prod.ext hp hq).trans (map_zero (closedFormPair K d)).symm
  have hk := LinearMap.finrank_le_finrank_of_injective hi
  have he' := A.mulVecLin.finrank_range_add_finrank_ker
  change A.rank + Module.finrank K U = _ at he'
  simp only [Module.finrank_self] at hk
  have hdim : Module.finrank K (ClosedFormColumns d → K) = 2*d^2 := by simp [ClosedFormColumns, BivariateGrid, pow_two, two_mul]
  rw [hdim] at he'
  exact Matrix.hasNonzeroMinor_of_le_rank A (by omega)

end
end CCDN
