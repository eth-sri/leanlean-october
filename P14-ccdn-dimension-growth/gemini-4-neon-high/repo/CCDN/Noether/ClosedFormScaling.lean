/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Algebra.CharZeroOrGT
public import CCDN.Noether.BivariateTotalDegree
import CCDN.Noether.ClosedFormGradient
import CCDN.Noether.ClosedFormReducibility

@[expose] public section
namespace CCDN
noncomputable section
open Polynomial Matrix Submodule

theorem closedForm_coefficient_rank_lower
    {F : Type*} [Field F] [IsAlgClosed F]
    (d : ℕ) (f : F[X][X]) (hf : Irreducible f) (hm : f.Monic) (hdeg : f.degree = d)
    (D : ℕ) (htotal : bivariateTotalDegree f ≤ D) (hchar : CharZeroOrGT F (2 * d * D)) :
    2 * d ^ 2 ≤ (closedFormCoefficientMatrix d f).rank + 1 := by
  let U := (closedFormCoefficientMatrix d f).mulVecLin.ker
  have hle : LinearMap.range ((closedFormPair F d).domRestrict U) ≤
      F ∙ (f.derivative, (bivariateCoefficientDerivative F) f) := by
    rintro u ⟨v, rfl⟩
    have hv := (closedFormCoefficientMatrix_kernel d f v.val).mp (LinearMap.mem_ker.mp v.property)
    let p := (closedFormPair F d v.val).1; let q := (closedFormPair F d v.val).2
    have hfd : f.natDegree = d := natDegree_eq_of_degree_eq_some hdeg
    have hd : 0 < d := hfd ▸ hm.natDegree_pos.mpr hf.ne_one
    have hdD : d ≤ D := hfd ▸ (bivariate_natDegree_le_totalDegree f).trans htotal
    have hlt (w : BivariateGrid d → F) : (bivariateGridPolynomial F d w).natDegree < d := by
      by_cases h : bivariateGridPolynomial F d w = 0
      · simpa only [h, natDegree_zero] using hd
      · exact (natDegree_lt_iff_degree_lt h).mpr (bivariateGridPolynomial_degree_lt w)
    have hinner (w : BivariateGrid d → F) (i : ℕ) : ((bivariateGridPolynomial F d w).coeff i).natDegree ≤ d :=
      natDegree_le_of_degree_le (le_of_lt (by
        rw [degree_lt_iff_coeff_zero]; exact fun j hj => bivariateGridPolynomial_coeff_zero d w i j (Or.inr hj)))
    obtain ⟨a, ha, hb⟩ := bivariate_closed_form_eq_gradient f p q hf hm (hfd ▸ hlt _) (hfd ▸ hlt _) D
      (fun i => (bivariate_coefficient_natDegree_le_totalDegree f i).trans htotal)
      (fun i => (hinner _ i).trans hdD) (hchar.mono (by rw [hfd]; nlinarith))
      (hchar.mono (by rw [hfd]; exact Nat.mul_le_mul_right D (by omega)))
      (by change (bivariateCoefficientDerivative F) p * f - p * (bivariateCoefficientDerivative F) f -
            q.derivative * f + q * f.derivative = 0 at hv; linear_combination hv)
    exact Submodule.mem_span_singleton.mpr ⟨a, Prod.ext
      (by change a • f.derivative = p; simpa only [Algebra.smul_def, Polynomial.algebraMap_apply,
        Algebra.algebraMap_self, RingHom.id_apply] using ha.symm)
      (by change a • (bivariateCoefficientDerivative F) f = q; simpa only [Algebra.smul_def,
        Polynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply] using hb.symm)⟩
  have hk : Module.finrank F U ≤ 1 := by
    have hinj : Function.Injective ((closedFormPair F d).domRestrict U) :=
      (closedFormPair_injective (R := F) d).comp Subtype.val_injective
    rw [← LinearMap.finrank_range_of_inj hinj]
    have h1 : Module.finrank F (F ∙ (f.derivative, (bivariateCoefficientDerivative F) f)) ≤ 1 := by
      simpa using finrank_span_le_card (R := F) ({(f.derivative, (bivariateCoefficientDerivative F) f)} : Set _)
    exact (Submodule.finrank_mono hle).trans h1
  have he := (closedFormCoefficientMatrix d f).mulVecLin.finrank_range_add_finrank_ker
  have hdim : Module.finrank F (ClosedFormColumns d → F) = 2 * d ^ 2 := by
    simp [ClosedFormColumns, BivariateGrid, pow_two, two_mul]
  rw [hdim] at he; change (closedFormCoefficientMatrix d f).rank + Module.finrank F U = _ at he; omega

lemma closedFormOperator_smul_equation {R : Type*} [CommRing R]
    (a : R) (f : R[X][X]) (u : R[X][X] × R[X][X]) :
    closedFormOperator (a • f) u = a • closedFormOperator f u := by
  change _ * (a • f) - _ * (bivariateCoefficientDerivative R) (a • f) -
    _ * (a • f) + _ * (a • f).derivative = a • (_ - _ - _ + _)
  rw [(bivariateCoefficientDerivative R).map_smul, derivative_smul]
  simp only [mul_smul_comm, smul_sub, smul_add]

lemma closedFormCoefficientMatrix_smul {R : Type*} [CommRing R]
    (a : R) (d : ℕ) (f : R[X][X]) :
    closedFormCoefficientMatrix d (a • f) = a • closedFormCoefficientMatrix d f := by
  classical
  ext i j
  change (bivariateCoefficients R (closedFormOperator (a • f) (closedFormPair R d (Pi.single j 1)))) i =
    a * (bivariateCoefficients R (closedFormOperator f (closedFormPair R d (Pi.single j 1)))) i
  rw [closedFormOperator_smul_equation, (bivariateCoefficients R).map_smul]; rfl

lemma bivariate_smul_eq_constant_mul {R : Type*} [CommRing R] (a : R) (f : R[X][X]) :
    a • f = C (C a) * f := by
  simp only [Algebra.smul_def, Polynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]

lemma bivariate_irreducible_smul_iff {F : Type*} [Field F]
    (a : F) (ha : a ≠ 0) (f : F[X][X]) : Irreducible (a • f) ↔ Irreducible f := by
  rw [bivariate_smul_eq_constant_mul]
  exact (associated_unit_mul_left f (C (C a)) (((isUnit_iff_ne_zero.mpr ha).map C).map C)).irreducible_iff

lemma bivariateTotalDegree_smul_le {R : Type*} [CommRing R] (a : R) (f : R[X][X]) :
    bivariateTotalDegree (a • f) ≤ bivariateTotalDegree f := by
  unfold bivariateTotalDegree; rw [map_smul]; exact MvPolynomial.totalDegree_smul_le _ _

lemma bivariate_monic_normalize {F : Type*} [Field F]
    (a : F) (ha : a ≠ 0) (f : F[X][X]) (hl : f.leadingCoeff = C a) :
    (a⁻¹ • f).Monic := by
  rw [bivariate_smul_eq_constant_mul]
  change (C (C a⁻¹) * f).leadingCoeff = 1
  rw [leadingCoeff_mul, leadingCoeff_C, hl, ← map_mul, inv_mul_cancel₀ ha, map_one]

theorem closedForm_rank_lower_of_constant_leading
    {F : Type*} [Field F] [CharZero F] [IsAlgClosed F]
    (d : ℕ) (a : F) (ha : a ≠ 0) (f : F[X][X])
    (hl : f.leadingCoeff = C a) (hf : Irreducible f) (hdeg : f.natDegree = d) :
    2 * d ^ 2 ≤ (closedFormCoefficientMatrix d f).rank + 1 := by
  have hm := bivariate_monic_normalize a ha f hl
  have hr := closedForm_coefficient_rank_lower d (a⁻¹ • f)
    ((bivariate_irreducible_smul_iff a⁻¹ (inv_ne_zero ha) f).mpr hf) hm
    (by rw [degree_eq_natDegree hm.ne_zero, natDegree_smul f (inv_ne_zero ha), hdeg]) _ le_rfl (.of_charZero _)
  rwa [closedFormCoefficientMatrix_smul, Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (inv_ne_zero ha))] at hr

theorem closedForm_rank_drop_of_constant_leading
    {F : Type*} [Field F] (d : ℕ) (hd : 0 < d) (hchar : CharZeroOrGT F d)
    (a : F) (ha : a ≠ 0) (f : F[X][X])
    (hl : f.leadingCoeff = C a) (hred : ¬Irreducible f)
    (hdeg : f.natDegree = d) (htotal : bivariateTotalDegree f ≤ d) :
    (closedFormCoefficientMatrix d f).rank + 2 ≤ 2 * d ^ 2 := by
  have hr := closedForm_rank_drop_of_not_irreducible d hd hchar (a⁻¹ • f)
    (bivariate_monic_normalize a ha f hl) (fun h => hred ((bivariate_irreducible_smul_iff a⁻¹ (inv_ne_zero ha) f).mp h))
    ((natDegree_smul f (inv_ne_zero ha)).trans hdeg) ((bivariateTotalDegree_smul_le _ _).trans htotal)
  rwa [closedFormCoefficientMatrix_smul, Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (inv_ne_zero ha))] at hr

end
end CCDN
