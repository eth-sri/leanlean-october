/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Algebra.CharZeroOrGT
public import CCDN.Noether.BivariateClosedForms
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
import CCDN.Determinant.ResidueEliminantEvaluation
import CCDN.ForMathlib.Polynomial
import CCDN.Noether.DifferentialConstantRelation
import CCDN.Noether.DifferentialResidue
import Mathlib.RingTheory.Polynomial.IsIntegral

@[expose] public section
namespace CCDN
noncomputable section
open Polynomial Differential
open scoped Differential
attribute [local instance] rationalDifferential

set_option backward.isDefEq.respectTransparency false in
theorem bivariate_closed_form_eq_gradient
    {F : Type*} [Field F] [IsAlgClosed F]
    (f g h : F[X][X]) (hf : Irreducible f) (hm : f.Monic)
    (hgdeg : g.natDegree < f.natDegree) (hhdeg : h.natDegree < f.natDegree)
    (D : ℕ) (hfD : ∀ i, (f.coeff i).natDegree ≤ D)
    (hgD : ∀ i, (g.coeff i).natDegree ≤ D)
    (hmchar : CharZeroOrGT F f.natDegree)
    (hchar : CharZeroOrGT F ((f.natDegree + (f.natDegree - 1)) * D))
    (hclosed : (bivariateCoefficientDerivative F) g * f -
        g * (bivariateCoefficientDerivative F) f = h.derivative * f - h * f.derivative) :
    ∃ a : F, g = C (C a) * f.derivative ∧
      h = C (C a) * (bivariateCoefficientDerivative F) f := by
  let φ := algebraMap F[X] (RatFunc F)
  let fr := f.map φ
  have hinj : Function.Injective φ := RatFunc.algebraMap_injective F
  have hfr : Irreducible fr := hm.irreducible_iff_irreducible_map_fraction_map.mp hf
  have hfd : fr.natDegree = f.natDegree := natDegree_map_eq_of_injective hinj f
  have hsep : fr.Separable := (separable_iff_derivative_ne_zero hfr).mpr
    (derivative_ne_zero_of_natCast_natDegree_ne_zero
      ((hfd ▸ hmchar.map (algebraMap F (RatFunc F))).natCast_ne_zero hfr.natDegree_pos.ne' le_rfl))
  let : Fact (Irreducible fr) := ⟨hfr⟩
  let : Fact fr.Monic := ⟨hm.map φ⟩
  let : Algebra ℤ (RatFunc F) := Ring.toIntAlgebra _
  let droot : Differential (AdjoinRoot fr) :=
    ⟨Derivation.liftOfSurjective (f := (AdjoinRoot.mk fr).toIntAlgHom) AdjoinRoot.mk_surjective
      (d := implicitDeriv <| AdjoinRoot.modByMonicHom Fact.out <|
        -(aeval (AdjoinRoot.root fr) (Differential.mapCoeffs fr)) /
          (aeval (AdjoinRoot.root fr) fr.derivative)) (by
        rintro x hx
        simp_all only [RingHom.toIntAlgHom_apply, AdjoinRoot.mk_eq_zero]
        obtain ⟨q, rfl⟩ := hx
        simp only [Derivation.leibniz, smul_eq_mul]
        refine dvd_add (dvd_mul_right ..) (dvd_mul_of_dvd_right ?_ _)
        rw [← AdjoinRoot.mk_eq_zero]; unfold implicitDeriv
        simp only [AdjoinRoot.aeval_eq, Derivation.coe_add, Derivation.coe_smul, Pi.add_apply,
          Pi.smul_apply, Derivation.restrictScalars_apply, derivative'_apply, smul_eq_mul, map_add,
          map_mul, AdjoinRoot.mk_leftInverse Fact.out _]
        rw [div_mul_cancel₀, add_neg_cancel]
        have hc : aeval (AdjoinRoot.root fr) fr = 0 := by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
        simpa only [AdjoinRoot.aeval_eq] using hsep.aeval_derivative_ne_zero hc)⟩
  let : Differential (AdjoinRoot fr) := droot
  have : DifferentialAlgebra (RatFunc F) (AdjoinRoot fr) := ⟨fun a => by
    change (Derivation.liftOfSurjective _ _) ((AdjoinRoot.mk fr).toIntAlgHom (C a)) = _
    rw [Derivation.liftOfSurjective_apply, implicitDeriv_C]; rfl⟩
  let ψ := algebraMap (RatFunc F) (AdjoinRoot fr)
  let β : AdjoinRoot fr := AdjoinRoot.root fr
  have hβ : aeval β fr = 0 := by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  have hs : aeval β fr.derivative ≠ 0 := hsep.aeval_derivative_ne_zero hβ
  have hclR : Differential.mapCoeffs (g.map φ) * fr - g.map φ * Differential.mapCoeffs fr =
      (h.map φ).derivative * fr - h.map φ * fr.derivative := by
    dsimp only [fr]; rw [← bivariateCoefficientDerivative_map, ← bivariateCoefficientDerivative_map]
    simpa only [Polynomial.map_sub, Polynomial.map_mul, derivative_map] using congrArg (Polynomial.map φ) hclosed
  have hres : aeval β (g.map φ) / aeval β fr.derivative ∈ (algebraMap F (AdjoinRoot fr)).range := by
    let t : AdjoinRoot fr := ψ RatFunc.X
    have haeval (a : F[X]) : aeval t a = ψ (φ a) := by
      induction a using Polynomial.induction_on' with
      | add a b ha hb => simp only [map_add, ha, hb]
      | monomial n c =>
        simp only [aeval_monomial, RatFunc.algebraMap_monomial, map_mul, map_pow, t, φ, ψ,
          ← RatFunc.algebraMap_eq_C, ← IsScalarTower.algebraMap_apply]
    have hmaps (q : F[X][X]) : q.map (aeval t).toRingHom = (q.map φ).map ψ := by
      ext i; simp only [coeff_map]; exact haeval _
    have hbase (a : F) : (algebraMap F (AdjoinRoot fr) a)′ = 0 := by
      rw [IsScalarTower.algebraMap_apply F (RatFunc F) (AdjoinRoot fr), deriv_algebraMap]
      have ha : (algebraMap F (RatFunc F) a)′ = 0 := by
        change rationalDerivative (algebraMap F (RatFunc F) a) = 0
        rw [IsScalarTower.algebraMap_apply F F[X] (RatFunc F), rationalDerivative_polynomial]; simp
      rw [ha, map_zero]
    have ht : t′ = 1 := by
      rw [deriv_algebraMap]
      have hX : (RatFunc.X : RatFunc F)′ = 1 := by
        change rationalDerivative RatFunc.X = 1
        rw [← RatFunc.algebraMap_X, rationalDerivative_polynomial, derivative_X, map_one]
      rw [hX, map_one]
    have hclosedL : Differential.mapCoeffs ((g.map φ).map ψ) * (fr.map ψ) -
        (g.map φ).map ψ * Differential.mapCoeffs (fr.map ψ) =
        ((h.map φ).map ψ).derivative * (fr.map ψ) - (h.map φ).map ψ * (fr.map ψ).derivative := by
      dsimp only [ψ]; simp only [differential_mapCoeffs_map, derivative_map]
      simpa only [Polynomial.map_sub, Polynomial.map_mul, derivative_map] using congrArg (Polynomial.map ψ) hclR
    have hrootL : (fr.map ψ).eval β = 0 := by simpa only [eval_map, aeval_def] using hβ
    have hsL : (fr.map ψ).derivative.eval β ≠ 0 := by simpa only [derivative_map, eval_map, aeval_def] using hs
    have hder := closed_form_residue_deriv_eq_zero (fr.map ψ) ((g.map φ).map ψ) ((h.map φ).map ψ) β
      (by simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id] using hrootL)
      (by simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id] using hsL) hclosedL
    have hh : (g.map (aeval t).toRingHom).eval β / (f.map (aeval t).toRingHom).derivative.eval β ∈
        (algebraMap F (AdjoinRoot fr)).range := by
      by_cases hg : g = 0
      · simp only [hg, Polynomial.map_zero, eval_zero, zero_div]; exact ⟨0, map_zero _⟩
      · exact differential_constant_mem_base_of_relation hbase t _ ht
          (by simpa only [hmaps, aeval_def, Algebra.algebraMap_self, eval₂_id] using hder)
          (residueEliminant f g) (residueEliminant_ne_zero f g hfr hg hgdeg)
          ((hchar.map (algebraMap F (AdjoinRoot fr))).mono (residueEliminant_natDegree_le f g D hfD hgD))
          (residueEliminant_eval_ratio_eq_zero t β f g hgdeg
            (by simpa only [hmaps] using hrootL) (by simpa only [hmaps] using hsL))
    simpa only [hmaps, ψ, fr, derivative_map, eval_map, aeval_def] using hh
  have hdeg_lt (q : F[X][X]) (hq : q.natDegree < f.natDegree) : (q.map φ).degree < fr.degree := by
    rw [degree_eq_natDegree hfr.ne_zero]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast (natDegree_map_eq_of_injective hinj q).trans_lt (hfd ▸ hq))
  obtain ⟨a, ha, hb⟩ := closed_form_eq_constant_gradient_of_residue_mem_base fr (g.map φ) (h.map φ) hfr
    (hm.map φ) β hβ hs (hdeg_lt g hgdeg) (hdeg_lt h hhdeg) hclR hres
  exact ⟨a,
    Polynomial.map_injective φ hinj (by simpa only [φ, fr, Polynomial.map_mul, Polynomial.map_C,
      RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C, derivative_map] using ha),
    Polynomial.map_injective φ hinj (by simpa only [φ, fr, Polynomial.map_mul, Polynomial.map_C,
      RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C, bivariateCoefficientDerivative_map] using hb)⟩

end
end CCDN
