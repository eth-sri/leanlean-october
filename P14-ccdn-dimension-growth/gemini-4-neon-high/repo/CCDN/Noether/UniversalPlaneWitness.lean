/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Algebra.AffineLineLeading
public import CCDN.Algebra.CharZeroOrGT
public import CCDN.Noether.UniversalPlane
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import CCDN.Determinant.ClosedFormIntegerMinor
import CCDN.Determinant.UniversalPlaneMinor
import CCDN.ForMathlib.MvPolynomial
import CCDN.Noether.ClosedFormParameterDegree
import CCDN.Noether.ShearNormalization

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

lemma universalPlanePolynomial_map {K L σ : Type*} [CommRing K] [CommRing L]
    (φ : K →+* L) (f : MvPolynomial σ K) :
    universalPlanePolynomial (MvPolynomial.map φ f) =
      bivariateMap (MvPolynomial.map φ) (universalPlanePolynomial f) := by
  have hm : universalPlaneMap L σ (MvPolynomial.map φ f) =
      MvPolynomial.map (MvPolynomial.map φ) (universalPlaneMap K σ f) :=
    RingHom.congr_fun (show (universalPlaneMap L σ).toRingHom.comp (MvPolynomial.map φ) =
        (MvPolynomial.map (MvPolynomial.map φ)).comp (universalPlaneMap K σ).toRingHom from
      MvPolynomial.ringHom_ext (fun _ => by simp [universalPlaneMap])
        (fun _ => by simp [universalPlaneMap])) f
  rw [universalPlanePolynomial, hm, universalPlanePolynomial, bivariatePolynomialEquiv_map]

theorem exists_universalPlane_minor_degree
    {K σ : Type*} [Field K] [Fintype σ] (f : MvPolynomial (Option σ) K)
    (hf : Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) f))
    (hpos : 0 < f.totalDegree) (hchar : CharZeroOrGT K (2 * f.totalDegree ^ 2)) :
    ∃ (rows : Fin (2 * f.totalDegree ^ 2 - 1) → ℕ × ℕ)
      (cols : Fin (2 * f.totalDegree ^ 2 - 1) → ClosedFormColumns f.totalDegree),
      ((closedFormCoefficientMatrix f.totalDegree (universalPlanePolynomial f)).submatrix rows cols).det ≠ 0 ∧
      (((closedFormCoefficientMatrix f.totalDegree (universalPlanePolynomial f)).submatrix rows cols).det).totalDegree ≤
        (2 * f.totalDegree ^ 2 - 1) * f.totalDegree := by
  let φ := algebraMap K (AlgebraicClosure K)
  have ht : (MvPolynomial.map φ f).totalDegree = f.totalDegree := totalDegree_map_of_injective φ.injective _
  have hex := exists_universalPlane_minor (MvPolynomial.map φ f) hf (ht ▸ hpos) (ht ▸ hchar.map φ)
  rw [ht] at hex; obtain ⟨rows, cols, hdet⟩ := hex
  exact ⟨rows, cols, fun he => hdet (by rw [universalPlanePolynomial_map, ← closedForm_minor_map, he, map_zero]),
    closedForm_minor_parameterDegree _ _ _ _ (universalPlanePolynomial_coefficient_degree f) rows cols⟩

def universalPlaneLeading {K σ : Type*} [CommRing K] (f : MvPolynomial σ K) :
    MvPolynomial (PlaneParameters σ) K :=
  ((universalPlanePolynomial f).coeff f.totalDegree).coeff 0

theorem universalPlaneLeading_ne_zero_of_irreducible
    {K σ : Type*} [Field K] [IsAlgClosed K] [Fintype σ]
    (f : MvPolynomial (Option σ) K) (hf : Irreducible f) (hpos : 0 < f.totalDegree)
    (hchar : CharZeroOrGT K f.totalDegree) : universalPlaneLeading f ≠ 0 := by
  obtain ⟨a, b, _, hdir, _⟩ := exists_monic_smooth_hypersurface_coordinates f hf hpos hchar
  intro hz; apply hdir
  have haxis : Polynomial.map (Polynomial.evalRingHom 0)
      (bivariateMap (planeParameterEval (RingHom.id K) a b 0) (universalPlanePolynomial f)) =
      affineLinePolynomial a b f := by
    rw [universalPlanePolynomial_specialize]
    exact RingHom.congr_fun (show (Polynomial.mapRingHom (Polynomial.evalRingHom (0 : K))).comp
        ((bivariatePolynomialEquiv K).toRingHom.comp (eval₂Hom (C.comp (RingHom.id K))
          (fun i => C (a i) + C (b i) * X 0 + C ((0 : Option σ → K) i) * X 1))) = affineLinePolynomial a b from
      MvPolynomial.ringHom_ext
        (fun _ => by simp [affineLinePolynomial, bivariatePolynomialEquiv_C])
        (fun _ => by simp [affineLinePolynomial, bivariatePolynomialEquiv_C,
          bivariatePolynomialEquiv_X_zero])) f
  have h := congrArg (fun q : Polynomial K => q.coeff f.totalDegree) haxis
  rw [Polynomial.coeff_map, affineLinePolynomial_top_coefficient a b f _ le_rfl] at h
  change Polynomial.eval 0 ((bivariateMap (planeParameterEval (RingHom.id K) a b 0)
    (universalPlanePolynomial f)).coeff f.totalDegree) = _ at h
  rw [← Polynomial.coeff_zero_eq_eval_zero, bivariateMap_coeff] at h
  exact h.symm.trans (by rw [show ((universalPlanePolynomial f).coeff f.totalDegree).coeff 0 =
    universalPlaneLeading f from rfl, hz, map_zero])

theorem universalPlaneLeading_ne_zero
    {K σ : Type*} [Field K] [Fintype σ] (f : MvPolynomial (Option σ) K)
    (hf : Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) f))
    (hpos : 0 < f.totalDegree) (hchar : CharZeroOrGT K f.totalDegree) :
    universalPlaneLeading f ≠ 0 := by
  let φ := algebraMap K (AlgebraicClosure K)
  have ht : (MvPolynomial.map φ f).totalDegree = f.totalDegree := totalDegree_map_of_injective φ.injective _
  have hn := universalPlaneLeading_ne_zero_of_irreducible (MvPolynomial.map φ f) hf (ht ▸ hpos) (ht ▸ hchar.map φ)
  simp only [universalPlaneLeading, ht, universalPlanePolynomial_map, bivariateMap_coeff] at hn
  exact fun hz => hn (by rw [show ((universalPlanePolynomial f).coeff f.totalDegree).coeff 0 =
    universalPlaneLeading f from rfl, hz, map_zero])

end
end CCDN
