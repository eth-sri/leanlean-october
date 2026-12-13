/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Noether.BivariateTotalDegree
import CCDN.Determinant.PlaneMultiplicity
import CCDN.Noether.ClosedFormScaling
import CCDN.Noether.ShearNormalization

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

abbrev PlaneParameters (σ : Type*) := σ × Fin 3

def universalPlaneMap (K σ : Type*) [CommRing K] :
    MvPolynomial σ K →ₐ[K] MvPolynomial (Fin 2) (MvPolynomial (PlaneParameters σ) K) :=
  aeval (fun i => C (X (i, 0)) + C (X (i, 1)) * X 0 + C (X (i, 2)) * X 1)

def universalPlanePolynomial {K σ : Type*} [CommRing K] (f : MvPolynomial σ K) :
    Polynomial (Polynomial (MvPolynomial (PlaneParameters σ) K)) :=
  bivariatePolynomialEquiv _ (universalPlaneMap K σ f)

def planeParameterEval {K A σ : Type*} [CommRing K] [CommRing A]
    (φ : K →+* A) (a b c : σ → A) : MvPolynomial (PlaneParameters σ) K →+* A :=
  eval₂Hom φ (fun i => ![a i.1, b i.1, c i.1] i.2)

theorem universalPlaneMap_specialize {K A σ : Type*} [CommRing K] [CommRing A]
    (φ : K →+* A) (a b c : σ → A) (f : MvPolynomial σ K) :
    MvPolynomial.map (planeParameterEval φ a b c) (universalPlaneMap K σ f) =
      eval₂Hom (C.comp φ) (fun i => C (a i) + C (b i) * X 0 + C (c i) * X 1) f :=
  RingHom.congr_fun (show (MvPolynomial.map (planeParameterEval φ a b c)).comp (universalPlaneMap K σ).toRingHom =
      eval₂Hom (C.comp φ) (fun i => C (a i) + C (b i) * X 0 + C (c i) * X 1) from
    MvPolynomial.ringHom_ext
      (fun _ => by simp [universalPlaneMap, planeParameterEval])
      (fun _ => by simp [universalPlaneMap, planeParameterEval])) f

lemma universalPlanePolynomial_specialize {K A σ : Type*} [CommRing K] [CommRing A]
    (φ : K →+* A) (a b c : σ → A) (f : MvPolynomial σ K) :
    bivariateMap (planeParameterEval φ a b c) (universalPlanePolynomial f) =
      bivariatePolynomialEquiv A
        (eval₂Hom (C.comp φ) (fun i => C (a i) + C (b i) * X 0 + C (c i) * X 1) f) := by
  rw [universalPlanePolynomial, bivariatePolynomialEquiv_map, universalPlaneMap_specialize]

lemma closedForm_minor_smul {R : Type*} [CommRing R]
    (u : R) (d r : ℕ) (f : Polynomial (Polynomial R))
    (a : Fin r → ℕ × ℕ) (c : Fin r → ClosedFormColumns d) :
    ((closedFormCoefficientMatrix d (u • f)).submatrix a c).det =
      u ^ r * ((closedFormCoefficientMatrix d f).submatrix a c).det := by
  rw [closedFormCoefficientMatrix_smul]
  change (u • (closedFormCoefficientMatrix d f).submatrix a c).det = _
  rw [Matrix.det_smul, Fintype.card_fin]

theorem universalPlanePolynomial_coefficient_degree {K σ : Type*} [CommRing K]
    (f : MvPolynomial σ K) (i j : ℕ) :
    (((universalPlanePolynomial f).coeff i).coeff j).totalDegree ≤ f.totalDegree := by
  classical
  rw [universalPlanePolynomial, bivariatePolynomialEquiv_coeff]
  have hcc (g : MvPolynomial (Fin 2) (MvPolynomial (PlaneParameters σ) K)) (m : Fin 2 →₀ ℕ) (n : PlaneParameters σ →₀ ℕ) :
      ((commAlgEquiv K (Fin 2) (PlaneParameters σ) g).coeff n).coeff m = (g.coeff m).coeff n := by
    induction g using MvPolynomial.induction_on' with
    | add p q hp hq => simp [hp, hq]
    | monomial a b =>
      induction b using MvPolynomial.induction_on' with
      | add b c hb hc => simp [hb, hc]
      | monomial b c =>
        simp [commAlgEquiv, monomial, AddMonoidAlgebra.commAlgEquiv_single_single, Finsupp.single_apply, eq_comm]
        split_ifs <;> simp_all [AddMonoidAlgebra.coeff_single]
  have hle : ((universalPlaneMap K σ f).coeff (Finsupp.cons i (Finsupp.single 0 j))).totalDegree ≤
      (commAlgEquiv K (Fin 2) (PlaneParameters σ) (universalPlaneMap K σ f)).totalDegree :=
    Finset.sup_le fun n hn => le_totalDegree (mem_support_iff.mpr fun he =>
      mem_support_iff.mp hn (by rw [← hcc, he]; rfl))
  refine hle.trans ?_
  have hcomm : commAlgEquiv K (Fin 2) (PlaneParameters σ) (universalPlaneMap K σ f) =
      eval₂Hom (C.comp (C : K →+* MvPolynomial (Fin 2) K))
        (fun i => X (i, 0) + X (i, 1) * C (X 0) + X (i, 2) * C (X 1)) f :=
    RingHom.congr_fun (show (commAlgEquiv K (Fin 2) (PlaneParameters σ)).toRingHom.comp (universalPlaneMap K σ).toRingHom =
        eval₂Hom (C.comp (C : K →+* MvPolynomial (Fin 2) K))
          (fun i => X (i, 0) + X (i, 1) * C (X 0) + X (i, 2) * C (X 1)) from
      MvPolynomial.ringHom_ext (fun _ => by simp [universalPlaneMap]) (fun _ => by simp [universalPlaneMap])) f
  rw [hcomm]
  refine linear_eval₂_totalDegree_le _ _ (fun i => ?_) f
  have hx (k : PlaneParameters σ) : (X k : MvPolynomial (PlaneParameters σ) (MvPolynomial (Fin 2) K)).totalDegree ≤ 1 := by
    simpa [X] using totalDegree_monomial_le (Finsupp.single k 1) (1 : MvPolynomial (Fin 2) K)
  exact (totalDegree_add _ _).trans (max_le
    ((totalDegree_add _ _).trans (max_le (hx _) ((totalDegree_mul _ _).trans (by simpa using hx (i, 1)))))
    ((totalDegree_mul _ _).trans (by simpa using hx (i, 2))))

end
end CCDN
