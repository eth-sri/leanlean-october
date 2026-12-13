module

public import MIPStarRE.LDT.Test.StrategyCore
public import QPBT.Combining.DirectLowDegree.Game

@[expose] public section

open scoped BigOperators MatrixOrder Matrix ComplexOrder

namespace MIPStarRE.QPBT

open MIPStarRE.LDT MIPStarRE.Quantum

noncomputable section

@[reducible] def DirectLdParams.toLDTParameters (D : DirectLdParams) : Parameters where
  m := D.m; q := D.q; d := D.d
  hm := lt_of_lt_of_le Nat.zero_lt_one D.hm
  hq := let ⟨_, _, hq⟩ := D.hq; hq ▸ Nat.pow_pos (by decide)
  hqPrimePower := let ⟨n, hn, hq⟩ := D.hq; ⟨2, n, Nat.prime_two, hn.pos, hq⟩

@[reducible] def DirectLdParams.toLDTFieldModel (D : DirectLdParams) :
    FieldModel D.toLDTParameters.q := D.model.toFieldModel

def directScalarEquiv (D : DirectLdParams) : DirectScalarQ D ≃ Fq D.toLDTParameters :=
  binaryRepresentation D.model

def directPointEquiv (D : DirectLdParams) : (Fin D.m → DirectScalarQ D) ≃ Point D.toLDTParameters where
  toFun u i := directScalarEquiv D (u (Fin.rev i))
  invFun u j := (directScalarEquiv D).symm (u (Fin.rev j))
  left_inv u := funext fun _ => by simp
  right_inv u := funext fun _ => by simp

@[simp] theorem directPointEquiv_apply (D : DirectLdParams) (u : Fin D.m → DirectScalarQ D) (i : Fin D.m) :
    directPointEquiv D u i = directScalarEquiv D (u (Fin.rev i)) := rfl

@[simp] theorem directPointEquiv_symm_apply (D : DirectLdParams) (u : Point D.toLDTParameters) (j : Fin D.m) :
    (directPointEquiv D).symm u j = (directScalarEquiv D).symm (u (Fin.rev j)) := rfl

def coefficientPolynomial {K : Type*} [Field K] (n : ℕ) (c : Fin (n + 1) → K) : Polynomial K :=
  ((Polynomial.degreeLTEquiv K (n + 1)).symm c).1

theorem coefficientPolynomial_degree_le {K : Type*} [Field K] (n : ℕ) (c : Fin (n + 1) → K) :
    (coefficientPolynomial n c).natDegree ≤ n := by
  let p := (Polynomial.degreeLTEquiv K (n + 1)).symm c
  have hdeg : p.1.degree ≤ n := Polynomial.mem_degreeLE.mp (by rw [← Polynomial.degreeLT_succ_eq_degreeLE]; exact p.2)
  by_cases h0 : p.1 = 0
  · simp [coefficientPolynomial, p, h0]
  · exact Polynomial.natDegree_le_iff_degree_le.mpr hdeg

theorem coefficientPolynomial_coeff {K : Type*} [Field K] (n : ℕ) (c : Fin (n + 1) → K) (i : Fin (n + 1)) :
    (coefficientPolynomial n c).coeff i = c i :=
  congrFun ((Polynomial.degreeLTEquiv K (n + 1)).apply_symm_apply c) i

private lemma coefficientPolynomial_eval {K : Type*} [Field K] (n : ℕ) (c : Fin (n + 1) → K) (t : K) :
    (coefficientPolynomial n c).eval t = evalCoefficient c t := by
  simpa [coefficientPolynomial, evalCoefficient] using
    Polynomial.eval_eq_sum_degreeLTEquiv ((Polynomial.degreeLTEquiv K (n + 1)).symm c).2 t

def directAxisAnswerEquiv (D : DirectLdParams) :
    letI := D.toLDTFieldModel
    DirectDegPoly D D.d ≃ AxisLinePolynomial D.toLDTParameters :=
  letI := D.toLDTFieldModel
  { toFun := fun c => ⟨coefficientPolynomial D.d c, coefficientPolynomial_degree_le D.d c⟩
    invFun := fun f i => f.poly.coeff i
    left_inv := fun c => funext (coefficientPolynomial_coeff D.d c)
    right_inv := fun f => AxisLinePolynomial.ext <|
      linePolynomial_coeff_fin_injective D.toLDTParameters
        (coefficientPolynomial_degree_le D.d _) f.degreeBounded (coefficientPolynomial_coeff D.d _) }

def directDiagonalAnswerEquiv (D : DirectLdParams) :
    letI := D.toLDTFieldModel
    DirectDegPoly D (D.m * D.d) ≃ DiagonalLinePolynomial D.toLDTParameters :=
  letI := D.toLDTFieldModel
  { toFun := fun c => ⟨coefficientPolynomial (D.m * D.d) c, coefficientPolynomial_degree_le (D.m * D.d) c⟩
    invFun := fun f i => f.poly.coeff i
    left_inv := fun c => funext (coefficientPolynomial_coeff (D.m * D.d) c)
    right_inv := fun f => DiagonalLinePolynomial.ext <|
      linePolynomial_coeff_fin_injective D.toLDTParameters
        (coefficientPolynomial_degree_le (D.m * D.d) _) f.degreeBounded (coefficientPolynomial_coeff (D.m * D.d) _) }

theorem directAxisAnswerEquiv_apply (D : DirectLdParams) (c : DirectDegPoly D D.d) (t : DirectScalarQ D) :
    letI := D.toLDTFieldModel
    directAxisAnswerEquiv D c (directScalarEquiv D t) = directScalarEquiv D (evalCoefficient c t) := by
  letI := D.toLDTFieldModel
  simp only [directAxisAnswerEquiv, Equiv.coe_fn_mk, AxisLinePolynomial.toFun, evalLinePolynomialModel]
  rw [show decodeScalar (directScalarEquiv D t) = t from (FieldModel.equiv (q := D.q)).symm_apply_apply t]
  exact congrArg (FieldModel.equiv (q := D.q)) (coefficientPolynomial_eval D.d c t)

theorem directDiagonalAnswerEquiv_apply (D : DirectLdParams)
    (c : DirectDegPoly D (D.m * D.d)) (t : DirectScalarQ D) :
    letI := D.toLDTFieldModel
    directDiagonalAnswerEquiv D c (directScalarEquiv D t) = directScalarEquiv D (evalCoefficient c t) := by
  letI := D.toLDTFieldModel
  simp only [directDiagonalAnswerEquiv, Equiv.coe_fn_mk, DiagonalLinePolynomial.toFun, evalLinePolynomialModel]
  rw [show decodeScalar (directScalarEquiv D t) = t from (FieldModel.equiv (q := D.q)).symm_apply_apply t]
  exact congrArg (FieldModel.equiv (q := D.q)) (coefficientPolynomial_eval (D.m * D.d) c t)

@[reducible] def LdParams.toDirectLdParams (L : LdParams) : DirectLdParams where
  q := L.q; m := L.m; d := L.d; k := L.k; hm := L.hm; hd := L.hd; hk := L.hk; hq := L.hq

def ldDirectAnswerEquiv (L : LdParams) : LdAnswer L ≃ DirectLdAnswer L.toDirectLdParams where
  toFun | .pointVals a => .pointVals a | .alinePolys a => .alinePolys a | .dlinePolys a => .dlinePolys a
  invFun | .pointVals a => .pointVals a | .alinePolys a => .alinePolys a | .dlinePolys a => .dlinePolys a
  left_inv a := by cases a <;> rfl
  right_inv a := by cases a <;> rfl

def parseLdQuestion (L : LdParams) : LdQuestion L → DirectLdQuestion L.toDirectLdParams
  | (.point, z) => (.point, ⟨z.point, L.toDirectLdParams.firstIndex, 0⟩)
  | (.aline, z) => (.aline, ⟨z.point, chiIndex L z.seed, 0⟩)
  | (.dline, z) => (.dline, ⟨z.point, chiIndex L z.seed, z.direction⟩)

def ldSpaceOfDirectResidue (L : LdParams) (sample : DirectLdSpace L.toDirectLdParams)
    (residue : Fin (L.q / L.m)) : LdSpace L
  | .inl (.inl i) => sample.point i
  | .inl (.inr _) => seedOfIndexResidue L sample.index residue
  | .inr i => sample.direction i

theorem parseLdQuestion_ldCL_ofDirectResidue (L : LdParams) (t : LdType)
    (sample : DirectLdSpace L.toDirectLdParams) (residue : Fin (L.q / L.m)) :
    parseLdQuestion L (t, ldCL L t (ldSpaceOfDirectResidue L sample residue)) =
      (t, directLdMap L.toDirectLdParams t sample) := by
  cases t with
  | point => rfl
  | aline =>
    ext <;> simp only [parseLdQuestion, ldCL, ldALineCL, directLdMap, ldSpaceOfDirectResidue,
      LdSpace.point, LdSpace.seed, chiIndex_seedOfIndexResidue]
    congr 1
  | dline =>
    ext <;> simp only [parseLdQuestion, ldCL, ldDLineCL, directLdMap, ldSpaceOfDirectResidue,
      LdSpace.point, LdSpace.seed, LdSpace.direction, chiIndex_seedOfIndexResidue, prefixProjection]
    rfl

theorem ldWinPredicate_parse (L : LdParams) (x y : LdQuestion L) (a b : LdAnswer L) :
    directLdWinPredicate L.toDirectLdParams (parseLdQuestion L x) (parseLdQuestion L y)
        (ldDirectAnswerEquiv L a) (ldDirectAnswerEquiv L b) = ldWinPredicate L x y a b := by
  rcases x with ⟨tx, x⟩; rcases y with ⟨ty, y⟩
  cases tx <;> cases ty <;> cases a <;> cases b <;> rfl

def ldQuestionSeedFiberEquiv (L : LdParams) :
    ((LdType × LdType) × LdSpace L) ≃
      (((LdType × LdType) × DirectLdSpace L.toDirectLdParams) × Fin (L.q / L.m)) :=
  let e : LdSpace L ≃ DirectLdSpace L.toDirectLdParams × Fin (L.q / L.m) :=
    { toFun := fun z => (⟨z.point, (seedFiberEquiv L z.seed).1, z.direction⟩, (seedFiberEquiv L z.seed).2)
      invFun := fun x => ldSpaceOfDirectResidue L x.1 x.2
      left_inv := fun z => funext fun
        | .inl (.inl _) => rfl
        | .inl (.inr ⟨⟩) => (seedFiberEquiv L).symm_apply_apply z.seed
        | .inr _ => rfl
      right_inv := fun ⟨⟨_, _, _⟩, _⟩ => Prod.ext
        (by dsimp only; congr 1; exact congrArg Prod.fst (seedFiberEquiv_seedOfIndexResidue L _ _))
        (by simp [ldSpaceOfDirectResidue, LdSpace.seed, seedOfIndexResidue]) }
  (Equiv.prodCongr (Equiv.refl _) e).trans (Equiv.prodAssoc _ _ _).symm

end

end MIPStarRE.QPBT
