module

public import QPBT.Combining.Defs
public import QPBT.Combining.DirectLowDegree.Transport.Combining.Parameters
public import QPBT.Combining.DirectLowDegree.Transport.Questions
public import QPBT.Games.Sandwich.Support

@[expose] public section

open scoped BigOperators MatrixOrder Matrix ComplexOrder

namespace MIPStarRE.QPBT

open MIPStarRE.LDT MIPStarRE.LDT.Preliminaries MIPStarRE.Quantum

noncomputable section

def coefficientsOfPolynomial {K : Type*} [Semiring K] (n : ℕ) (p : Polynomial K) : Fin (n + 1) → K :=
  fun i => p.coeff i.val

theorem evalCoefficient_coefficientsOfPolynomial {K : Type*} [Semiring K] {n : ℕ}
    {p : Polynomial K} (hp : p.natDegree ≤ n) (t : K) :
    evalCoefficient (coefficientsOfPolynomial n p) t = p.eval t := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp) t,
    ← Fin.sum_univ_eq_sum_range (fun i => p.coeff i * t ^ i) (n + 1)]; rfl

def shiftedLinePolynomial {K : Type*} [CommSemiring K] {n : ℕ}
    (f : Fin (n + 1) → K) (s : K) : Polynomial K :=
  (linePolynomialOfCoefficients f).comp (Polynomial.X + Polynomial.C s)

private lemma shiftedLinePolynomial_natDegree_le {K : Type*} [CommSemiring K] {n : ℕ}
    (f : Fin (n + 1) → K) (s : K) : (shiftedLinePolynomial f s).natDegree ≤ n :=
  Polynomial.natDegree_comp_le.trans <| by
    have h : (Polynomial.X + Polynomial.C s : Polynomial K).natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le _ _).trans (by simp [Polynomial.natDegree_X_le])
    simpa using Nat.mul_le_mul (linePolynomialOfCoefficients_natDegree_le f) h

def combinedAxisPolynomial {K : Type*} [CommSemiring K] {k n : ℕ}
    (α : Fin k → K) (s : K) (f : Fin k → Fin (n + 1) → K) : Polynomial K :=
  ∑ r : Fin k, Polynomial.C (α r) * shiftedLinePolynomial (f r) s

theorem combinedAxisPolynomial_natDegree_le {K : Type*} [CommSemiring K] {k n : ℕ}
    (α : Fin k → K) (s : K) (f : Fin k → Fin (n + 1) → K) :
    (combinedAxisPolynomial α s f).natDegree ≤ n :=
  Polynomial.natDegree_sum_le_of_forall_le _ _ fun r _ =>
    (Polynomial.natDegree_C_mul_le _ _).trans (shiftedLinePolynomial_natDegree_le (f r) s)

theorem combinedAxisPolynomial_eval {K : Type*} [CommSemiring K] {k n : ℕ}
    (α : Fin k → K) (s : K) (f : Fin k → Fin (n + 1) → K) (t : K) :
    (combinedAxisPolynomial α s f).eval t = ∑ r : Fin k, α r * evalCoefficient (f r) (t + s) := by
  rw [combinedAxisPolynomial, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp [shiftedLinePolynomial, Polynomial.eval_comp, linePolynomialOfCoefficients_eval]

def combinedDiagonalPolynomial {K : Type*} [CommSemiring K] {k n : ℕ}
    (α w : Fin k → K) (s : K) (f : Fin k → Fin (n + 1) → K) : Polynomial K :=
  ∑ r : Fin k, (Polynomial.C (α r) + Polynomial.C (w r) * Polynomial.X) * shiftedLinePolynomial (f r) s

theorem combinedDiagonalPolynomial_natDegree_le {K : Type*} [CommSemiring K]
    {k n : ℕ} (α w : Fin k → K) (s : K) (f : Fin k → Fin (n + 1) → K) :
    (combinedDiagonalPolynomial α w s f).natDegree ≤ n + 1 :=
  Polynomial.natDegree_sum_le_of_forall_le _ _ fun r _ => Polynomial.natDegree_mul_le.trans <| by
    have h1 : (Polynomial.C (α r) + Polynomial.C (w r) * Polynomial.X : Polynomial K).natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))
    have h2 := shiftedLinePolynomial_natDegree_le (f r) s
    omega

theorem combinedDiagonalPolynomial_eval {K : Type*} [CommSemiring K] {k n : ℕ}
    (α w : Fin k → K) (s : K) (f : Fin k → Fin (n + 1) → K) (t : K) :
    (combinedDiagonalPolynomial α w s f).eval t =
      ∑ r : Fin k, (α r + t * w r) * evalCoefficient (f r) (t + s) := by
  rw [combinedDiagonalPolynomial, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
    shiftedLinePolynomial, Polynomial.eval_comp]
  rw [show t + s = Polynomial.eval t (Polynomial.X + Polynomial.C s) by simp,
    ← linePolynomialOfCoefficients_eval]; ring

def fiberLinePolynomial {K : Type*} [CommSemiring K] {k : ℕ} (α w b : Fin k → K) : Polynomial K :=
  Polynomial.C (∑ r : Fin k, α r * b r) + Polynomial.C (∑ r : Fin k, w r * b r) * Polynomial.X

theorem fiberLinePolynomial_natDegree_le {K : Type*} [CommSemiring K] {k : ℕ}
    (α w b : Fin k → K) : (fiberLinePolynomial α w b).natDegree ≤ 1 :=
  (Polynomial.natDegree_add_le _ _).trans
    (max_le (by rw [Polynomial.natDegree_C]; exact Nat.zero_le 1)
      ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))

theorem fiberLinePolynomial_eval {K : Type*} [CommSemiring K] {k : ℕ}
    (α w b : Fin k → K) (t : K) :
    (fiberLinePolynomial α w b).eval t = ∑ r : Fin k, (α r + t * w r) * b r := by
  simp only [fiberLinePolynomial, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

def directCombinedPointPart (D : DirectLdParams)
    (z : Fin D.combined.m → DirectScalarQ D) : Fin D.m → DirectScalarQ D :=
  combinedPointPart (m := D.m) (k := D.k) z

def directCombinedCoefficientPart (D : DirectLdParams)
    (z : Fin D.combined.m → DirectScalarQ D) : Fin D.k → DirectScalarQ D :=
  combinedCoefficientPart (m := D.m) (k := D.k) z

@[simp] theorem directCombinedPointPart_combinedPoint (D : DirectLdParams)
    (u : Fin D.m → DirectScalarQ D) (α : Fin D.k → DirectScalarQ D) :
    directCombinedPointPart D (combinedPoint u α) = u :=
  combinedPointPart_combinedPoint u α

@[simp] theorem directCombinedCoefficientPart_combinedPoint (D : DirectLdParams)
    (u : Fin D.m → DirectScalarQ D) (α : Fin D.k → DirectScalarQ D) :
    directCombinedCoefficientPart D (combinedPoint u α) = α :=
  combinedCoefficientPart_combinedPoint u α

def directCombinedIndexSplit (D : DirectLdParams) (i : Fin D.combined.m) : Fin D.m ⊕ Fin D.k :=
  finSumFinEquiv.symm i

@[simp] theorem directCombinedIndexSplit_combinedPointVar (D : DirectLdParams) (j : Fin D.m) :
    directCombinedIndexSplit D (combinedPointVar D.m D.k j) = Sum.inl j := by
  simp [directCombinedIndexSplit, combinedPointVar]

@[simp] theorem directCombinedIndexSplit_combinedCoefficientVar (D : DirectLdParams) (r : Fin D.k) :
    directCombinedIndexSplit D (combinedCoefficientVar D.m D.k r) = Sum.inr r := by
  simp [directCombinedIndexSplit, combinedCoefficientVar]

def directCombinedQuestionDirection (D : DirectLdParams)
    (q : DirectLdQuestion D.combined) : Fin D.combined.m → DirectScalarQ D :=
  match q.1 with | .point => 0 | .aline => coordinateDirection q.2.index | .dline => q.2.direction

def directCombinedMeasuredDirection (D : DirectLdParams)
    (q : DirectLdQuestion D.combined) : Fin D.m → DirectScalarQ D :=
  match q.1, directCombinedIndexSplit D q.2.index with
  | .aline, .inl j => coordinateDirection j
  | .dline, .inl j => directPrefixProjection j (directCombinedPointPart D q.2.direction)
  | _, _ => 0

def directCombinedRebaseParameter (D : DirectLdParams)
    (q : DirectLdQuestion D.combined) : DirectScalarQ D :=
  directLineRepParameter (directCombinedMeasuredDirection D q) (directCombinedPointPart D q.2.point)

def directCombinedMeasuredQuestion (D : DirectLdParams)
    (q : DirectLdQuestion D.combined) : DirectLdQuestion D :=
  match q.1, directCombinedIndexSplit D q.2.index with
  | .aline, .inl j => (.aline, directLdMap D .aline ⟨directCombinedPointPart D q.2.point, j, 0⟩)
  | .dline, .inl j => (.dline, directLdMap D .dline
      ⟨directCombinedPointPart D q.2.point, j, directCombinedPointPart D q.2.direction⟩)
  | _, _ => directLdPointQuestionOf D (directCombinedPointPart D q.2.point)

def directCombinedAnswerMap (D : DirectLdParams)
    (q : DirectLdQuestion D.combined) (a : DirectLdAnswer D) : DirectLdAnswer D.combined :=
  let α := directCombinedCoefficientPart D q.2.point
  let w := directCombinedCoefficientPart D (directCombinedQuestionDirection D q)
  let s := directCombinedRebaseParameter D q
  match q.1, directCombinedIndexSplit D q.2.index with
  | .point, _ => .pointVals fun _ => match a with | .pointVals b => ∑ r, α r * b r | _ => 0
  | .aline, .inl _ => .alinePolys fun _ => match a with
      | .alinePolys f => coefficientsOfPolynomial D.combined.d (combinedAxisPolynomial α s f) | _ => 0
  | .aline, .inr _ => .alinePolys fun _ => match a with
      | .pointVals b => coefficientsOfPolynomial D.combined.d (fiberLinePolynomial α w b) | _ => 0
  | .dline, .inl _ => .dlinePolys fun _ => match a with
      | .dlinePolys f => coefficientsOfPolynomial (D.combined.m * D.combined.d)
          (combinedDiagonalPolynomial α w s f) | _ => 0
  | .dline, .inr _ => .dlinePolys fun _ => match a with
      | .pointVals b => coefficientsOfPolynomial (D.combined.m * D.combined.d)
          (fiberLinePolynomial α w b) | _ => 0

def directCombinedStrategy (D : DirectLdParams) (S : Strategy (directLdGame D)) :
    Strategy (directLdGame D.combined) where
  ιA := S.ιA; ιB := S.ιB; ψ := S.ψ; ψ_norm := S.ψ_norm
  A q := (S.A (directCombinedMeasuredQuestion D q)).postprocess (directCombinedAnswerMap D q)
  B q := (S.B (directCombinedMeasuredQuestion D q)).postprocess (directCombinedAnswerMap D q)

theorem directCombinedStrategy_isProjective (D : DirectLdParams)
    (S : Strategy (directLdGame D)) (hS : S.IsProjective) :
    (directCombinedStrategy D S).IsProjective :=
  ⟨fun _ => SandwichProduct.postprocess_isProjective _ (hS.1 _) _,
   fun _ => SandwichProduct.postprocess_isProjective _ (hS.2 _) _⟩

@[simp] theorem directCombinedPointPart_coordinateDirection_pointVar
    (D : DirectLdParams) (j : Fin D.m) :
    directCombinedPointPart D (coordinateDirection (combinedPointVar D.m D.k j)) =
      coordinateDirection j := by
  funext j'
  by_cases h : j' = j
  · subst h; simp [directCombinedPointPart, combinedPointPart, coordinateDirection]
  · simp [directCombinedPointPart, combinedPointPart, coordinateDirection,
      Pi.single_eq_of_ne h, Pi.single_eq_of_ne fun hc => h (combinedPointVar_injective D.m D.k hc)]

@[simp] theorem directCombinedPointPart_coordinateDirection_coefficientVar
    (D : DirectLdParams) (r : Fin D.k) :
    directCombinedPointPart D (coordinateDirection (combinedCoefficientVar D.m D.k r)) = 0 :=
  funext fun j => by
    change (coordinateDirection (combinedCoefficientVar D.m D.k r) :
      Fin (D.m + D.k) → DirectScalarQ D) (combinedPointVar D.m D.k j) = 0
    rw [coordinateDirection,
      Pi.single_eq_of_ne (combinedCoefficientVar_ne_combinedPointVar D.m D.k r j).symm]

@[simp] theorem directCombinedPointPart_directPrefixProjection_pointVar
    (D : DirectLdParams) (j : Fin D.m) (w : Fin D.combined.m → DirectScalarQ D) :
    directCombinedPointPart D (directPrefixProjection (combinedPointVar D.m D.k j) w) =
      directPrefixProjection j (directCombinedPointPart D w) :=
  funext fun j' => by
    simp only [directCombinedPointPart, combinedPointPart, directPrefixProjection, combinedPointVar,
      finSumFinEquiv_apply_left, Fin.val_castAdd]; rfl

@[simp] theorem directCombinedPointPart_directPrefixProjection_coefficientVar
    (D : DirectLdParams) (r : Fin D.k) (w : Fin D.combined.m → DirectScalarQ D) :
    directCombinedPointPart D (directPrefixProjection (combinedCoefficientVar D.m D.k r) w) = 0 :=
  funext fun j' => by
    simp only [directCombinedPointPart, combinedPointPart, directPrefixProjection, combinedPointVar,
      combinedCoefficientVar, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      Fin.val_castAdd, Fin.val_natAdd, Pi.zero_apply]
    exact if_pos (by omega)

theorem directCombinedPointPart_lineRepMap_of_pointPart_eq_zero
    (D : DirectLdParams) (V z : Fin D.combined.m → DirectScalarQ D)
    (hV : directCombinedPointPart D V = 0) :
    directCombinedPointPart D (lineRepMap V z) = directCombinedPointPart D z := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (sub_lineRepMap_mem_span V z)
  have hz : lineRepMap V z = z - c • V := by rw [hc]; abel
  rw [hz]; change directCombinedPointPart D z - c • directCombinedPointPart D V = _
  rw [hV, smul_zero, sub_zero]

theorem lineRepMap_directCombinedPointPart_lineRepMap (D : DirectLdParams)
    (V z : Fin D.combined.m → DirectScalarQ D) :
    lineRepMap (directCombinedPointPart D V) (directCombinedPointPart D (lineRepMap V z)) =
      lineRepMap (directCombinedPointPart D V) (directCombinedPointPart D z) := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (sub_lineRepMap_mem_span V z)
  have hz : lineRepMap V z = z - c • V := by rw [hc]; abel
  rw [hz]; change lineRepMap _ (directCombinedPointPart D z - c • directCombinedPointPart D V) = _
  rw [sub_eq_add_neg, ← neg_smul]; exact lineRepMap_add_smul _ _ (-c)

def directCombinedSampleProjection (D : DirectLdParams) (j : Fin D.m)
    (sample : DirectLdSpace D.combined) : DirectLdSpace D :=
  ⟨directCombinedPointPart D sample.point, j, directCombinedPointPart D sample.direction⟩

theorem directCombined_measuredQuestion_of_pointVar (D : DirectLdParams)
    (t : LdType) (j : Fin D.m) (sample : DirectLdSpace D.combined)
    (hindex : sample.index = combinedPointVar D.m D.k j) :
    directCombinedMeasuredQuestion D (t, directLdMap D.combined t sample) =
      (t, directLdMap D t (directCombinedSampleProjection D j sample)) := by
  cases t with
  | point => rfl
  | aline =>
    have hb := lineRepMap_directCombinedPointPart_lineRepMap D
      (coordinateDirection (combinedPointVar D.m D.k j)) sample.point
    rw [directCombinedPointPart_coordinateDirection_pointVar] at hb
    simp [directLdMap, directCombinedMeasuredQuestion, hindex, directCombinedSampleProjection, hb]
  | dline =>
    have hb := lineRepMap_directCombinedPointPart_lineRepMap D
      (directPrefixProjection (combinedPointVar D.m D.k j) sample.direction) sample.point
    rw [directCombinedPointPart_directPrefixProjection_pointVar] at hb
    simp [directLdMap, directCombinedMeasuredQuestion, hindex, directCombinedSampleProjection,
      directPrefixProjection_idem, hb]

theorem directCombined_measuredQuestion_of_coefficientVar (D : DirectLdParams)
    (t : LdType) (r : Fin D.k) (sample : DirectLdSpace D.combined)
    (hindex : sample.index = combinedCoefficientVar D.m D.k r) :
    directCombinedMeasuredQuestion D (t, directLdMap D.combined t sample) =
      directLdPointQuestionOf D (directCombinedPointPart D sample.point) := by
  cases t with
  | point => rfl
  | aline =>
    have hb := directCombinedPointPart_lineRepMap_of_pointPart_eq_zero D
      (coordinateDirection (combinedCoefficientVar D.m D.k r)) sample.point
      (directCombinedPointPart_coordinateDirection_coefficientVar D r)
    simp [directLdMap, directCombinedMeasuredQuestion, hindex, hb]
  | dline =>
    have hb := directCombinedPointPart_lineRepMap_of_pointPart_eq_zero D
      (directPrefixProjection (combinedCoefficientVar D.m D.k r) sample.direction) sample.point
      (directCombinedPointPart_directPrefixProjection_coefficientVar D r sample.direction)
    simp [directLdMap, directCombinedMeasuredQuestion, hindex, hb]

local instance directCombinedIndexNonempty (D : DirectLdParams) :
    Nonempty (Fin D.combined.m) := ⟨D.combined.firstIndex⟩

theorem directCombinedSample_indexPointParts_uniform (D : DirectLdParams) :
    (uniformDistribution (DirectLdSpace D.combined)).map
        (fun sample => (sample.index,
          (directCombinedPointPart D sample.point, directCombinedPointPart D sample.direction))) =
      uniformDistribution (Fin D.combined.m ×
        ((Fin D.m → DirectScalarQ D) × (Fin D.m → DirectScalarQ D))) := by
  have hrec : ∀ z : Fin (D.m + D.k) → DirectScalarQ D,
      combinedPoint (combinedPointPart z) (combinedCoefficientPart z) = z := fun z => funext fun i => by
    rw [combinedPoint]; rcases hi : finSumFinEquiv.symm i with j | r
    · change z (finSumFinEquiv (Sum.inl j)) = z i; rw [← hi, Equiv.apply_symm_apply]
    · change z (finSumFinEquiv (Sum.inr r)) = z i; rw [← hi, Equiv.apply_symm_apply]
  let e : DirectLdSpace D.combined ≃
      ((Fin D.combined.m × ((Fin D.m → DirectScalarQ D) × (Fin D.m → DirectScalarQ D))) ×
        ((Fin D.k → DirectScalarQ D) × (Fin D.k → DirectScalarQ D))) :=
    { toFun := fun s => ((s.index, (directCombinedPointPart D s.point, directCombinedPointPart D s.direction)),
        (directCombinedCoefficientPart D s.point, directCombinedCoefficientPart D s.direction))
      invFun := fun x => ⟨combinedPoint x.1.2.1 x.2.1, x.1.1, combinedPoint x.1.2.2 x.2.2⟩
      left_inv := fun ⟨p, i, d⟩ => by dsimp only; congr 1; exact hrec p; exact hrec d
      right_inv := fun ⟨⟨_, u, v⟩, α, w⟩ => by simp [directCombinedPointPart, directCombinedCoefficientPart] }
  exact uniformDistribution_map_fst_of_equiv (e := e) _ fun _ => rfl

end

end MIPStarRE.QPBT
