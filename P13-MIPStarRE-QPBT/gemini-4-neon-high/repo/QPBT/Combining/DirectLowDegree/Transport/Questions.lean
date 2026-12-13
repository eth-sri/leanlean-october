module

public import QPBT.Combining.DirectLowDegree.Transport.Correspondence

@[expose] public section

open scoped BigOperators MatrixOrder Matrix ComplexOrder

namespace MIPStarRE.QPBT

open MIPStarRE.LDT MIPStarRE.Quantum

noncomputable section

def directLineRepParameter {K : Type*} [Field K] {m : ℕ} (v u : Fin m → K) : K :=
  Classical.choose (mem_linePoints_lineRepMap v u)

theorem directLineRepParameter_spec {K : Type*} [Field K] {m : ℕ} (v u : Fin m → K) :
    u = lineRepMap v u + directLineRepParameter v u • v :=
  Classical.choose_spec (mem_linePoints_lineRepMap v u)

theorem lineRepMap_add_smul {K : Type*} [Field K] {m : ℕ} (v u : Fin m → K) (t : K) :
    lineRepMap v (u + t • v) = lineRepMap v u := by
  have h0 : lineRepMap v v = 0 := by
    simp [lineRepMap, canonicalProjOfKernel, LinearMap.comp_apply,
      Submodule.projectionOnto_apply_of_mem_right
        (isCompl_registerSubmodule_canonicalComplement (Submodule.span K ({v} : Set (Fin m → K)))).symm
        (Submodule.subset_span (Set.mem_singleton v))]
  simp [map_add, map_smul, h0]

theorem directLineRepParameter_eq_of_nonzero {K : Type*} [Field K] {m : ℕ}
    {v u : Fin m → K} (hv : v ≠ 0) {t : K} (ht : u = lineRepMap v u + t • v) :
    directLineRepParameter v u = t := by
  have hfun : directLineRepParameter v u • v = t • v :=
    add_left_cancel ((directLineRepParameter_spec v u).symm.trans ht)
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra h; exact hv (funext fun i => by simpa using not_exists.mp h i)
  exact mul_right_cancel₀ hi (congrFun hfun i)

private lemma directLineRepParameter_add_smul {K : Type*} [Field K] {m : ℕ}
    {v u : Fin m → K} (hv : v ≠ 0) (t : K) :
    directLineRepParameter v (u + t • v) = directLineRepParameter v u + t :=
  directLineRepParameter_eq_of_nonzero hv <| by
    rw [lineRepMap_add_smul, add_smul, ← add_assoc, ← directLineRepParameter_spec v u]

def directionSupport (D : DirectLdParams) (v : Fin D.m → DirectScalarQ D) : Finset (Fin D.m) :=
  open Classical in Finset.univ.filter fun j => v j ≠ 0

theorem mem_directionSupport (D : DirectLdParams) (v : Fin D.m → DirectScalarQ D) (j : Fin D.m) :
    j ∈ directionSupport D v ↔ v j ≠ 0 := by simp [directionSupport]

def directDiagonalIndexOf (D : DirectLdParams) (v : Fin D.m → DirectScalarQ D) : Fin D.m :=
  open Classical in
  if h : (directionSupport D v).Nonempty then (directionSupport D v).min' h else Fin.rev D.firstIndex

theorem directDiagonalIndexOf_prefixProjection (D : DirectLdParams)
    (i : Fin D.m) (v : Fin D.m → DirectScalarQ D) (hi : v i ≠ 0) :
    directDiagonalIndexOf D (directPrefixProjection i v) = i := by
  classical
  have hmem : i ∈ directionSupport D (directPrefixProjection i v) := by
    simp [directionSupport, directPrefixProjection, hi]
  rw [directDiagonalIndexOf, dif_pos ⟨i, hmem⟩]
  refine le_antisymm (Finset.min'_le _ _ hmem) (Finset.le_min' _ _ _ fun j hj => ?_)
  by_contra hlt
  exact (mem_directionSupport D _ j).mp hj (by simp [directPrefixProjection, Fin.lt_def.mp (not_le.mp hlt)])

abbrev ldtPointToDirect (D : DirectLdParams) : Point D.toLDTParameters → Fin D.m → DirectScalarQ D :=
  (directPointEquiv D).symm

def directAxisQuestionOf (D : DirectLdParams) (line : AxisParallelLine D.toLDTParameters) :
    DirectLdQuestion D :=
  (.aline, ⟨lineRepMap (coordinateDirection (Fin.rev line.direction)) (ldtPointToDirect D line.base),
    Fin.rev line.direction, 0⟩)

def directDiagonalQuestionOf (D : DirectLdParams) (line : DiagonalLine D.toLDTParameters) :
    DirectLdQuestion D :=
  let v := ldtPointToDirect D line.direction
  (.dline, ⟨lineRepMap v (ldtPointToDirect D line.base), directDiagonalIndexOf D v, v⟩)

def directPointQuestionOf (D : DirectLdParams) (u : Point D.toLDTParameters) : DirectLdQuestion D :=
  directLdPointQuestionOf D (ldtPointToDirect D u)

def ldtDiagonalLineOf (D : DirectLdParams) (sample : DirectLdSpace D) :
    DiagonalLine D.toLDTParameters :=
  ⟨directPointEquiv D sample.point, directPointEquiv D sample.direction⟩

theorem ldtPointToDirect_extendRestrictedDirection_prefix_zero (D : DirectLdParams) (j : Fin D.m)
    (free : Fin (j.val + 1) → Fq D.toLDTParameters) :
    letI := D.toLDTFieldModel
    ∀ c : Fin D.m, c.val < (Fin.rev j).val →
      ldtPointToDirect D (extendRestrictedDirection j free) c = 0 := by
  letI := D.toLDTFieldModel
  intro c hc
  have hgt : ¬ (Fin.rev c).val ≤ j.val := by rw [Fin.val_rev] at hc ⊢; omega
  simp only [ldtPointToDirect, directPointEquiv_symm_apply, extendRestrictedDirection, dif_neg hgt]
  exact (FieldModel.equiv (q := D.q)).symm_apply_apply 0

private lemma ldtPointToDirect_axis_rebase (D : DirectLdParams)
    (line : AxisParallelLine D.toLDTParameters) (t : Fq D.toLDTParameters) :
    letI := D.toLDTFieldModel
    ldtPointToDirect D (line.rebaseAt t).base =
      ldtPointToDirect D line.base + (directScalarEquiv D).symm t • coordinateDirection (Fin.rev line.direction) := by
  letI := D.toLDTFieldModel
  funext i
  simp only [ldtPointToDirect, directPointEquiv_symm_apply, AxisParallelLine.rebaseAt,
    AxisParallelLine.pointAt, Pi.add_apply, Pi.smul_apply]
  by_cases hi : i = Fin.rev line.direction
  · subst hi; simp only [coordinateDirection, Fin.rev_rev, if_pos, smul_eq_mul, Pi.single_eq_same, mul_one]
    exact (FieldModel.equiv (q := D.q)).symm_apply_apply _
  · have hrev : Fin.rev i ≠ line.direction := fun h => hi (by rw [← h, Fin.rev_rev])
    simp [hi, hrev, coordinateDirection]

private lemma ldtPointToDirect_diagonal_rebase (D : DirectLdParams)
    (line : DiagonalLine D.toLDTParameters) (t : Fq D.toLDTParameters) :
    letI := D.toLDTFieldModel
    ldtPointToDirect D (line.rebaseAt t).base =
      ldtPointToDirect D line.base + (directScalarEquiv D).symm t • ldtPointToDirect D line.direction := by
  letI := D.toLDTFieldModel
  funext i
  change decodeScalar (addCoord (line.base (Fin.rev i)) (mulCoord t (line.direction (Fin.rev i)))) =
    decodeScalar (line.base (Fin.rev i)) + decodeScalar t * decodeScalar (line.direction (Fin.rev i))
  simp [addCoord, mulCoord]

theorem directAxisQuestionOf_rebase (D : DirectLdParams)
    (line : AxisParallelLine D.toLDTParameters) (t : Fq D.toLDTParameters) :
    letI := D.toLDTFieldModel
    directAxisQuestionOf D (line.rebaseAt t) = directAxisQuestionOf D line := by
  letI := D.toLDTFieldModel
  simp only [directAxisQuestionOf, AxisParallelLine.rebaseAt_direction]
  rw [ldtPointToDirect_axis_rebase, lineRepMap_add_smul]

theorem directDiagonalQuestionOf_rebase (D : DirectLdParams)
    (line : DiagonalLine D.toLDTParameters) (t : Fq D.toLDTParameters) :
    letI := D.toLDTFieldModel
    directDiagonalQuestionOf D (line.rebaseAt t) = directDiagonalQuestionOf D line := by
  letI := D.toLDTFieldModel
  simp only [directDiagonalQuestionOf, DiagonalLine.rebaseAt]
  have hr := ldtPointToDirect_diagonal_rebase D line t
  change ldtPointToDirect D (line.pointAt t) = _ at hr
  rw [hr, lineRepMap_add_smul]

private lemma directScalarEquiv_add (D : DirectLdParams) (x y : DirectScalarQ D) :
    letI := D.toLDTFieldModel
    directScalarEquiv D (x + y) = addCoord (directScalarEquiv D x) (directScalarEquiv D y) := by
  letI := D.toLDTFieldModel
  change FieldModel.equiv (x + y) = FieldModel.equiv
    (FieldModel.equiv.symm (FieldModel.equiv x) + FieldModel.equiv.symm (FieldModel.equiv y))
  simp

def directAxisRebaseParameter (D : DirectLdParams) (line : AxisParallelLine D.toLDTParameters) :
    DirectScalarQ D :=
  directLineRepParameter (coordinateDirection (Fin.rev line.direction)) (ldtPointToDirect D line.base)

def directDiagonalRebaseParameter (D : DirectLdParams) (line : DiagonalLine D.toLDTParameters) :
    DirectScalarQ D :=
  directLineRepParameter (ldtPointToDirect D line.direction) (ldtPointToDirect D line.base)

def constantDiagonalAnswer (D : DirectLdParams) (x : DirectScalarQ D) :
    letI := D.toLDTFieldModel
    DiagonalLinePolynomial D.toLDTParameters :=
  letI := D.toLDTFieldModel
  ⟨Polynomial.C x, by simp⟩

theorem constantDiagonalAnswer_apply (D : DirectLdParams) (x : DirectScalarQ D) (t : Fq D.toLDTParameters) :
    letI := D.toLDTFieldModel
    constantDiagonalAnswer D x t = directScalarEquiv D x := by
  letI := D.toLDTFieldModel
  change encodeScalar ((Polynomial.C x).eval (decodeScalar t)) = directScalarEquiv D x
  rw [Polynomial.eval_C]; rfl

def directPointAnswerReadout (D : DirectLdParams) (r : Fin D.k) :
    letI := D.toLDTFieldModel
    DirectLdAnswer D → Fq D.toLDTParameters :=
  letI := D.toLDTFieldModel
  fun | .pointVals a => directScalarEquiv D (a r) | _ => directScalarEquiv D 0

def directAxisAnswerReadout (D : DirectLdParams) (r : Fin D.k)
    (line : AxisParallelLine D.toLDTParameters) :
    letI := D.toLDTFieldModel
    DirectLdAnswer D → AxisLinePolynomial D.toLDTParameters :=
  letI := D.toLDTFieldModel
  fun
    | .alinePolys a => AxisLinePolynomial.reparamAt (directAxisAnswerEquiv D (a r))
        (directScalarEquiv D (directAxisRebaseParameter D line))
    | _ => default

def directDiagonalAnswerReadout (D : DirectLdParams) (r : Fin D.k)
    (line : DiagonalLine D.toLDTParameters) :
    letI := D.toLDTFieldModel
    DirectLdAnswer D → DiagonalLinePolynomial D.toLDTParameters :=
  letI := D.toLDTFieldModel
  open Classical in fun
    | .dlinePolys a =>
        if ldtPointToDirect D line.direction = 0 then constantDiagonalAnswer D (evalCoefficient (a r) 0)
        else DiagonalLinePolynomial.reparamAt (directDiagonalAnswerEquiv D (a r))
          (directScalarEquiv D (directDiagonalRebaseParameter D line))
    | _ => default

theorem directAxisAnswerReadout_rebase (D : DirectLdParams) (r : Fin D.k)
    (line : AxisParallelLine D.toLDTParameters) (t : Fq D.toLDTParameters) (answer : DirectLdAnswer D) :
    letI := D.toLDTFieldModel
    directAxisAnswerReadout D r (line.rebaseAt t) answer =
      AxisLinePolynomial.reparamAt (directAxisAnswerReadout D r line answer) t := by
  letI := D.toLDTFieldModel
  cases answer with
  | pointVals _ | dlinePolys _ => simp [directAxisAnswerReadout]
  | alinePolys a =>
    have hne : (coordinateDirection (Fin.rev line.direction) : Fin D.m → DirectScalarQ D) ≠ 0 := fun h => by
      have := congrFun h (Fin.rev line.direction); simp [coordinateDirection] at this
    have hr : directAxisRebaseParameter D (line.rebaseAt t) =
        directAxisRebaseParameter D line + (directScalarEquiv D).symm t := by
      unfold directAxisRebaseParameter
      rw [ldtPointToDirect_axis_rebase]; exact directLineRepParameter_add_smul hne _
    simp only [directAxisAnswerReadout, hr, directScalarEquiv_add, (directScalarEquiv D).apply_symm_apply]
    exact (AxisLinePolynomial.reparamAt_reparamAt (directAxisAnswerEquiv D (a r)) _ _).symm

theorem directDiagonalAnswerReadout_rebase (D : DirectLdParams) (r : Fin D.k)
    (line : DiagonalLine D.toLDTParameters) (t : Fq D.toLDTParameters) (answer : DirectLdAnswer D) :
    letI := D.toLDTFieldModel
    directDiagonalAnswerReadout D r (line.rebaseAt t) answer =
      DiagonalLinePolynomial.reparamAt (directDiagonalAnswerReadout D r line answer) t := by
  letI := D.toLDTFieldModel
  cases answer with
  | pointVals _ | alinePolys _ => simp [directDiagonalAnswerReadout]
  | dlinePolys a =>
    by_cases hdir : ldtPointToDirect D line.direction = 0
    · have hre : ldtPointToDirect D (line.rebaseAt t).direction = 0 := hdir
      simp only [directDiagonalAnswerReadout, hdir, hre, ↓reduceIte]
      exact (DiagonalLinePolynomial.ext (by simp [constantDiagonalAnswer, DiagonalLinePolynomial.reparamAt])).symm
    · have hre : ldtPointToDirect D (line.rebaseAt t).direction ≠ 0 := hdir
      have hr : directDiagonalRebaseParameter D (line.rebaseAt t) =
          directDiagonalRebaseParameter D line + (directScalarEquiv D).symm t := by
        unfold directDiagonalRebaseParameter
        rw [ldtPointToDirect_diagonal_rebase]; exact directLineRepParameter_add_smul hdir _
      simp only [directDiagonalAnswerReadout, hdir, hre, ↓reduceIte, hr, directScalarEquiv_add,
        (directScalarEquiv D).apply_symm_apply]
      exact (DiagonalLinePolynomial.reparamAt_reparamAt (directDiagonalAnswerEquiv D (a r)) _ _).symm

end

end MIPStarRE.QPBT
