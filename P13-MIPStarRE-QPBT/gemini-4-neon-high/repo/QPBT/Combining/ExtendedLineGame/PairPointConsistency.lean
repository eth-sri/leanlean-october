module

public import QPBT.Combining.ExtendedLineGame.PassingValue
public import QPBT.Combining.DirectLowDegree.AnyStrategySoundness
public import QPBT.Games.DistanceTheorems.RoundingTransport
public import Mathlib.Algebra.MvPolynomial.Equiv
public import QPBT.Combining.PolynomialImageBounds

/-! # Rounded extended-polynomial separation and global pair consistency -/

@[expose] public section

open scoped BigOperators Matrix MatrixOrder ComplexOrder

namespace MIPStarRE.QPBT.ExtendedLineGame

open MIPStarRE.LDT hiding Measurement
open MIPStarRE.Quantum DistanceCalculus PolynomialImageBounds

noncomputable section

private def extendedPolynomialRead (P : AdmissibleParams) (x : ExtendedPointQuestion P)
    (g : DirectPolyTuple P.extendedDirectLd) : PauliScalar P :=
  extendedDirectScalarEquiv P
    (evalDirectPolyTupleAt ((directPointExtendedQuestionEquiv P).symm x) g (0 : Fin 1))

private def extendedPolynomialOrderedError {P : AdmissibleParams} {ε : ℝ}
    (S : ProjectiveSetting P ε) (p1 p2 : Placement)
    (R : DirectPolyMeasTuple P.extendedDirectLd (S.ExpandedLocalSpace p1.side))
    (reverse : Bool) : ℝ :=
  avgOver (uniformDistribution (ExtendedPointQuestion P)) fun x =>
    ∑ g, ‖applyOperatorToState (S.place p1 (R.effect g) *
      (1 - S.place p2 (∑ ab ∈ Finset.univ.filter (fun ab : PauliScalar P × PauliScalar P =>
          x.2.1 * ab.1 + x.2.2 * ab.2 = extendedPolynomialRead P x g),
        if reverse then
          (S.pointMeasExp p2.side .Z x.1.2).effect ab.2 * (S.pointMeasExp p2.side .X x.1.1).effect ab.1
        else
          (S.pointMeasExp p2.side .X x.1.1).effect ab.1 * (S.pointMeasExp p2.side .Z x.1.2).effect ab.2)))
      S.psiHat‖ ^ 2

private lemma sum_placed_norm_sq {P : AdmissibleParams} {ε : ℝ}
    (S : ProjectiveSetting P ε) (p : Placement)
    (R : DirectPolyMeasTuple P.extendedDirectLd (S.ExpandedLocalSpace p.side))
    (hR : Measurement.IsProjective R) :
    ∑ g, ‖applyOperatorToState (S.place p (R.effect g)) S.psiHat‖ ^ 2 = 1 := by
  simpa only [ProjectiveSetting.placedMeasurement_effect, S.psiHat_norm, one_pow] using
    sum_projective_state_norm_sq (S.placedMeasurement p R)
      (S.placedMeasurement_isProjective p R hR) S.psiHat

private lemma placed_residual {P : AdmissibleParams} {ε : ℝ}
    (S : ProjectiveSetting P ε) (p1 p2 : Placement) (hop : p1.IsOpposite p2)
    (R : Op (S.ExpandedLocalSpace p1.side)) (T : Op (S.ExpandedLocalSpace p2.side)) :
    applyOperatorToState (S.place p1 R) S.psiHat -
      applyOperatorToState (S.place p2 T) (applyOperatorToState (S.place p1 R) S.psiHat) =
      applyOperatorToState (S.place p1 R * (1 - S.place p2 T)) S.psiHat := by
  rw [← applyOperatorToState_mul, ← S.place_comm p1 p2 hop R T, mul_sub, mul_one]
  simp only [applyOperatorToState, map_sub, LinearMap.sub_apply]

/-! ## Scalar and block polynomial expansions -/

private lemma coeff_coeff_sumRingEquiv {F A B : Type*} [CommSemiring F]
    (p : MvPolynomial (A ⊕ B) F) (a : A →₀ ℕ) (b : B →₀ ℕ) :
    ((MvPolynomial.sumRingEquiv F A B p).coeff a).coeff b =
      p.coeff (Finsupp.sumFinsuppAddEquivProdFinsupp.symm (a, b)) := by
  simp [MvPolynomial.sumRingEquiv, AddMonoidAlgebra.curryRingEquiv, AddMonoidAlgebra.curryAddEquiv]

private lemma totalDegree_le_of_exponents {R : Type*} [CommSemiring R] {m d : ℕ}
    (q : MvPolynomial (Fin m) R) (hq : ∀ e ∈ q.support, ∀ i, e i ≤ d) :
    q.totalDegree ≤ m * d :=
  Finset.sup_le fun e he => by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    exact (Finset.sum_le_sum fun i _ => hq e he i).trans_eq (by simp)

private lemma sumRingEquiv_degrees {F : Type*} [CommSemiring F] {k n d : ℕ}
    (p : MvPolynomial (Fin k ⊕ Fin n) F) (h : ∀ e ∈ p.support, ∀ i, e i ≤ d) :
    (∀ a, ((MvPolynomial.sumRingEquiv F (Fin k) (Fin n) p).coeff a).totalDegree ≤ n * d) ∧
      (MvPolynomial.sumRingEquiv F (Fin k) (Fin n) p).totalDegree ≤ k * d := by
  have hc (a : Fin k →₀ ℕ) (b : Fin n →₀ ℕ)
      (hb : b ∈ ((MvPolynomial.sumRingEquiv F (Fin k) (Fin n) p).coeff a).support) :
      Finsupp.sumFinsuppAddEquivProdFinsupp.symm (a, b) ∈ p.support := by
    simpa only [MvPolynomial.mem_support_iff, coeff_coeff_sumRingEquiv] using hb
  refine ⟨fun a => totalDegree_le_of_exponents _ fun b hb i => by simpa using h _ (hc a b hb) (.inr i),
    totalDegree_le_of_exponents _ fun a ha i => ?_⟩
  obtain ⟨b, hb⟩ := MvPolynomial.support_nonempty.mpr (MvPolynomial.mem_support_iff.mp ha)
  simpa using h _ (hc a b hb) (.inl i)

private lemma eval_sumRingEquiv {F A B : Type*} [CommSemiring F]
    (p : MvPolynomial (A ⊕ B) F) (u : B → F) (v : A → F) :
    MvPolynomial.eval v (MvPolynomial.map (MvPolynomial.eval u)
      (MvPolynomial.sumRingEquiv F A B p)) = MvPolynomial.eval (Sum.elim v u) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => cases i <;> simp [hp]

private lemma sumRingEquiv_rename_inr {F A B : Type*} [CommSemiring F]
    (p : MvPolynomial B F) :
    MvPolynomial.sumRingEquiv F A B (MvPolynomial.rename Sum.inr p) = MvPolynomial.C p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private def baseCoordinateEquiv (m : ℕ) : Fin (2 * m) ≃ Fin m ⊕ Fin m :=
  (finCongr (by omega)).trans finSumFinEquiv.symm

private def scalarBaseCoordinateEquiv (m : ℕ) : Fin (2 * m + 2) ≃ Fin 2 ⊕ Fin (2 * m) :=
  (finCombineEquiv m).trans
    ((Equiv.sumCongr (baseCoordinateEquiv m).symm (Equiv.refl _)).trans (Equiv.sumComm _ _))

private def scalarPolynomial (P : AdmissibleParams) (g : DirectPolyTuple P.extendedDirectLd) :
    MvPolynomial (Fin 2) (MvPolynomial (Fin (2 * P.m)) (PauliScalar P)) :=
  MvPolynomial.sumRingEquiv _ _ _ (MvPolynomial.rename (scalarBaseCoordinateEquiv P.m)
    (MvPolynomial.map (extendedDirectScalarEquiv P).toRingHom (g (0 : Fin 1)).1))

private lemma scalarPolynomial_renamed_exponents (P : AdmissibleParams)
    (g : DirectPolyTuple P.extendedDirectLd) :
    ∀ e ∈ (MvPolynomial.rename (scalarBaseCoordinateEquiv P.m)
      (MvPolynomial.map (extendedDirectScalarEquiv P).toRingHom (g (0 : Fin 1)).1)).support,
      ∀ i, e i ≤ P.d := by
  intro e he i
  obtain ⟨v, rfl, hvp⟩ := MvPolynomial.coeff_rename_ne_zero _ _ _ (MvPolynomial.mem_support_iff.mp he)
  have hmem := MvPolynomial.support_map_subset _ _ (MvPolynomial.mem_support_iff.mpr hvp)
  have hb := (MvPolynomial.le_degreeOf_of_mem_support _ hmem).trans
    (Preliminaries.degreeOf_le_of_mem_polyFunc (g (0 : Fin 1)).2 ((scalarBaseCoordinateEquiv P.m).symm i))
  simpa only [Finsupp.mapDomain_equiv_apply] using hb

private def blockEquiv (m : ℕ) (reverse : Bool) : Fin (2 * m) ≃ Fin m ⊕ Fin m :=
  (baseCoordinateEquiv m).trans (if reverse then Equiv.sumComm _ _ else Equiv.refl _)

private def blockCoefficientPolynomial (P : AdmissibleParams)
    (g : DirectPolyTuple P.extendedDirectLd) (a : Fin 2 →₀ ℕ) (reverse : Bool) :
    MvPolynomial (Fin P.m) (MvPolynomial (Fin P.m) (PauliScalar P)) :=
  MvPolynomial.sumRingEquiv _ _ _ (MvPolynomial.rename (blockEquiv P.m reverse)
    ((scalarPolynomial P g).coeff a))

private lemma blockCoefficientPolynomial_renamed_exponents (P : AdmissibleParams)
    (g : DirectPolyTuple P.extendedDirectLd) (a : Fin 2 →₀ ℕ) (reverse : Bool) :
    ∀ e ∈ (MvPolynomial.rename (blockEquiv P.m reverse) ((scalarPolynomial P g).coeff a)).support,
      ∀ i, e i ≤ P.d := by
  intro e he i
  obtain ⟨v, rfl, hvp⟩ := MvPolynomial.coeff_rename_ne_zero _ _ _ (MvPolynomial.mem_support_iff.mp he)
  have hc : (MvPolynomial.rename (scalarBaseCoordinateEquiv P.m)
      (MvPolynomial.map (extendedDirectScalarEquiv P).toRingHom (g (0 : Fin 1)).1)).coeff
      (Finsupp.sumFinsuppAddEquivProdFinsupp.symm (a, v)) ≠ 0 := by
    simpa only [scalarPolynomial, coeff_coeff_sumRingEquiv] using hvp
  have hb := scalarPolynomial_renamed_exponents P g _ (MvPolynomial.mem_support_iff.mpr hc)
    (.inr ((blockEquiv P.m reverse).symm i))
  change v ((blockEquiv P.m reverse).symm i) ≤ P.d at hb
  simpa only [Finsupp.mapDomain_equiv_apply] using hb

private def scalarBaseQuestionEquiv (P : AdmissibleParams) :
    ((Fin (2 * P.m) → PauliScalar P) × (Fin 2 → PauliScalar P)) ≃ ExtendedPointQuestion P :=
  (((baseCoordinateEquiv P.m).piCongrLeft fun _ => PauliScalar P).trans
    (Equiv.sumPiEquivProdPi fun _ : Fin P.m ⊕ Fin P.m => PauliScalar P)).prodCongr
      (finTwoArrowEquiv (PauliScalar P))

private lemma scalarPolynomial_eval (P : AdmissibleParams)
    (g : DirectPolyTuple P.extendedDirectLd)
    (u : Fin (2 * P.m) → PauliScalar P) (v : Fin 2 → PauliScalar P) :
    MvPolynomial.eval v (MvPolynomial.map (MvPolynomial.eval u) (scalarPolynomial P g)) =
      extendedPolynomialRead P (scalarBaseQuestionEquiv P (u, v)) g := by
  have hdir : (directPointExtendedQuestionEquiv P).symm (scalarBaseQuestionEquiv P (u, v)) =
      fun i => (extendedDirectScalarEquiv P).symm (Sum.elim v u (scalarBaseCoordinateEquiv P.m i)) := by
    apply (directPointExtendedQuestionEquiv P).injective
    rw [Equiv.apply_symm_apply, directPointExtendedQuestionEquiv_apply]
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
    · funext i; simp [scalarBaseQuestionEquiv, scalarBaseCoordinateEquiv, projX, embX,
        directPointToPauli, Equiv.piCongrLeft_apply]
    · funext i; simp [scalarBaseQuestionEquiv, scalarBaseCoordinateEquiv, projZ, embZ,
        directPointToPauli, Equiv.piCongrLeft_apply]
    · simp [scalarBaseQuestionEquiv, scalarBaseCoordinateEquiv, alphaVar, directPointToPauli]
    · simp [scalarBaseQuestionEquiv, scalarBaseCoordinateEquiv, betaVar, directPointToPauli]
  rw [scalarPolynomial, eval_sumRingEquiv, MvPolynomial.eval_rename, MvPolynomial.eval_map]
  unfold extendedPolynomialRead evalDirectPolyTupleAt
  rw [hdir]
  have h := (MvPolynomial.eval₂_comp (extendedDirectScalarEquiv P).toRingHom
    (fun i => (extendedDirectScalarEquiv P).symm (Sum.elim v u (scalarBaseCoordinateEquiv P.m i)))
    (g (0 : Fin 1)).1).symm
  change MvPolynomial.eval₂ (extendedDirectScalarEquiv P).toRingHom
    (fun i => extendedDirectScalarEquiv P ((extendedDirectScalarEquiv P).symm
      (Sum.elim v u (scalarBaseCoordinateEquiv P.m i)))) (g (0 : Fin 1)).1 = _ at h
  simp only [RingEquiv.apply_symm_apply] at h
  exact h

private def fiberQuestionEquiv (P : AdmissibleParams) (reverse : Bool) :
    (((Fin P.m → PauliScalar P) × (Fin P.m → PauliScalar P)) × (Fin 2 → PauliScalar P)) ≃
      ExtendedPointQuestion P :=
  (if reverse then Equiv.refl _ else Equiv.prodComm _ _).prodCongr
    ((finTwoArrowEquiv (PauliScalar P)).trans
      (if reverse then Equiv.prodComm _ _ else Equiv.refl _))

private lemma scalarPolynomial_linear_read_fiber (P : AdmissibleParams)
    (g : DirectPolyTuple P.extendedDirectLd)
    (hg : ∃ r t : MvPolynomial (Fin (2 * P.m)) (PauliScalar P),
      scalarPolynomial P g = MvPolynomial.C r * MvPolynomial.X 0 + MvPolynomial.C t * MvPolynomial.X 1)
    (reverse : Bool) (x z : Fin P.m → PauliScalar P) (v : Fin 2 → PauliScalar P) :
    extendedPolynomialRead P (fiberQuestionEquiv P reverse ((z, x), v)) g =
      v 0 * MvPolynomial.eval x (MvPolynomial.map (MvPolynomial.eval z)
        (blockCoefficientPolynomial P g (Finsupp.single (if reverse then 1 else 0) 1) reverse)) +
      v 1 * MvPolynomial.eval x (MvPolynomial.map (MvPolynomial.eval z)
        (blockCoefficientPolynomial P g (Finsupp.single (if reverse then 0 else 1) 1) reverse)) := by
  obtain ⟨r, t, hg⟩ := hg
  let u : Fin (2 * P.m) → PauliScalar P := fun i => Sum.elim x z (blockEquiv P.m reverse i)
  let v' : Fin 2 → PauliScalar P := if reverse then ![v 1, v 0] else v
  have heq : scalarBaseQuestionEquiv P (u, v') = fiberQuestionEquiv P reverse ((z, x), v) := by
    cases reverse <;> simp [scalarBaseQuestionEquiv, fiberQuestionEquiv, blockEquiv, u, v',
      Equiv.piCongrLeft_apply]
  have hbe : ∀ a, MvPolynomial.eval x (MvPolynomial.map (MvPolynomial.eval z)
      (blockCoefficientPolynomial P g a reverse)) = MvPolynomial.eval u ((scalarPolynomial P g).coeff a) :=
    fun a => by rw [blockCoefficientPolynomial, eval_sumRingEquiv, MvPolynomial.eval_rename]; rfl
  have h01 : (Finsupp.single (0 : Fin 2) 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := fun h => by
    simpa using congrArg (fun e : Fin 2 →₀ ℕ => e 0) h
  rw [← heq, ← scalarPolynomial_eval, hbe, hbe, hg]
  simp only [map_add, map_mul, MvPolynomial.map_C, MvPolynomial.map_X,
    MvPolynomial.eval_C, MvPolynomial.eval_X]
  cases reverse <;>
    simp only [Bool.false_eq_true, MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_X, h01, Ne.symm h01, ↓reduceIte, mul_one, mul_zero, zero_add, add_zero]
  · change MvPolynomial.eval u r * v 0 + MvPolynomial.eval u t * v 1 = _; ring
  · change MvPolynomial.eval u r * v 1 + MvPolynomial.eval u t * v 0 = _; ring

private lemma exists_polyPair_of_scalar_separated (P : AdmissibleParams)
    (g : DirectPolyTuple P.extendedDirectLd)
    (hlin : ∃ r t : MvPolynomial (Fin (2 * P.m)) (PauliScalar P),
      scalarPolynomial P g = MvPolynomial.C r * MvPolynomial.X 0 + MvPolynomial.C t * MvPolynomial.X 1)
    (hX : ∃ r, blockCoefficientPolynomial P g (Finsupp.single 0 1) true = MvPolynomial.C r)
    (hZ : ∃ r, blockCoefficientPolynomial P g (Finsupp.single 1 1) false = MvPolynomial.C r) :
    ∃ pair : PolyPair P,
      MvPolynomial.map (extendedDirectScalarEquiv P).toRingHom (g (0 : Fin 1)).1 =
        combinePoly pair.1.1 pair.2.1 := by
  have hconst (a : Fin 2 →₀ ℕ) (rev : Bool)
      (h : ∃ r, blockCoefficientPolynomial P g a rev = MvPolynomial.C r) :
      ∃ r : Poly P, (scalarPolynomial P g).coeff a =
        MvPolynomial.rename (fun i => (blockEquiv P.m rev).symm (.inr i)) r.1 := by
    obtain ⟨r, hr⟩ := h
    have hmem : r ∈ Preliminaries.polyFunc P.m (PauliScalar P) P.d :=
      mem_polyFunc_of_degreeOf_le fun i => MvPolynomial.degreeOf_le_iff.mpr fun b hb => by
        have hc : ((blockCoefficientPolynomial P g a rev).coeff 0).coeff b ≠ 0 := by
          simpa only [hr, MvPolynomial.coeff_C, ↓reduceIte] using MvPolynomial.mem_support_iff.mp hb
        have hs : Finsupp.sumFinsuppAddEquivProdFinsupp.symm (0, b) ∈
            (MvPolynomial.rename (blockEquiv P.m rev) ((scalarPolynomial P g).coeff a)).support := by
          simpa only [blockCoefficientPolynomial, coeff_coeff_sumRingEquiv, MvPolynomial.mem_support_iff] using hc
        simpa using blockCoefficientPolynomial_renamed_exponents P g a rev _ hs (.inr i)
    refine ⟨⟨r, hmem⟩, ?_⟩
    apply MvPolynomial.rename_injective (blockEquiv P.m rev) (blockEquiv P.m rev).injective
    apply (MvPolynomial.sumRingEquiv (PauliScalar P) (Fin P.m) (Fin P.m)).injective
    change blockCoefficientPolynomial P g a rev = _
    rw [hr, MvPolynomial.rename_rename,
      show blockEquiv P.m rev ∘ (fun i => (blockEquiv P.m rev).symm (.inr i)) = Sum.inr from
        funext fun i => (blockEquiv P.m rev).apply_symm_apply _,
      sumRingEquiv_rename_inr]
  obtain ⟨f, hf⟩ := hconst _ true hX
  obtain ⟨h, hh⟩ := hconst _ false hZ
  refine ⟨(f, h), ?_⟩
  apply MvPolynomial.rename_injective (scalarBaseCoordinateEquiv P.m) (scalarBaseCoordinateEquiv P.m).injective
  apply (MvPolynomial.sumRingEquiv (PauliScalar P) (Fin 2) (Fin (2 * P.m))).injective
  change scalarPolynomial P g = _
  have hcomb : MvPolynomial.sumRingEquiv _ _ _ (MvPolynomial.rename (scalarBaseCoordinateEquiv P.m)
        (combinePoly f.1 h.1)) =
      MvPolynomial.C (MvPolynomial.rename (fun i => (baseCoordinateEquiv P.m).symm (.inl i)) f.1) *
        MvPolynomial.X (0 : Fin 2) +
      MvPolynomial.C (MvPolynomial.rename (fun i => (baseCoordinateEquiv P.m).symm (.inr i)) h.1) *
        MvPolynomial.X 1 := by
    have hX' : scalarBaseCoordinateEquiv P.m ∘ embX P.m =
        Sum.inr ∘ fun i => (baseCoordinateEquiv P.m).symm (.inl i) :=
      funext fun i => by simp [scalarBaseCoordinateEquiv, embX]
    have hZ' : scalarBaseCoordinateEquiv P.m ∘ embZ P.m =
        Sum.inr ∘ fun i => (baseCoordinateEquiv P.m).symm (.inr i) :=
      funext fun i => by simp [scalarBaseCoordinateEquiv, embZ]
    simp only [combinePoly, map_add, map_mul, MvPolynomial.rename_X, MvPolynomial.rename_rename, hX', hZ']
    rw [← MvPolynomial.rename_rename, ← MvPolynomial.rename_rename]
    simp only [sumRingEquiv_rename_inr,
      show scalarBaseCoordinateEquiv P.m (alphaVar P.m) = .inl 0 by simp [scalarBaseCoordinateEquiv, alphaVar],
      show scalarBaseCoordinateEquiv P.m (betaVar P.m) = .inl 1 by simp [scalarBaseCoordinateEquiv, betaVar],
      MvPolynomial.sumRingEquiv_X_inl]
    ring
  rw [hcomb]
  obtain ⟨r, t, hlin⟩ := hlin
  have h01 : (Finsupp.single (0 : Fin 2) 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := fun h => by
    simpa using congrArg (fun e : Fin 2 →₀ ℕ => e 0) h
  simp only [hlin, MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
    h01, Ne.symm h01, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add] at hf hh
  change r = MvPolynomial.rename (fun i => (baseCoordinateEquiv P.m).symm (.inl i)) f.1 at hf
  change t = MvPolynomial.rename (fun i => (baseCoordinateEquiv P.m).symm (.inr i)) h.1 at hh
  rw [hlin, hf, hh]

/-! ## Pair embedding and measurement completion -/

private lemma map_mem_polyFunc {K L : Type*} [CommSemiring K] [CommSemiring L]
    {n d : ℕ} (e : K →+* L) (p : Preliminaries.polyFunc n K d) :
    MvPolynomial.map e p.1 ∈ Preliminaries.polyFunc n L d :=
  (MvPolynomial.mem_restrictDegree _ _ _).mpr fun s hs i =>
    (MvPolynomial.mem_restrictDegree _ _ _).mp p.2 s (MvPolynomial.support_map_subset e p.1 hs) i

private def directPolynomialEquiv (P : AdmissibleParams) :
    DirectPolyTuple P.extendedDirectLd ≃ Preliminaries.polyFunc (2 * P.m + 2) (PauliScalar P) P.d where
  toFun g := ⟨MvPolynomial.map (extendedDirectScalarEquiv P).toRingHom (g (0 : Fin 1)).1, map_mem_polyFunc _ _⟩
  invFun p _ := ⟨MvPolynomial.map (extendedDirectScalarEquiv P).symm.toRingHom p.1, map_mem_polyFunc _ _⟩
  left_inv g := funext fun i => by
    have : i = (0 : Fin 1) := Subsingleton.elim _ _; subst this
    exact Subtype.ext ((MvPolynomial.mapEquiv _ (extendedDirectScalarEquiv P)).symm_apply_apply _)
  right_inv p := Subtype.ext ((MvPolynomial.mapEquiv _ (extendedDirectScalarEquiv P)).apply_symm_apply _)

private def directCombinedEmbedding (P : AdmissibleParams) :
    PolyPair P ↪ DirectPolyTuple P.extendedDirectLd :=
  (combinedPolyEmbedding P).trans (directPolynomialEquiv P).symm.toEmbedding

private def directPairMeasurement {P : AdmissibleParams} {ι : Type*}
    [Fintype ι] [DecidableEq ι] (R : DirectPolyMeasTuple P.extendedDirectLd ι)
    (pair₀ : PolyPair P) : Quantum.Measurement (PolyPair P) ι :=
  completedPairMeasurement P (R.postprocess (directPolynomialEquiv P)) pair₀

private lemma directCombinedEmbedding_read (P : AdmissibleParams)
    (x : ExtendedPointQuestion P) (pair : PolyPair P) :
    extendedPolynomialRead P x (directCombinedEmbedding P pair) =
      x.2.1 * evalAt .X x.1.1 pair + x.2.2 * evalAt .Z x.1.2 pair := by
  let u := (directPointExtendedQuestionEquiv P).symm x
  have heval : extendedPolynomialRead P x (directCombinedEmbedding P pair) =
      MvPolynomial.eval (directPointToPauli P u) (combinedPolyEmbedding P pair).1 := by
    have hp := congrArg Subtype.val ((directPolynomialEquiv P).apply_symm_apply (combinedPolyEmbedding P pair))
    change MvPolynomial.map (extendedDirectScalarEquiv P).toRingHom
      (directCombinedEmbedding P pair (0 : Fin 1)).1 = _ at hp
    rw [← hp]
    change extendedDirectScalarEquiv P (MvPolynomial.eval u _) = _
    rw [MvPolynomial.eval_map]
    exact (MvPolynomial.eval₂_comp (extendedDirectScalarEquiv P).toRingHom u _).symm
  rw [heval, combinedPolyEmbedding_eval,
    show x = ((projX (directPointToPauli P u), projZ (directPointToPauli P u)),
      (directPointToPauli P u (alphaVar P.m), directPointToPauli P u (betaVar P.m))) from
      ((directPointExtendedQuestionEquiv P).apply_symm_apply x).symm.trans
        (directPointExtendedQuestionEquiv_apply P u)]

/-! ## Fiber ordered-error transport and mass bounds -/

private lemma placed_fiber_orderedIndicator {P : AdmissibleParams} {ε : ℝ}
    (S : ProjectiveSetting P ε) (p : Placement) (reverse : Bool)
    (x z : Fin P.m → PauliScalar P) (v : Fin 2 → PauliScalar P) (a : PauliScalar P) :
    orderedIndicator
      (S.placedMeasurement p (S.pointMeasExp p.side (if reverse then .Z else .X) x))
      (S.placedMeasurement p (S.pointMeasExp p.side (if reverse then .X else .Z) z))
      (v 0) (v 1) a =
    let y := fiberQuestionEquiv P reverse ((z, x), v)
    S.place p (∑ ab ∈ Finset.univ.filter (fun ab : PauliScalar P × PauliScalar P =>
        y.2.1 * ab.1 + y.2.2 * ab.2 = a),
      if reverse then
        (S.pointMeasExp p.side .Z y.1.2).effect ab.2 * (S.pointMeasExp p.side .X y.1.1).effect ab.1
      else
        (S.pointMeasExp p.side .X y.1.1).effect ab.1 * (S.pointMeasExp p.side .Z y.1.2).effect ab.2) := by
  dsimp only
  rw [S.place_finsetSum, Finset.sum_filter]
  simp only [orderedIndicator, ProjectiveSetting.placedMeasurement_effect]
  cases reverse
  · simp [fiberQuestionEquiv, ProjectiveSetting.place_mul]
  · refine Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun ab => ?_
    simp [fiberQuestionEquiv, add_comm, ProjectiveSetting.place_mul]

private lemma avg_fiber_residual_eq_orderedError {P : AdmissibleParams} {ε : ℝ}
    (S : ProjectiveSetting P ε) (p1 p2 : Placement) (hop : p1.IsOpposite p2)
    (R : DirectPolyMeasTuple P.extendedDirectLd (S.ExpandedLocalSpace p1.side))
    (reverse : Bool) :
    avgOver (uniformDistribution (Fin P.m → PauliScalar P)) (fun z =>
      avgOver (uniformDistribution (Fin P.m → PauliScalar P)) (fun x =>
        avgOver (uniformDistribution (Fin 2 → PauliScalar P)) (fun v =>
          ∑ g, ‖applyOperatorToState (S.place p1 (R.effect g)) S.psiHat -
            applyOperatorToState (orderedIndicator
              (S.placedMeasurement p2 (S.pointMeasExp p2.side (if reverse then .Z else .X) x))
              (S.placedMeasurement p2 (S.pointMeasExp p2.side (if reverse then .X else .Z) z))
              (v 0) (v 1) (extendedPolynomialRead P (fiberQuestionEquiv P reverse ((z, x), v)) g))
              (applyOperatorToState (S.place p1 (R.effect g)) S.psiHat)‖ ^ 2))) =
    extendedPolynomialOrderedError S p1 p2 R reverse := by
  rw [← avgOver_uniform_prod (fun z x => avgOver (uniformDistribution (Fin 2 → PauliScalar P)) _),
    ← avgOver_uniform_prod (fun (zx : (Fin P.m → PauliScalar P) × (Fin P.m → PauliScalar P)) v => _)]
  unfold extendedPolynomialOrderedError
  rw [avgOver_uniform_equiv (fiberQuestionEquiv P reverse).symm]
  refine avgOver_congr _ _ _ fun ⟨⟨z, x⟩, v⟩ => Finset.sum_congr rfl fun g _ => ?_
  rw [placed_fiber_orderedIndicator, placed_residual S p1 p2 hop]; rfl

private def separatedPolynomialMass {P : AdmissibleParams} {ε : ℝ}
    (S : ProjectiveSetting P ε) (p : Placement)
    (R : DirectPolyMeasTuple P.extendedDirectLd (S.ExpandedLocalSpace p.side)) : ℝ := by
  classical
  exact ∑ g ∈ Finset.univ.filter (fun g => ¬ ∃ pair : PolyPair P,
      MvPolynomial.map (extendedDirectScalarEquiv P).toRingHom (g (0 : Fin 1)).1 =
        combinePoly pair.1.1 pair.2.1),
    ‖applyOperatorToState (S.place p (R.effect g)) S.psiHat‖ ^ 2

private lemma separatedPolynomialMass_le_ordered_errors {P : AdmissibleParams} {ε : ℝ}
    (S : ProjectiveSetting P ε) (p1 p2 : Placement) (hop : p1.IsOpposite p2)
    (R : DirectPolyMeasTuple P.extendedDirectLd (S.ExpandedLocalSpace p1.side))
    (hR : Measurement.IsProjective R) :
    separatedPolynomialMass S p1 R ≤
      4 * extendedPolynomialOrderedError S p1 p2 R false +
      2 * extendedPolynomialOrderedError S p1 p2 R true +
      (((12 * P.m * P.d + 4 * P.d + 10 : ℕ) : ℝ) / P.q) := by
  classical
  let ψ := fun g => applyOperatorToState (S.place p1 (R.effect g)) S.psiHat
  have hmass : ∑ g, ‖ψ g‖ ^ 2 = 1 := sum_placed_norm_sq S p1 R hR
  have hcard : Fintype.card (PauliScalar P) = P.q := @FieldModel.card P.q P.model.toFieldModel
  let sNL := Finset.univ.filter (fun g => ¬ ∃ r t : MvPolynomial (Fin (2 * P.m)) (PauliScalar P),
    scalarPolynomial P g = MvPolynomial.C r * MvPolynomial.X 0 + MvPolynomial.C t * MvPolynomial.X 1)
  have hNL : ∑ g ∈ sNL, ‖ψ g‖ ^ 2 ≤ 2 * extendedPolynomialOrderedError S p1 p2 R false +
      2 * (((2 * P.m + 2) * P.d + 1 : ℕ) : ℝ) / P.q := by
    let X := fun u : Fin (2 * P.m) → PauliScalar P =>
      S.placedMeasurement p2 (S.pointMeasExp p2.side .X (fun i => u ((baseCoordinateEquiv P.m).symm (.inl i))))
    let Z := fun u : Fin (2 * P.m) → PauliScalar P =>
      S.placedMeasurement p2 (S.pointMeasExp p2.side .Z (fun i => u ((baseCoordinateEquiv P.m).symm (.inr i))))
    have h := nonlinear_mass_le_ordered_error sNL (scalarPolynomial P)
      (fun g hg => (Finset.mem_filter.mp hg).2) X Z
      (fun _ => S.placedMeasurement_isProjective p2 _ (S.pointMeasExp_isProjective _ _ _))
      (fun _ => S.placedMeasurement_isProjective p2 _ (S.pointMeasExp_isProjective _ _ _)) ψ
    have hdeg : (∑ g ∈ sNL, (((scalarPolynomial P g).support.sup fun e =>
          ((scalarPolynomial P g).coeff e).totalDegree) + max 1 (scalarPolynomial P g).totalDegree + 1 : ℕ) /
          (Fintype.card (PauliScalar P) : ℝ) * ‖ψ g‖ ^ 2) ≤
        (((2 * P.m + 2) * P.d + 1 : ℕ) : ℝ) / P.q := by
      rw [hcard]
      calc _ ≤ ∑ g ∈ sNL, ((((2 * P.m + 2) * P.d + 1 : ℕ) : ℝ) / P.q) * ‖ψ g‖ ^ 2 :=
            Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right (by
                have hd := sumRingEquiv_degrees _ (scalarPolynomial_renamed_exponents P g)
                have h1 : ((scalarPolynomial P g).support.sup fun e =>
                    ((scalarPolynomial P g).coeff e).totalDegree) ≤ 2 * P.m * P.d :=
                  Finset.sup_le fun e _ => hd.1 e
                have h2 : max 1 (scalarPolynomial P g).totalDegree ≤ 2 * P.d :=
                  max_le (by have := P.hd; omega) hd.2
                exact_mod_cast (show _ ≤ (2 * P.m + 2) * P.d + 1 by nlinarith))
                (Nat.cast_nonneg _)) (sq_nonneg _)
        _ ≤ ∑ g, ((((2 * P.m + 2) * P.d + 1 : ℕ) : ℝ) / P.q) * ‖ψ g‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity
        _ = _ := by rw [← Finset.mul_sum, hmass, mul_one]
    have hfull : avgOver (uniformDistribution (Fin (2 * P.m) → PauliScalar P)) (fun u =>
        avgOver (uniformDistribution (Fin 2 → PauliScalar P)) (fun v => ∑ g,
          ‖ψ g - applyOperatorToState (orderedIndicator (X u) (Z u) (v 0) (v 1)
            (MvPolynomial.eval v (MvPolynomial.map (MvPolynomial.eval u) (scalarPolynomial P g)))) (ψ g)‖ ^ 2)) =
        extendedPolynomialOrderedError S p1 p2 R false := by
      rw [← avgOver_uniform_prod (fun u v => ∑ g, _)]
      unfold extendedPolynomialOrderedError
      rw [avgOver_uniform_equiv (scalarBaseQuestionEquiv P).symm]
      refine avgOver_congr _ _ _ fun ⟨u, v⟩ => Finset.sum_congr rfl fun g _ => ?_
      rw [scalarPolynomial_eval]
      have hord : orderedIndicator (X u) (Z u) (v 0) (v 1)
          (extendedPolynomialRead P (scalarBaseQuestionEquiv P (u, v)) g) =
          S.place p2 (∑ ab ∈ Finset.univ.filter (fun ab : PauliScalar P × PauliScalar P =>
            (scalarBaseQuestionEquiv P (u, v)).2.1 * ab.1 +
              (scalarBaseQuestionEquiv P (u, v)).2.2 * ab.2 =
              extendedPolynomialRead P (scalarBaseQuestionEquiv P (u, v)) g),
            (S.pointMeasExp p2.side .X (scalarBaseQuestionEquiv P (u, v)).1.1).effect ab.1 *
              (S.pointMeasExp p2.side .Z (scalarBaseQuestionEquiv P (u, v)).1.2).effect ab.2) := by
        rw [S.place_finsetSum, Finset.sum_filter]
        simp [orderedIndicator, X, Z, scalarBaseQuestionEquiv, Equiv.piCongrLeft_apply,
          ProjectiveSetting.place_mul]
      rw [hord, placed_residual S p1 p2 hop]; rfl
    have herr : avgOver (uniformDistribution (Fin (2 * P.m) → PauliScalar P)) (fun u =>
        avgOver (uniformDistribution (Fin 2 → PauliScalar P)) (fun v => ∑ g ∈ sNL,
          ‖ψ g - applyOperatorToState (orderedIndicator (X u) (Z u) (v 0) (v 1)
            (MvPolynomial.eval v (MvPolynomial.map (MvPolynomial.eval u) (scalarPolynomial P g)))) (ψ g)‖ ^ 2)) ≤
        extendedPolynomialOrderedError S p1 p2 R false := by
      rw [← hfull]
      exact avgOver_mono _ _ _ fun u => avgOver_mono _ _ _ fun v =>
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
    linarith [mul_div_assoc (2 : ℝ) (((2 * P.m + 2) * P.d + 1 : ℕ) : ℝ) P.q]
  have hWV (rev : Bool) :
      ∑ g ∈ Finset.univ.filter (fun g =>
        (∃ r t : MvPolynomial (Fin (2 * P.m)) (PauliScalar P),
          scalarPolynomial P g = MvPolynomial.C r * MvPolynomial.X 0 + MvPolynomial.C t * MvPolynomial.X 1) ∧
        ¬ ∃ r, blockCoefficientPolynomial P g (Finsupp.single (if rev then 0 else 1) 1) rev = MvPolynomial.C r),
        ‖ψ g‖ ^ 2 ≤ 2 * extendedPolynomialOrderedError S p1 p2 R rev +
          2 * (((P.m * P.d + P.m * P.d + 2 : ℕ) : ℝ) / P.q) := by
    let s := Finset.univ.filter (fun g =>
      (∃ r t : MvPolynomial (Fin (2 * P.m)) (PauliScalar P),
        scalarPolynomial P g = MvPolynomial.C r * MvPolynomial.X 0 + MvPolynomial.C t * MvPolynomial.X 1) ∧
      ¬ ∃ r, blockCoefficientPolynomial P g (Finsupp.single (if rev then 0 else 1) 1) rev = MvPolynomial.C r)
    let X := fun x : Fin P.m → PauliScalar P =>
      S.placedMeasurement p2 (S.pointMeasExp p2.side (if rev then .Z else .X) x)
    let Z := fun z : Fin P.m → PauliScalar P =>
      S.placedMeasurement p2 (S.pointMeasExp p2.side (if rev then .X else .Z) z)
    let A := fun z x v g => applyOperatorToState (orderedIndicator (X x) (Z z) (v 0) (v 1)
      (extendedPolynomialRead P (fiberQuestionEquiv P rev ((z, x), v)) g)) (ψ g)
    let B : ℝ := ((P.m * P.d + P.m * P.d + 2 : ℕ) : ℝ) / P.q
    have hnormsum : avgOver (uniformDistribution (Fin P.m → PauliScalar P)) (fun z =>
        avgOver (uniformDistribution (Fin P.m → PauliScalar P)) (fun x =>
          avgOver (uniformDistribution (Fin 2 → PauliScalar P)) (fun v => ∑ g ∈ s, ‖A z x v g‖ ^ 2))) ≤ B := by
      simp_rw [avgOver_finset_sum]
      calc _ ≤ ∑ g ∈ s, B * ‖ψ g‖ ^ 2 := Finset.sum_le_sum fun g hg => by
            obtain ⟨hlin, hnon⟩ := (Finset.mem_filter.mp hg).2
            have hd := sumRingEquiv_degrees _ (blockCoefficientPolynomial_renamed_exponents P g
              (Finsupp.single (if rev then 0 else 1) 1) rev)
            simpa only [A, scalarPolynomial_linear_read_fiber P g hlin, hcard, B] using
              avg_orderedIndicator_norm_sq_le_of_nonconstant _ hnon hd.1 hd.2
                (fun x z => MvPolynomial.eval x (MvPolynomial.map (MvPolynomial.eval z)
                  (blockCoefficientPolynomial P g (Finsupp.single (if rev then 1 else 0) 1) rev)))
                X Z (fun _ => S.placedMeasurement_isProjective p2 _ (S.pointMeasExp_isProjective _ _ _))
                (fun _ => S.placedMeasurement_isProjective p2 _ (S.pointMeasExp_isProjective _ _ _)) (ψ g)
        _ ≤ ∑ g, B * ‖ψ g‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by dsimp [B]; positivity
        _ = B := by rw [← Finset.mul_sum, hmass, mul_one]
    have herr : avgOver (uniformDistribution (Fin P.m → PauliScalar P)) (fun z =>
        avgOver (uniformDistribution (Fin P.m → PauliScalar P)) (fun x =>
          avgOver (uniformDistribution (Fin 2 → PauliScalar P)) (fun v => ∑ g ∈ s, ‖ψ g - A z x v g‖ ^ 2))) ≤
        extendedPolynomialOrderedError S p1 p2 R rev := by
      rw [← avg_fiber_residual_eq_orderedError S p1 p2 hop R rev]
      exact avgOver_mono _ _ _ fun z => avgOver_mono _ _ _ fun x => avgOver_mono _ _ _ fun v =>
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
    have h := avgOver_mono (uniformDistribution (Fin P.m → PauliScalar P)) _ _ fun z =>
      avgOver_mono (uniformDistribution (Fin P.m → PauliScalar P)) _ _ fun x =>
        avgOver_mono (uniformDistribution (Fin 2 → PauliScalar P)) _ _ fun v =>
          sum_mass_le_residual_add_image s ψ (A z x v)
    simp only [avgOver_uniform_const, avgOver_add, avgOver_const_mul] at h
    linarith
  have hsplit : separatedPolynomialMass S p1 R ≤ (∑ g ∈ sNL, ‖ψ g‖ ^ 2) +
      (∑ g ∈ Finset.univ.filter (fun g =>
        (∃ r t : MvPolynomial (Fin (2 * P.m)) (PauliScalar P),
          scalarPolynomial P g = MvPolynomial.C r * MvPolynomial.X 0 + MvPolynomial.C t * MvPolynomial.X 1) ∧
        ¬ ∃ r, blockCoefficientPolynomial P g (Finsupp.single 1 1) false = MvPolynomial.C r), ‖ψ g‖ ^ 2) +
      (∑ g ∈ Finset.univ.filter (fun g =>
        (∃ r t : MvPolynomial (Fin (2 * P.m)) (PauliScalar P),
          scalarPolynomial P g = MvPolynomial.C r * MvPolynomial.X 0 + MvPolynomial.C t * MvPolynomial.X 1) ∧
        ¬ ∃ r, blockCoefficientPolynomial P g (Finsupp.single 0 1) true = MvPolynomial.C r), ‖ψ g‖ ^ 2) := by
    simp only [separatedPolynomialMass, sNL, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun g _ => ?_
    have h0 := sq_nonneg ‖ψ g‖
    by_cases hlin : ∃ r t : MvPolynomial (Fin (2 * P.m)) (PauliScalar P),
        scalarPolynomial P g = MvPolynomial.C r * MvPolynomial.X 0 + MvPolynomial.C t * MvPolynomial.X 1
    · by_cases hX : ∃ r, blockCoefficientPolynomial P g (Finsupp.single 0 1) true = MvPolynomial.C r
      · by_cases hZ : ∃ r, blockCoefficientPolynomial P g (Finsupp.single 1 1) false = MvPolynomial.C r
        · have himg := exists_polyPair_of_scalar_separated P g hlin hX hZ
          simp only [hlin, hX, hZ, not_true_eq_false, and_false, ↓reduceIte, zero_add]
          split_ifs with hout
          · exact le_rfl
          · exact False.elim (hout himg)
        · simp only [hlin, hX, hZ, not_true_eq_false, not_false_eq_true, and_true, and_false,
            ↓reduceIte, zero_add, add_zero]
          split_ifs <;> linarith
      · simp only [hlin, hX, not_true_eq_false, not_false_eq_true, true_and, ↓reduceIte, zero_add]
        split_ifs <;> linarith
    · simp only [hlin, not_false_eq_true, false_and, ↓reduceIte, add_zero]
      split_ifs <;> linarith
  have hZ := hWV false; have hX := hWV true
  simp only [Bool.false_eq_true, ↓reduceIte] at hZ hX
  refine hsplit.trans ((add_le_add (add_le_add hNL hZ) hX).trans_eq ?_)
  push_cast; ring

private lemma directPairMeasurement_consistency_le_ordered_error
    {P : AdmissibleParams} {ε : ℝ}
    (S : ProjectiveSetting P ε) (p1 p2 : Placement) (hop : p1.IsOpposite p2)
    (R : DirectPolyMeasTuple P.extendedDirectLd (S.ExpandedLocalSpace p1.side))
    (hR : Measurement.IsProjective R) (pair₀ : PolyPair P) (reverse : Bool) :
    consistencyDefect (uniformDistribution (Fin P.m → PauliScalar P))
      (fun x a => S.place p1 (((directPairMeasurement R pair₀).postprocess
        (evalAt (if reverse then .Z else .X) x)).effect a))
      (fun x a => S.place p2
        ((S.pointMeasExp p2.side (if reverse then .Z else .X) x).effect a)) S.psiHat ≤
      separatedPolynomialMass S p1 R +
        2 * extendedPolynomialOrderedError S p1 p2 R reverse + 4 / P.q := by
  classical
  let W : PauliKind := if reverse then .Z else .X
  let C := directPairMeasurement R pair₀
  let ψ := fun g => applyOperatorToState (S.place p1 (R.effect g)) S.psiHat
  have hmass : ∑ g, ‖ψ g‖ ^ 2 = 1 := sum_placed_norm_sq S p1 R hR
  have hmem : ∀ g, g ∈ Set.range (directCombinedEmbedding P) ↔
      ∃ pair : PolyPair P, MvPolynomial.map (extendedDirectScalarEquiv P).toRingHom (g (0 : Fin 1)).1 =
        combinePoly pair.1.1 pair.2.1 := fun g =>
    ⟨by rintro ⟨pair, rfl⟩; exact ⟨pair, congrArg Subtype.val ((directPolynomialEquiv P).apply_symm_apply _)⟩,
     by rintro ⟨pair, hp⟩; exact ⟨pair, (directPolynomialEquiv P).injective
          (((directPolynomialEquiv P).apply_symm_apply _).trans (Subtype.ext hp.symm))⟩⟩
  have hretMass : (∑ pair : PolyPair P, ‖ψ (directCombinedEmbedding P pair)‖ ^ 2) =
      1 - separatedPolynomialMass S p1 R := by
    have hgood : Finset.univ.image (directCombinedEmbedding P) =
        Finset.univ.filter (fun g => ∃ pair : PolyPair P,
          MvPolynomial.map (extendedDirectScalarEquiv P).toRingHom (g (0 : Fin 1)).1 =
            combinePoly pair.1.1 pair.2.1) := by
      ext g; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]; exact hmem g
    rw [← Finset.sum_image (f := fun g => ‖ψ g‖ ^ 2) (fun _ _ _ _ h => (directCombinedEmbedding P).injective h), hgood]
    have hsp := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun g => ∃ pair : PolyPair P, MvPolynomial.map (extendedDirectScalarEquiv P).toRingHom (g (0 : Fin 1)).1 =
        combinePoly pair.1.1 pair.2.1) (fun g => ‖ψ g‖ ^ 2)
    rw [hmass] at hsp; exact eq_sub_of_add_eq hsp
  have hretMismatch : avgOver (uniformDistribution (Fin P.m → PauliScalar P)) (fun x =>
        ∑ pair : PolyPair P, ‖applyOperatorToState
          (1 - S.place p2 ((S.pointMeasExp p2.side W x).effect (evalAt W x pair)))
          (ψ (directCombinedEmbedding P pair))‖ ^ 2) ≤
      2 * extendedPolynomialOrderedError S p1 p2 R reverse + 4 / P.q := by
    let X := fun x : Fin P.m → PauliScalar P => S.placedMeasurement p2 (S.pointMeasExp p2.side W x)
    let Z := fun z : Fin P.m → PauliScalar P =>
      S.placedMeasurement p2 (S.pointMeasExp p2.side (if reverse then .X else .Z) z)
    let A := fun z x v g => applyOperatorToState (orderedIndicator (X x) (Z z) (v 0) (v 1)
      (extendedPolynomialRead P (fiberQuestionEquiv P reverse ((z, x), v)) g)) (ψ g)
    have hcard : Fintype.card (PauliScalar P) = P.q := @FieldModel.card P.q P.model.toFieldModel
    have hret1 : ∑ pair, ‖ψ (directCombinedEmbedding P pair)‖ ^ 2 ≤ 1 := by
      rw [hretMass]; exact sub_le_self _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hpoint (z x : Fin P.m → PauliScalar P) :
        (∑ pair : PolyPair P, ‖applyOperatorToState (1 - (X x).effect (evalAt W x pair))
          (ψ (directCombinedEmbedding P pair))‖ ^ 2) ≤
        2 * avgOver (uniformDistribution (Fin 2 → PauliScalar P)) (fun v => ∑ g, ‖ψ g - A z x v g‖ ^ 2) +
          4 / P.q := by
      have hread (v : Fin 2 → PauliScalar P) (pair : PolyPair P) :
          extendedPolynomialRead P (fiberQuestionEquiv P reverse ((z, x), v)) (directCombinedEmbedding P pair) =
          v 0 * evalAt W x pair + v 1 * evalAt (if reverse then .X else .Z) z pair := by
        rw [directCombinedEmbedding_read]; cases reverse <;> simp [W, fiberQuestionEquiv, finTwoArrowEquiv, add_comm]
      have hs := Finset.sum_le_sum (s := Finset.univ) fun pair _ => by
        simpa only [← hread _ pair] using point_mismatch_le_ordered_error (X x) (Z z)
          (S.placedMeasurement_isProjective p2 _ (S.pointMeasExp_isProjective _ _ _))
          (S.placedMeasurement_isProjective p2 _ (S.pointMeasExp_isProjective _ _ _))
          (evalAt W x pair) (evalAt (if reverse then .X else .Z) z pair) (ψ (directCombinedEmbedding P pair))
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← avgOver_sum, hcard] at hs
      have herr : avgOver (uniformDistribution (Fin 2 → PauliScalar P)) (fun v =>
            ∑ pair, ‖ψ (directCombinedEmbedding P pair) - A z x v (directCombinedEmbedding P pair)‖ ^ 2) ≤
          avgOver (uniformDistribution (Fin 2 → PauliScalar P)) (fun v => ∑ g, ‖ψ g - A z x v g‖ ^ 2) :=
        avgOver_mono _ _ _ fun v => by
          rw [← Finset.sum_image (f := fun g => ‖ψ g - A z x v g‖ ^ 2)
            (fun _ _ _ _ h => (directCombinedEmbedding P).injective h)]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
      have hc := mul_le_mul_of_nonneg_left hret1 (show 0 ≤ 4 * (P.q : ℝ)⁻¹ by positivity)
      rw [div_eq_mul_inv]; linarith
    have h := avgOver_mono (uniformDistribution (Fin P.m → PauliScalar P)) _ _ fun z =>
      avgOver_mono (uniformDistribution (Fin P.m → PauliScalar P)) _ _ (hpoint z)
    simp only [avgOver_uniform_const, avgOver_add, avgOver_const_mul] at h
    dsimp only [A, X, Z, ψ, W] at h
    rw [avg_fiber_residual_eq_orderedError S p1 p2 hop R reverse] at h
    simpa only [ProjectiveSetting.placedMeasurement_effect] using h
  have hcons : consistencyDefect (uniformDistribution (Fin P.m → PauliScalar P))
      (fun x a => S.place p1 ((C.postprocess (evalAt W x)).effect a))
      (fun x a => S.place p2 ((S.pointMeasExp p2.side W x).effect a)) S.psiHat ≤
      separatedPolynomialMass S p1 R +
      avgOver (uniformDistribution (Fin P.m → PauliScalar P)) (fun x =>
        ∑ pair : PolyPair P, ‖applyOperatorToState
          (1 - S.place p2 ((S.pointMeasExp p2.side W x).effect (evalAt W x pair)))
          (ψ (directCombinedEmbedding P pair))‖ ^ 2) := by
    have hsub : ∀ (x : Fin P.m → PauliScalar P) (pair : PolyPair P),
        ‖applyOperatorToState (1 - S.place p2 ((S.pointMeasExp p2.side W x).effect (evalAt W x pair)))
          (ψ (directCombinedEmbedding P pair))‖ ^ 2 =
        ‖ψ (directCombinedEmbedding P pair)‖ ^ 2 - stateQForm S.psiHat
          (S.place p1 (R.effect (directCombinedEmbedding P pair)) *
            S.place p2 ((S.pointMeasExp p2.side W x).effect (evalAt W x pair))) := by
      intro x pair
      have hM := S.placedMeasurement_isProjective p2 _ (S.pointMeasExp_isProjective _ W x) (evalAt W x pair)
      have hG := S.placedMeasurement_isProjective p1 R hR (directCombinedEmbedding P pair)
      simp only [ProjectiveSetting.placedMeasurement_effect] at hM hG
      have hcomm := S.place_comm p1 p2 hop (R.effect (directCombinedEmbedding P pair))
        ((S.pointMeasExp p2.side W x).effect (evalAt W x pair))
      rw [MagicSquareRigidity.norm_applyOperatorToState_sq]
      change stateQForm _ _ = _
      rw [hM.one_sub.isSelfAdjoint.isHermitian.eq, hM.one_sub.isIdempotentElem.eq,
        show ∀ (φ : EuclideanSpace ℂ (SixReg P S.toStrategy.ιA S.toStrategy.ιB)) (A B),
          stateQForm φ (A - B) = stateQForm φ A - stateQForm φ B from
          fun _ _ _ => by simp [stateQForm, applyOperatorToState],
        stateQForm_one, ← stateQForm_conjTranspose_mul_mul, hG.isSelfAdjoint.isHermitian.eq,
        mul_assoc, ← hcomm, ← mul_assoc, hG.isIdempotentElem.eq]
    simp_rw [hsub, Finset.sum_sub_distrib, avgOver_sub, avgOver_uniform_const, hretMass]
    have hdiag (x : Fin P.m → PauliScalar P) :
        (∑ a : PauliScalar P, stateQForm S.psiHat
          (S.place p1 ((C.postprocess (evalAt W x)).effect a) *
            S.place p2 ((S.pointMeasExp p2.side W x).effect a))) =
        ∑ pair : PolyPair P, stateQForm S.psiHat
          (S.place p1 (C.effect pair) * S.place p2 ((S.pointMeasExp p2.side W x).effect (evalAt W x pair))) := by
      simp_rw [Measurement.postprocess_effect, S.place_finsetSum, Finset.sum_mul, stateQForm_finset_sum]
      calc _ = ∑ a, ∑ pair ∈ Finset.univ.filter (fun pair => evalAt W x pair = a),
            stateQForm S.psiHat (S.place p1 (C.effect pair) *
              S.place p2 ((S.pointMeasExp p2.side W x).effect (evalAt W x pair))) :=
          Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun pair hp => by rw [(Finset.mem_filter.mp hp).2]
        _ = _ := Finset.sum_fiberwise Finset.univ (evalAt W x) _
    have hret (x : Fin P.m → PauliScalar P) :
        (∑ pair : PolyPair P, stateQForm S.psiHat
          (S.place p1 (R.effect (directCombinedEmbedding P pair)) *
            S.place p2 ((S.pointMeasExp p2.side W x).effect (evalAt W x pair)))) ≤
        ∑ pair : PolyPair P, stateQForm S.psiHat
          (S.place p1 (C.effect pair) * S.place p2 ((S.pointMeasExp p2.side W x).effect (evalAt W x pair))) := by
      refine Finset.sum_le_sum fun pair _ => ?_
      have hplace_add : ∀ A B : Op (S.ExpandedLocalSpace p1.side),
          S.place p1 (A + B) = S.place p1 A + S.place p1 B := fun A B => by
        ext i j; cases p1 <;> simp only [ProjectiveSetting.place, Matrix.add_apply, add_mul, mul_add]
      dsimp only [C, directPairMeasurement]
      rw [completedPairMeasurement_effect, hplace_add, add_mul, stateQForm_add,
        show (combinedPairSubmeasurement P (R.postprocess (directPolynomialEquiv P))).effect pair =
          R.effect (directCombinedEmbedding P pair) by
          simpa only [combinedPairSubmeasurement, directCombinedEmbedding,
            Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.apply_symm_apply] using
            SandwichProduct.postprocess_effect_of_injective R (directPolynomialEquiv P)
              (directPolynomialEquiv P).injective ((directPolynomialEquiv P).symm (combinedPolyEmbedding P pair))]
      refine le_add_of_nonneg_right (stateQForm_nonneg _ (Commute.mul_nonneg ?_
        (S.place_nonneg p2 ((S.pointMeasExp p2.side W x).pos _)) (S.place_comm p1 p2 hop _ _)))
      apply S.place_nonneg; split_ifs
      · exact sub_nonneg.mpr (combinedPairSubmeasurement P _).total_le_one
      · exact le_rfl
    have hb : consistencyDefect (uniformDistribution (Fin P.m → PauliScalar P))
        (fun x a => S.place p1 ((C.postprocess (evalAt W x)).effect a))
        (fun x a => S.place p2 ((S.pointMeasExp p2.side W x).effect a)) S.psiHat ≤
        1 - avgOver (uniformDistribution (Fin P.m → PauliScalar P)) (fun x =>
          ∑ pair : PolyPair P, stateQForm S.psiHat
            (S.place p1 (R.effect (directCombinedEmbedding P pair)) *
              S.place p2 ((S.pointMeasExp p2.side W x).effect (evalAt W x pair)))) := by
      unfold consistencyDefect
      simp_rw [consistency_term_eq_stateQForm]
      have heq (x : Fin P.m → PauliScalar P) := point_defect_eq
        (S.placedMeasurement p1 (C.postprocess (evalAt W x)))
        (S.placedMeasurement p2 (S.pointMeasExp p2.side W x)) S.psiHat
      simp only [ProjectiveSetting.placedMeasurement_effect, S.psiHat_norm, one_pow] at heq
      simp_rw [heq, hdiag]
      simpa only [avgOver_sub, avgOver_uniform_const] using
        avgOver_mono (uniformDistribution (Fin P.m → PauliScalar P)) _ _
          fun x => sub_le_sub_left (hret x) 1
    linarith
  linarith

set_option maxHeartbeats 800000 in
-- Combines direct soundness, projective rounding, and polynomial-pair separation.
/-- There are universal low-degree constants for which supplied point and
extended-line witnesses determine complete projective polynomial-pair
measurements satisfying all four point-consistency bounds. -/
theorem exists_pairWitness_of_points_lines :
    ∃ a b : ℝ, 1 ≤ a ∧ 0 < b ∧ b ≤ 1 ∧
      ∀ (P : AdmissibleParams) (ε δQ δL : ℝ) (S : ProjectiveSetting P ε)
        (points : CombinedPointsWitness S δQ) (_lines : ExtendedLinesWitness S points δL),
      let delta := deltaLd a b
        (directPassingErrorEnvelope (δQ + δL) ((P.m * P.d : ℝ) / P.q))
        P.q (2 * P.m + 2) P.d 1
      let eta := delta + Real.sqrt (220 * Real.rpow delta (1 / 4 : ℝ)) +
        2 * Real.sqrt (2 * delta)
      Nonempty (GlobalPairWitness S (8 * (4 * eta + 8 * δQ) +
        (((12 * P.m * P.d + 4 * P.d + 14 : ℕ) : ℝ) / P.q))) := by
  classical
  refine ⟨pauliBaselineLowDegreeConstant, pauliBaselineLowDegreePower,
    by unfold pauliBaselineLowDegreeConstant; norm_num,
    by unfold pauliBaselineLowDegreePower; norm_num,
    by unfold pauliBaselineLowDegreePower; norm_num, ?_⟩
  intro P ε δQ δL S points lines delta eta
  have hq : 0 < P.q := by obtain ⟨k, _, hk⟩ := P.hq; rw [hk]; positivity
  have hm := P.one_le_m; have hd := P.hd
  have hpos : 0 < directPassingErrorEnvelope (δQ + δL) ((P.m * P.d : ℝ) / P.q) :=
    directPassingErrorEnvelope_pos _ _ (by positivity)
  obtain ⟨A, B, hB, hA, hAB⟩ := direct_ld_soundness_of_k_eq_one_any_strategy_explicit
    P.extendedDirectLd _ rfl hpos (strategy lines) (strategy_value_ge_directPassingErrorEnvelope lines)
  change consistencyDefect _ _ _ _ ≤ delta at hA hB hAB
  have hdelta : 0 ≤ delta := by
    dsimp [delta, deltaLd, pauliBaselineLowDegreeConstant]; positivity
  obtain ⟨RA, RB, hRA, hRB, _, _, htransport⟩ :=
    projective_rounding_preserves_postprocessed_consistency (pairState S) (pairState_norm S) A B delta hdelta hAB
  have hround := htransport (uniformDistribution (Fin P.extendedDirectLd.m → DirectScalarQ P.extendedDirectLd))
    (uniformDistribution_isProbability _) (fun u => evalDirectPolyTupleAt u)
  have hRApt := hround.1 (fun u => ((strategy lines).B (directLdPointQuestionOf P.extendedDirectLd u)).postprocess
    (directLdPointValuesOrZero P.extendedDirectLd)) delta hA
  have hRBpt := hround.2 (fun u => ((strategy lines).A (directLdPointQuestionOf P.extendedDirectLd u)).postprocess
    (directLdPointValuesOrZero P.extendedDirectLd)) delta hB
  rw [← two_mul delta] at hRApt hRBpt
  change consistencyDefect _ _ _ _ ≤ eta at hRApt hRBpt
  have hptScalar (side : PlayerSide) (u : Fin P.extendedDirectLd.m → DirectScalarQ P.extendedDirectLd) :
      (((answerMeasurement lines side (directLdPointQuestionOf P.extendedDirectLd u)).postprocess
        (directLdPointValuesOrZero P.extendedDirectLd)).postprocess
          (fun vals => extendedDirectScalarEquiv P (vals (0 : Fin 1)))) =
        points.extendedQ side (directPointExtendedQuestionEquiv P u).1.1
          (directPointExtendedQuestionEquiv P u).1.2
          (directPointExtendedQuestionEquiv P u).2.1
          (directPointExtendedQuestionEquiv P u).2.2 := by
    rw [directPointExtendedQuestionEquiv_apply]
    simp only [answerMeasurement, directLdPointQuestionOf, Measurement.postprocess_comp,
      pointAnswer, directLdPointValuesOrZero, RingEquiv.apply_symm_apply]
    exact Measurement.ext fun a => by
      change (∑ b ∈ Finset.univ.filter (fun b : PauliScalar P => b = a), _) = _
      erw [Finset.sum_filter, Finset.sum_ite_eq']; simp
  have hreadEq (u : Fin P.extendedDirectLd.m → DirectScalarQ P.extendedDirectLd) :
      extendedPolynomialRead P (directPointExtendedQuestionEquiv P u) =
        fun g => extendedDirectScalarEquiv P (evalDirectPolyTupleAt u g (0 : Fin 1)) :=
    funext fun g => by unfold extendedPolynomialRead; rw [Equiv.symm_apply_apply]
  have hAscalar := (consistencyDefect_postprocess_question_le
    (uniformDistribution (Fin P.extendedDirectLd.m → DirectScalarQ P.extendedDirectLd))
    (fun u => RA.postprocess (evalDirectPolyTupleAt u))
    (fun u => ((strategy lines).B (directLdPointQuestionOf P.extendedDirectLd u)).postprocess
      (directLdPointValuesOrZero P.extendedDirectLd)) (pairState S)
    (fun _ vals => extendedDirectScalarEquiv P (vals (0 : Fin 1)))).trans hRApt
  have hBscalar := (consistencyDefect_postprocess_question_le
    (uniformDistribution (Fin P.extendedDirectLd.m → DirectScalarQ P.extendedDirectLd))
    (fun u => ((strategy lines).A (directLdPointQuestionOf P.extendedDirectLd u)).postprocess
      (directLdPointValuesOrZero P.extendedDirectLd))
    (fun u => RB.postprocess (evalDirectPolyTupleAt u)) (pairState S)
    (fun _ vals => extendedDirectScalarEquiv P (vals (0 : Fin 1)))).trans hRBpt
  change consistencyDefect _ _ _ (pairState S) ≤ eta at hAscalar hBscalar
  dsimp only [strategy] at hAscalar hBscalar
  have hAplaced : consistencyDefect (uniformDistribution (ExtendedPointQuestion P))
      (fun x a => S.place .AA' ((RA.postprocess (extendedPolynomialRead P x)).effect a))
      (fun x a => S.place .BA'' ((points.extendedQ .bob x.1.1 x.1.2 x.2.1 x.2.2).effect a)) S.psiHat ≤ eta := by
    rw [(placed_consistency_pairState S _ (fun x => RA.postprocess (extendedPolynomialRead P x))
      (fun x => points.extendedQ .bob x.1.1 x.1.2 x.2.1 x.2.2)).1,
      ← consistencyDefect_uniform_question_equiv (directPointExtendedQuestionEquiv P)]
    refine le_trans (le_of_eq ?_) hAscalar
    apply consistencyDefect_congr
    · intro u c; apply congrArg (heteroKron · 1)
      erw [Measurement.postprocess_comp, hreadEq u]
    · intro u c; apply congrArg (heteroKron 1 ·)
      erw [hptScalar .bob u]
  have hBplaced : consistencyDefect (uniformDistribution (ExtendedPointQuestion P))
      (fun x a => S.place .BB' ((RB.postprocess (extendedPolynomialRead P x)).effect a))
      (fun x a => S.place .AB'' ((points.extendedQ .alice x.1.1 x.1.2 x.2.1 x.2.2).effect a)) S.psiHat ≤ eta := by
    rw [(placed_consistency_pairState S _ (fun x => points.extendedQ .alice x.1.1 x.1.2 x.2.1 x.2.2)
      (fun x => RB.postprocess (extendedPolynomialRead P x))).2,
      ← consistencyDefect_uniform_question_equiv (directPointExtendedQuestionEquiv P)]
    refine le_trans (le_of_eq ?_) hBscalar
    apply consistencyDefect_congr
    · intro u c; apply congrArg (heteroKron · 1)
      erw [hptScalar .alice u]
    · intro u c; apply congrArg (heteroKron 1 ·)
      erw [Measurement.postprocess_comp, hreadEq u]
  have hord (p1 p2 : Placement) (hop : p1.IsOpposite p2)
      (R : DirectPolyMeasTuple P.extendedDirectLd (S.ExpandedLocalSpace p1.side))
      (hR : Measurement.IsProjective R)
      (hp : consistencyDefect (uniformDistribution (ExtendedPointQuestion P))
        (fun x a => S.place p1 ((R.postprocess (extendedPolynomialRead P x)).effect a))
        (fun x a => S.place p2 ((points.extendedQ p2.side x.1.1 x.1.2 x.2.1 x.2.2).effect a)) S.psiHat ≤ eta)
      (rev : Bool) : extendedPolynomialOrderedError S p1 p2 R rev ≤ 4 * eta + 8 * δQ := by
    have h := points.ordered_dist_le p1 p2 hop R hR (extendedPolynomialRead P) eta hp
    cases rev
    · simpa only [extendedPolynomialOrderedError, Bool.false_eq_true, ↓reduceIte, mul_sub, mul_one, opFamilyDistSq] using h.1
    · simpa only [extendedPolynomialOrderedError, ↓reduceIte, mul_sub, mul_one, opFamilyDistSq] using h.2
  have hordA := hord .AA' .BA'' trivial RA hRA hAplaced
  have hordB := hord .BB' .AB'' trivial RB hRB hBplaced
  have hmassA : separatedPolynomialMass S .AA' RA ≤ 6 * (4 * eta + 8 * δQ) +
      (((12 * P.m * P.d + 4 * P.d + 10 : ℕ) : ℝ) / P.q) := by
    have h1 := separatedPolynomialMass_le_ordered_errors S .AA' .BA'' trivial RA hRA
    linarith [hordA false, hordA true]
  have hmassB : separatedPolynomialMass S .BB' RB ≤ 6 * (4 * eta + 8 * δQ) +
      (((12 * P.m * P.d + 4 * P.d + 10 : ℕ) : ℝ) / P.q) := by
    have h1 := separatedPolynomialMass_le_ordered_errors S .BB' .AB'' trivial RB hRB
    linarith [hordB false, hordB true]
  let pair₀ : PolyPair P := (0, 0)
  have hbound : 6 * (4 * eta + 8 * δQ) + (((12 * P.m * P.d + 4 * P.d + 10 : ℕ) : ℝ) / P.q) +
      2 * (4 * eta + 8 * δQ) + 4 / P.q =
      8 * (4 * eta + 8 * δQ) + (((12 * P.m * P.d + 4 * P.d + 14 : ℕ) : ℝ) / P.q) := by
    push_cast; ring
  refine ⟨{
    Smeas := fun side => match side with
      | .alice => directPairMeasurement RA pair₀
      | .bob => directPairMeasurement RB pair₀
    projective := fun side => by
      cases side <;> exact completedPairMeasurement_projective P _
        (SandwichProduct.postprocess_isProjective _ (by assumption) _) pair₀
    point_consistent_alice := fun W => by
      cases W
      · exact (directPairMeasurement_consistency_le_ordered_error S .AA' .BA'' trivial RA hRA pair₀ false).trans
          (by linarith [hmassA, hordA false, hbound])
      · exact (directPairMeasurement_consistency_le_ordered_error S .AA' .BA'' trivial RA hRA pair₀ true).trans
          (by linarith [hmassA, hordA true, hbound])
    point_consistent_bob := fun W => by
      cases W
      · exact (directPairMeasurement_consistency_le_ordered_error S .BB' .AB'' trivial RB hRB pair₀ false).trans
          (by linarith [hmassB, hordB false, hbound])
      · exact (directPairMeasurement_consistency_le_ordered_error S .BB' .AB'' trivial RB hRB pair₀ true).trans
          (by linarith [hmassB, hordB true, hbound]) }⟩

end

end MIPStarRE.QPBT.ExtendedLineGame
