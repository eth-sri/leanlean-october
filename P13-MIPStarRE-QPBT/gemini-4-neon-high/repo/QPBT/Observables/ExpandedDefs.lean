module

public import QPBT.Algebra.PauliTheorems
public import QPBT.Observables.Defs

@[expose] public section

open scoped BigOperators Matrix MatrixOrder ComplexOrder

namespace MIPStarRE.QPBT

open MIPStarRE.LDT hiding Measurement
open MIPStarRE.Quantum
open MIPStarRE.LDT.Preliminaries

noncomputable section

abbrev SixReg (P : AdmissibleParams) (ιA ιB : Type*) :=
  (ιA × (PauliRegister P × PauliRegister P)) × (ιB × (PauliRegister P × PauliRegister P))

noncomputable instance sixRegDecidableEq (P : AdmissibleParams) (ιA ιB : Type*) :
    DecidableEq (SixReg P ιA ιB) := Classical.decEq _

def sixRegShuffle (P : AdmissibleParams) (ιA ιB : Type*) :
    (((ιA × ιB) × (PauliRegister P × PauliRegister P)) ×
        (PauliRegister P × PauliRegister P)) ≃ SixReg P ιA ιB where
  toFun p := ((p.1.1.1, (p.1.2.1, p.1.2.2)), (p.1.1.2, (p.2.1, p.2.2)))
  invFun p := (((p.1.1, p.2.1), (p.1.2.1, p.1.2.2)), (p.2.2.1, p.2.2.2))
  left_inv p := by cases p; rfl
  right_inv p := by cases p; rfl

inductive Placement where
  | AA' | BA'' | BB' | AB''
  deriving DecidableEq, Repr, Inhabited

instance instFintypePlacement : Fintype Placement :=
  ⟨{.AA', .BA'', .BB', .AB''}, fun p => by cases p <;> simp⟩

@[reducible] def Placement.side : Placement → PlayerSide
  | .AA' | .AB'' => .alice
  | .BA'' | .BB' => .bob

namespace ProjectiveSetting

variable {P : AdmissibleParams} {ε : ℝ}

abbrev ExpandedLocalSpace (S : ProjectiveSetting P ε) (side : PlayerSide) :=
  S.LocalSpace side × PauliRegister P

def psiHat (S : ProjectiveSetting P ε) :
    EuclideanSpace ℂ (SixReg P S.toStrategy.ιA S.toStrategy.ιB) := by
  classical
  exact reindexState (sixRegShuffle P S.toStrategy.ιA S.toStrategy.ιB)
    (vecTensor (vecTensor S.toStrategy.ψ (eprState (PauliRegister P)))
      (eprState (PauliRegister P)))

def place (S : ProjectiveSetting P ε) (p : Placement)
    (O : Op (S.ExpandedLocalSpace p.side)) :
    Op (SixReg P S.toStrategy.ιA S.toStrategy.ιB) :=
  fun i j =>
    match p with
    | .AA' =>
        O (i.1.1, i.1.2.1) (j.1.1, j.1.2.1) *
          (1 : Op (PauliRegister P)) i.1.2.2 j.1.2.2 *
          (1 : Op S.toStrategy.ιB) i.2.1 j.2.1 *
          (1 : Op (PauliRegister P)) i.2.2.1 j.2.2.1 *
          (1 : Op (PauliRegister P)) i.2.2.2 j.2.2.2
    | .BA'' =>
        (1 : Op S.toStrategy.ιA) i.1.1 j.1.1 *
          (1 : Op (PauliRegister P)) i.1.2.1 j.1.2.1 *
          O (i.2.1, i.1.2.2) (j.2.1, j.1.2.2) *
          (1 : Op (PauliRegister P)) i.2.2.1 j.2.2.1 *
          (1 : Op (PauliRegister P)) i.2.2.2 j.2.2.2
    | .BB' =>
        (1 : Op S.toStrategy.ιA) i.1.1 j.1.1 *
          (1 : Op (PauliRegister P)) i.1.2.1 j.1.2.1 *
          (1 : Op (PauliRegister P)) i.1.2.2 j.1.2.2 *
          O (i.2.1, i.2.2.1) (j.2.1, j.2.2.1) *
          (1 : Op (PauliRegister P)) i.2.2.2 j.2.2.2
    | .AB'' =>
        O (i.1.1, i.2.2.2) (j.1.1, j.2.2.2) *
          (1 : Op (PauliRegister P)) i.1.2.1 j.1.2.1 *
          (1 : Op (PauliRegister P)) i.1.2.2 j.1.2.2 *
          (1 : Op S.toStrategy.ιB) i.2.1 j.2.1 *
          (1 : Op (PauliRegister P)) i.2.2.1 j.2.2.1

def expObs (S : ProjectiveSetting P ε) (side : PlayerSide)
    (W : PauliKind) (r : PauliScalar P) (u : Fin P.m → PauliScalar P) :
    Op (S.ExpandedLocalSpace side) :=
  heteroKron (S.pointObs side W r u) (tauObservable W (fun h => r * indicatorVec u h))

def expPointOp (S : ProjectiveSetting P ε) (side : PlayerSide)
    (W : PauliKind) (u : Fin P.m → PauliScalar P) (a : PauliScalar P) :
    Op (S.ExpandedLocalSpace side) :=
  averageOperatorOverDistribution (uniformDistribution (PauliScalar P)) fun r =>
    phaseSign (fixedBinTrace P.model (a * r)) • S.expObs side W r u

def tauPointProj (W : PauliKind) (u : Fin P.m → PauliScalar P) (a : PauliScalar P) :
    Op (PauliRegister P) :=
  ∑ h ∈ Finset.univ.filter (fun h : PauliRegister P => dotProduct h (indicatorVec u) = a),
    pauliProj W h

theorem tauPointProj_transpose (W : PauliKind) (u : Fin P.m → PauliScalar P) (a : PauliScalar P) :
    (tauPointProj W u a)ᵀ = tauPointProj W u a := by
  classical simp only [tauPointProj, Matrix.transpose_sum, pauliProj_transpose]

theorem tauPointProj_mul_tauPointProj (W : PauliKind) (u : Fin P.m → PauliScalar P)
    (a b : PauliScalar P) :
    tauPointProj W u a * tauPointProj W u b = if a = b then tauPointProj W u a else 0 := by
  classical
  unfold tauPointProj
  rw [Finset.sum_mul]; simp_rw [Finset.mul_sum, pauliProj_mul_pauliProj]
  split_ifs with hab
  · subst hab
    refine Finset.sum_congr rfl fun e he => ?_
    rw [Finset.sum_ite_eq]; simp [he]
  · refine Finset.sum_eq_zero fun e he => Finset.sum_eq_zero fun f hf => ?_
    rw [if_neg]; rintro rfl
    exact hab ((Finset.mem_filter.mp he).2.symm.trans (Finset.mem_filter.mp hf).2)

private theorem heteroKron_sum_sum {α β ι κ : Type*} [Fintype α] [Fintype β]
    (A : α → Op ι) (B : β → Op κ) :
    heteroKron (∑ x, A x) (∑ y, B y) = ∑ x, ∑ y, heteroKron (A x) (B y) := by
  rw [DistanceCalculus.heteroKron_finset_sum_left]
  simp only [DistanceCalculus.heteroKron_finset_sum_right]

theorem expPointOp_eq_convolution (S : ProjectiveSetting P ε) (side : PlayerSide)
    (W : PauliKind) (u : Fin P.m → PauliScalar P) (a : PauliScalar P) :
    S.expPointOp side W u a =
      ∑ p ∈ Finset.univ.filter (fun p : PauliScalar P × PauliScalar P => p.1 + p.2 = a),
        heteroKron ((S.pointMeas side W u).effect p.1) (tauPointProj W u p.2) := by
  classical
  haveI : CharP (PauliScalar P) 2 :=
    (Algebra.charP_iff (ZMod 2) (PauliScalar P) 2).mp (ZMod.charP 2)
  have htr : ∀ x y : PauliScalar P,
      phaseSign (fixedBinTrace P.model x) * phaseSign (fixedBinTrace P.model y) =
        phaseSign (fixedBinTrace P.model (x + y)) := fun x y => by
    rw [fixedBinTrace, map_add]; exact (phaseSign_add _ _).symm
  have havg3 : ∀ (x y : PauliScalar P) (A : Op (S.ExpandedLocalSpace side)),
      averageOperatorOverDistribution (uniformDistribution (PauliScalar P))
        (fun r => phaseSign (fixedBinTrace P.model (a * r)) •
          (phaseSign (fixedBinTrace P.model (x * r)) •
            (phaseSign (fixedBinTrace P.model (y * r)) • A))) =
        if x + y = a then A else 0 := by
    intro x y A
    have hzero : a + x + y = 0 ↔ x + y = a := by
      rw [add_assoc, CharTwo.add_eq_zero, eq_comm]
    rw [averageOperatorOverDistribution_congr _ _ _ fun r => by
        rw [smul_smul, smul_smul, htr, htr, ← add_mul, ← add_mul],
      averageOperatorOverDistribution_smul_const]
    simp only [uniformDistribution, Distribution.uniformOnFinset, Finset.mem_univ, if_true,
      Finset.card_univ, ← Finset.mul_sum]
    have havg : (𝔼 r : PauliScalar P, phaseSign (fixedBinTrace P.model ((a + x + y) * r))) =
        if a + x + y = 0 then (1 : ℂ) else 0 := by
      simpa only [fixedBinTrace, phaseSign_eq_ffChar, ffChar_apply, mul_comm (a + x + y)] using
        (fourier_fact_scalar (p := 2) (F := PauliScalar P) (a + x + y))
    rw [Fintype.expect_eq_sum_div_card] at havg
    have hcoeff : ((1 / (Fintype.card (PauliScalar P) : ℝ) : ℝ) : ℂ) *
        (∑ r : PauliScalar P, phaseSign (fixedBinTrace P.model ((a + x + y) * r))) =
        if a + x + y = 0 then 1 else 0 := by
      push_cast; simpa only [one_div, div_eq_mul_inv, one_mul, mul_comm] using havg
    rw [hcoeff, if_congr hzero rfl rfl]
    split_ifs <;> simp
  have hdot : ∀ (r : PauliScalar P) (e : PauliRegister P),
      dotProduct (fun h => r * indicatorVec u h) e = dotProduct e (indicatorVec u) * r := fun r e => by
    change dotProduct (r • indicatorVec u) e = _
    rw [smul_dotProduct, dotProduct_comm, smul_eq_mul, mul_comm]
  rw [expPointOp]
  simp only [expObs, pointObs, tauObservable_eq_sum_pauliProj, hdot]
  calc
    _ = averageOperatorOverDistribution (uniformDistribution (PauliScalar P)) (fun r =>
        ∑ x, ∑ e, phaseSign (fixedBinTrace P.model (a * r)) •
          (phaseSign (fixedBinTrace P.model (x * r)) •
            (phaseSign (fixedBinTrace P.model (dotProduct e (indicatorVec u) * r)) •
              heteroKron ((S.pointMeas side W u).effect x) (pauliProj W e)))) := by
        refine averageOperatorOverDistribution_congr _ _ _ fun r => ?_
        rw [heteroKron_sum_sum]
        simp_rw [show ∀ (c d : ℂ) (A : Op (S.LocalSpace side)) (B : Op (PauliRegister P)),
          heteroKron (c • A) (d • B) = c • (d • heteroKron A B) from fun c d A B => by
            unfold heteroKron Matrix.kronecker; rw [Matrix.smul_kronecker, Matrix.kronecker_smul],
          Finset.smul_sum]; rfl
    _ = ∑ x, ∑ e, if x + dotProduct e (indicatorVec u) = a then
          heteroKron ((S.pointMeas side W u).effect x) (pauliProj W e) else 0 := by
        rw [averageOperatorOverDistribution_sum]
        simp_rw [averageOperatorOverDistribution_sum, havg3]
    _ = _ := by
        simp only [tauPointProj]
        rw [Finset.sum_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_fiberwise Finset.univ (fun e : PauliRegister P => dotProduct e (indicatorVec u))]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hxy : x + y = a
        · rw [if_pos hxy, DistanceCalculus.heteroKron_finset_sum_right]
          exact Finset.sum_congr rfl fun e he => by rw [if_pos ((Finset.mem_filter.mp he).2 ▸ hxy)]
        · rw [if_neg hxy]
          exact Finset.sum_eq_zero fun e he => if_neg (fun heq => hxy ((Finset.mem_filter.mp he).2 ▸ heq))

theorem tauPointProj_nonneg (W : PauliKind) (u : Fin P.m → PauliScalar P) (a : PauliScalar P) :
    0 ≤ tauPointProj W u a := by
  classical exact Finset.sum_nonneg fun e _ => Matrix.nonneg_iff_posSemidef.mpr (posSemidef_pauliProj W e)

theorem sum_tauPointProj_eq_one (W : PauliKind) (u : Fin P.m → PauliScalar P) :
    ∑ a, tauPointProj W u a = 1 := by
  classical
  rw [show (∑ a, tauPointProj W u a) = ∑ e : PauliRegister P, pauliProj W e from
    Finset.sum_fiberwise Finset.univ (fun e => dotProduct e (indicatorVec u)) (fun e => pauliProj W e)]
  exact sum_pauliProj_eq_one W

def tauPointMeas (W : PauliKind) (u : Fin P.m → PauliScalar P) :
    Measurement (PauliScalar P) (PauliRegister P) :=
  Measurement.ofSumEqOne (tauPointProj W u) (tauPointProj_nonneg W u) (sum_tauPointProj_eq_one W u)

def pointTauMeas (S : ProjectiveSetting P ε) (side : PlayerSide)
    (W : PauliKind) (u : Fin P.m → PauliScalar P) :
    Measurement (PauliScalar P × PauliScalar P) (S.ExpandedLocalSpace side) :=
  Measurement.ofSumEqOne
    (fun p => heteroKron ((S.pointMeas side W u).effect p.1) ((tauPointMeas W u).effect p.2))
    (fun p => Quantum.kronecker_nonneg ((S.pointMeas side W u).pos p.1) ((tauPointMeas W u).pos p.2))
    (by
      rw [Fintype.sum_prod_type]
      change ∑ x, ∑ y, heteroKron ((S.pointMeas side W u).effect x) (tauPointProj W u y) = 1
      rw [← heteroKron_sum_sum, (S.pointMeas side W u).sum_eq_one, sum_tauPointProj_eq_one]
      exact Matrix.one_kronecker_one)

theorem expPointOp_sum_eq_one (S : ProjectiveSetting P ε) (side : PlayerSide)
    (W : PauliKind) (u : Fin P.m → PauliScalar P) :
    ∑ a, S.expPointOp side W u a = 1 := by
  simp_rw [expPointOp_eq_convolution]
  let f : PauliScalar P × PauliScalar P → PauliScalar P := fun p => p.1 + p.2
  let A : PauliScalar P × PauliScalar P → Op (S.ExpandedLocalSpace side) := fun p =>
    heteroKron ((S.pointMeas side W u).effect p.1) (tauPointProj W u p.2)
  calc
    (∑ a, ∑ p ∈ Finset.univ.filter (fun p => f p = a), A p) = ∑ p, A p :=
      Finset.sum_fiberwise Finset.univ f A
    _ = heteroKron (∑ x, (S.pointMeas side W u).effect x) (∑ y, tauPointProj W u y) := by
      rw [Fintype.sum_prod_type]; exact (heteroKron_sum_sum _ _).symm
    _ = 1 := by
      rw [(S.pointMeas side W u).sum_eq_one, sum_tauPointProj_eq_one (P := P)]
      exact Matrix.one_kronecker_one

def pointMeasExp (S : ProjectiveSetting P ε) (side : PlayerSide)
    (W : PauliKind) (u : Fin P.m → PauliScalar P) :
    Measurement (PauliScalar P) (S.ExpandedLocalSpace side) :=
  Measurement.ofSumEqOne (S.expPointOp side W u)
    (fun a => by
      rw [expPointOp_eq_convolution]
      exact Finset.sum_nonneg fun p _ =>
        Quantum.kronecker_nonneg ((S.pointMeas side W u).pos p.1) (tauPointProj_nonneg W u p.2))
    (S.expPointOp_sum_eq_one side W u)

theorem pointMeasExp_effect_eq_pointTauMeas_postprocess
    (S : ProjectiveSetting P ε) (side : PlayerSide) (W : PauliKind)
    (u : Fin P.m → PauliScalar P) (a : PauliScalar P) :
    (S.pointMeasExp side W u).effect a =
      ((S.pointTauMeas side W u).postprocess (fun p => p.1 + p.2)).effect a := by
  change S.expPointOp side W u a = _
  rw [Measurement.postprocess_effect]
  exact expPointOp_eq_convolution S side W u a

theorem pointMeasExp_isProjective (S : ProjectiveSetting P ε) (side : PlayerSide)
    (W : PauliKind) (u : Fin P.m → PauliScalar P) :
    MIPStarRE.QPBT.Measurement.IsProjective (S.pointMeasExp side W u) := by
  classical
  intro a
  refine isStarProjection_iff'.2 ⟨?_, ?_⟩
  · let D := uniformDistribution (PauliScalar P)
    let F : PauliScalar P → Op (S.ExpandedLocalSpace side) := fun r =>
      phaseSign (fixedBinTrace P.model (a * r)) • S.expObs side W r u
    have hexpMul : ∀ r s, S.expObs side W r u * S.expObs side W s u = S.expObs side W (r + s) u := fun r s => by
      rw [expObs, expObs, heteroKron_mul, pointObs_mul, tauObservable_mul]
      congr 2; funext h; simp only [Pi.add_apply]; ring
    change averageOperatorOverDistribution D F * averageOperatorOverDistribution D F =
      averageOperatorOverDistribution D F
    calc
      _ = averageOperatorOverDistribution D (fun r => F r * averageOperatorOverDistribution D F) := by
          simpa using (averageOperatorOverDistribution_mul_left_right D 1
            (averageOperatorOverDistribution D F) F).symm
      _ = averageOperatorOverDistribution D (fun r => averageOperatorOverDistribution D (fun s => F r * F s)) :=
          averageOperatorOverDistribution_congr _ _ _ fun r => by
            simpa using (averageOperatorOverDistribution_mul_left_right D (F r) 1 F).symm
      _ = averageOperatorOverDistribution D (fun r => averageOperatorOverDistribution D (fun s => F (r + s))) :=
          averageOperatorOverDistribution_congr _ _ _ fun r =>
            averageOperatorOverDistribution_congr _ _ _ fun s => by
              dsimp only [F]
              rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hexpMul]
              congr 1; rw [mul_add, fixedBinTrace, map_add, phaseSign_add]
      _ = averageOperatorOverDistribution D (fun _ => averageOperatorOverDistribution D F) :=
          averageOperatorOverDistribution_congr _ _ _ fun r =>
            (averageOperatorOverDistribution_uniform_equiv (Equiv.addLeft r).symm F).symm
      _ = _ := averageOperatorOverDistribution_const_of_isProbability D
          (uniformDistribution_isProbability (PauliScalar P)) _
  · rw [Matrix.star_eq_conjTranspose]
    exact (Matrix.nonneg_iff_posSemidef.mp ((S.pointMeasExp side W u).pos a)).isHermitian.eq

end ProjectiveSetting

end

end MIPStarRE.QPBT
