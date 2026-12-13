module

public import QPBT.Observables.ExpandedPlacement

@[expose] public section

open scoped BigOperators Matrix ComplexOrder

namespace MIPStarRE.QPBT

open MIPStarRE.LDT hiding Measurement
open MIPStarRE.Quantum

noncomputable section

theorem tauObservable_conjTranspose {K ι : Type*} [Field K] [Finite K]
    [DecidableEq K] [Algebra (ZMod 2) K] [Fintype ι] [DecidableEq ι]
    (W : PauliKind) (v : ι → K) :
    (tauObservable W v)ᴴ = tauObservable W v := by
  cases nonempty_fintype K
  rw [tauObservable_eq_sum_pauliProj, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Matrix.conjTranspose_smul, star_phaseSign]
  exact congrArg _ (Matrix.posSemidef_vecMulVec_self_star (pauliVec W e)).isHermitian.eq

theorem tauObservable_conjTranspose_mul_self {K ι : Type*} [Field K]
    [Fintype K] [DecidableEq K] [Algebra (ZMod 2) K] [Fintype ι]
    [DecidableEq ι] (W : PauliKind) (v : ι → K) :
    (tauObservable W v)ᴴ * tauObservable W v = 1 := by
  rw [tauObservable_conjTranspose, tauObservable_sq]

namespace ProjectiveSetting

variable {P : AdmissibleParams} {ε : ℝ}

def tauX (P : AdmissibleParams) (ω : PauliTuple P) : Op (PauliRegister P) :=
  tauObservable .X (fun h => ω.2.2.1 * indicatorVec ω.1 h)

def tauZ (P : AdmissibleParams) (ω : PauliTuple P) : Op (PauliRegister P) :=
  tauObservable .Z (fun h => ω.2.2.2 * indicatorVec ω.2.1 h)

theorem tauX_mul_tauZ_isometry (P : AdmissibleParams) (ω : PauliTuple P) :
    (tauX P ω * tauZ P ω)ᴴ * (tauX P ω * tauZ P ω) = 1 :=
  WinImplications.mul_conjTranspose_mul_self
    (tauObservable_conjTranspose_mul_self _ _) (tauObservable_conjTranspose_mul_self _ _)

def twistedCommutator (S : ProjectiveSetting P ε) (side : PlayerSide) (ω : PauliTuple P) :
    Op (S.LocalSpace side) :=
  S.pointObs side .X ω.2.2.1 ω.1 * S.pointObs side .Z ω.2.2.2 ω.2.1 -
    phaseSign (gammaValue P ω.1 ω.2.1 ω.2.2.1 ω.2.2.2) •
      (S.pointObs side .Z ω.2.2.2 ω.2.1 * S.pointObs side .X ω.2.2.1 ω.1)

theorem expObs_commutator (S : ProjectiveSetting P ε) (side : PlayerSide) (ω : PauliTuple P) :
    S.expObs side .X ω.2.2.1 ω.1 * S.expObs side .Z ω.2.2.2 ω.2.1 -
        S.expObs side .Z ω.2.2.2 ω.2.1 * S.expObs side .X ω.2.2.1 ω.1 =
      heteroKron (S.twistedCommutator side ω) (tauX P ω * tauZ P ω) := by
  have hzx : tauZ P ω * tauX P ω =
      phaseSign (gammaValue P ω.1 ω.2.1 ω.2.2.1 ω.2.2.2) • (tauX P ω * tauZ P ω) := by
    have h : tauX P ω * tauZ P ω =
        phaseSign (gammaValue P ω.1 ω.2.1 ω.2.2.1 ω.2.2.2) • (tauZ P ω * tauX P ω) :=
      tauObservable_X_mul_Z (K := PauliScalar P) _ _
    rw [h, smul_smul, phaseSign_mul_self, one_smul]
  rw [expObs, expObs, heteroKron_mul, heteroKron_mul]
  change heteroKron _ (tauX P ω * tauZ P ω) - heteroKron _ (tauZ P ω * tauX P ω) = _
  rw [hzx, MagicSquareRigidity.heteroKron_smul_right, ← WinImplications.heteroKron_smul_left,
    ← heteroKron_sub_left, twistedCommutator]

theorem place_smul (S : ProjectiveSetting P ε) (p : Placement) (c : ℂ)
    (O : Op (S.ExpandedLocalSpace p.side)) :
    S.place p (c • O) = c • S.place p O := by
  ext i j; cases p <;> simp only [place, Matrix.smul_apply, smul_eq_mul] <;> ring

theorem twisted_commutator_avg_le_explicit :
    ∀ (P : AdmissibleParams) (ε : ℝ) (S : ProjectiveSetting P ε) (side : PlayerSide), 0 ≤ ε →
      avgOver (uniformDistribution (PauliTuple P)) (fun ω =>
        ‖applyOperatorToState (S.placeStrategySide side (S.twistedCommutator side ω))
          S.toStrategy.ψ‖ ^ 2) ≤
        2 * (2 * (1024 * (2 * (Fintype.card PauliEdge : ℝ)) +
              1024 * Real.sqrt (4 * (Fintype.card PauliEdge : ℝ))) +
            (96 * (16 * (Fintype.card PauliEdge : ℝ)) +
              3551040 * (16 * (Fintype.card PauliEdge : ℝ))) + 4) *
            Real.sqrt ε := by
  intro P ε S side hε
  have hcoeff : 0 ≤ (2 * (1024 * (2 * (Fintype.card PauliEdge : ℝ)) +
      1024 * Real.sqrt (4 * (Fintype.card PauliEdge : ℝ))) +
    (96 * (16 * (Fintype.card PauliEdge : ℝ)) +
      3551040 * (16 * (Fintype.card PauliEdge : ℝ))) + 4) * Real.sqrt ε := by positivity
  cases side with
  | alice =>
    have h := WinImplications.point_obs_twisted_commutation_explicit P ε S hε
    rw [WinImplications.opDistSq_eq_avgOver] at h
    refine (le_of_eq (avgOver_congr _ _ _ fun ω => by
      rw [placeStrategySide, twistedCommutator, heteroKron_sub_left,
        WinImplications.heteroKron_smul_left])).trans (by linarith)
  | bob =>
    have h := WinImplications.point_obs_twisted_commutation_interchanged_explicit P ε S hε
    rw [WinImplications.opDistSq_eq_avgOver] at h
    refine (le_of_eq (avgOver_congr _ _ _ fun ω => by
      rw [placeStrategySide, twistedCommutator, heteroKron_sub_right,
        MagicSquareRigidity.heteroKron_smul_right])).trans (by linarith)

end ProjectiveSetting

end

end MIPStarRE.QPBT
