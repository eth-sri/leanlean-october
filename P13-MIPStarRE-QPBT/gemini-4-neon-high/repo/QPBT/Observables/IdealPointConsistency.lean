module

public import QPBT.Observables.ExpandedDefs
public import QPBT.Test.MagicSquareTheorems.PerfectStrategy.Observables

@[expose] public section

open scoped BigOperators Matrix MatrixOrder ComplexOrder

namespace MIPStarRE.QPBT

open MIPStarRE.Quantum

noncomputable section

namespace ProjectiveSetting

open MIPStarRE.LDT hiding Measurement
open DistanceCalculus

variable {P : AdmissibleParams}

theorem tauPointProj_epr_offDiagonal_eq_zero (W : PauliKind) (u : Fin P.m → PauliScalar P) :
    (∑ a : PauliScalar P, ∑ b : PauliScalar P, if a = b then 0 else
      stateQForm (eprState (PauliRegister P))
        (heteroKron (tauPointProj W u a) (tauPointProj W u b))) = 0 := by
  classical
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  split_ifs with hab
  · rfl
  · have hmv : (heteroKron (tauPointProj W u a) (tauPointProj W u b)).mulVec
        (eprState (PauliRegister P)) = 0 := by
      rw [show heteroKron (tauPointProj W u a) (tauPointProj W u b) =
            heteroKron (tauPointProj W u a) (1 : Op (PauliRegister P)) *
              heteroKron (1 : Op (PauliRegister P)) (tauPointProj W u b) by
            rw [heteroKron_mul, mul_one, one_mul],
        ← Matrix.mulVec_mulVec, ← epr_action_eq_of_transpose _ (tauPointProj_transpose W u b),
        Matrix.mulVec_mulVec, heteroKron_mul, tauPointProj_mul_tauPointProj, if_neg hab]
      simp [heteroKron]
    unfold stateQForm applyOperatorToState
    change (inner ℂ (eprState (PauliRegister P))
      ((EuclideanSpace.equiv _ ℂ).symm
        ((heteroKron (tauPointProj W u a) (tauPointProj W u b)).mulVec
          (eprState (PauliRegister P))))).re = 0
    rw [hmv, map_zero, inner_zero_right]; rfl

end ProjectiveSetting

end

end MIPStarRE.QPBT
