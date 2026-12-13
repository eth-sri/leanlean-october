module

public import QPBT.Games.DistanceTheorems
public import QPBT.Observables.Anticommuting
public import QPBT.Observables.Defs

@[expose] public section

open scoped BigOperators Matrix ComplexOrder

namespace MIPStarRE.QPBT

open MIPStarRE.LDT hiding Measurement
open MIPStarRE.Quantum

noncomputable section

def ProjectiveSetting.swappedState {P : AdmissibleParams} {ε : ℝ}
    (S : ProjectiveSetting P ε) : EuclideanSpace ℂ (S.toStrategy.ιB × S.toStrategy.ιA) :=
  reindexState (Equiv.prodComm S.toStrategy.ιA S.toStrategy.ιB) S.toStrategy.ψ

noncomputable instance pauliQuestionPairFintype (P : AdmissibleParams) :
    Fintype (PauliQuestion P × PauliQuestion P) := Fintype.ofFinite _

noncomputable instance pauliQuestionPairDecidableEq (P : AdmissibleParams) :
    DecidableEq (PauliQuestion P × PauliQuestion P) := Classical.decEq _

noncomputable instance lineDescFintype (P : AdmissibleParams) :
    Fintype (LineDesc P.toLdParams) :=
  Fintype.ofInjective
    (fun l : LineDesc P.toLdParams =>
      match l with
      | .axis b s _ => Sum.inl (b, s)
      | .diagonal b s d _ _ => Sum.inr (b, s, d))
    (fun x y h => by
      cases x <;> cases y <;> simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq] at h
      · rcases h with ⟨rfl, rfl⟩; rfl
      · rcases h with ⟨rfl, rfl, rfl⟩; rfl)

noncomputable instance linePointFintype (P : AdmissibleParams) :
    Fintype (LineDesc P.toLdParams × (Fin P.m → PauliScalar P)) := Fintype.ofFinite _

namespace ProjectiveSetting

variable {P : AdmissibleParams} {ε : ℝ}

def pointMeasOption (S : ProjectiveSetting P ε) (side : PlayerSide) (W : PauliKind)
    (u : Fin P.m → PauliScalar P) : Measurement (Option (PauliScalar P)) (S.LocalSpace side) :=
  (S.pointMeas side W u).postprocess some

def pointTraceMeas (S : ProjectiveSetting P ε) (side : PlayerSide) (W : PauliKind)
    (u : Fin P.m → PauliScalar P) (r : PauliScalar P) : Measurement (ZMod 2) (S.LocalSpace side) :=
  (S.pointMeas side W u).postprocess fun a => fixedBinTrace P.model (a * r)

def pauliEvalMeas (S : ProjectiveSetting P ε) (side : PlayerSide) (W : PauliKind)
    (u : Fin P.m → PauliScalar P) : Measurement (PauliScalar P) (S.LocalSpace side) :=
  (S.pauliMeas side W).postprocess fun h => lowDegreeEnc h u

def pairComponentMeas (S : ProjectiveSetting P ε) (side : PlayerSide) (W : PauliKind)
    (ω : PauliTuple P) : Measurement (ZMod 2) (S.LocalSpace side) :=
  (S.pairMeas side ω.1 ω.2.1 ω.2.2.1 ω.2.2.2).postprocess fun bits =>
    match W with | .X => bits.1 | .Z => bits.2

def msVarBitMeas (S : ProjectiveSetting P ε) (side : PlayerSide) (j : Fin 9)
    (ω : PauliTuple P) : Measurement (ZMod 2) (S.LocalSpace side) :=
  (S.msMeas side (.var j) ω.1 ω.2.1 ω.2.2.1 ω.2.2.2).postprocess msBitOrZero

def msStrategyAt (S : ProjectiveSetting P ε) (ω : PauliTuple P) : Strategy msGame where
  ιA := S.toStrategy.ιA
  ιB := S.toStrategy.ιB
  ψ := S.toStrategy.ψ
  ψ_norm := S.toStrategy.ψ_norm
  A t := S.msMeas .alice t ω.1 ω.2.1 ω.2.2.1 ω.2.2.2
  B t := S.msMeas .bob t ω.1 ω.2.1 ω.2.2.1 ω.2.2.2

def msValueAt (S : ProjectiveSetting P ε) (ω : PauliTuple P) : ℝ := (S.msStrategyAt ω).value

end ProjectiveSetting

end

end MIPStarRE.QPBT
