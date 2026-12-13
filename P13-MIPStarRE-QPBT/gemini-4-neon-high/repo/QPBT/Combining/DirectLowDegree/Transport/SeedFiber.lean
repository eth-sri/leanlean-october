module

public import QPBT.Combining.DirectLowDegree.Transport.Correspondence
public import QPBT.State
public import MIPStarRE.Quantum.FiniteMatrix.BlockDiagonal

@[expose] public section

open scoped BigOperators MatrixOrder Matrix ComplexOrder

namespace MIPStarRE.QPBT

open MIPStarRE.LDT MIPStarRE.Quantum

noncomputable section

def matrixMeasurementTransport {alpha beta iota : Type*}
    [Fintype alpha] [Fintype beta] [Fintype iota] [DecidableEq iota]
    (e : alpha ≃ beta) (M : MIPStarRE.Quantum.Measurement alpha iota) :
    MIPStarRE.Quantum.Measurement beta iota :=
  MIPStarRE.Quantum.Measurement.ofSumEqOne (fun b => M.effect (e.symm b)) (fun b => M.pos (e.symm b))
    ((Equiv.sum_comp e.symm M.effect).trans M.sum_eq_one)

def blockDiagonalMeasurement {alpha iota block : Type*}
    [Fintype alpha] [Fintype iota] [DecidableEq iota] [Fintype block] [DecidableEq block]
    (M : block → MIPStarRE.Quantum.Measurement alpha iota) :
    MIPStarRE.Quantum.Measurement alpha (iota × block) :=
  MIPStarRE.Quantum.Measurement.ofSumEqOne (fun a => Matrix.blockDiagonal fun r => (M r).effect a)
    (fun a => Matrix.blockDiagonal_nonneg _ fun r => (M r).pos a) (by
      ext ⟨i, r⟩ ⟨j, s⟩
      simp only [Matrix.sum_apply, Matrix.blockDiagonal_apply]
      by_cases hrs : r = s
      · subst s; simp only [↓reduceIte]
        have h1 : ∑ x, (M r).effect x i j = (1 : Matrix iota iota ℂ) i j := by
          simpa only [Matrix.sum_apply] using congrFun (congrFun (M r).sum_eq_one i) j
        rw [h1]; simp [Matrix.one_apply]
      · simp [hrs])

@[simp] theorem blockDiagonalMeasurement_effect {alpha iota block : Type*}
    [Fintype alpha] [Fintype iota] [DecidableEq iota] [Fintype block] [DecidableEq block]
    (M : block → MIPStarRE.Quantum.Measurement alpha iota) (a : alpha) :
    (blockDiagonalMeasurement M).effect a = Matrix.blockDiagonal (fun r => (M r).effect a) := rfl

def seedFiberLiftedState {G : Game} (S : Strategy G) (L : LdParams) :
    EuclideanSpace ℂ ((S.ιA × Fin (L.q / L.m)) × (S.ιB × Fin (L.q / L.m))) :=
  letI : Nonempty (Fin (L.q / L.m)) := Fin.pos_iff_nonempty.mp L.seedFiberCard_pos
  reindexState prodShuffle (vecTensor S.ψ (eprState (Fin (L.q / L.m))))

theorem seedFiberLiftedState_apply {G : Game} (S : Strategy G) (L : LdParams)
    (i : S.ιA) (j : S.ιB) (r s : Fin (L.q / L.m)) :
    seedFiberLiftedState S L ((i, r), (j, s)) =
      if r = s then S.ψ (i, j) * (Real.sqrt (Fintype.card (Fin (L.q / L.m)) : ℝ) : ℂ)⁻¹ else 0 := by
  let _ : Nonempty (Fin (L.q / L.m)) := Fin.pos_iff_nonempty.mp L.seedFiberCard_pos
  simp [seedFiberLiftedState, reindexState, vecTensor, eprState, prodShuffle]

def seededLdQuestion (L : LdParams) (q : DirectLdQuestion L.toDirectLdParams)
    (residue : Fin (L.q / L.m)) : LdQuestion L :=
  (q.1, ldCL L q.1 (ldSpaceOfDirectResidue L q.2 residue))

def ldStrategyToDirect (L : LdParams) (S : Strategy (ldGame L)) :
    Strategy (directLdGame L.toDirectLdParams) where
  ιA := S.ιA × Fin (L.q / L.m); ιB := S.ιB × Fin (L.q / L.m)
  ψ := seedFiberLiftedState S L
  ψ_norm := by
    let _ : Nonempty (Fin (L.q / L.m)) := Fin.pos_iff_nonempty.mp L.seedFiberCard_pos
    rw [seedFiberLiftedState, reindexState_norm_eq, vecTensor_norm_eq, S.ψ_norm, eprState_norm, one_mul]
  A q := blockDiagonalMeasurement fun r =>
    matrixMeasurementTransport (ldDirectAnswerEquiv L) (S.A (seededLdQuestion L q r))
  B q := blockDiagonalMeasurement fun r =>
    matrixMeasurementTransport (ldDirectAnswerEquiv L) (S.B (seededLdQuestion L q r))

theorem ldStrategyToDirect_isProjective (L : LdParams) (S : Strategy (ldGame L)) (hS : S.IsProjective) :
    (ldStrategyToDirect L S).IsProjective := by
  have hbd : ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
      (M : LdQuestion L → MIPStarRE.Quantum.Measurement (LdAnswer L) ι),
      (∀ q, MIPStarRE.QPBT.Measurement.IsProjective (M q)) →
      ∀ q, MIPStarRE.QPBT.Measurement.IsProjective
        (blockDiagonalMeasurement fun r =>
          matrixMeasurementTransport (ldDirectAnswerEquiv L) (M (seededLdQuestion L q r))) :=
    fun M hM q a =>
      ⟨by change Matrix.blockDiagonal (fun r => (M (seededLdQuestion L q r)).effect ((ldDirectAnswerEquiv L).symm a)) *
            Matrix.blockDiagonal (fun r => (M (seededLdQuestion L q r)).effect ((ldDirectAnswerEquiv L).symm a)) = _
          rw [← Matrix.blockDiagonal_mul]; exact congrArg Matrix.blockDiagonal (funext fun r =>
            (hM _ ((ldDirectAnswerEquiv L).symm a)).isIdempotentElem.eq),
       by change (Matrix.blockDiagonal (fun r => (M (seededLdQuestion L q r)).effect ((ldDirectAnswerEquiv L).symm a)))ᴴ = _
          rw [Matrix.blockDiagonal_conjTranspose]; exact congrArg Matrix.blockDiagonal (funext fun r =>
            (hM _ ((ldDirectAnswerEquiv L).symm a)).isSelfAdjoint.star_eq)⟩
  exact ⟨hbd S.A hS.1, hbd S.B hS.2⟩

end

end MIPStarRE.QPBT
