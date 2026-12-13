module

public import QPBT.Extraction.EPRProjection

@[expose] public section

open scoped BigOperators Matrix

namespace MIPStarRE.QPBT

open MIPStarRE.Quantum

noncomputable section

namespace Extraction

def eprPartialInner {R V : Type*} [Fintype R] [DecidableEq R]
    [Fintype V] [DecidableEq V] [Nonempty V]
    (ψ : EuclideanSpace ℂ (R × (V × V))) : EuclideanSpace ℂ R :=
  (EuclideanSpace.equiv R ℂ).symm (fun r => ∑ p : V × V, star (eprState V p) * ψ (r, p))

theorem vecTensor_eprPartialInner {R V : Type*} [Fintype R] [DecidableEq R]
    [Fintype V] [DecidableEq V] [Nonempty V] (ψ : EuclideanSpace ℂ (R × (V × V))) :
    vecTensor (eprPartialInner ψ) (eprState V) =
      applyOperatorToState
        (heteroKron (1 : Op R) (Matrix.vecMulVec (fun x => eprState V x)
          (fun y => star (eprState V y)))) ψ := by
  ext x
  change (∑ p : V × V, star (eprState V p) * ψ (x.1, p)) * eprState V x.2 =
    ∑ j : R × (V × V), ((1 : Op R) x.1 j.1 * (eprState V x.2 * star (eprState V j.2))) * ψ j
  conv_rhs => rw [Fintype.sum_prod_type]
  simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul]
  conv_rhs => rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun p _ => by ring

end Extraction

namespace ProjectiveSetting

variable {P : AdmissibleParams} {ε : ℝ} (S : ProjectiveSetting P ε)

open scoped Classical

theorem idealExpState_norm (aux : EuclideanSpace ℂ (ExtractionAuxRegisters P S.toStrategy.ιA S.toStrategy.ιB)) :
    ‖S.idealExpState aux‖ = ‖aux‖ := by
  rw [idealExpState, reindexState_norm_eq, vecTensor_norm_eq, eprState_norm, mul_one]

def extractionEprProjection : Op (SixReg P S.toStrategy.ιA S.toStrategy.ιB) :=
  reindexOp (extractionIdealShuffle P S.toStrategy.ιA S.toStrategy.ιB).symm
    (heteroKron (1 : Op (ExtractionAuxRegisters P S.toStrategy.ιA S.toStrategy.ιB))
      (Matrix.vecMulVec (fun x => eprState (PauliRegister P) x)
        (fun y => star (eprState (PauliRegister P) y))))

def extractionAux0 (θ : EuclideanSpace ℂ (SixReg P S.toStrategy.ιA S.toStrategy.ιB)) :
    EuclideanSpace ℂ (ExtractionAuxRegisters P S.toStrategy.ιA S.toStrategy.ιB) :=
  Extraction.eprPartialInner
    (reindexState (extractionIdealShuffle P S.toStrategy.ιA S.toStrategy.ιB).symm θ)

theorem idealExpState_extractionAux0 (θ : EuclideanSpace ℂ (SixReg P S.toStrategy.ιA S.toStrategy.ιB)) :
    S.idealExpState (S.extractionAux0 θ) = applyOperatorToState S.extractionEprProjection θ := by
  unfold idealExpState extractionAux0
  rw [Extraction.vecTensor_eprPartialInner]
  ext x
  let e := (extractionIdealShuffle P S.toStrategy.ιA S.toStrategy.ιB).symm
  let T := heteroKron (1 : Op (ExtractionAuxRegisters P S.toStrategy.ιA S.toStrategy.ιB))
    (Matrix.vecMulVec (fun x => eprState (PauliRegister P) x) (fun y => star (eprState (PauliRegister P) y)))
  change (T *ᵥ (fun j => θ (e.symm j))) (e x) = ((T.submatrix e e) *ᵥ (fun j => θ j)) x
  exact (congrFun (Matrix.submatrix_mulVec_equiv T (fun j => θ j) e e) x).symm

def extractionAuxReference : EuclideanSpace ℂ (ExtractionAuxRegisters P S.toStrategy.ιA S.toStrategy.ιB) :=
  reindexState prodShuffle (vecTensor S.toStrategy.ψ (eprState (PauliRegister P)))

theorem extractionAuxReference_norm : ‖S.extractionAuxReference‖ = 1 := by
  rw [extractionAuxReference, reindexState_norm_eq, vecTensor_norm_eq, eprState_norm, S.toStrategy.ψ_norm, one_mul]

theorem exists_unit_aux_near_eprProjection
    (θ : EuclideanSpace ℂ (SixReg P S.toStrategy.ιA S.toStrategy.ιB)) (hθ : ‖θ‖ = 1) :
    ∃ aux : EuclideanSpace ℂ (ExtractionAuxRegisters P S.toStrategy.ιA S.toStrategy.ιB),
      ‖aux‖ = 1 ∧ ‖θ - S.idealExpState aux‖ ≤
        2 * ‖θ - applyOperatorToState S.extractionEprProjection θ‖ := by
  set r0 := S.extractionAux0 θ
  set c := ‖θ - applyOperatorToState S.extractionEprProjection θ‖
  have hc : ‖θ - S.idealExpState r0‖ ≤ c := by rw [S.idealExpState_extractionAux0]
  have hgap : |1 - ‖r0‖| ≤ c := by simpa [hθ, S.idealExpState_norm] using (abs_norm_sub_norm_le θ _).trans hc
  by_cases h0 : r0 = 0
  · refine ⟨S.extractionAuxReference, S.extractionAuxReference_norm, (norm_sub_le _ _).trans ?_⟩
    rw [hθ, S.idealExpState_norm, S.extractionAuxReference_norm]
    simp only [h0, norm_zero, sub_zero, abs_one] at hgap; linarith
  · have hN : 0 < ‖r0‖ := norm_pos_iff.mpr h0
    have hsmul (a : ℂ) (v : EuclideanSpace ℂ (ExtractionAuxRegisters P S.toStrategy.ιA S.toStrategy.ιB)) :
        S.idealExpState (a • v) = a • S.idealExpState v := by
      ext p; simp [idealExpState, reindexState, vecTensor, EuclideanSpace.equiv]; ring
    refine ⟨((‖r0‖ : ℝ) : ℂ)⁻¹ • r0, by simp [norm_smul, abs_of_pos hN, inv_mul_cancel₀ hN.ne'], ?_⟩
    have hdiff : ‖S.idealExpState r0 - S.idealExpState (((‖r0‖ : ℝ) : ℂ)⁻¹ • r0)‖ = |1 - ‖r0‖| := by
      rw [hsmul, show S.idealExpState r0 - ((‖r0‖ : ℝ) : ℂ)⁻¹ • S.idealExpState r0 =
          (((1 - ‖r0‖⁻¹ : ℝ) : ℂ)) • S.idealExpState r0 by push_cast; module,
        norm_smul, S.idealExpState_norm, Complex.norm_real, Real.norm_eq_abs]
      calc |1 - ‖r0‖⁻¹| * ‖r0‖ = |1 - ‖r0‖⁻¹| * |‖r0‖| := by rw [abs_of_pos hN]
        _ = |(1 - ‖r0‖⁻¹) * ‖r0‖| := (abs_mul _ _).symm
        _ = |-(1 - ‖r0‖)| := by congr 1; field_simp; ring
        _ = |1 - ‖r0‖| := abs_neg _
    linarith [norm_sub_le_norm_sub_add_norm_sub θ (S.idealExpState r0)
      (S.idealExpState (((‖r0‖ : ℝ) : ℂ)⁻¹ • r0))]

end ProjectiveSetting

end

end MIPStarRE.QPBT
