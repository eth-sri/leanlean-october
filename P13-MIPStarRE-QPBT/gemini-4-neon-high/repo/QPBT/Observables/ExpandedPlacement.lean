module

public import QPBT.Observables.ExpandedDefs
public import QPBT.Observables.WinImplications
public import QPBT.Test.MagicSquareTheorems.PerfectStrategy.Observables

@[expose] public section

set_option synthInstance.maxSize 400

open scoped BigOperators Matrix ComplexOrder

namespace MIPStarRE.QPBT

open MIPStarRE.LDT hiding Measurement
open MIPStarRE.Quantum

noncomputable section

private theorem applyOperatorToState_heteroKron_vecTensor {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A : Op ι) (B : Op κ) (u : EuclideanSpace ℂ ι) (v : EuclideanSpace ℂ κ) :
    applyOperatorToState (heteroKron A B) (vecTensor u v) =
      vecTensor (applyOperatorToState A u) (applyOperatorToState B v) := by
  classical
  ext ⟨i, j⟩
  change (Matrix.mulVec (heteroKron A B) (vecTensor u v).ofLp) (i, j) =
    (Matrix.mulVec A u.ofLp) i * (Matrix.mulVec B v.ofLp) j
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.mulVec, Matrix.mulVec,
    dotProduct, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by
    change A i k * B j l * (u.ofLp k * v.ofLp l) = A i k * u.ofLp k * (B j l * v.ofLp l); ring

private theorem inner_vecTensor {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (u x : EuclideanSpace ℂ ι) (v y : EuclideanSpace ℂ κ) :
    inner ℂ (vecTensor u v) (vecTensor x y) = inner ℂ u x * inner ℂ v y := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct]
  change (∑ p : ι × κ, (x.ofLp p.1 * y.ofLp p.2) * star (u.ofLp p.1 * v.ofLp p.2)) =
    (∑ i : ι, x.ofLp i * star (u.ofLp i)) * ∑ j : κ, y.ofLp j * star (v.ofLp j)
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [star_mul]; ring

theorem stateQForm_vecTensor_heteroKron {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A : Op ι) (B : Op κ) (u : EuclideanSpace ℂ ι) (v : EuclideanSpace ℂ κ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    DistanceCalculus.stateQForm (vecTensor u v) (heteroKron A B) =
      DistanceCalculus.stateQForm u A * DistanceCalculus.stateQForm v B := by
  unfold DistanceCalculus.stateQForm
  have himA : (inner ℂ u (applyOperatorToState A u)).im = 0 :=
    ((Matrix.isSymmetric_toEuclideanLin_iff (A := A)).mpr hA).im_inner_self_apply u
  have himB : (inner ℂ v (applyOperatorToState B v)).im = 0 :=
    ((Matrix.isSymmetric_toEuclideanLin_iff (A := B)).mpr hB).im_inner_self_apply v
  rw [applyOperatorToState_heteroKron_vecTensor, inner_vecTensor, Complex.mul_re, himA, himB]; ring

theorem heteroKron_isHermitian {ι κ : Type*} (A : Op ι) (B : Op κ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (heteroKron A B).IsHermitian := by
  rw [Matrix.IsHermitian, heteroKron, Matrix.kronecker, Matrix.conjTranspose_kronecker, hA.eq, hB.eq]

theorem stateQForm_one_eq_norm_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : EuclideanSpace ℂ ι) :
    DistanceCalculus.stateQForm u (1 : Op ι) = ‖u‖ ^ 2 := by
  unfold DistanceCalculus.stateQForm
  rw [WinImplications.applyOperatorToState_one]
  simpa using inner_self_eq_norm_sq (𝕜 := ℂ) u

namespace ProjectiveSetting

theorem sum_tauPointProj_pair_stateQForm_eprState {P : AdmissibleParams}
    (W : PauliKind) (u : Fin P.m → PauliScalar P) :
    ∑ a : PauliScalar P,
      DistanceCalculus.stateQForm (eprState (PauliRegister P))
        (heteroKron (tauPointProj W u a) (tauPointProj W u a)) = 1 := by
  have hterm (a : PauliScalar P) :
      DistanceCalculus.stateQForm (eprState (PauliRegister P))
          (heteroKron (tauPointProj W u a) (tauPointProj W u a)) =
        DistanceCalculus.stateQForm (eprState (PauliRegister P))
          (heteroKron (tauPointProj W u a) (1 : Op (PauliRegister P))) := by
    unfold DistanceCalculus.stateQForm; congr 2; ext p
    have hmv : (heteroKron (tauPointProj W u a) (tauPointProj W u a)).mulVec
        (eprState (PauliRegister P)) =
      (heteroKron (tauPointProj W u a) 1).mulVec (eprState (PauliRegister P)) := by
      rw [show heteroKron (tauPointProj W u a) (tauPointProj W u a) =
            heteroKron (tauPointProj W u a) 1 * heteroKron 1 (tauPointProj W u a) by
            rw [heteroKron_mul, Matrix.mul_one, Matrix.one_mul],
        ← Matrix.mulVec_mulVec, ← epr_action_eq_of_transpose _ (tauPointProj_transpose W u a),
        Matrix.mulVec_mulVec, heteroKron_mul, Matrix.mul_one, tauPointProj_mul_tauPointProj, if_pos rfl]
    simpa [applyOperatorToState] using congrFun hmv p
  simp_rw [hterm]
  rw [← DistanceCalculus.stateQForm_finset_sum, ← DistanceCalculus.heteroKron_finset_sum_left,
    sum_tauPointProj_eq_one, heteroKron_one_one, stateQForm_one_eq_norm_sq, eprState_norm]
  norm_num

variable {P : AdmissibleParams} {ε : ℝ}

def placeStrategySide (S : ProjectiveSetting P ε) :
    (side : PlayerSide) → Op (S.LocalSpace side) → Op (S.toStrategy.ιA × S.toStrategy.ιB)
  | .alice, T => heteroKron T 1
  | .bob, T => heteroKron 1 T

theorem place_sub (S : ProjectiveSetting P ε) (p : Placement)
    (O₁ O₂ : Op (S.ExpandedLocalSpace p.side)) :
    S.place p (O₁ - O₂) = S.place p O₁ - S.place p O₂ := by
  ext i j; cases p <;> simp only [place, Matrix.sub_apply, sub_mul, mul_sub]

theorem psiHat_eq_reindexState (S : ProjectiveSetting P ε) :
    S.psiHat = reindexState (sixRegShuffle P S.toStrategy.ιA S.toStrategy.ιB)
      (vecTensor (vecTensor S.toStrategy.ψ (eprState (PauliRegister P)))
        (eprState (PauliRegister P))) := rfl

theorem psiHat_norm (S : ProjectiveSetting P ε) : ‖S.psiHat‖ = 1 := by
  rw [psiHat_eq_reindexState, reindexState_norm_eq, vecTensor_norm_eq,
    vecTensor_norm_eq, S.toStrategy.ψ_norm, eprState_norm]
  norm_num

def aaBaBipartition (P : AdmissibleParams) (ιA ιB : Type*) :
    SixReg P ιA ιB ≃
      (ιA × PauliRegister P) ×
        ((ιB × PauliRegister P) × (PauliRegister P × PauliRegister P)) where
  toFun p := ((p.1.1, p.1.2.1), ((p.2.1, p.1.2.2), (p.2.2.1, p.2.2.2)))
  invFun p := ((p.1.1, (p.1.2, p.2.1.2)), (p.2.1.1, (p.2.2.1, p.2.2.2)))
  left_inv p := by cases p; rfl
  right_inv p := by cases p; rfl

def abBbBipartition (P : AdmissibleParams) (ιA ιB : Type*) :
    SixReg P ιA ιB ≃
      (ιA × PauliRegister P) ×
        ((ιB × PauliRegister P) × (PauliRegister P × PauliRegister P)) where
  toFun p := ((p.1.1, p.2.2.2), ((p.2.1, p.2.2.1), (p.1.2.1, p.1.2.2)))
  invFun p := ((p.1.1, (p.2.2.1, p.2.2.2)), (p.2.1.1, (p.2.1.2, p.1.2)))
  left_inv p := by cases p; rfl
  right_inv p := by cases p; rfl

theorem reindexOp_aaBaBipartition_left (S : ProjectiveSetting P ε)
    (O : Op (S.ExpandedLocalSpace .alice)) :
    reindexOp (aaBaBipartition P S.toStrategy.ιA S.toStrategy.ιB)
        (heteroKron O (1 : Op ((S.toStrategy.ιB × PauliRegister P) ×
          (PauliRegister P × PauliRegister P)))) = S.place .AA' O := by
  ext i j
  simp [reindexOp, aaBaBipartition, place, heteroKron, Matrix.kronecker,
    Matrix.kroneckerMap_apply, Matrix.one_apply, LocalSpace, Prod.ext_iff]
  split_ifs <;> simp_all <;> rfl

theorem reindexOp_aaBaBipartition_right (S : ProjectiveSetting P ε)
    (O : Op (S.ExpandedLocalSpace .bob)) :
    reindexOp (aaBaBipartition P S.toStrategy.ιA S.toStrategy.ιB)
        (heteroKron (1 : Op (S.toStrategy.ιA × PauliRegister P))
          (heteroKron O (1 : Op (PauliRegister P × PauliRegister P)))) = S.place .BA'' O := by
  ext i j
  simp [reindexOp, aaBaBipartition, place, heteroKron, Matrix.kronecker,
    Matrix.kroneckerMap_apply, Matrix.one_apply, LocalSpace, Prod.ext_iff]
  split_ifs <;> simp_all <;> rfl

theorem reindexOp_abBbBipartition_left (S : ProjectiveSetting P ε)
    (O : Op (S.ExpandedLocalSpace .alice)) :
    reindexOp (abBbBipartition P S.toStrategy.ιA S.toStrategy.ιB)
        (heteroKron O (1 : Op ((S.toStrategy.ιB × PauliRegister P) ×
          (PauliRegister P × PauliRegister P)))) = S.place .AB'' O := by
  ext i j
  simp [reindexOp, abBbBipartition, place, heteroKron, Matrix.kronecker,
    Matrix.kroneckerMap_apply, Matrix.one_apply, LocalSpace, Prod.ext_iff]
  split_ifs <;> simp_all <;> rfl

theorem reindexOp_abBbBipartition_right (S : ProjectiveSetting P ε)
    (O : Op (S.ExpandedLocalSpace .bob)) :
    reindexOp (abBbBipartition P S.toStrategy.ιA S.toStrategy.ιB)
        (heteroKron (1 : Op (S.toStrategy.ιA × PauliRegister P))
          (heteroKron O (1 : Op (PauliRegister P × PauliRegister P)))) = S.place .BB' O := by
  ext i j
  simp [reindexOp, abBbBipartition, place, heteroKron, Matrix.kronecker,
    Matrix.kroneckerMap_apply, Matrix.one_apply, LocalSpace, Prod.ext_iff]
  split_ifs <;> simp_all <;> rfl

theorem reindexOp_sixRegShuffle_place_AA'_heteroKron (S : ProjectiveSetting P ε)
    (T : Op S.toStrategy.ιA) (V : Op (PauliRegister P)) :
    reindexOp (sixRegShuffle P S.toStrategy.ιA S.toStrategy.ιB)
        (S.place .AA' (heteroKron T V)) =
      heteroKron (heteroKron (heteroKron T (1 : Op S.toStrategy.ιB))
          (heteroKron V (1 : Op (PauliRegister P))))
        (heteroKron (1 : Op (PauliRegister P)) (1 : Op (PauliRegister P))) := by
  ext ⟨⟨⟨iA, iB⟩, iA', iA''⟩, iB', iB''⟩ ⟨⟨⟨jA, jB⟩, jA', jA''⟩, jB', jB''⟩
  simp only [reindexOp, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    place, sixRegShuffle, Equiv.coe_fn_mk, heteroKron, Matrix.kronecker, Matrix.kroneckerMap,
    Matrix.of_apply, Matrix.one_apply]; ring

theorem reindexOp_sixRegShuffle_place_BA''_heteroKron (S : ProjectiveSetting P ε)
    (T : Op S.toStrategy.ιB) (V : Op (PauliRegister P)) :
    reindexOp (sixRegShuffle P S.toStrategy.ιA S.toStrategy.ιB)
        (S.place .BA'' (heteroKron T V)) =
      heteroKron (heteroKron (heteroKron (1 : Op S.toStrategy.ιA) T)
          (heteroKron (1 : Op (PauliRegister P)) V))
        (heteroKron (1 : Op (PauliRegister P)) (1 : Op (PauliRegister P))) := by
  ext ⟨⟨⟨iA, iB⟩, iA', iA''⟩, iB', iB''⟩ ⟨⟨⟨jA, jB⟩, jA', jA''⟩, jB', jB''⟩
  simp only [reindexOp, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    place, sixRegShuffle, Equiv.coe_fn_mk, heteroKron, Matrix.kronecker, Matrix.kroneckerMap,
    Matrix.of_apply, Matrix.one_apply]; ring

theorem reindexOp_sixRegShuffle_place_BB'_heteroKron (S : ProjectiveSetting P ε)
    (T : Op S.toStrategy.ιB) (V : Op (PauliRegister P)) :
    reindexOp (sixRegShuffle P S.toStrategy.ιA S.toStrategy.ιB)
        (S.place .BB' (heteroKron T V)) =
      heteroKron (heteroKron (heteroKron (1 : Op S.toStrategy.ιA) T)
          (heteroKron (1 : Op (PauliRegister P)) (1 : Op (PauliRegister P))))
        (heteroKron V (1 : Op (PauliRegister P))) := by
  ext ⟨⟨⟨iA, iB⟩, iA', iA''⟩, iB', iB''⟩ ⟨⟨⟨jA, jB⟩, jA', jA''⟩, jB', jB''⟩
  simp only [reindexOp, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    place, sixRegShuffle, Equiv.coe_fn_mk, heteroKron, Matrix.kronecker, Matrix.kroneckerMap,
    Matrix.of_apply, Matrix.one_apply]; ring

theorem reindexOp_sixRegShuffle_place_AB''_heteroKron (S : ProjectiveSetting P ε)
    (T : Op S.toStrategy.ιA) (V : Op (PauliRegister P)) :
    reindexOp (sixRegShuffle P S.toStrategy.ιA S.toStrategy.ιB)
        (S.place .AB'' (heteroKron T V)) =
      heteroKron (heteroKron (heteroKron T (1 : Op S.toStrategy.ιB))
          (heteroKron (1 : Op (PauliRegister P)) (1 : Op (PauliRegister P))))
        (heteroKron (1 : Op (PauliRegister P)) V) := by
  ext ⟨⟨⟨iA, iB⟩, iA', iA''⟩, iB', iB''⟩ ⟨⟨⟨jA, jB⟩, jA', jA''⟩, jB', jB''⟩
  simp only [reindexOp, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    place, sixRegShuffle, Equiv.coe_fn_mk, heteroKron, Matrix.kronecker, Matrix.kroneckerMap,
    Matrix.of_apply, Matrix.one_apply]; ring

theorem stateQForm_place_AA'_mul_BA'' (S : ProjectiveSetting P ε)
    (A : Op S.toStrategy.ιA) (B : Op S.toStrategy.ιB) (T : Op (PauliRegister P))
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hT : T.IsHermitian) :
    DistanceCalculus.stateQForm S.psiHat
        (S.place .AA' (heteroKron A T) * S.place .BA'' (heteroKron B T)) =
      DistanceCalculus.stateQForm S.toStrategy.ψ (heteroKron A B) *
        DistanceCalculus.stateQForm (eprState (PauliRegister P)) (heteroKron T T) := by
  have hAB := heteroKron_isHermitian A B hA hB
  have hTT := heteroKron_isHermitian T T hT hT
  rw [psiHat_eq_reindexState, WinImplications.stateQForm_reindexState,
    WinImplications.reindexOp_mul, reindexOp_sixRegShuffle_place_AA'_heteroKron,
    reindexOp_sixRegShuffle_place_BA''_heteroKron]
  simp only [heteroKron_mul, Matrix.mul_one, Matrix.one_mul, heteroKron_one_one]
  rw [stateQForm_vecTensor_heteroKron _ _ _ _ (heteroKron_isHermitian _ _ hAB hTT) Matrix.isHermitian_one,
    stateQForm_vecTensor_heteroKron _ _ _ _ hAB hTT, stateQForm_one_eq_norm_sq, eprState_norm]; ring

theorem stateQForm_place_AB''_mul_BB' (S : ProjectiveSetting P ε)
    (A : Op S.toStrategy.ιA) (B : Op S.toStrategy.ιB) (T : Op (PauliRegister P))
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hT : T.IsHermitian) :
    DistanceCalculus.stateQForm S.psiHat
        (S.place .AB'' (heteroKron A T) * S.place .BB' (heteroKron B T)) =
      DistanceCalculus.stateQForm S.toStrategy.ψ (heteroKron A B) *
        DistanceCalculus.stateQForm (eprState (PauliRegister P)) (heteroKron T T) := by
  have hAB := heteroKron_isHermitian A B hA hB
  have hTT := heteroKron_isHermitian T T hT hT
  rw [psiHat_eq_reindexState, WinImplications.stateQForm_reindexState,
    WinImplications.reindexOp_mul, reindexOp_sixRegShuffle_place_AB''_heteroKron,
    reindexOp_sixRegShuffle_place_BB'_heteroKron]
  simp only [heteroKron_mul, Matrix.mul_one, Matrix.one_mul, heteroKron_one_one]
  rw [stateQForm_vecTensor_heteroKron _ _ _ _ (heteroKron_isHermitian _ _ hAB Matrix.isHermitian_one) hTT,
    stateQForm_vecTensor_heteroKron _ _ _ _ hAB Matrix.isHermitian_one,
    stateQForm_one_eq_norm_sq, eprState_norm]; ring

theorem norm_place_heteroKron_psiHat (S : ProjectiveSetting P ε)
    (p : Placement) (T : Op (S.LocalSpace p.side)) (V : Op (PauliRegister P))
    (hV : Vᴴ * V = 1) :
    ‖applyOperatorToState (S.place p (heteroKron T V)) S.psiHat‖ =
      ‖applyOperatorToState (S.placeStrategySide p.side T) S.toStrategy.ψ‖ := by
  classical
  have hL := MagicSquareRigidity.norm_applyOperatorToState_of_isometry
    (WinImplications.heteroKron_left_isometry (ιB := PauliRegister P) V hV)
  have hR := MagicSquareRigidity.norm_applyOperatorToState_of_isometry
    (WinImplications.heteroKron_right_isometry (ιA := PauliRegister P) V hV)
  rw [psiHat_eq_reindexState, WinImplications.norm_applyOperatorToState_reindexState]
  cases p
  · rw [reindexOp_sixRegShuffle_place_AA'_heteroKron, applyOperatorToState_heteroKron_vecTensor,
      applyOperatorToState_heteroKron_vecTensor, vecTensor_norm_eq, vecTensor_norm_eq,
      heteroKron_one_one, WinImplications.applyOperatorToState_one, hL, eprState_norm]
    simp [placeStrategySide]
  · rw [reindexOp_sixRegShuffle_place_BA''_heteroKron, applyOperatorToState_heteroKron_vecTensor,
      applyOperatorToState_heteroKron_vecTensor, vecTensor_norm_eq, vecTensor_norm_eq,
      heteroKron_one_one, WinImplications.applyOperatorToState_one, hR, eprState_norm]
    simp [placeStrategySide]
  · rw [reindexOp_sixRegShuffle_place_BB'_heteroKron, applyOperatorToState_heteroKron_vecTensor,
      applyOperatorToState_heteroKron_vecTensor, vecTensor_norm_eq, vecTensor_norm_eq,
      heteroKron_one_one, WinImplications.applyOperatorToState_one, hL, eprState_norm]
    simp [placeStrategySide]
  · rw [reindexOp_sixRegShuffle_place_AB''_heteroKron, applyOperatorToState_heteroKron_vecTensor,
      applyOperatorToState_heteroKron_vecTensor, vecTensor_norm_eq, vecTensor_norm_eq,
      heteroKron_one_one, WinImplications.applyOperatorToState_one, hR, eprState_norm]
    simp [placeStrategySide]

end ProjectiveSetting

end

end MIPStarRE.QPBT
