module

public import QPBT.Test.SoundnessDefs
public import QPBT.Test.MagicSquareTheorems.Rigidity.GroundSlice
public import QPBT.Games.MeasurementCompression
public import QPBT.Combining.RootErrorBounds
public import QPBT.Combining.ActualErrorBounds
public import QPBT.Extraction.SourceUnitary
public import QPBT.Observables.WinImplications.LowDegree
public import QPBT.Observables.WinImplications.Interchange

@[expose] public section

open scoped BigOperators Matrix MatrixOrder ComplexOrder

namespace MIPStarRE.QPBT

open MIPStarRE.LDT hiding Measurement
open MIPStarRE.Quantum DistanceCalculus MagicSquareRigidity

noncomputable section

/-! ## Range-projection and Naimark-compression operator bounds -/

private theorem liftedAEffect_eq {P : AdmissibleParams} {G : Game} (S : Strategy G)
    {ιA' ιB' : Type*} [Fintype ιA'] [DecidableEq ιA'] [Fintype ιB'] [DecidableEq ιB']
    (φ : EuclideanSpace ℂ S.ιA →ₗᵢ[ℂ] EuclideanSpace ℂ (ιA' × PauliRegister P)) (M : Op S.ιA) :
    liftedAEffect S (ιB' := ιB') φ M = heteroKron (conjIsometry φ M) 1 := by
  ext i j; simp [liftedAEffect, heteroKron, Matrix.kronecker, Matrix.one_apply]

private theorem liftedBEffect_eq {P : AdmissibleParams} {G : Game} (S : Strategy G)
    {ιA' ιB' : Type*} [Fintype ιA'] [DecidableEq ιA'] [Fintype ιB'] [DecidableEq ιB']
    (φ : EuclideanSpace ℂ S.ιB →ₗᵢ[ℂ] EuclideanSpace ℂ (ιB' × PauliRegister P)) (M : Op S.ιB) :
    liftedBEffect S (ιA' := ιA') φ M = heteroKron 1 (conjIsometry φ M) := by
  ext i j; simp [liftedBEffect, heteroKron, Matrix.kronecker, Matrix.one_apply]

private theorem isProj_conjIsometry {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (φ : EuclideanSpace ℂ ι →ₗᵢ[ℂ] EuclideanSpace ℂ κ)
    {Q : Op ι} (hQ : IsProj Q) : IsProj (conjIsometry φ Q) :=
  ⟨by change _ * _ = _; rw [conjIsometry_mul, hQ.isIdempotentElem.eq],
   by change star _ = _; simp [conjIsometry_eq, Matrix.star_eq_conjTranspose,
     Matrix.conjTranspose_mul, hQ.isSelfAdjoint.isHermitian.eq, Matrix.mul_assoc]⟩

private theorem isProj_left_one {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {Q : Op ι} (hQ : IsProj Q) : IsProj (heteroKron Q (1 : Op κ)) := by
  classical
  exact ⟨by change _ * _ = _; rw [heteroKron_mul, hQ.isIdempotentElem.eq, Matrix.one_mul],
    by change star _ = _; simp [heteroKron, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_kronecker, hQ.isSelfAdjoint.isHermitian.eq]⟩

private theorem isProj_right_one {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {Q : Op κ} (hQ : IsProj Q) : IsProj (heteroKron (1 : Op ι) Q) := by
  classical
  exact ⟨by change _ * _ = _; rw [heteroKron_mul, hQ.isIdempotentElem.eq, Matrix.one_mul],
    by change star _ = _; simp [heteroKron, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_kronecker, hQ.isSelfAdjoint.isHermitian.eq]⟩

private theorem sum_norm_mul_projection_sub_sq_le {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    (N : Measurement α ι) (T : α → Op ι) (Q : Op ι) (hQ : IsProj Q)
    (theta delta : EuclideanSpace ℂ ι) (htheta : applyOperatorToState Q theta = theta) :
    ∑ a : α, ‖applyOperatorToState (N.effect a * Q - T a) delta‖ ^ 2 ≤
      2 * (∑ a : α, ‖applyOperatorToState (N.effect a - T a) delta‖ ^ 2) + 2 * ‖delta - theta‖ ^ 2 := by
  have hcomp : ‖applyOperatorToState (1 - Q) delta‖ ^ 2 ≤ ‖delta - theta‖ ^ 2 := by
    have h := norm_applyOperatorToState_le (conjTranspose_mul_le_one_of_isProj hQ.one_sub) (delta - theta)
    rw [applyOperatorToState_sub, show applyOperatorToState (1 - Q) theta = 0 by
      simp [applyOperatorToState, show Matrix.toEuclideanLin Q theta = theta from htheta], sub_zero] at h
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  have hsum := (sum_norm_mul_apply_le N.effect (1 - Q) delta (measurement_sum_adjoint_mul_le_one N)).trans hcomp
  calc ∑ a, ‖applyOperatorToState (N.effect a * Q - T a) delta‖ ^ 2
      ≤ ∑ a, (2 * ‖applyOperatorToState (N.effect a - T a) delta‖ ^ 2 +
          2 * ‖applyOperatorToState (N.effect a * (1 - Q)) delta‖ ^ 2) := Finset.sum_le_sum fun a _ => by
        rw [show applyOperatorToState (N.effect a * Q - T a) delta =
          applyOperatorToState (N.effect a - T a) delta - applyOperatorToState (N.effect a * (1 - Q)) delta by
          rw [show N.effect a * Q - T a = (N.effect a - T a) - N.effect a * (1 - Q) by rw [mul_sub, mul_one]; abel]
          exact applyOperatorToState_sub_op _ _ _]
        have hpar := parallelogram_law_with_norm ℂ (applyOperatorToState (N.effect a - T a) delta)
          (applyOperatorToState (N.effect a * (1 - Q)) delta)
        nlinarith [sq_nonneg ‖applyOperatorToState (N.effect a - T a) delta +
          applyOperatorToState (N.effect a * (1 - Q)) delta‖]
    _ = 2 * (∑ a, ‖applyOperatorToState (N.effect a - T a) delta‖ ^ 2) +
        2 * (∑ a, ‖applyOperatorToState (N.effect a * (1 - Q)) delta‖ ^ 2) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ _ := by linarith

private theorem sum_norm_compression_sub_sq_le {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    (N T R : α → Op ι) (Q : Op ι) (hQ : IsProj Q)
    (hN : ∑ a, (N a)ᴴ * N a ≤ 1) (hR : ∑ a, (R a)ᴴ * R a ≤ 1)
    (theta delta : EuclideanSpace ℂ ι) (hfix : applyOperatorToState Q theta = theta)
    (hmirror : ∀ a, applyOperatorToState (T a) delta = applyOperatorToState (R a) delta)
    (hcomm : ∀ a, Q * R a = R a * Q) :
    ∑ a, ‖applyOperatorToState (Q * N a * Q - T a) delta‖ ^ 2 ≤
      3 * (∑ a, ‖applyOperatorToState (N a - T a) delta‖ ^ 2) + 6 * ‖delta - theta‖ ^ 2 := by
  have hcon (v : EuclideanSpace ℂ ι) : ‖applyOperatorToState Q v‖ ^ 2 ≤ ‖v‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_applyOperatorToState_le (conjTranspose_mul_le_one_of_isProj hQ) v) 2
  have hrange : ‖applyOperatorToState (1 - Q) delta‖ ^ 2 ≤ ‖delta - theta‖ ^ 2 := by
    have h := norm_applyOperatorToState_le (conjTranspose_mul_le_one_of_isProj hQ.one_sub) (delta - theta)
    rw [applyOperatorToState_sub, show applyOperatorToState (1 - Q) theta = 0 by
      simp [applyOperatorToState, show Matrix.toEuclideanLin Q theta = theta from hfix], sub_zero] at h
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  have hn := (sum_norm_mul_apply_le N (1 - Q) delta hN).trans hrange
  have hr := (sum_norm_mul_apply_le R (1 - Q) delta hR).trans hrange
  have hpt (a : α) : ‖applyOperatorToState (Q * N a * Q - T a) delta‖ ^ 2 ≤
      3 * (‖applyOperatorToState (N a - T a) delta‖ ^ 2 +
        ‖applyOperatorToState (N a * (1 - Q)) delta‖ ^ 2 + ‖applyOperatorToState (R a * (1 - Q)) delta‖ ^ 2) := by
    have hm : applyOperatorToState ((1 - Q) * T a) delta = applyOperatorToState (R a * (1 - Q)) delta := by
      rw [applyOperatorToState_mul, hmirror, ← applyOperatorToState_mul]
      congr 1; rw [sub_mul, mul_sub, one_mul, mul_one, hcomm]
    rw [show Q * N a * Q - T a = Q * (N a - T a) - Q * (N a * (1 - Q)) - (1 - Q) * T a by noncomm_ring,
      applyOperatorToState_sub_op, applyOperatorToState_sub_op, hm, applyOperatorToState_mul,
      applyOperatorToState_mul, sub_eq_add_neg, sub_eq_add_neg]
    set x := applyOperatorToState Q (applyOperatorToState (N a - T a) delta)
    set y := -applyOperatorToState Q (applyOperatorToState (N a * (1 - Q)) delta)
    set z := -applyOperatorToState (R a * (1 - Q)) delta
    have h3 : ‖x + y + z‖ ^ 2 ≤ 3 * (‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2) := by
      have h := pow_le_pow_left₀ (norm_nonneg _) (show ‖x + y + z‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ from norm_add₃_le) 2
      nlinarith [sq_nonneg (‖x‖ - ‖y‖), sq_nonneg (‖x‖ - ‖z‖), sq_nonneg (‖y‖ - ‖z‖)]
    simp only [x, y, z, norm_neg] at h3
    linarith [hcon (applyOperatorToState (N a - T a) delta), hcon (applyOperatorToState (N a * (1 - Q)) delta)]
  have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hpt a
  simp only [← Finset.mul_sum, Finset.sum_add_distrib] at hsum; nlinarith

/-! ## Ancilla isometry and projective-setting extraction transfer -/

private def ancillaBlockIsometry {ι κ ν : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]
    (eta : EuclideanSpace ℂ (κ × ν)) (heta : ‖eta‖ = 1) :
    EuclideanSpace ℂ ι →ₗᵢ[ℂ] EuclideanSpace ℂ ((ι × κ) × ν) where
  toFun psi := reindexState (Equiv.prodAssoc ι κ ν).symm (vecTensor psi eta)
  map_add' psi chi := by ext p; simp [reindexState, vecTensor, add_mul]
  map_smul' c psi := by ext p; simp [reindexState, vecTensor, mul_assoc]
  norm_map' psi := by
    change ‖reindexState (Equiv.prodAssoc ι κ ν).symm (vecTensor psi eta)‖ = ‖psi‖
    rw [reindexState_norm_eq, vecTensor_norm_eq, heta, mul_one]

private def unitaryAncillaIsometry {ι κ ν : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]
    (eta : EuclideanSpace ℂ (κ × ν)) (heta : ‖eta‖ = 1)
    (U : Op ((ι × κ) × ν)) (hU : Uᴴ * U = 1) :
    EuclideanSpace ℂ ι →ₗᵢ[ℂ] EuclideanSpace ℂ ((ι × κ) × ν) where
  toLinearMap := (Matrix.toEuclideanLin U).comp (ancillaBlockIsometry eta heta).toLinearMap
  norm_map' psi := by
    change ‖Matrix.toEuclideanLin U (ancillaBlockIsometry eta heta psi)‖ = ‖psi‖
    rw [norm_toEuclideanLin_of_conjTranspose_mul_eq_one hU, LinearIsometry.norm_map]

private theorem unitaryAncillaIsometry_matrix {ι κ ν : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]
    (eta : EuclideanSpace ℂ (κ × ν)) (heta : ‖eta‖ = 1) (U : Op ((ι × κ) × ν)) (hU : Uᴴ * U = 1) :
    isometryMatrix (unitaryAncillaIsometry (ι := ι) eta heta U hU) =
      U * isometryMatrix (ancillaBlockIsometry (ι := ι) eta heta) := by
  apply Matrix.toEuclideanLin.injective; apply LinearMap.ext; intro psi
  rw [toEuclideanLin_mul_apply]; simp only [isometryMatrix, Matrix.toEuclideanLin.apply_symm_apply]; rfl

private theorem unitaryAncillaIsometry_intertwines {ι κ ν : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]
    (eta : EuclideanSpace ℂ (κ × ν)) (heta : ‖eta‖ = 1) (U : Op ((ι × κ) × ν)) (hU : Uᴴ * U = 1) (M : Op ι) :
    (U * heteroKron (heteroKron M (1 : Op κ)) (1 : Op ν) * Uᴴ) *
        isometryMatrix (unitaryAncillaIsometry eta heta U hU) =
      isometryMatrix (unitaryAncillaIsometry eta heta U hU) * M := by
  have hint : heteroKron (heteroKron M (1 : Op κ)) (1 : Op ν) *
      isometryMatrix (ancillaBlockIsometry (ι := ι) eta heta) =
      isometryMatrix (ancillaBlockIsometry (ι := ι) eta heta) * M := by
    have hmat (p : (ι × κ) × ν) (i : ι) :
        isometryMatrix (ancillaBlockIsometry (ι := ι) eta heta) p i = if p.1.1 = i then eta (p.1.2, p.2) else 0 := by
      rw [isometryMatrix_apply]; simp [ancillaBlockIsometry, reindexState, vecTensor, eq_comm]
    ext p i
    simp [Matrix.mul_apply, hmat, heteroKron, Matrix.kronecker, Matrix.one_apply, Fintype.sum_prod_type, mul_comm]
  rw [unitaryAncillaIsometry_matrix]; simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul, hint]

private theorem exists_projective_setting_isometry_bounds :
    ∃ a b : ℝ, 1 ≤ a ∧ 0 < b ∧ b < 1 ∧
      ∀ (P : AdmissibleParams) (ε : ℝ), 0 ≤ ε → ε ≤ 1 → ∀ S : ProjectiveSetting P ε,
        ∃ t : PauliSoundnessWitness P S.toStrategy,
          ‖isometryTensor t.φA t.φB S.toStrategy.ψ - idealState P t.aux‖ ≤ deltaQld a b ε P.m P.d P.q ∧
          (∀ W : PauliKind, pauliOperatorDistanceA P S.toStrategy t W ≤ deltaQld a b ε P.m P.d P.q) ∧
          (∀ W : PauliKind, pauliOperatorDistanceB P S.toStrategy t W ≤ deltaQld a b ε P.m P.d P.q) := by
  obtain ⟨a, b, C, ha, hb, hb1, hC, hextract⟩ := exists_extractionWitness
  obtain ⟨A, B, hA, hB, hB1, herror⟩ := deltaExtract_le_deltaQld C a b hC ha hb hb1
  refine ⟨4 * A, B / 2, by linarith, by positivity, by linarith, fun P ε hε0 hε1 S => ?_⟩
  letI : DecidableEq (PauliRegister P) := fun a b => Fintype.decidablePiFintype a b
  obtain ⟨w, ⟨v⟩⟩ := hextract P ε hε0 hε1 S
  let t : PauliSoundnessWitness P S.toStrategy :=
    { ιA' := S.toStrategy.ιA × PauliRegister P, ιB' := S.toStrategy.ιB × PauliRegister P,
      φA := unitaryAncillaIsometry (eprState (PauliRegister P)) (eprState_norm _)
        (swapUnitary w .alice) (v.swap_left_unitary .alice),
      φB := unitaryAncillaIsometry (eprState (PauliRegister P)) (eprState_norm _)
        (swapUnitary w .bob) (v.swap_left_unitary .bob),
      aux := v.aux, aux_norm := v.aux_norm }
  have hiso_eq : isometryTensor t.φA t.φB S.toStrategy.ψ =
      reindexState (sixRegExtractionEquiv P S.toStrategy.ιA S.toStrategy.ιB)
        (S.applyBoth (swapUnitary w .alice) (swapUnitary w .bob) S.psiHat) := by
    have hanc : isometryTensor
        (ancillaBlockIsometry (ι := S.toStrategy.ιA) (eprState (PauliRegister P)) (eprState_norm _))
        (ancillaBlockIsometry (ι := S.toStrategy.ιB) (eprState (PauliRegister P)) (eprState_norm _))
        S.toStrategy.ψ = reindexState (sixRegExtractionEquiv P S.toStrategy.ιA S.toStrategy.ιB) S.psiHat := by
      have hmat {ι : Type} [Fintype ι] [DecidableEq ι] (p : (ι × PauliRegister P) × PauliRegister P) (i : ι) :
          isometryMatrix (ancillaBlockIsometry (ι := ι) (eprState (PauliRegister P)) (eprState_norm _)) p i =
            if p.1.1 = i then eprState (PauliRegister P) (p.1.2, p.2) else 0 := by
        rw [isometryMatrix_apply]; simp [ancillaBlockIsometry, reindexState, vecTensor, eq_comm]
      ext p; simp [isometryTensor_apply_eq, hmat, Matrix.kronecker, Fintype.sum_prod_type,
        ProjectiveSetting.psiHat, reindexState, vecTensor, sixRegExtractionEquiv, sixRegShuffle,
        mul_comm, mul_left_comm]
    rw [isometryTensor_eq_toEuclideanLin]
    change Matrix.toEuclideanLin (Matrix.kronecker
      (isometryMatrix (unitaryAncillaIsometry _ _ (swapUnitary w .alice) (v.swap_left_unitary .alice)))
      (isometryMatrix (unitaryAncillaIsometry _ _ (swapUnitary w .bob) (v.swap_left_unitary .bob)))) S.toStrategy.ψ = _
    rw [unitaryAncillaIsometry_matrix, unitaryAncillaIsometry_matrix, Matrix.kronecker,
      Matrix.mul_kronecker_mul, toEuclideanLin_mul_apply]
    rw [isometryTensor_eq_toEuclideanLin] at hanc; erw [hanc]
    ext p; symm
    change ((Matrix.kronecker (swapUnitary w .alice) (swapUnitary w .bob)).submatrix
      (sixRegExtractionEquiv P S.toStrategy.ιA S.toStrategy.ιB)
      (sixRegExtractionEquiv P S.toStrategy.ιA S.toStrategy.ιB) *ᵥ (fun i => S.psiHat i))
      ((sixRegExtractionEquiv P S.toStrategy.ιA S.toStrategy.ιB).symm p) = _
    erw [Matrix.submatrix_mulVec_equiv]; rfl
  have hideal : idealState P t.aux =
      reindexState (sixRegExtractionEquiv P S.toStrategy.ιA S.toStrategy.ιB) (S.idealExpState v.aux) := by ext p; rfl
  have hst_eq : ‖isometryTensor t.φA t.φB S.toStrategy.ψ - idealState P t.aux‖ ^ 2 =
      ‖S.applyBoth (swapUnitary w .alice) (swapUnitary w .bob) S.psiHat - S.idealExpState v.aux‖ ^ 2 := by
    rw [hiso_eq, hideal]
    have hsub : reindexState (sixRegExtractionEquiv P S.toStrategy.ιA S.toStrategy.ιB)
        (S.applyBoth (swapUnitary w .alice) (swapUnitary w .bob) S.psiHat) -
      reindexState (sixRegExtractionEquiv P S.toStrategy.ιA S.toStrategy.ιB) (S.idealExpState v.aux) =
      reindexState (sixRegExtractionEquiv P S.toStrategy.ιA S.toStrategy.ιB)
        (S.applyBoth (swapUnitary w .alice) (swapUnitary w .bob) S.psiHat - S.idealExpState v.aux) := rfl
    rw [hsub, reindexState_norm_eq]
  let Δ := deltaExtract C (deltaConstructPaulis C ε (deltaQld a b ε P.m P.d P.q) P.m P.d P.q) P.m P.d P.q
  have hst : ‖isometryTensor t.φA t.φB S.toStrategy.ψ - idealState P t.aux‖ ^ 2 ≤ Δ := hst_eq.le.trans v.state_close
  have hcommon : max (Real.sqrt Δ) (4 * Δ) ≤ deltaQld (4 * A) (B / 2) ε P.m P.d P.q := by
    have hfour : 4 * deltaQld A (B / 2) ε P.m P.d P.q ≤ deltaQld (4 * A) (B / 2) ε P.m P.d P.q := by
      have hmd : (1 : ℝ) ≤ ((P.m * P.d : ℕ) : ℝ) := Nat.one_le_cast.mpr (Nat.mul_pos P.one_le_m P.hd)
      unfold deltaQld; simp only [Real.rpow_eq_pow]
      have hpow := Real.rpow_le_rpow_of_exponent_le hmd (show A ≤ 4 * A by linarith)
      have hnn : 0 ≤ ε ^ (B / 2) + (P.q : ℝ) ^ (-(B / 2)) + (2 : ℝ) ^ (-(B / 2 * ((P.m * P.d : ℕ) : ℝ))) := by positivity
      calc 4 * (A * ((P.m * P.d : ℕ) : ℝ) ^ A * _) = (4 * A) * ((P.m * P.d : ℕ) : ℝ) ^ A * _ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by linarith)) hnn
    have hmono := deltaQld_mono (P := P) hA le_rfl (show B / 2 ≤ B by linarith) (by positivity) hε0 hε1
    have hnn : 0 ≤ deltaQld A (B / 2) ε P.m P.d P.q := by unfold deltaQld; simp only [Real.rpow_eq_pow]; positivity
    exact max_le (((Real.sqrt_le_sqrt (herror P ε hε0 hε1)).trans (sqrt_deltaQld_le hA hε0)).trans
      ((by linarith : deltaQld A (B / 2) ε P.m P.d P.q ≤ 4 * deltaQld A (B / 2) ε P.m P.d P.q).trans hfour))
      ((mul_le_mul_of_nonneg_left ((herror P ε hε0 hε1).trans hmono) (by norm_num)).trans hfour)
  have honeProj {ι : Type} [Fintype ι] [DecidableEq ι] : IsProj (1 : Op ι) :=
    ⟨by change (1 : Op ι) * 1 = 1; simp, by change star (1 : Op ι) = 1; simp⟩
  refine ⟨t, ((Real.le_sqrt_of_sq_le hst).trans (le_max_left _ _)).trans hcommon, fun W => ?_, fun W => ?_⟩
  · let Q : Op ((t.ιA' × PauliRegister P) × (t.ιB' × PauliRegister P)) := heteroKron (conjIsometry t.φA 1) 1
    have hQ : IsProj Q := isProj_left_one (isProj_conjIsometry t.φA honeProj)
    have hfix : applyOperatorToState Q (isometryTensor t.φA t.φB S.toStrategy.ψ) = isometryTensor t.φA t.φB S.toStrategy.ψ := by
      dsimp only [Q]; rw [applyOperatorToState_leftTensor_conjIsometry, heteroKron_one_one, applyOperatorToState_one]
    have hcmp (h : PauliRegister P) : (leftPlacedMeasurement (S.swappedPauliMeas w .alice W)).effect h * Q =
        liftedAEffect S.toStrategy t.φA ((S.pauliMeas .alice W).effect h) := by
      rw [liftedAEffect_eq]; change heteroKron _ 1 * heteroKron _ 1 = _
      rw [heteroKron_mul, Matrix.one_mul, conjIsometry_eq, Matrix.mul_one, ← Matrix.mul_assoc]
      have hint := unitaryAncillaIsometry_intertwines (eprState (PauliRegister P)) (eprState_norm _)
        (swapUnitary w .alice) (v.swap_left_unitary .alice) ((S.pauliMeas .alice W).effect h)
      exact congrArg (fun X => heteroKron (X * (isometryMatrix t.φA)ᴴ) (1 : Op (t.ιB' × PauliRegister P))) hint
    have hb := sum_norm_mul_projection_sub_sq_le (leftPlacedMeasurement (S.swappedPauliMeas w .alice W))
      (pauliProjOnA'' P W) Q hQ (isometryTensor t.φA t.φB S.toStrategy.ψ) (idealState P t.aux) hfix
    simp_rw [hcmp, leftPlacedMeasurement, Measurement.ofSumEqOne] at hb
    have hsw : (∑ h, ‖applyOperatorToState (heteroKron ((S.swappedPauliMeas w .alice W).effect h) 1 -
        pauliProjOnA'' P W h) (idealState P t.aux)‖ ^ 2) ≤ Δ := by
      classical
      have hc := v.pauli_close .alice W; rw [opFamilyDistSq_uniform_unit] at hc
      have hext (h : PauliRegister P) : S.placeExtractedRegister .alice (pauliProj W h) =
          reindexOp (sixRegExtractionEquiv P S.toStrategy.ιA S.toStrategy.ιB) (pauliProjOnA'' P W h) := by
        ext i j; change (1 : Op _) _ _ * (1 : Op _) _ _ * ((1 : Op _) _ _ * _) * (1 : Op _) _ _ * (1 : Op _) _ _ = _
        simp [reindexOp, sixRegExtractionEquiv, pauliProjOnA'', Matrix.one_apply, Prod.ext_iff, ite_and, mul_ite, ite_mul]
        split_ifs <;> simp_all
      have hconj (h : PauliRegister P) :
          conjBy (S.placeSide .alice (swapUnitary w .alice))
            (S.placePlayer .alice ((S.pauliMeas .alice W).effect h)) =
          reindexOp (sixRegExtractionEquiv P S.toStrategy.ιA S.toStrategy.ιB)
            (heteroKron ((S.swappedPauliMeas w .alice W).effect h) 1) :=
        (S.placeSide_swappedPauliMeas w .alice W h).symm
      simp_rw [hconj, hext, ← WinImplications.reindexOp_sub,
        ← WinImplications.norm_applyOperatorToState_reindexState] at hc
      rwa [hideal]
    have h4 : pauliOperatorDistanceA P S.toStrategy t W ≤ 4 * Δ := by
      unfold pauliOperatorDistanceA
      dsimp only [ProjectiveSetting.pauliMeas, ProjectiveSetting.strategyMeasurement] at hb
      rw [norm_sub_rev (idealState P t.aux)] at hb; linarith
    exact (h4.trans (le_max_right _ _)).trans hcommon
  · let Q : Op ((t.ιA' × PauliRegister P) × (t.ιB' × PauliRegister P)) := heteroKron 1 (conjIsometry t.φB 1)
    have hQ : IsProj Q := isProj_right_one (isProj_conjIsometry t.φB honeProj)
    have hfix : applyOperatorToState Q (isometryTensor t.φA t.φB S.toStrategy.ψ) = isometryTensor t.φA t.φB S.toStrategy.ψ := by
      dsimp only [Q]; rw [applyOperatorToState_rightTensor_conjIsometry, heteroKron_one_one, applyOperatorToState_one]
    have hcmp (h : PauliRegister P) : (rightPlacedMeasurement (S.swappedPauliMeas w .bob W)).effect h * Q =
        liftedBEffect S.toStrategy t.φB ((S.pauliMeas .bob W).effect h) := by
      rw [liftedBEffect_eq]; change heteroKron 1 _ * heteroKron 1 _ = _
      rw [heteroKron_mul, Matrix.one_mul, conjIsometry_eq, Matrix.mul_one, ← Matrix.mul_assoc]
      have hint := unitaryAncillaIsometry_intertwines (eprState (PauliRegister P)) (eprState_norm _)
        (swapUnitary w .bob) (v.swap_left_unitary .bob) ((S.pauliMeas .bob W).effect h)
      exact congrArg (fun X => heteroKron (1 : Op (t.ιA' × PauliRegister P)) (X * (isometryMatrix t.φB)ᴴ)) hint
    have hb := sum_norm_mul_projection_sub_sq_le (rightPlacedMeasurement (S.swappedPauliMeas w .bob W))
      (pauliProjOnB'' P W) Q hQ (isometryTensor t.φA t.φB S.toStrategy.ψ) (idealState P t.aux) hfix
    simp_rw [hcmp, rightPlacedMeasurement, Measurement.ofSumEqOne] at hb
    have hsw : (∑ h, ‖applyOperatorToState (heteroKron 1 ((S.swappedPauliMeas w .bob W).effect h) -
        pauliProjOnB'' P W h) (idealState P t.aux)‖ ^ 2) ≤ Δ := by
      classical
      have hc := v.pauli_close .bob W; rw [opFamilyDistSq_uniform_unit] at hc
      have hext (h : PauliRegister P) : S.placeExtractedRegister .bob (pauliProj W h) =
          reindexOp (sixRegExtractionEquiv P S.toStrategy.ιA S.toStrategy.ιB) (pauliProjOnB'' P W h) := by
        ext i j; change ((1 : Op _) _ _ * _) * (1 : Op _) _ _ * (1 : Op _) _ _ * (1 : Op _) _ _ * (1 : Op _) _ _ = _
        simp [reindexOp, sixRegExtractionEquiv, pauliProjOnB'', Matrix.one_apply, Prod.ext_iff, ite_and, mul_ite, ite_mul]
        split_ifs <;> simp_all
      have hconj (h : PauliRegister P) :
          conjBy (S.placeSide .bob (swapUnitary w .bob))
            (S.placePlayer .bob ((S.pauliMeas .bob W).effect h)) =
          reindexOp (sixRegExtractionEquiv P S.toStrategy.ιA S.toStrategy.ιB)
            (heteroKron 1 ((S.swappedPauliMeas w .bob W).effect h)) :=
        (S.placeSide_swappedPauliMeas w .bob W h).symm
      simp_rw [hconj, hext, ← WinImplications.reindexOp_sub,
        ← WinImplications.norm_applyOperatorToState_reindexState] at hc
      rwa [hideal]
    have h4 : pauliOperatorDistanceB P S.toStrategy t W ≤ 4 * Δ := by
      unfold pauliOperatorDistanceB
      dsimp only [ProjectiveSetting.pauliMeas, ProjectiveSetting.strategyMeasurement] at hb
      rw [norm_sub_rev (idealState P t.aux)] at hb; linarith
    exact (h4.trans (le_max_right _ _)).trans hcommon

/-! ## Naimark reduction and completed-to-raw transfer for arbitrary strategies -/

private theorem sum_conjIsometry_adjoint_mul_le_one {α ι κ : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (φ : EuclideanSpace ℂ ι →ₗᵢ[ℂ] EuclideanSpace ℂ κ)
    (N : α → Op ι) (hN : ∑ a, (N a)ᴴ * N a ≤ 1) :
    ∑ a, (conjIsometry φ (N a))ᴴ * conjIsometry φ (N a) ≤ 1 := by
  have heq (a : α) : (conjIsometry φ (N a))ᴴ * conjIsometry φ (N a) =
      isometryMatrix φ * ((N a)ᴴ * N a) * (isometryMatrix φ)ᴴ := by
    simp only [conjIsometry_eq, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (isometryMatrix φ)ᴴ (isometryMatrix φ), isometryMatrix_conjTranspose_mul, Matrix.one_mul]
  simp_rw [heq]; rw [← Matrix.sum_mul, ← Matrix.mul_sum]
  refine le_trans ?_ (isometryMatrix_mul_conjTranspose_le_one φ)
  rw [← Matrix.mul_one (isometryMatrix φ), Matrix.le_iff]
  convert (Matrix.le_iff.mp hN).mul_mul_conjTranspose_same (isometryMatrix φ) using 1
  simp [Matrix.mul_sub, Matrix.sub_mul]

private theorem three_add_six_sq_deltaQld_le {P : AdmissibleParams} {a b ε : ℝ}
    (ha : 1 ≤ a) (hb : 0 < b) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    3 * deltaQld a b ε P.m P.d P.q + 6 * deltaQld a b ε P.m P.d P.q ^ 2 ≤
      deltaQld (21 * a ^ 2) b ε P.m P.d P.q := by
  let N : ℝ := ((P.m * P.d : ℕ) : ℝ)
  have hN : 1 ≤ N := Nat.one_le_cast.mpr (Nat.mul_pos P.one_le_m P.hd)
  have hq : (1 : ℝ) ≤ P.q := by obtain ⟨k, -, hk⟩ := P.hq; rw [hk]; exact_mod_cast Nat.one_le_pow _ _ (by norm_num)
  have hpre : 1 ≤ a * N ^ a := one_le_mul_of_one_le_of_one_le ha (Real.one_le_rpow hN (by linarith))
  let T := ε ^ b + (P.q : ℝ) ^ (-b) + (2 : ℝ) ^ (-(b * N))
  have hT0 : 0 ≤ T := by dsimp [T]; positivity
  have hT3 : T ≤ 3 := by
    have h1 := Real.rpow_le_one hε0 hε1 hb.le
    have h2 := Real.rpow_le_one_of_one_le_of_nonpos hq (neg_nonpos.mpr hb.le)
    have h3 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num : (1 : ℝ) ≤ 2)
      (neg_nonpos.mpr (mul_nonneg hb.le (zero_le_one.trans hN)))
    dsimp [T]; linarith
  have hδ : deltaQld a b ε P.m P.d P.q = a * N ^ a * T := by unfold deltaQld; simp only [Real.rpow_eq_pow, N, T]
  have hδ2 : deltaQld (21 * a ^ 2) b ε P.m P.d P.q = 21 * a ^ 2 * N ^ (21 * a ^ 2) * T := by
    unfold deltaQld; simp only [Real.rpow_eq_pow, N, T]
  rw [hδ, hδ2]
  have h1 : 3 * (a * N ^ a * T) + 6 * (a * N ^ a * T) ^ 2 ≤ 21 * (a * N ^ a) * (a * N ^ a * T) := by
    have hnn : 0 ≤ a * N ^ a * T := mul_nonneg (zero_le_one.trans hpre) hT0
    have h3 : a * N ^ a * T ≤ 3 * (a * N ^ a) := by nlinarith [mul_nonneg (zero_le_one.trans hpre) (sub_nonneg.mpr hT3)]
    nlinarith [mul_nonneg hnn (sub_nonneg.mpr h3), mul_nonneg hnn (sub_nonneg.mpr hpre)]
  refine h1.trans ?_
  have hpow : N ^ a * N ^ a ≤ N ^ (21 * a ^ 2) := by
    rw [← Real.rpow_add (by linarith : 0 < N)]; exact Real.rpow_le_rpow_of_exponent_le hN (by nlinarith)
  exact (show 21 * (a * N ^ a) * (a * N ^ a * T) = 21 * a ^ 2 * (N ^ a * N ^ a) * T by ring).trans_le
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity)) hT0)

set_option maxHeartbeats 800000 in
private theorem exists_arbitrary_completed_bounds :
    ∃ a b : ℝ, 1 ≤ a ∧ 0 < b ∧ b < 1 ∧
      ∀ (P : AdmissibleParams) (ε : ℝ), 0 ≤ ε → ε ≤ 1 →
        ∀ S : Strategy (pauliBasisTest P), 1 - ε ≤ S.value →
          ∃ w : PauliSoundnessWitness P S,
            ‖isometryTensor w.φA w.φB S.ψ - idealState P w.aux‖ ≤ deltaQld a b ε P.m P.d P.q ∧
            (∀ W : PauliKind, pauliOperatorDistanceA P S w W ≤ deltaQld a b ε P.m P.d P.q) ∧
            (∀ W : PauliKind, pauliOperatorDistanceB P S w W ≤ deltaQld a b ε P.m P.d P.q) := by
  obtain ⟨a, b, ha, hb, hb1, hproj⟩ := exists_projective_setting_isometry_bounds
  refine ⟨21 * a ^ 2, b, by nlinarith, hb, hb1, fun P ε hε0 hε1 S hwin => ?_⟩
  let Sd : Strategy (pauliBasisTest P) :=
    paddedStrategy S (none : Option (PauliAnswer P)) (none : Option (PauliAnswer P))
      (fun q => dilatedMeasurement (default : PauliAnswer P) (S.A q))
      (fun q => dilatedMeasurement (default : PauliAnswer P) (S.B q))
  have hSd_val : Sd.value = S.value := paddedStrategy_value S none none _ _
    (fun q a => dilatedMeasurement_compression _ a (S.A q))
    (fun q a => dilatedMeasurement_compression _ a (S.B q))
  have hSd_psi : Sd.ψ = naimarkDilatedState (PauliAnswer P) S.ψ := by
    ext p; rw [naimarkDilatedState_apply]; simp only [Sd, paddedStrategy, padState, EuclideanSpace.equiv]
    by_cases hA : p.1.2 = none <;> by_cases hB : p.2.2 = none <;> simp [hA, hB]
  let PSet : ProjectiveSetting P ε :=
    { toStrategy := Sd,
      isProjective := paddedStrategy_isProjective S none none _ _
        (fun q => dilatedMeasurement_isProjective _ (S.A q)) (fun q => dilatedMeasurement_isProjective _ (S.B q)),
      win := by rw [hSd_val]; exact hwin }
  obtain ⟨t, hst, hA, hB⟩ := hproj P ε hε0 hε1 PSet
  let w : PauliSoundnessWitness P S :=
    { ιA' := t.ιA', ιB' := t.ιB',
      φA := t.φA.comp (naimarkEmbedding S.ιA (PauliAnswer P)),
      φB := t.φB.comp (naimarkEmbedding S.ιB (PauliAnswer P)),
      aux := t.aux, aux_norm := t.aux_norm }
  have hw_state : isometryTensor w.φA w.φB S.ψ = isometryTensor t.φA t.φB Sd.ψ := by
    rw [hSd_psi]; exact isometryTensor_comp t.φA t.φB _ _ S.ψ
  have hmono : deltaQld a b ε P.m P.d P.q ≤ deltaQld (21 * a ^ 2) b ε P.m P.d P.q :=
    deltaQld_mono ha (by nlinarith) le_rfl hb hε0 hε1
  have habs := three_add_six_sq_deltaQld_le (P := P) ha hb hε0 hε1
  have hsq : ‖isometryTensor t.φA t.φB Sd.ψ - idealState P t.aux‖ ^ 2 ≤ deltaQld a b ε P.m P.d P.q ^ 2 := by
    nlinarith [norm_nonneg (isometryTensor t.φA t.φB Sd.ψ - idealState P t.aux)]
  have hpauliA (W : PauliKind) (h : PauliRegister P) :
      pauliProjOnA'' P (ιA' := t.ιA') (ιB' := t.ιB') W h = heteroKron (heteroKron 1 (pauliProj W h)) 1 := by
    ext i j; simp [pauliProjOnA'', heteroKron, Matrix.kronecker, Matrix.one_apply, ite_and]; split_ifs <;> simp_all
  have hpauliB (W : PauliKind) (h : PauliRegister P) :
      pauliProjOnB'' P (ιA' := t.ιA') (ιB' := t.ιB') W h = heteroKron 1 (heteroKron 1 (pauliProj W h)) := by
    ext i j; simp [pauliProjOnB'', heteroKron, Matrix.kronecker, Matrix.one_apply, ite_and]; split_ifs <;> simp_all
  have hmirror (W : PauliKind) (h : PauliRegister P) :
      applyOperatorToState (pauliProjOnA'' P W h) (idealState P t.aux) =
        applyOperatorToState (pauliProjOnB'' P W h) (idealState P t.aux) := by
    rw [hpauliA, hpauliB]; conv_rhs => rw [← pauliProj_transpose W h]
    ext p; simp [applyOperatorToState, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      heteroKron, Matrix.kronecker, Matrix.one_apply, idealState, eprState, Fintype.sum_prod_type, mul_comm]
  let idealM (W : PauliKind) : Measurement (PauliRegister P) (PauliRegister P) :=
    Measurement.ofSumEqOne (pauliProj W) (fun h => (posSemidef_pauliProj W h).nonneg) (sum_pauliProj_eq_one W)
  have hconj_comp {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
      (φ : EuclideanSpace ℂ (ι × Option (PauliAnswer P)) →ₗᵢ[ℂ] EuclideanSpace ℂ κ)
      (N : Op (ι × Option (PauliAnswer P))) :
      conjIsometry (φ.comp (naimarkEmbedding ι (PauliAnswer P))) (naimarkCompression N) =
        conjIsometry φ (groundProjection ι (PauliAnswer P)) * conjIsometry φ N *
          conjIsometry φ (groundProjection ι (PauliAnswer P)) := by
    rw [conjIsometry_comp_naimarkEmbedding, naimarkInflation_naimarkCompression, conjIsometry_mul, conjIsometry_mul]
  refine ⟨w, by rw [hw_state]; exact hst.trans hmono, fun W => ?_, fun W => ?_⟩
  · let Q := liftedAEffect Sd (ιB' := t.ιB') t.φA (groundProjection S.ιA (PauliAnswer P))
    have hQ : IsProj Q := by
      rw [show Q = heteroKron (conjIsometry t.φA (groundProjection S.ιA (PauliAnswer P))) 1 from liftedAEffect_eq _ _ _]
      exact isProj_left_one (isProj_conjIsometry t.φA (isProj_groundProjection _ _))
    have hfix : applyOperatorToState Q (isometryTensor t.φA t.φB Sd.ψ) = isometryTensor t.φA t.φB Sd.ψ := by
      dsimp only [Q]; rw [liftedAEffect_eq, applyOperatorToState_leftTensor_conjIsometry, hSd_psi]
      erw [applyOperatorToState_leftTensor_groundProjection (PauliAnswer P) S.ψ]
    have hN : ∑ h, (liftedAEffect Sd (ιB' := t.ιB') t.φA (((Sd.A (pauliQuestion P W)).postprocess pauliAnswerOrZero).effect h))ᴴ *
        liftedAEffect Sd t.φA (((Sd.A (pauliQuestion P W)).postprocess pauliAnswerOrZero).effect h) ≤ 1 := by
      simp_rw [liftedAEffect_eq]
      change ∑ h, (leftTensor _ )ᴴ * leftTensor _ ≤ 1
      simpa only [← leftTensor_finset_sum, leftTensor_one, leftTensor_conjTranspose, leftTensor_mul_leftTensor] using
        leftTensor_mono (ι₂ := t.ιB' × PauliRegister P) (sum_conjIsometry_adjoint_mul_le_one t.φA _
          (measurement_sum_adjoint_mul_le_one _))
    have hR : ∑ h, (pauliProjOnB'' P (ιA' := t.ιA') (ιB' := t.ιB') W h)ᴴ * pauliProjOnB'' P W h ≤ 1 := by
      simp_rw [hpauliB]; exact measurement_sum_adjoint_mul_le_one (rightPlacedMeasurement (rightPlacedMeasurement (idealM W)))
    have hb := sum_norm_compression_sub_sq_le _ (pauliProjOnA'' P W) (pauliProjOnB'' P W) Q hQ hN hR
      (isometryTensor t.φA t.φB Sd.ψ) (idealState P t.aux) hfix (hmirror W) fun h => by
        dsimp only [Q]; rw [liftedAEffect_eq, hpauliB]; simp only [heteroKron_mul, Matrix.mul_one, Matrix.one_mul]
    have hcomp (h : PauliRegister P) : liftedAEffect S (ιB' := t.ιB') w.φA (((S.A (pauliQuestion P W)).postprocess pauliAnswerOrZero).effect h) =
        Q * liftedAEffect Sd t.φA (((Sd.A (pauliQuestion P W)).postprocess pauliAnswerOrZero).effect h) * Q := by
      have hcmp : ((Sd.A (pauliQuestion P W)).postprocess pauliAnswerOrZero).compressAt none =
          (S.A (pauliQuestion P W)).postprocess pauliAnswerOrZero := by
        change ((dilatedMeasurement (default : PauliAnswer P) (S.A (pauliQuestion P W))).postprocess pauliAnswerOrZero).compressAt none = _
        rw [Measurement.compressAt_postprocess, Measurement.compressAt_dilatedMeasurement]
      have hc : naimarkCompression (((Sd.A (pauliQuestion P W)).postprocess pauliAnswerOrZero).effect h) =
          ((S.A (pauliQuestion P W)).postprocess pauliAnswerOrZero).effect h := congrArg (fun M => M.effect h) hcmp
      dsimp only [Q, w]; simp only [liftedAEffect_eq, heteroKron_mul, Matrix.one_mul]
      rw [← hc, hconj_comp]
    have hle : pauliOperatorDistanceA P S w W ≤ 3 * pauliOperatorDistanceA P Sd t W +
        6 * ‖isometryTensor t.φA t.φB Sd.ψ - idealState P t.aux‖ ^ 2 := by
      unfold pauliOperatorDistanceA
      refine (le_of_eq (Finset.sum_congr rfl fun h _ => congrArg (fun M => ‖applyOperatorToState (M - _) _‖ ^ 2) (hcomp h))).trans ?_
      rw [norm_sub_rev (idealState P t.aux)] at hb; exact hb
    have hA' : pauliOperatorDistanceA P Sd t W ≤ deltaQld a b ε P.m P.d P.q := hA W
    linarith
  · let Q := liftedBEffect Sd (ιA' := t.ιA') t.φB (groundProjection S.ιB (PauliAnswer P))
    have hQ : IsProj Q := by
      rw [show Q = heteroKron 1 (conjIsometry t.φB (groundProjection S.ιB (PauliAnswer P))) from liftedBEffect_eq _ _ _]
      exact isProj_right_one (isProj_conjIsometry t.φB (isProj_groundProjection _ _))
    have hfix : applyOperatorToState Q (isometryTensor t.φA t.φB Sd.ψ) = isometryTensor t.φA t.φB Sd.ψ := by
      dsimp only [Q]; rw [liftedBEffect_eq, applyOperatorToState_rightTensor_conjIsometry, hSd_psi]
      erw [applyOperatorToState_rightTensor_groundProjection (PauliAnswer P) S.ψ]
    have hN : ∑ h, (liftedBEffect Sd (ιA' := t.ιA') t.φB (((Sd.B (pauliQuestion P W)).postprocess pauliAnswerOrZero).effect h))ᴴ *
        liftedBEffect Sd t.φB (((Sd.B (pauliQuestion P W)).postprocess pauliAnswerOrZero).effect h) ≤ 1 := by
      simp_rw [liftedBEffect_eq]
      change ∑ h, (rightTensor _ )ᴴ * rightTensor _ ≤ 1
      simpa only [← rightTensor_finset_sum, rightTensor_one, rightTensor_conjTranspose, rightTensor_mul_rightTensor] using
        rightTensor_mono (ι₁ := t.ιA' × PauliRegister P) (sum_conjIsometry_adjoint_mul_le_one t.φB _
          (measurement_sum_adjoint_mul_le_one _))
    have hR : ∑ h, (pauliProjOnA'' P (ιA' := t.ιA') (ιB' := t.ιB') W h)ᴴ * pauliProjOnA'' P W h ≤ 1 := by
      simp_rw [hpauliA]; exact measurement_sum_adjoint_mul_le_one (leftPlacedMeasurement (rightPlacedMeasurement (idealM W)))
    have hb := sum_norm_compression_sub_sq_le _ (pauliProjOnB'' P W) (pauliProjOnA'' P W) Q hQ hN hR
      (isometryTensor t.φA t.φB Sd.ψ) (idealState P t.aux) hfix (fun h => (hmirror W h).symm) fun h => by
        dsimp only [Q]; rw [liftedBEffect_eq, hpauliA]; simp only [heteroKron_mul, Matrix.mul_one, Matrix.one_mul]
    have hcomp (h : PauliRegister P) : liftedBEffect S (ιA' := t.ιA') w.φB (((S.B (pauliQuestion P W)).postprocess pauliAnswerOrZero).effect h) =
        Q * liftedBEffect Sd t.φB (((Sd.B (pauliQuestion P W)).postprocess pauliAnswerOrZero).effect h) * Q := by
      have hcmp : ((Sd.B (pauliQuestion P W)).postprocess pauliAnswerOrZero).compressAt none =
          (S.B (pauliQuestion P W)).postprocess pauliAnswerOrZero := by
        change ((dilatedMeasurement (default : PauliAnswer P) (S.B (pauliQuestion P W))).postprocess pauliAnswerOrZero).compressAt none = _
        rw [Measurement.compressAt_postprocess, Measurement.compressAt_dilatedMeasurement]
      have hc : naimarkCompression (((Sd.B (pauliQuestion P W)).postprocess pauliAnswerOrZero).effect h) =
          ((S.B (pauliQuestion P W)).postprocess pauliAnswerOrZero).effect h := congrArg (fun M => M.effect h) hcmp
      dsimp only [Q, w]; simp only [liftedBEffect_eq, heteroKron_mul, Matrix.one_mul]
      rw [← hc, hconj_comp]
    have hle : pauliOperatorDistanceB P S w W ≤ 3 * pauliOperatorDistanceB P Sd t W +
        6 * ‖isometryTensor t.φA t.φB Sd.ψ - idealState P t.aux‖ ^ 2 := by
      unfold pauliOperatorDistanceB
      refine (le_of_eq (Finset.sum_congr rfl fun h _ => congrArg (fun M => ‖applyOperatorToState (M - _) _‖ ^ 2) (hcomp h))).trans ?_
      rw [norm_sub_rev (idealState P t.aux)] at hb; exact hb
    have hB' : pauliOperatorDistanceB P Sd t W ≤ deltaQld a b ε P.m P.d P.q := hB W
    linarith

private theorem raw_pauli_side_le {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {P : AdmissibleParams} (M : Measurement (PauliAnswer P) ι) (W : PauliKind)
    (lift : Op ι → Op κ) (T : PauliRegister P → Op κ) (theta delta : EuclideanSpace ℂ κ) {δ r : ℝ}
    (hlift_add : ∀ A B, lift (A + B) = lift A + lift B)
    (hlift_contr : (lift (ProjectiveSetting.wrongFormEffect (.pauli W) M))ᴴ *
      lift (ProjectiveSetting.wrongFormEffect (.pauli W) M) ≤ 1)
    (hstate : ‖theta - delta‖ ≤ δ)
    (htheta : ‖applyOperatorToState (lift (ProjectiveSetting.wrongFormEffect (.pauli W) M)) theta‖ ^ 2 ≤ r) :
    (∑ u : PauliRegister P, ‖applyOperatorToState (lift (M.effect (.pauliOutcome u)) - T u) delta‖ ^ 2) ≤
      2 * (∑ u : PauliRegister P, ‖applyOperatorToState (lift ((M.postprocess pauliAnswerOrZero).effect u) - T u) delta‖ ^ 2) +
        4 * δ ^ 2 + 4 * r := by
  classical
  let E := ProjectiveSetting.wrongFormEffect (.pauli W) M
  let Q := lift E
  have hbad : ‖applyOperatorToState Q delta‖ ^ 2 ≤ 2 * δ ^ 2 + 2 * r := by
    have h1 : ‖applyOperatorToState Q (delta - theta)‖ ≤ δ :=
      (norm_applyOperatorToState_le hlift_contr _).trans (by rwa [norm_sub_rev])
    rw [show applyOperatorToState Q delta = applyOperatorToState Q (delta - theta) + applyOperatorToState Q theta by
      simp [applyOperatorToState]]
    have hsq := pow_le_pow_left₀ (norm_nonneg _)
      (norm_add_le (applyOperatorToState Q (delta - theta)) (applyOperatorToState Q theta)) 2
    have h1sq := pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [sq_nonneg (‖applyOperatorToState Q (delta - theta)‖ - ‖applyOperatorToState Q theta‖)]
  have hcomp (u : PauliRegister P) : (M.postprocess pauliAnswerOrZero).effect u =
      M.effect (.pauliOutcome u) + if u = 0 then E else 0 := by
    rw [Measurement.postprocess_effect, show E = ∑ a ∈ Finset.univ.filter (fun a => validPauliAnswer (.pauli W) a = false),
      M.effect a from rfl, Finset.sum_filter]
    by_cases hu : u = 0
    · subst u; simp only [ite_true]
      calc (∑ a, if pauliAnswerOrZero a = 0 then M.effect a else 0)
          = ∑ a, ((if a = .pauliOutcome 0 then M.effect a else 0) +
              (if validPauliAnswer (.pauli W) a = false then M.effect a else 0)) :=
            Finset.sum_congr rfl fun a _ => by
              cases a with
              | pauliOutcome v => by_cases hv : v = 0 <;> simp [pauliAnswerOrZero, validPauliAnswer, hv]
              | _ => simp [pauliAnswerOrZero, validPauliAnswer]
        _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_ite_eq']; simp [E, ProjectiveSetting.wrongFormEffect, Finset.sum_filter]
    · simp only [hu, ite_false, add_zero]
      rw [Finset.sum_eq_single (.pauliOutcome u)]
      · simp [pauliAnswerOrZero]
      · intro a _ ha; cases a <;> simp_all [pauliAnswerOrZero, Ne.symm hu]
      · simp
  have hpt (u : PauliRegister P) :
      ‖applyOperatorToState (lift (M.effect (.pauliOutcome u)) - T u) delta‖ ^ 2 ≤
        2 * ‖applyOperatorToState (lift ((M.postprocess pauliAnswerOrZero).effect u) - T u) delta‖ ^ 2 +
          if u = 0 then 2 * ‖applyOperatorToState Q delta‖ ^ 2 else 0 := by
    rw [hcomp u]
    by_cases hu : u = 0
    · subst u; simp only [ite_true]
      have hvec : applyOperatorToState (lift (M.effect (.pauliOutcome 0)) - T 0) delta =
          applyOperatorToState (lift (M.effect (.pauliOutcome 0) + E) - T 0) delta - applyOperatorToState Q delta := by
        rw [hlift_add]; simp only [Q, applyOperatorToState, map_sub, LinearMap.sub_apply, map_add, LinearMap.add_apply]; abel
      rw [hvec]
      have hsq := pow_le_pow_left₀ (norm_nonneg _)
        (norm_sub_le (applyOperatorToState (lift (M.effect (.pauliOutcome 0) + E) - T 0) delta)
          (applyOperatorToState Q delta)) 2
      nlinarith [sq_nonneg (‖applyOperatorToState (lift (M.effect (.pauliOutcome 0) + E) - T 0) delta‖ -
        ‖applyOperatorToState Q delta‖)]
    · simp only [hu, ite_false, add_zero]
      nlinarith [sq_nonneg ‖applyOperatorToState (lift (M.effect (.pauliOutcome u)) - T u) delta‖]
  calc _ ≤ ∑ u, (2 * ‖applyOperatorToState (lift ((M.postprocess pauliAnswerOrZero).effect u) - T u) delta‖ ^ 2 +
          if u = 0 then 2 * ‖applyOperatorToState Q delta‖ ^ 2 else 0) := Finset.sum_le_sum fun u _ => hpt u
    _ = 2 * (∑ u, ‖applyOperatorToState (lift ((M.postprocess pauliAnswerOrZero).effect u) - T u) delta‖ ^ 2) +
          2 * ‖applyOperatorToState Q delta‖ ^ 2 := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp
    _ ≤ _ := by linarith

theorem pauli_soundness :
    ∃ a b : ℝ, 1 ≤ a ∧ 0 < b ∧ b < 1 ∧
      ∀ (P : AdmissibleParams) (ε : ℝ), 0 ≤ ε →
        ∀ S : Strategy (pauliBasisTest P), 1 - ε ≤ S.value →
          ∃ w : PauliSoundnessWitness P S,
            ‖isometryTensor w.φA w.φB S.ψ - idealState P w.aux‖ ≤ deltaQld a b ε P.m P.d P.q ∧
            (∀ W : PauliKind, rawPauliOperatorDistanceA P S w W ≤ deltaQld a b ε P.m P.d P.q) ∧
            (∀ W : PauliKind, rawPauliOperatorDistanceB P S w W ≤ deltaQld a b ε P.m P.d P.q) := by
  letI : Nonempty PauliEdge := pauliEdge_nonempty
  obtain ⟨a, b, ha, hb, hb1, hcompleted⟩ := exists_arbitrary_completed_bounds
  let K : ℝ := 2 + 4 * (Fintype.card PauliEdge : ℝ)
  let A : ℝ := K * (21 * a ^ 2)
  have hK : 1 ≤ K := by dsimp [K]; linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card PauliEdge)]
  have h21 : 1 ≤ 21 * a ^ 2 := by nlinarith
  have hA : 1 ≤ A := one_le_mul_of_one_le_of_one_le hK h21
  have haA : a ≤ A := (by nlinarith : a ≤ 21 * a ^ 2).trans (le_mul_of_one_le_left (by positivity) hK)
  have hsmall (P : AdmissibleParams) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
      (S : Strategy (pauliBasisTest P)) (hwin : 1 - ε ≤ S.value) :
      ∃ w : PauliSoundnessWitness P S,
        ‖isometryTensor w.φA w.φB S.ψ - idealState P w.aux‖ ≤ deltaQld A b ε P.m P.d P.q ∧
        (∀ W : PauliKind, rawPauliOperatorDistanceA P S w W ≤ deltaQld A b ε P.m P.d P.q) ∧
        (∀ W : PauliKind, rawPauliOperatorDistanceB P S w W ≤ deltaQld A b ε P.m P.d P.q) := by
    obtain ⟨w, hst, hA0, hB0⟩ := hcompleted P ε hε0 hε1 S hwin
    have hrej (e : PauliEdge) :
        avgOver (uniformDistribution (PauliSpace P)) (WinImplications.pauliRejectionAt S e) ≤
          (Fintype.card PauliEdge : ℝ) * ε := by
      have havg : avgOver (uniformDistribution (PauliEdge × PauliSpace P))
          (fun ez => WinImplications.pauliRejectionAt S ez.1 ez.2) ≤ ε := by
        rw [show avgOver (uniformDistribution (PauliEdge × PauliSpace P))
            (fun ez => WinImplications.pauliRejectionAt S ez.1 ez.2) = 1 - S.value by
          rw [← WinImplications.rejectionEventAverage_eq_one_sub_value S]
          unfold pauliBasisTest pauliQuestionDistribution; rw [Distribution.avgOver_map]; rfl]; linarith
      exact (WinImplications.avgOver_uniform_fixed_le_card_mul_prod _ (fun e z => WinImplications.pauliRejectionAt_nonneg S e z) e).trans
        (mul_le_mul_of_nonneg_left havg (Nat.cast_nonneg _))
    have habs : 2 * deltaQld a b ε P.m P.d P.q + 4 * deltaQld a b ε P.m P.d P.q ^ 2 +
        4 * (Fintype.card PauliEdge : ℝ) * ε ≤ deltaQld A b ε P.m P.d P.q := by
      let d := deltaQld a b ε P.m P.d P.q
      have hterm0 : 0 ≤ ε ^ b + (P.q : ℝ) ^ (-b) + (2 : ℝ) ^ (-(b * ((P.m * P.d : ℕ) : ℝ))) :=
        add_nonneg (add_nonneg (Real.rpow_nonneg hε0 _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
          (Real.rpow_nonneg (by norm_num) _)
      have hd : 0 ≤ d := by
        unfold d deltaQld; simp only [Real.rpow_eq_pow]
        exact mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) hterm0
      have hεd : ε ≤ d := by
        have hmd : (1 : ℝ) ≤ ((P.m * P.d : ℕ) : ℝ) := Nat.one_le_cast.mpr (Nat.mul_pos P.one_le_m P.hd)
        have hpref : 1 ≤ a * ((P.m * P.d : ℕ) : ℝ) ^ a :=
          one_le_mul_of_one_le_of_one_le ha (Real.one_le_rpow hmd (by linarith))
        have hεp : ε ≤ ε ^ b := by simpa using Real.rpow_le_rpow_of_exponent_ge' hε0 hε1 hb.le hb1.le
        unfold d deltaQld; simp only [Real.rpow_eq_pow]
        nlinarith [mul_nonneg (sub_nonneg.mpr hpref) hterm0,
          Real.rpow_nonneg (Nat.cast_nonneg P.q) (-b),
          Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-(b * ((P.m * P.d : ℕ) : ℝ)))]
      have hcard : (0 : ℝ) ≤ Fintype.card PauliEdge := Nat.cast_nonneg _
      calc 2 * d + 4 * d ^ 2 + 4 * (Fintype.card PauliEdge : ℝ) * ε
          ≤ K * (3 * d + 6 * d ^ 2) := by
            dsimp [K]; nlinarith [mul_nonneg hcard (sub_nonneg.mpr hεd), mul_nonneg hcard hd, mul_nonneg hcard (sq_nonneg d), sq_nonneg d]
        _ ≤ K * deltaQld (21 * a ^ 2) b ε P.m P.d P.q :=
            mul_le_mul_of_nonneg_left (three_add_six_sq_deltaQld_le ha hb hε0 hε1) (by linarith)
        _ ≤ deltaQld A b ε P.m P.d P.q := scale_deltaQld_le h21 hε0 hK
    refine ⟨w, hst.trans (deltaQld_mono ha haA le_rfl hb hε0 hε1), fun W => ?_, fun W => ?_⟩
    · let M := S.A (pauliQuestion P W); let N := M.postprocess (validPauliAnswer (.pauli W))
      have hE : ProjectiveSetting.wrongFormEffect (.pauli W) M = N.effect false := by
        rw [ProjectiveSetting.wrongFormEffect, Measurement.postprocess_effect]
      have hmass : stateQForm S.ψ (heteroKron (ProjectiveSetting.wrongFormEffect (.pauli W) M) 1) ≤
          (Fintype.card PauliEdge : ℝ) * ε := by
        refine (avgOver_uniform_const (α := PauliSpace P) _).symm.trans_le ?_
        refine (avgOver_mono _ _ (WinImplications.pauliRejectionAt S (WinImplications.pauliPointEdge W)) fun z => ?_).trans (hrej _)
        have hm : stateQForm S.ψ (heteroKron (ProjectiveSetting.wrongFormEffect (.pauli W) M) 1) =
            aliceEventWeight S (pauliQuestion P W) (fun a => validPauliAnswer (.pauli W) a = false) := by
          unfold ProjectiveSetting.wrongFormEffect aliceEventWeight
          rw [DistanceCalculus.heteroKron_finset_sum_left, DistanceCalculus.stateQForm_finset_sum, Finset.sum_filter]
          exact Finset.sum_congr rfl fun a _ => by by_cases h : validPauliAnswer (.pauli W) a = false <;> simp [h, stateQForm, aliceOutcomeWeight, M]
        rw [hm, ← outcome_event_weight_left_eq S (pauliQuestion P W) (.point W, pauliCL P (.point W) z)]
        unfold WinImplications.pauliRejectionAt WinImplications.pauliSourceQuestions
        simp only [WinImplications.pauliPointEdge, pauliCL, pauliQuestion]
        exact outcome_event_weight_mono S _ _ _ _ fun a b ha => by simp [pauliWinPredicate, ha]
      have hcontr : (liftedAEffect S (ιB' := w.ιB') w.φA (ProjectiveSetting.wrongFormEffect (.pauli W) M))ᴴ *
          liftedAEffect S w.φA (ProjectiveSetting.wrongFormEffect (.pauli W) M) ≤ 1 := by
        rw [liftedAEffect_eq]
        exact conjTranspose_mul_le_one_leftTensor
          (conjTranspose_mul_le_one_conjIsometry w.φA (by rw [hE]; exact conjTranspose_mul_le_one_of_effect N false))
      have hraw := raw_pauli_side_le (r := (Fintype.card PauliEdge : ℝ) * ε) M W (liftedAEffect S w.φA) (pauliProjOnA'' P W)
        (isometryTensor w.φA w.φB S.ψ) (idealState P w.aux)
        (fun X Y => by simp only [liftedAEffect_eq, ← heteroKron_add_left, conjIsometry, Matrix.mul_add, Matrix.add_mul])
        hcontr hst (by
          rw [liftedAEffect_eq, applyOperatorToState_leftTensor_conjIsometry, norm_isometryTensor, norm_applyOperatorToState_sq]
          have hK0 : 0 ≤ heteroKron (ProjectiveSetting.wrongFormEffect (.pauli W) M) (1 : Op S.ιB) :=
            kronecker_nonneg (by rw [hE]; exact N.pos false) (by simp)
          have hK1 : heteroKron (ProjectiveSetting.wrongFormEffect (.pauli W) M) (1 : Op S.ιB) ≤ 1 := by
            rw [← Matrix.one_kronecker_one]; exact kronecker_mono_left (by rw [hE]; exact measurement_effect_le_one N false) (by simp)
          rw [(Matrix.nonneg_iff_posSemidef.mp hK0).isHermitian.eq]
          exact (quadratic_form_mono (sq_le_self hK0 hK1) S.ψ).trans hmass)
      have hA' : pauliOperatorDistanceA P S w W ≤ deltaQld a b ε P.m P.d P.q := hA0 W
      unfold rawPauliOperatorDistanceA; unfold pauliOperatorDistanceA at hA'; linarith
    · let M := S.B (pauliQuestion P W); let N := M.postprocess (validPauliAnswer (.pauli W))
      have hE : ProjectiveSetting.wrongFormEffect (.pauli W) M = N.effect false := by
        rw [ProjectiveSetting.wrongFormEffect, Measurement.postprocess_effect]
      have hmass : stateQForm S.ψ (heteroKron 1 (ProjectiveSetting.wrongFormEffect (.pauli W) M)) ≤
          (Fintype.card PauliEdge : ℝ) * ε := by
        refine (avgOver_uniform_const (α := PauliSpace P) _).symm.trans_le ?_
        refine (avgOver_mono _ _ (WinImplications.pauliRejectionAt S (WinImplications.pointPauliEdge W)) fun z => ?_).trans (hrej _)
        have hm : stateQForm S.ψ (heteroKron 1 (ProjectiveSetting.wrongFormEffect (.pauli W) M)) =
            bobEventWeight S (pauliQuestion P W) (fun b => validPauliAnswer (.pauli W) b = false) := by
          unfold ProjectiveSetting.wrongFormEffect bobEventWeight
          rw [DistanceCalculus.heteroKron_finset_sum_right, DistanceCalculus.stateQForm_finset_sum, Finset.sum_filter]
          exact Finset.sum_congr rfl fun b _ => by by_cases h : validPauliAnswer (.pauli W) b = false <;> simp [h, stateQForm, bobOutcomeWeight, M]
        rw [hm, ← outcome_event_weight_right_eq S (.point W, pauliCL P (.point W) z) (pauliQuestion P W)]
        unfold WinImplications.pauliRejectionAt WinImplications.pauliSourceQuestions
        simp only [WinImplications.pointPauliEdge, pauliCL, pauliQuestion]
        exact outcome_event_weight_mono S _ _ _ _ fun a b hb => by simp [pauliWinPredicate, hb]
      have hcontr : (liftedBEffect S (ιA' := w.ιA') w.φB (ProjectiveSetting.wrongFormEffect (.pauli W) M))ᴴ *
          liftedBEffect S w.φB (ProjectiveSetting.wrongFormEffect (.pauli W) M) ≤ 1 := by
        rw [liftedBEffect_eq]
        exact conjTranspose_mul_le_one_rightTensor
          (conjTranspose_mul_le_one_conjIsometry w.φB (by rw [hE]; exact conjTranspose_mul_le_one_of_effect N false))
      have hraw := raw_pauli_side_le (r := (Fintype.card PauliEdge : ℝ) * ε) M W (liftedBEffect S w.φB) (pauliProjOnB'' P W)
        (isometryTensor w.φA w.φB S.ψ) (idealState P w.aux)
        (fun X Y => by simp only [liftedBEffect_eq, ← heteroKron_add_right, conjIsometry, Matrix.mul_add, Matrix.add_mul])
        hcontr hst (by
          rw [liftedBEffect_eq, applyOperatorToState_rightTensor_conjIsometry, norm_isometryTensor, norm_applyOperatorToState_sq]
          have hK0 : 0 ≤ heteroKron (1 : Op S.ιA) (ProjectiveSetting.wrongFormEffect (.pauli W) M) :=
            kronecker_nonneg (by simp) (by rw [hE]; exact N.pos false)
          have hK1 : heteroKron (1 : Op S.ιA) (ProjectiveSetting.wrongFormEffect (.pauli W) M) ≤ 1 := by
            rw [← Matrix.one_kronecker_one]; exact kronecker_le_kronecker_right_one (by simp) (by rw [hE]; exact measurement_effect_le_one N false)
          rw [(Matrix.nonneg_iff_posSemidef.mp hK0).isHermitian.eq]
          exact (quadratic_form_mono (sq_le_self hK0 hK1) S.ψ).trans hmass)
      have hB' : pauliOperatorDistanceB P S w W ≤ deltaQld a b ε P.m P.d P.q := hB0 W
      unfold rawPauliOperatorDistanceB; unfold pauliOperatorDistanceB at hB'; linarith
  refine ⟨A, b, hA, hb, hb1, fun P ε hε0 S hwin => ?_⟩
  rcases le_or_gt ε 1 with hε1 | hε1
  · exact hsmall P ε hε0 hε1 S hwin
  · obtain ⟨w, hst, hAr, hBr⟩ := hsmall P 1 zero_le_one le_rfl S (by simpa using S.value_nonneg)
    have hm : deltaQld A b 1 P.m P.d P.q ≤ deltaQld A b ε P.m P.d P.q := by
      unfold deltaQld; simp only [Real.rpow_eq_pow]
      exact mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add (Real.rpow_le_rpow zero_le_one hε1.le hb.le) le_rfl) le_rfl)
        (mul_nonneg (by linarith) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    exact ⟨w, hst.trans hm, fun W => (hAr W).trans hm, fun W => (hBr W).trans hm⟩

end

end MIPStarRE.QPBT
