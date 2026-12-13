module

public import QPBT.Games.DistanceTheorems
public import QPBT.Test.MagicSquareTheorems.Basic

@[expose] public section

open scoped BigOperators Matrix MatrixOrder ComplexOrder

namespace MIPStarRE.QPBT.MagicSquareRigidity

open MIPStarRE.LDT hiding Measurement
open MIPStarRE.Quantum MIPStarRE.QPBT.DistanceCalculus

noncomputable section

theorem mul_eq_zero_of_isProj_family {d α : Type*} [Fintype d] [DecidableEq d]
    [Fintype α] {P : α → Op d} (hP : ∀ a, IsProj (P a))
    (hsum : ∑ a, P a ≤ 1) {a b : α} (hab : a ≠ b) : P a * P b = 0 := by
  classical
  have hle1 : P a + P b ≤ 1 := by
    refine le_trans ?_ hsum
    rw [← Finset.sum_pair hab]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun c _ _ => (hP c).nonneg
  have hle : Complex.re (Matrix.trace (P a * P b)) ≤ 0 := by
    have h := trace_mul_nonneg_of_nonneg (hP a).nonneg (sub_nonneg.mpr hle1)
    rw [show P a * (1 - (P a + P b)) = -(P a * P b) by
      rw [Matrix.mul_sub, Matrix.mul_add, (hP a).isIdempotentElem.eq, Matrix.mul_one]; abel] at h
    simpa using h
  exact mul_eq_zero_of_nonneg_of_trace_mul_eq_zero (hP a).nonneg (hP b).nonneg
    (le_antisymm hle (trace_mul_nonneg_of_nonneg (hP a).nonneg (hP b).nonneg))

def naimarkEmbedding (ι α : Type) [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] :
    EuclideanSpace ℂ ι →ₗᵢ[ℂ] EuclideanSpace ℂ (ι × Option α) :=
  LinearMap.isometryOfInner
    { toFun := fun x => (EuclideanSpace.equiv (ι × Option α) ℂ).symm
        (fun p => if p.2 = none then x p.1 else 0)
      map_add' := fun x y => by ext p; by_cases h : p.2 = none <;> simp [h]
      map_smul' := fun c x => by ext p; by_cases h : p.2 = none <;> simp [h] }
    fun x y => by simp [PiLp.inner_apply, Fintype.sum_prod_type]

@[simp] private theorem naimarkEmbedding_apply {ι α : Type} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] (x : EuclideanSpace ℂ ι) (p : ι × Option α) :
    naimarkEmbedding ι α x p = if p.2 = none then x p.1 else 0 := rfl

def naimarkCompression {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    (M : Op (ι × Option α)) : Op ι :=
  M.submatrix (fun i => (i, none)) (fun j => (j, none))

def naimarkInflation {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    (M : Op ι) : Op (ι × Option α) :=
  Matrix.of fun p q => if p.2 = none ∧ q.2 = none then M p.1 q.1 else 0

def naimarkDilatedState (α : Type) [Fintype α] [DecidableEq α]
    {ιA ιB : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    (ψ : EuclideanSpace ℂ (ιA × ιB)) :
    EuclideanSpace ℂ ((ιA × Option α) × (ιB × Option α)) :=
  isometryTensor (naimarkEmbedding ιA α) (naimarkEmbedding ιB α) ψ

theorem naimarkDilatedState_apply (α : Type) [Fintype α] [DecidableEq α]
    {ιA ιB : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    (ψ : EuclideanSpace ℂ (ιA × ιB)) (p : (ιA × Option α) × (ιB × Option α)) :
    naimarkDilatedState α ψ p =
      if p.1.2 = none ∧ p.2.2 = none then ψ (p.1.1, p.2.1) else 0 := by
  classical
  obtain ⟨⟨i, oa⟩, ⟨j, ob⟩⟩ := p
  simp only [naimarkDilatedState, isometryTensor, naimarkEmbedding_apply]
  by_cases hoa : oa = none
  · by_cases hob : ob = none <;> simp [hoa, hob, EuclideanSpace.equiv, eq_comm]
  · simp [hoa]

def outcomeEventWeight {G : Game} (S : Strategy G) (x : G.QuestionA) (y : G.QuestionB)
    (E : G.AnswerA → G.AnswerB → Prop) [DecidableRel E] : ℝ :=
  ∑ a : G.AnswerA, ∑ b : G.AnswerB, if E a b then outcomeWeight S x y a b else 0

def isometryMatrix {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
    (φ : EuclideanSpace ℂ ι →ₗᵢ[ℂ] EuclideanSpace ℂ ι') : Matrix ι' ι ℂ :=
  Matrix.toEuclideanLin.symm φ.toLinearMap

theorem conjIsometry_eq {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
    (φ : EuclideanSpace ℂ ι →ₗᵢ[ℂ] EuclideanSpace ℂ ι') (M : Op ι) :
    conjIsometry φ M = isometryMatrix φ * M * (isometryMatrix φ)ᴴ := rfl

private theorem isometryMatrix_mulVec {ι ι' : Type} [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι']
    (φ : EuclideanSpace ℂ ι →ₗᵢ[ℂ] EuclideanSpace ℂ ι') (x : EuclideanSpace ℂ ι) :
    isometryMatrix φ *ᵥ WithLp.ofLp x = WithLp.ofLp (φ x) :=
  congrArg WithLp.ofLp (show Matrix.toEuclideanLin (isometryMatrix φ) x = φ x by
    rw [isometryMatrix, Matrix.toEuclideanLin.apply_symm_apply]; rfl)

theorem isometryMatrix_apply {ι ι' : Type} [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι']
    (φ : EuclideanSpace ℂ ι →ₗᵢ[ℂ] EuclideanSpace ℂ ι') (k : ι') (i : ι) :
    isometryMatrix φ k i = φ ((EuclideanSpace.equiv ι ℂ).symm (Pi.single i 1)) k := by
  have h := congrFun (isometryMatrix_mulVec φ ((EuclideanSpace.equiv ι ℂ).symm (Pi.single i 1))) k
  rw [← h]; simp [Matrix.mulVec, dotProduct, EuclideanSpace.equiv, eq_comm]

private theorem isometryMatrix_comp {ι κ ν : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]
    (φ : EuclideanSpace ℂ κ →ₗᵢ[ℂ] EuclideanSpace ℂ ν)
    (E : EuclideanSpace ℂ ι →ₗᵢ[ℂ] EuclideanSpace ℂ κ) :
    isometryMatrix (φ.comp E) = isometryMatrix φ * isometryMatrix E := by
  ext k i
  have h := congrFun (isometryMatrix_mulVec φ (E ((EuclideanSpace.equiv ι ℂ).symm (Pi.single i 1)))) k
  rw [isometryMatrix_apply, Matrix.mul_apply]; simp only [isometryMatrix_apply E]
  simpa [Matrix.mulVec, dotProduct] using h.symm

theorem isometryTensor_apply_eq {ιA ιB κA κB : Type}
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    [Fintype κA] [DecidableEq κA] [Fintype κB] [DecidableEq κB]
    (φA : EuclideanSpace ℂ ιA →ₗᵢ[ℂ] EuclideanSpace ℂ κA)
    (φB : EuclideanSpace ℂ ιB →ₗᵢ[ℂ] EuclideanSpace ℂ κB)
    (ψ : EuclideanSpace ℂ (ιA × ιB)) (p : κA × κB) :
    isometryTensor φA φB ψ p =
      ∑ q : ιA × ιB, Matrix.kronecker (isometryMatrix φA) (isometryMatrix φB) p q * ψ q := by
  simp [isometryTensor, Matrix.kronecker, Fintype.sum_prod_type, isometryMatrix_apply,
    EuclideanSpace.equiv, mul_assoc]

theorem isometryTensor_comp {ιA ιB κA κB νA νB : Type}
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    [Fintype κA] [DecidableEq κA] [Fintype κB] [DecidableEq κB]
    [Fintype νA] [DecidableEq νA] [Fintype νB] [DecidableEq νB]
    (φA : EuclideanSpace ℂ κA →ₗᵢ[ℂ] EuclideanSpace ℂ νA)
    (φB : EuclideanSpace ℂ κB →ₗᵢ[ℂ] EuclideanSpace ℂ νB)
    (EA : EuclideanSpace ℂ ιA →ₗᵢ[ℂ] EuclideanSpace ℂ κA)
    (EB : EuclideanSpace ℂ ιB →ₗᵢ[ℂ] EuclideanSpace ℂ κB)
    (ψ : EuclideanSpace ℂ (ιA × ιB)) :
    isometryTensor (φA.comp EA) (φB.comp EB) ψ = isometryTensor φA φB (isometryTensor EA EB ψ) := by
  ext p
  rw [isometryTensor_apply_eq, isometryTensor_apply_eq]
  simp only [isometryTensor_apply_eq, isometryMatrix_comp, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hk : (isometryMatrix φA * isometryMatrix EA).kronecker (isometryMatrix φB * isometryMatrix EB) =
      (isometryMatrix φA).kronecker (isometryMatrix φB) * (isometryMatrix EA).kronecker (isometryMatrix EB) :=
    Matrix.mul_kronecker_mul _ _ _ _
  rw [hk, Matrix.mul_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ => by ring

theorem conjIsometry_comp_naimarkEmbedding {ι α κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ]
    (φ : EuclideanSpace ℂ (ι × Option α) →ₗᵢ[ℂ] EuclideanSpace ℂ κ) (M : Op ι) :
    conjIsometry (φ.comp (naimarkEmbedding ι α)) M = conjIsometry φ (naimarkInflation (α := α) M) := by
  have h1 : conjIsometry (naimarkEmbedding ι α) M = naimarkInflation (α := α) M := by
    ext p q
    simp only [conjIsometry_eq, Matrix.mul_apply, Matrix.conjTranspose_apply, isometryMatrix_apply,
      naimarkEmbedding_apply, naimarkInflation, Matrix.of_apply, EuclideanSpace.equiv]
    by_cases hp : p.2 = none
    · by_cases hq : q.2 = none <;> simp [hp, hq, eq_comm]
    · simp [hp]
  rw [conjIsometry_eq, isometryMatrix_comp, Matrix.conjTranspose_mul]
  simpa [conjIsometry_eq, Matrix.mul_assoc] using congrArg (fun X => isometryMatrix φ * X * (isometryMatrix φ)ᴴ) h1

theorem applyOperatorToState_one {ι : Type*} [Fintype ι] [DecidableEq ι] (v : EuclideanSpace ℂ ι) :
    applyOperatorToState (1 : Op ι) v = v := by simp [applyOperatorToState]

theorem applyOperatorToState_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Op ι) (u v : EuclideanSpace ℂ ι) :
    applyOperatorToState M (u - v) = applyOperatorToState M u - applyOperatorToState M v := by
  simp [applyOperatorToState]

theorem applyOperatorToState_add_op {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M N : Op ι) (v : EuclideanSpace ℂ ι) :
    applyOperatorToState (M + N) v = applyOperatorToState M v + applyOperatorToState N v := by
  simp [applyOperatorToState]

theorem applyOperatorToState_sub_op {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M N : Op ι) (v : EuclideanSpace ℂ ι) :
    applyOperatorToState (M - N) v = applyOperatorToState M v - applyOperatorToState N v := by
  simp [applyOperatorToState]

theorem applyOperatorToState_finset_sum {ι γ : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset γ) (M : γ → Op ι) (ψ : EuclideanSpace ℂ ι) :
    applyOperatorToState (∑ c ∈ s, M c) ψ = ∑ c ∈ s, applyOperatorToState (M c) ψ := by
  simp [applyOperatorToState]

theorem toEuclideanLin_mul_apply {m n o : Type*} [Fintype n] [Fintype o]
    [DecidableEq n] [DecidableEq o]
    (A : Matrix m n ℂ) (B : Matrix n o ℂ) (v : EuclideanSpace ℂ o) :
    Matrix.toEuclideanLin (A * B) v = Matrix.toEuclideanLin A (Matrix.toEuclideanLin B v) := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]

private theorem norm_toEuclideanLin_sq {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) (v : EuclideanSpace ℂ n) :
    ‖Matrix.toEuclideanLin A v‖ ^ 2 = (inner ℂ v (Matrix.toEuclideanLin (Aᴴ * A) v)).re := by
  rw [@norm_sq_eq_re_inner ℂ, Matrix.toEuclideanLin_conjTranspose_mul_self]
  exact congrArg Complex.re (LinearMap.adjoint_inner_right _ _ _).symm

theorem norm_toEuclideanLin_of_conjTranspose_mul_eq_one {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq n] {A : Matrix m n ℂ} (hA : Aᴴ * A = 1) (v : EuclideanSpace ℂ n) :
    ‖Matrix.toEuclideanLin A v‖ = ‖v‖ := by
  have h := norm_toEuclideanLin_sq A v
  rw [hA, show Matrix.toEuclideanLin (1 : Matrix n n ℂ) v = v by simp [Matrix.toEuclideanLin],
    show (inner ℂ v v).re = ‖v‖ ^ 2 by simpa using inner_self_eq_norm_sq (𝕜 := ℂ) v] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

theorem norm_applyOperatorToState_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Op ι) (v : EuclideanSpace ℂ ι) :
    ‖applyOperatorToState K v‖ ^ 2 = (inner ℂ v (applyOperatorToState (Kᴴ * K) v)).re :=
  norm_toEuclideanLin_sq K v

theorem norm_applyOperatorToState_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Op ι} (hK : Kᴴ * K ≤ 1) (v : EuclideanSpace ℂ ι) :
    ‖applyOperatorToState K v‖ ≤ ‖v‖ := by
  have h := quadratic_form_mono hK v
  rw [← norm_applyOperatorToState_sq, applyOperatorToState_one,
    show (inner ℂ v v).re = ‖v‖ ^ 2 by simpa using inner_self_eq_norm_sq (𝕜 := ℂ) v] at h
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

theorem conjTranspose_mul_le_one_of_isProj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Op ι} (hP : IsProj P) : Pᴴ * P ≤ 1 := by
  rw [← Matrix.star_eq_conjTranspose, hP.isSelfAdjoint.star_eq, hP.isIdempotentElem.eq]
  exact sub_nonneg.mp hP.one_sub.nonneg

theorem conjTranspose_mul_le_one_of_effect {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    (M : MIPStarRE.Quantum.Measurement α ι) (a : α) : (M.effect a)ᴴ * M.effect a ≤ 1 := by
  rw [measurement_effect_hermitian]
  exact (sq_le_self (M.pos a) (measurement_effect_le_one M a)).trans (measurement_effect_le_one M a)

theorem conjTranspose_mul_le_one_leftTensor {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] [DecidableEq ιB] {A : Op ιA} (hA : Aᴴ * A ≤ 1) :
    (heteroKron A (1 : Op ιB))ᴴ * heteroKron A (1 : Op ιB) ≤ 1 := by
  change (leftTensor (ι₂ := ιB) A)ᴴ * leftTensor (ι₂ := ιB) A ≤ 1
  rw [leftTensor_conjTranspose, leftTensor_mul_leftTensor]; exact leftTensor_le_one hA

theorem conjTranspose_mul_le_one_rightTensor {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] [DecidableEq ιB] {B : Op ιB} (hB : Bᴴ * B ≤ 1) :
    (heteroKron (1 : Op ιA) B)ᴴ * heteroKron (1 : Op ιA) B ≤ 1 := by
  change (rightTensor (ι₁ := ιA) B)ᴴ * rightTensor (ι₁ := ιA) B ≤ 1
  rw [rightTensor_conjTranspose, rightTensor_mul_rightTensor]; exact rightTensor_le_one hB

theorem heteroKron_finset_sum_left {β ιA ιB : Type*} (s : Finset β) (A : β → Op ιA) (C : Op ιB) :
    heteroKron (∑ b ∈ s, A b) C = ∑ b ∈ s, heteroKron (A b) C :=
  DistanceCalculus.heteroKron_finset_sum_left s A C

theorem heteroKron_finset_sum_right {β ιA ιB : Type*} (s : Finset β) (A : Op ιA) (C : β → Op ιB) :
    heteroKron A (∑ b ∈ s, C b) = ∑ b ∈ s, heteroKron A (C b) :=
  DistanceCalculus.heteroKron_finset_sum_right s A C

theorem stateQForm_finset_sum {β ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : EuclideanSpace ℂ ι) (s : Finset β) (M : β → Op ι) :
    stateQForm ψ (∑ b ∈ s, M b) = ∑ b ∈ s, stateQForm ψ (M b) :=
  DistanceCalculus.stateQForm_finset_sum ψ s M

theorem opFamilyDistSq_uniform_unit {γ ι : Type*} [Fintype γ] [Fintype ι] [DecidableEq ι]
    (M N : Unit → γ → Op ι) (ψ : EuclideanSpace ℂ ι) :
    opFamilyDistSq (uniformDistribution Unit) M N ψ =
      ∑ c : γ, ‖applyOperatorToState (M () c - N () c) ψ‖ ^ 2 := by
  unfold opFamilyDistSq avgOver; simp [uniformDistribution, Distribution.uniformOnFinset_weight]

theorem isometryMatrix_conjTranspose_mul {ι ι' : Type} [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] (φ : EuclideanSpace ℂ ι →ₗᵢ[ℂ] EuclideanSpace ℂ ι') :
    (isometryMatrix φ)ᴴ * isometryMatrix φ = 1 := by
  apply Matrix.toEuclideanLin.injective
  rw [Matrix.toEuclideanLin_conjTranspose_mul_self,
    show Matrix.toEuclideanLin (isometryMatrix φ) = φ.toLinearMap from
      Matrix.toEuclideanLin.apply_symm_apply _, φ.adjoint_comp_self']
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_one]

theorem isometryMatrix_mul_conjTranspose_le_one {ι ι' : Type} [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] (φ : EuclideanSpace ℂ ι →ₗᵢ[ℂ] EuclideanSpace ℂ ι') :
    isometryMatrix φ * (isometryMatrix φ)ᴴ ≤ 1 := by
  have hproj : IsProj (isometryMatrix φ * (isometryMatrix φ)ᴴ) :=
    ⟨by change (_ * _) * (_ * _) = _; rw [Matrix.mul_assoc, ← Matrix.mul_assoc (isometryMatrix φ)ᴴ,
        isometryMatrix_conjTranspose_mul, Matrix.one_mul],
     by change star _ = _; simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul]⟩
  exact sub_nonneg.mp hproj.one_sub.nonneg

theorem conjTranspose_mul_le_one_conjIsometry {ι ι' : Type} [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι']
    (φ : EuclideanSpace ℂ ι →ₗᵢ[ℂ] EuclideanSpace ℂ ι') {A : Op ι} (hA : Aᴴ * A ≤ 1) :
    (conjIsometry φ A)ᴴ * conjIsometry φ A ≤ 1 := by
  rw [conjIsometry_eq, show (isometryMatrix φ * A * (isometryMatrix φ)ᴴ)ᴴ *
      (isometryMatrix φ * A * (isometryMatrix φ)ᴴ) =
      isometryMatrix φ * (Aᴴ * A) * (isometryMatrix φ)ᴴ by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (isometryMatrix φ)ᴴ (isometryMatrix φ), isometryMatrix_conjTranspose_mul, Matrix.one_mul]]
  refine le_trans ?_ (isometryMatrix_mul_conjTranspose_le_one φ)
  rw [← Matrix.mul_one (isometryMatrix φ), Matrix.le_iff]
  convert (Matrix.le_iff.mp hA).mul_mul_conjTranspose_same (isometryMatrix φ) using 1
  simp [Matrix.mul_sub, Matrix.sub_mul]

theorem conjIsometry_mul {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
    (φ : EuclideanSpace ℂ ι →ₗᵢ[ℂ] EuclideanSpace ℂ ι') (A B : Op ι) :
    conjIsometry φ A * conjIsometry φ B = conjIsometry φ (A * B) := by
  simp only [conjIsometry_eq, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (isometryMatrix φ)ᴴ (isometryMatrix φ), isometryMatrix_conjTranspose_mul, Matrix.one_mul]

theorem isometryTensor_eq_toEuclideanLin {ιA ιB κA κB : Type}
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    [Fintype κA] [DecidableEq κA] [Fintype κB] [DecidableEq κB]
    (φA : EuclideanSpace ℂ ιA →ₗᵢ[ℂ] EuclideanSpace ℂ κA)
    (φB : EuclideanSpace ℂ ιB →ₗᵢ[ℂ] EuclideanSpace ℂ κB)
    (ψ : EuclideanSpace ℂ (ιA × ιB)) :
    isometryTensor φA φB ψ =
      Matrix.toEuclideanLin (Matrix.kronecker (isometryMatrix φA) (isometryMatrix φB)) ψ := by
  ext p; rw [isometryTensor_apply_eq]; simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]

theorem norm_isometryTensor {ιA ιB κA κB : Type}
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    [Fintype κA] [DecidableEq κA] [Fintype κB] [DecidableEq κB]
    (φA : EuclideanSpace ℂ ιA →ₗᵢ[ℂ] EuclideanSpace ℂ κA)
    (φB : EuclideanSpace ℂ ιB →ₗᵢ[ℂ] EuclideanSpace ℂ κB)
    (ψ : EuclideanSpace ℂ (ιA × ιB)) : ‖isometryTensor φA φB ψ‖ = ‖ψ‖ := by
  rw [isometryTensor_eq_toEuclideanLin]
  exact norm_toEuclideanLin_of_conjTranspose_mul_eq_one (by
    unfold Matrix.kronecker
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, isometryMatrix_conjTranspose_mul,
      isometryMatrix_conjTranspose_mul, Matrix.one_kronecker_one]) ψ

theorem applyOperatorToState_leftTensor_conjIsometry {ιA ιB κA κB : Type}
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    [Fintype κA] [DecidableEq κA] [Fintype κB] [DecidableEq κB]
    (φA : EuclideanSpace ℂ ιA →ₗᵢ[ℂ] EuclideanSpace ℂ κA)
    (φB : EuclideanSpace ℂ ιB →ₗᵢ[ℂ] EuclideanSpace ℂ κB)
    (X : Op ιA) (ψ : EuclideanSpace ℂ (ιA × ιB)) :
    applyOperatorToState (heteroKron (conjIsometry φA X) 1) (isometryTensor φA φB ψ) =
      isometryTensor φA φB (applyOperatorToState (heteroKron X 1) ψ) := by
  rw [isometryTensor_eq_toEuclideanLin, isometryTensor_eq_toEuclideanLin]
  unfold applyOperatorToState; rw [← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply]
  refine congrArg (fun M => Matrix.toEuclideanLin M ψ) ?_
  unfold heteroKron Matrix.kronecker
  rw [conjIsometry_eq, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_assoc,
    isometryMatrix_conjTranspose_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]

theorem applyOperatorToState_rightTensor_conjIsometry {ιA ιB κA κB : Type}
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    [Fintype κA] [DecidableEq κA] [Fintype κB] [DecidableEq κB]
    (φA : EuclideanSpace ℂ ιA →ₗᵢ[ℂ] EuclideanSpace ℂ κA)
    (φB : EuclideanSpace ℂ ιB →ₗᵢ[ℂ] EuclideanSpace ℂ κB)
    (Y : Op ιB) (ψ : EuclideanSpace ℂ (ιA × ιB)) :
    applyOperatorToState (heteroKron 1 (conjIsometry φB Y)) (isometryTensor φA φB ψ) =
      isometryTensor φA φB (applyOperatorToState (heteroKron 1 Y) ψ) := by
  rw [isometryTensor_eq_toEuclideanLin, isometryTensor_eq_toEuclideanLin]
  unfold applyOperatorToState; rw [← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply]
  refine congrArg (fun M => Matrix.toEuclideanLin M ψ) ?_
  unfold heteroKron Matrix.kronecker
  rw [conjIsometry_eq, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_assoc,
    isometryMatrix_conjTranspose_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]

def groundProjection (ι α : Type) [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] :
    Op (ι × Option α) :=
  naimarkInflation (α := α) (1 : Op ι)

theorem isProj_groundProjection (ι α : Type) [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] : IsProj (groundProjection ι α) := by
  constructor
  · ext p q
    simp only [groundProjection, naimarkInflation, Matrix.mul_apply, Matrix.of_apply,
      Fintype.sum_prod_type, Fintype.sum_option]
    by_cases hp : p.2 = none <;> by_cases hq : q.2 = none <;> simp [hp, hq, Matrix.one_apply]
  · ext p q
    simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, groundProjection,
      naimarkInflation, Matrix.of_apply, Matrix.one_apply]
    by_cases hp : p.2 = none <;> by_cases hq : q.2 = none <;> simp [hp, hq, eq_comm]

theorem naimarkInflation_naimarkCompression {ι α : Type} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] (P : Op (ι × Option α)) :
    naimarkInflation (α := α) (naimarkCompression (α := α) P) =
      groundProjection ι α * P * groundProjection ι α := by
  ext p q
  simp only [Matrix.mul_apply, naimarkInflation, naimarkCompression, groundProjection,
    Matrix.of_apply, Matrix.submatrix_apply, Fintype.sum_prod_type, Fintype.sum_option,
    Matrix.one_apply]
  by_cases hp : p.2 = none <;> by_cases hq : q.2 = none <;> simp [hp, hq]

theorem applyOperatorToState_leftTensor_groundProjection (α : Type) [Fintype α] [DecidableEq α]
    {ιA ιB : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    (ψ : EuclideanSpace ℂ (ιA × ιB)) :
    applyOperatorToState (heteroKron (groundProjection ιA α) 1) (naimarkDilatedState α ψ) =
      naimarkDilatedState α ψ := by
  classical
  ext ⟨⟨i, oa⟩, ⟨j, ob⟩⟩
  simp only [applyOperatorToState, Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
    Matrix.mulVec, dotProduct, heteroKron, Matrix.kroneckerMap_apply, groundProjection,
    naimarkInflation, Matrix.of_apply, Matrix.one_apply, Fintype.sum_prod_type, Fintype.sum_option,
    naimarkDilatedState_apply]
  by_cases ha : oa = none <;> by_cases hb : ob = none <;> simp [ha, hb, Matrix.one_apply]

theorem applyOperatorToState_rightTensor_groundProjection (α : Type) [Fintype α] [DecidableEq α]
    {ιA ιB : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    (ψ : EuclideanSpace ℂ (ιA × ιB)) :
    applyOperatorToState (heteroKron 1 (groundProjection ιB α)) (naimarkDilatedState α ψ) =
      naimarkDilatedState α ψ := by
  classical
  ext ⟨⟨i, oa⟩, ⟨j, ob⟩⟩
  simp only [applyOperatorToState, Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
    Matrix.mulVec, dotProduct, heteroKron, Matrix.kroneckerMap_apply, groundProjection,
    naimarkInflation, Matrix.of_apply, Matrix.one_apply, Fintype.sum_prod_type, Fintype.sum_option,
    naimarkDilatedState_apply]
  by_cases ha : oa = none <;> by_cases hb : ob = none <;> simp [ha, hb, Matrix.one_apply]

end

end MIPStarRE.QPBT.MagicSquareRigidity
