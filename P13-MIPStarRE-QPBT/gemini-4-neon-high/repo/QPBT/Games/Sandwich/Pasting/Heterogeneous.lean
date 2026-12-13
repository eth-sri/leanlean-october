module

public import MIPStarRE.LDT.MakingMeasurementsProjective.QXPLayerIdentities.PositiveGram.Completion
public import QPBT.Games.Sandwich.Quantitative
public import QPBT.Games.ErrorFunctions

/-! # Pasting lemma on independent local spaces -/

@[expose] public section

open scoped BigOperators MatrixOrder Matrix ComplexOrder

namespace MIPStarRE.QPBT

open MIPStarRE.LDT hiding Measurement
open MIPStarRE.Quantum DistanceCalculus
open MIPStarRE.LDT.MakingMeasurementsProjective

theorem pastedMeasurement_isMeasurement {Γ₁ Γ₂ ι : Type*}
    [Fintype Γ₁] [Fintype Γ₂] [Fintype ι] [DecidableEq ι]
    (G₁ : Measurement Γ₁ ι) (G₂ : Measurement Γ₂ ι)
    (hG₂ : MIPStarRE.QPBT.Measurement.IsProjective G₂) :
    (∀ g : Γ₁ × Γ₂, 0 ≤ pastedMeasurement G₁.effect G₂.effect g.1 g.2) ∧
      (∑ g : Γ₁ × Γ₂, pastedMeasurement G₁.effect G₂.effect g.1 g.2) = 1 := by
  classical
  refine ⟨fun g => Matrix.nonneg_iff_posSemidef.mpr ?_, ?_⟩
  · simpa [pastedMeasurement, measurement_effect_hermitian G₂ g.2] using
      (Matrix.nonneg_iff_posSemidef.mp (G₁.pos g.1)).conjTranspose_mul_mul_same (G₂.effect g.2)
  · rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp only [pastedMeasurement, ← Finset.mul_sum, ← Finset.sum_mul, G₁.sum_eq_one, mul_one]
    simp_rw [(hG₂ _).isIdempotentElem.eq]; exact G₂.sum_eq_one

section PastingCore

/-! ### Shared operator-state helpers -/

private lemma heteroKron_conjTranspose {ιA ιB : Type*}
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB] (A : Op ιA) (B : Op ιB) :
    (heteroKron A B)ᴴ = heteroKron Aᴴ Bᴴ := Matrix.conjTranspose_kronecker A B

private lemma stateQForm_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : EuclideanSpace ℂ ι) (M N : Op ι) :
    stateQForm ψ (M - N) = stateQForm ψ M - stateQForm ψ N := by
  simp [stateQForm, applyOperatorToState, inner_sub_right]

private lemma stateQForm_mul_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : EuclideanSpace ℂ ι) (M N : Op ι) :
    stateQForm ψ (M * N) = (inner ℂ (applyOperatorToState Mᴴ ψ) (applyOperatorToState N ψ)).re := by
  have happ : applyOperatorToState (M * N) ψ = applyOperatorToState M (applyOperatorToState N ψ) := by
    simp [applyOperatorToState, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  have h1 := LinearMap.adjoint_inner_right (Matrix.toEuclideanLin Mᴴ) ψ (applyOperatorToState N ψ)
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, Matrix.conjTranspose_conjTranspose] at h1
  rw [stateQForm, happ]; exact congrArg Complex.re h1

private lemma norm_sq_apply_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : EuclideanSpace ℂ ι) (M : Op ι) :
    ‖applyOperatorToState M ψ‖ ^ 2 = stateQForm ψ (Mᴴ * M) := by
  rw [stateQForm_mul_eq, Matrix.conjTranspose_conjTranspose]
  exact (inner_self_eq_norm_sq (𝕜 := ℂ) (applyOperatorToState M ψ)).symm

private lemma stateQForm_one_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : EuclideanSpace ℂ ι) : stateQForm ψ (1 : Op ι) = ‖ψ‖ ^ 2 := by
  simpa [stateQForm, applyOperatorToState] using (inner_self_eq_norm_sq (𝕜 := ℂ) ψ)

private lemma conj_effect_nonneg {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    (M : Measurement α ι) (a : α) {N : Op ι} (hN : 0 ≤ N) :
    0 ≤ M.effect a * N * M.effect a := by
  simpa [measurement_effect_hermitian M a] using
    Matrix.nonneg_iff_posSemidef.mpr
      ((Matrix.nonneg_iff_posSemidef.mp hN).conjTranspose_mul_mul_same (M.effect a))

private lemma sum_norm_sq_eq_of_isom {γ ι : Type*} [Fintype γ] [Fintype ι] [DecidableEq ι]
    (C : γ → Op ι) (ψ : EuclideanSpace ℂ ι) (hC : (∑ c, (C c)ᴴ * C c) = 1) :
    (∑ c, ‖applyOperatorToState (C c) ψ‖ ^ 2) = ‖ψ‖ ^ 2 := by
  simp_rw [norm_sq_apply_eq]; rw [← stateQForm_finset_sum, hC, stateQForm_one_eq]

private lemma sum_norm_sq_perturb {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    (u v : α → EuclideanSpace ℂ ι) (hu : (∑ a, ‖u a‖ ^ 2) ≤ 1) :
    (∑ a, ‖v a‖ ^ 2) ≤ (∑ a, ‖u a‖ ^ 2) +
      2 * Real.sqrt (∑ a, ‖u a - v a‖ ^ 2) + ∑ a, ‖u a - v a‖ ^ 2 := by
  have hsum : (∑ a, ‖v a‖ ^ 2) ≤ (∑ a, ‖u a‖ ^ 2) + 2 * (∑ a, ‖u a‖ * ‖u a - v a‖) +
      ∑ a, ‖u a - v a‖ ^ 2 := by
    simpa [Finset.sum_add_distrib, Finset.mul_sum] using Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) =>
      show ‖v a‖ ^ 2 ≤ ‖u a‖ ^ 2 + 2 * (‖u a‖ * ‖u a - v a‖) + ‖u a - v a‖ ^ 2 by
        have hle : ‖v a‖ ≤ ‖u a‖ + ‖u a - v a‖ := by simpa using norm_sub_le (u a) (u a - v a)
        nlinarith [norm_nonneg (v a), norm_nonneg (u a), norm_nonneg (u a - v a)]
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (s := (Finset.univ : Finset α))
    (f := fun a => ‖u a‖) (g := fun a => ‖u a - v a‖)
  have hsq : Real.sqrt (∑ a, ‖u a‖ ^ 2) ≤ 1 := by
    simpa using Real.sqrt_le_sqrt hu
  nlinarith [Real.sqrt_nonneg (∑ a, ‖u a - v a‖ ^ 2)]

private lemma right_sum_adjoint_mul_le_one {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    (M : Measurement α ι) :
    ∑ a : α, (heteroKron (1 : Op ι) (M.effect a))ᴴ * heteroKron 1 (M.effect a) ≤ 1 := by
  simpa using MIPStarRE.QPBT.measurement_sum_adjoint_mul_le_one
    (Measurement.rightPlacement (ιA := ι) M)

private lemma sum_norm_ordered_product_le_one {R₁ Γ₂ ι : Type*}
    [Fintype R₁] [Fintype Γ₂] [Fintype ι] [DecidableEq ι]
    (P : Measurement R₁ ι) (G : Measurement Γ₂ ι) (ψ : EuclideanSpace ℂ (ι × ι)) (hψ : ‖ψ‖ = 1) :
    (∑ a : R₁, ∑ g : Γ₂, ‖applyOperatorToState
      (heteroKron 1 (P.effect a * G.effect g)) ψ‖ ^ 2) ≤ 1 := by
  rw [Finset.sum_comm]
  calc _ ≤ ∑ g : Γ₂, ‖applyOperatorToState (heteroKron 1 (G.effect g)) ψ‖ ^ 2 :=
        Finset.sum_le_sum fun g _ => by
          simpa [heteroKron_mul] using sum_norm_mul_apply_le
            (fun a : R₁ => heteroKron (1 : Op ι) (P.effect a))
            (heteroKron 1 (G.effect g)) ψ (right_sum_adjoint_mul_le_one P)
    _ ≤ 1 := by
        simpa [applyOperatorToState, hψ] using sum_norm_mul_apply_le
          (fun g : Γ₂ => heteroKron (1 : Op ι) (G.effect g)) (1 : Op (ι × ι)) ψ
          (right_sum_adjoint_mul_le_one G)

/-! ### Schmidt mirror -/

private lemma schmidt_entry_mass_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L R : Matrix.unitaryGroup ι ℂ) (C : Op ι) :
    (∑ i, ∑ j, Complex.normSq (((L : Op ι) * C * (R : Op ι)ᴴ) i j)) =
      ∑ i, ∑ j, Complex.normSq (C i j) := by
  have htr (M : Op ι) : (∑ i, ∑ j, Complex.normSq (M i j)) = (M * Mᴴ).trace.re := by
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.normSq_apply, Complex.mul_re]
  have hR : (R : Op ι)ᴴ * (R : Op ι) = 1 := Unitary.coe_star_mul_self R
  have hL : (L : Op ι)ᴴ * (L : Op ι) = 1 := Unitary.coe_star_mul_self L
  rw [htr, htr]
  have hprod : ((L : Op ι) * C * (R : Op ι)ᴴ) * ((L : Op ι) * C * (R : Op ι)ᴴ)ᴴ =
      (L : Op ι) * (C * Cᴴ) * (L : Op ι)ᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (R : Op ι)ᴴ (R : Op ι), hR, Matrix.one_mul]
  rw [hprod, Matrix.trace_mul_cycle, hL, Matrix.one_mul]

private lemma exists_schmidt_coordinates {ι : Type*} [Fintype ι] [DecidableEq ι] (C : Op ι) :
    ∃ (L R : Matrix.unitaryGroup ι ℂ) (v : ι → ℝ), (∀ i, 0 ≤ v i) ∧
      C = (L : Op ι) * Matrix.diagonal (fun i => (v i : ℂ)) * (R : Op ι)ᴴ := by
  classical
  let H := Matrix.isHermitian_conjTranspose_mul_self C
  obtain ⟨rows, hrows⟩ := exists_unitaryGroup_with_positive_gram_spectrum_rows
    C (Cᴴ * C) H rfl (Function.Embedding.subtype _)
  let L : Matrix.unitaryGroup ι ℂ := ⟨(rows : Op ι)ᵀ, Matrix.mem_unitaryGroup_iff.mpr <| by
    change (rows : Op ι)ᵀ * ((rows : Op ι)ᵀ)ᴴ = 1
    rw [show ((rows : Op ι)ᵀ)ᴴ = ((rows : Op ι)ᴴ)ᵀ from rfl, ← Matrix.transpose_mul,
      show (rows : Op ι)ᴴ * (rows : Op ι) = 1 from Unitary.coe_star_mul_self rows,
      Matrix.transpose_one]⟩
  let R := H.eigenvectorUnitary
  let v := fun i => Real.sqrt (H.eigenvalues i)
  have hcol : C * (R : Op ι) = (L : Op ι) * Matrix.diagonal (fun i => (v i : ℂ)) := by
    ext i j
    rw [Matrix.mul_diagonal]
    have him : (C * (R : Op ι)) i j = (Matrix.toEuclideanLin C (H.eigenvectorBasis j)) i := by
      simp [Matrix.mul_apply, R, Matrix.IsHermitian.eigenvectorUnitary_apply,
        Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    rw [him]
    by_cases hp : 0 < H.eigenvalues j
    · have hr := hrows ⟨j, hp⟩ i
      have hv : (v j : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hp).ne'
      change (rows : Op ι) j i = ((1 / v j : ℝ) : ℂ) *
        (Matrix.toEuclideanLin C (H.eigenvectorBasis j)) i at hr
      change _ = (rows : Op ι) j i * (v j : ℂ); rw [hr]; push_cast; field_simp
    · rw [matrix_image_eq_zero_of_nonpositive_gram_eigenvalue C (Cᴴ * C) H
        (Matrix.posSemidef_conjTranspose_mul_self C) rfl j hp]
      have hv0 : v j = 0 := Real.sqrt_eq_zero_of_nonpos (le_of_not_gt hp)
      simp [hv0]
  refine ⟨L, R, v, fun _ => Real.sqrt_nonneg _, ?_⟩
  rw [← hcol, Matrix.mul_assoc,
    show (R : Op ι) * (R : Op ι)ᴴ = 1 from Unitary.coe_mul_star_self R, Matrix.mul_one]

private lemma exists_schmidtMirror_family {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : EuclideanSpace ℂ (ι × ι)) :
    ∃ Φ : Op ι →ₗ[ℂ] Op ι,
      Φ 1 = 1 ∧ (∀ M N, Φ (M * N) = Φ N * Φ M) ∧ (∀ M, Φ Mᴴ = (Φ M)ᴴ) ∧
      (∀ M, M.PosSemidef → (Φ M).PosSemidef) ∧
      (∀ A B : Op ι, A.IsHermitian → B.IsHermitian →
        ‖applyOperatorToState (heteroKron (Φ B) 1 - heteroKron 1 B) ψ‖ ^ 2 ≤
          2 * ‖applyOperatorToState (heteroKron A 1 - heteroKron 1 B) ψ‖ ^ 2) := by
  let C : Op ι := Matrix.of fun i j => ψ (i, j)
  obtain ⟨L, R, v, hv, hfac⟩ := exists_schmidt_coordinates C
  let U : Matrix.unitaryGroup ι ℂ := L * star R
  have hU' : (U : Op ι)ᴴ * (U : Op ι) = 1 := Unitary.coe_star_mul_self U
  let Φ : Op ι →ₗ[ℂ] Op ι := {
    toFun := fun B => (U : Op ι) * Bᵀ * (U : Op ι)ᴴ
    map_add' := fun _ _ => by simp [Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul]
    map_smul' := fun _ _ => by simp [Matrix.transpose_smul] }
  have hact (A B : Op ι) : ‖applyOperatorToState (heteroKron A 1 - heteroKron 1 B) ψ‖ ^ 2 =
      ∑ i, ∑ j, Complex.normSq ((A * C - C * Bᵀ) i j) := by
    rw [PiLp.norm_sq_eq_of_L2]; simp only [Complex.sq_norm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => congrArg _ ?_
    simp [applyOperatorToState, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, heteroKron, Matrix.kronecker, Fintype.sum_prod_type, Matrix.mul_apply, C,
      Matrix.one_apply, ite_mul, mul_ite, mul_comm]
  refine ⟨Φ, ?_, ?_, ?_, ?_, ?_⟩
  · change (U : Op ι) * (1 : Op ι)ᵀ * (U : Op ι)ᴴ = 1
    rw [Matrix.transpose_one, Matrix.mul_one]; exact Unitary.coe_mul_star_self U
  · intro M N; change _ * (M * N)ᵀ * _ = (_ * Nᵀ * _) * (_ * Mᵀ * _)
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (U : Op ι)ᴴ (U : Op ι), hU', Matrix.one_mul]
  · intro M; change _ * Mᴴᵀ * _ = (_ * Mᵀ * _)ᴴ
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]; rfl
  · intro M hM; simpa [Φ] using hM.transpose.conjTranspose_mul_mul_same (U : Op ι)ᴴ
  · intro A B hA hB
    let D := Matrix.diagonal (fun i => (v i : ℂ))
    let A' := (L : Op ι)ᴴ * A * (L : Op ι)
    let B' := (R : Op ι)ᴴ * Bᵀ * (R : Op ι)
    have hL : (L : Op ι) * (L : Op ι)ᴴ = 1 := Unitary.coe_mul_star_self L
    have hL' : (L : Op ι)ᴴ * (L : Op ι) = 1 := Unitary.coe_star_mul_self L
    have hR : (R : Op ι) * (R : Op ι)ᴴ = 1 := Unitary.coe_mul_star_self R
    have hc1 (M : Op ι) : (L : Op ι) * ((L : Op ι)ᴴ * M) = M := by rw [← Matrix.mul_assoc, hL, one_mul]
    have hc2 (M : Op ι) : (L : Op ι)ᴴ * ((L : Op ι) * M) = M := by rw [← Matrix.mul_assoc, hL', one_mul]
    have hΦB : Φ B = (L : Op ι) * B' * (L : Op ι)ᴴ := by
      simp [Φ, U, B', Matrix.mul_assoc, Matrix.star_eq_conjTranspose]
    have hmd : Φ B * C - C * Bᵀ = (L : Op ι) * (B' * D - D * B') * (R : Op ι)ᴴ := by
      rw [hΦB, hfac]
      simp only [B', D, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, hc2, hR, Matrix.mul_one]
    have had : A * C - C * Bᵀ = (L : Op ι) * (A' * D - D * B') * (R : Op ι)ᴴ := by
      rw [hfac]
      simp only [A', B', D, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, hc1, hR, Matrix.mul_one]
    have hA' : A'.IsHermitian := by
      change ((L : Op ι)ᴴ * A * (L : Op ι))ᴴ = _
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hA.eq, A', Matrix.mul_assoc]
    have hB' : B'.IsHermitian := by
      change ((R : Op ι)ᴴ * Bᵀ * (R : Op ι))ᴴ = _
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hB.transpose.eq, B',
        Matrix.mul_assoc]
    rw [hact, hact, hmd, had, schmidt_entry_mass_unitary, schmidt_entry_mass_unitary]
    simp only [D, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
    have hpt (i j : ι) : Complex.normSq (B' i j * (v j : ℂ) - (v i : ℂ) * B' i j) ≤
        Complex.normSq (A' i j * (v j : ℂ) - (v i : ℂ) * B' i j) +
        Complex.normSq (A' j i * (v i : ℂ) - (v j : ℂ) * B' j i) := by
      have hconj : Complex.normSq (A' j i * (v i : ℂ) - (v j : ℂ) * B' j i) =
          Complex.normSq ((v i : ℂ) * A' i j - (v j : ℂ) * B' i j) := by
        rw [← Complex.normSq_conj (A' j i * (v i : ℂ) - (v j : ℂ) * B' j i)]
        simp only [map_sub, map_mul, Complex.conj_ofReal, ← Complex.star_def, hA'.apply i j,
          hB'.apply i j, mul_comm]
      rw [hconj]
      have hid : Complex.normSq (A' i j * (v j : ℂ) - (v i : ℂ) * B' i j) +
          Complex.normSq ((v i : ℂ) * A' i j - (v j : ℂ) * B' i j) -
          Complex.normSq (B' i j * (v j : ℂ) - (v i : ℂ) * B' i j) =
          (v i - v j) ^ 2 * Complex.normSq (A' i j) +
          2 * v i * v j * Complex.normSq (A' i j - B' i j) := by
        simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]; ring
      have hnn : 0 ≤ (v i - v j) ^ 2 * Complex.normSq (A' i j) +
          2 * v i * v j * Complex.normSq (A' i j - B' i j) :=
        add_nonneg (mul_nonneg (sq_nonneg _) (Complex.normSq_nonneg _))
          (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hv i)) (hv j)) (Complex.normSq_nonneg _))
      linarith
    have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hpt i j
    simp only [Finset.sum_add_distrib] at hs
    rw [Finset.sum_comm (f := fun i j => Complex.normSq (A' j i * (v i : ℂ) - (v j : ℂ) * B' j i))] at hs
    linarith

/-! ### Collision, commutator, pinching, cross move, and homogeneous assembly -/

variable {X Y₁ Y₂ R₁ R₂ Γ₁ Γ₂ ι : Type*}
  [Fintype X] [DecidableEq X] [Fintype Y₁] [DecidableEq Y₁]
  [Fintype Y₂] [DecidableEq Y₂] [Fintype R₁] [DecidableEq R₁]
  [Fintype R₂] [DecidableEq R₂] [Fintype Γ₁] [DecidableEq Γ₁]
  [Fintype Γ₂] [DecidableEq Γ₂] [Fintype ι] [DecidableEq ι]

private lemma avgOver_collision_le (D : Distribution ((X × Y₁) × Y₂)) (eval₂ : Γ₂ → Y₂ → R₂)
    (c : (X × Y₁) → Γ₂ → Γ₂ → ℝ) (η : ℝ) (hD : D.IsProbability) (hη : 0 ≤ η)
    (hc : ∀ p g g', 0 ≤ c p g g')
    (hmass : ∀ p, (∑ g, ∑ g', if g = g' then 0 else c p g g') ≤ 1)
    (hcoll : HasConditionalCollisionBound D eval₂ η) :
    avgOver D (fun q => ∑ g, ∑ g', if g = g' then 0 else
      if eval₂ g q.2 = eval₂ g' q.2 then c q.1 g g' else 0) ≤ η := by
  classical
  have hmarg (p : X × Y₁) : (∑ y₂ : Y₂, D.weight (p, y₂)) = (D.map Prod.fst).weight p := by
    rw [Distribution.map_weight]
    have : (∑ a ∈ D.support.filter (fun a : (X × Y₁) × Y₂ => a.1 = p), D.weight a) =
        ∑ a ∈ Finset.univ.filter (fun a : (X × Y₁) × Y₂ => a.1 = p), D.weight a :=
      Finset.sum_subset (Finset.filter_subset_filter _ (Finset.subset_univ _)) fun a ha hna =>
        D.outsideSupport a fun hs => hna (Finset.mem_filter.mpr ⟨hs, (Finset.mem_filter.mp ha).2⟩)
    rw [this, Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => by simp
  have hWsum : (∑ p : X × Y₁, (D.map Prod.fst).weight p) = 1 :=
    Distribution.IsProbability.weight_sum_univ_eq_one (by
      unfold Distribution.IsProbability; rw [Distribution.map_totalWeight]; exact hD)
  have hkey (p : X × Y₁) (g g' : Γ₂) :
      (∑ y₂ : Y₂, D.weight (p, y₂) *
        (if g = g' then 0 else if eval₂ g y₂ = eval₂ g' y₂ then c p g g' else 0)) ≤
        (if g = g' then 0 else c p g g') * (η * (D.map Prod.fst).weight p) := by
    by_cases hgg : g = g'
    · simp [hgg]
    · simp only [if_neg hgg]
      have hrw : (∑ y₂ : Y₂, D.weight (p, y₂) * if eval₂ g y₂ = eval₂ g' y₂ then c p g g' else 0) =
          c p g g' * ∑ y₂ : Y₂, D.weight (p, y₂) * if eval₂ g y₂ = eval₂ g' y₂ then 1 else 0 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y₂ _ => ?_
        split_ifs <;> ring
      rw [hrw]
      rcases lt_or_eq_of_le ((D.map Prod.fst).nonnegative p) with hpos | hz
      · exact mul_le_mul_of_nonneg_left (hcoll p.1 p.2 hpos g g' hgg) (hc p g g')
      · have h0 (y₂ : Y₂) : D.weight (p, y₂) = 0 :=
          le_antisymm ((Finset.single_le_sum (fun z _ => D.nonnegative (p, z))
            (Finset.mem_univ y₂)).trans_eq (by rw [hmarg p, ← hz])) (D.nonnegative _)
        rw [← hz]; simp [h0]
  rw [show avgOver D (fun q => ∑ g, ∑ g', if g = g' then 0 else
      if eval₂ g q.2 = eval₂ g' q.2 then c q.1 g g' else 0) =
      ∑ p : X × Y₁, ∑ g, ∑ g', ∑ y₂ : Y₂, D.weight (p, y₂) *
        (if g = g' then 0 else if eval₂ g y₂ = eval₂ g' y₂ then c p g g' else 0) by
    unfold avgOver
    rw [← Distribution.sum_univ_eq_sum_support D _ (fun q hq => by rw [D.outsideSupport q hq, zero_mul]),
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm]
  calc _ ≤ ∑ p : X × Y₁, (∑ g, ∑ g', if g = g' then 0 else c p g g') *
          (η * (D.map Prod.fst).weight p) := by
        simp only [Finset.sum_mul]
        exact Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun g _ =>
          Finset.sum_le_sum fun g' _ => hkey p g g'
    _ ≤ ∑ p : X × Y₁, 1 * (η * (D.map Prod.fst).weight p) :=
        Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (hmass p)
          (mul_nonneg hη ((D.map Prod.fst).nonnegative p))
    _ = η := by simp only [one_mul, ← Finset.mul_sum, hWsum, mul_one]

private lemma coarse_commutator_bound (D : Distribution ((X × Y₁) × Y₂))
    (eval₁ : Γ₁ → Y₁ → R₁) (eval₂ : Γ₂ → Y₂ → R₂)
    (G₁ : X → Measurement Γ₁ ι) (G₂ : X → Measurement Γ₂ ι)
    (A : ((X × Y₁) × Y₂) → Measurement (R₁ × R₂) ι) (ψ : EuclideanSpace ℂ (ι × ι)) (δ : ℝ)
    (hA : ∀ q, MIPStarRE.QPBT.Measurement.IsProjective (A q))
    (h₁ : consistencyDefect D (fun q a₁ => heteroKron (((A q).postprocess Prod.fst).effect a₁) 1)
      (fun q a₁ => heteroKron 1 (((G₁ q.1.1).postprocess (fun g => eval₁ g q.1.2)).effect a₁)) ψ ≤ δ)
    (h₂ : consistencyDefect D (fun q a₂ => heteroKron (((A q).postprocess Prod.snd).effect a₂) 1)
      (fun q a₂ => heteroKron 1 (((G₂ q.1.1).postprocess (fun g => eval₂ g q.2)).effect a₂)) ψ ≤ δ) :
    opFamilyDistSq D (fun q (a : R₁ × R₂) => heteroKron 1
      (((G₁ q.1.1).postprocess (fun g => eval₁ g q.1.2)).effect a.1 *
        ((G₂ q.1.1).postprocess (fun g => eval₂ g q.2)).effect a.2 -
       ((G₂ q.1.1).postprocess (fun g => eval₂ g q.2)).effect a.2 *
        ((G₁ q.1.1).postprocess (fun g => eval₁ g q.1.2)).effect a.1)) (fun _ _ => 0) ψ ≤ 32 * δ := by
  classical
  let f₁ : R₁ ≃ Unit × R₁ := ⟨fun a => ((), a), Prod.snd, fun _ => rfl, fun ⟨(), _⟩ => rfl⟩
  let f₂ : R₂ ≃ Unit × R₂ := ⟨fun a => ((), a), Prod.snd, fun _ => rfl, fun ⟨(), _⟩ => rfl⟩
  let eB : (Unit × R₁) × R₂ ≃ R₁ × R₂ :=
    ⟨fun p => (p.1.2, p.2), fun a => (((), a.1), a.2), fun ⟨⟨(), _⟩, _⟩ => rfl, fun _ => rfl⟩
  let P (q : (X × Y₁) × Y₂) := (G₁ q.1.1).postprocess (fun g => eval₁ g q.1.2)
  let Q (q : (X × Y₁) × Y₂) := (G₂ q.1.1).postprocess (fun g => eval₂ g q.2)
  let AR q := Measurement.congrAlphabet f₁.symm (P q)
  let DR q := Measurement.congrAlphabet f₂.symm (Q q)
  let BJ q := Measurement.congrAlphabet eB (A q)
  have hBA : opFamilyDistSq D (fun q ab => heteroKron (((BJ q).postprocess Prod.fst).effect ab) 1)
      (fun q ab => heteroKron 1 ((AR q).effect ab)) ψ ≤ 2 * δ := by
    have hd : opFamilyDistSq D (fun q a₁ => heteroKron (((A q).postprocess Prod.fst).effect a₁) 1)
        (fun q a₁ => heteroKron 1 ((P q).effect a₁)) ψ ≤ 2 * δ := by
      have := opFamilyDistSq_le_two_mul_consistencyDefect D
        (fun q => Measurement.leftPlacement ((A q).postprocess Prod.fst))
        (fun q => Measurement.rightPlacement (P q)) ψ
      simp only [Measurement.leftPlacement_effect, Measurement.rightPlacement_effect] at this
      linarith
    refine le_trans (le_of_eq ?_) hd
    rw [opFamilyDistSq_reindex D f₁ _ _ ψ]
    refine opFamilyDistSq_congr D _ _ _ _ ψ (fun q ab => ?_) (fun _ _ => rfl)
    congr 1; rw [Measurement.postprocess_congrAlphabet]
    simp only [Measurement.postprocess_effect]
    exact Finset.sum_congr (Finset.filter_congr fun _ _ => by simp [eB, f₁, Prod.ext_iff]) fun _ _ => rfl
  have hBD : opFamilyDistSq D
      (fun q ac => heteroKron (((BJ q).postprocess (fun abc => (abc.1.1, abc.2))).effect ac) 1)
      (fun q ac => heteroKron 1 ((DR q).effect ac)) ψ ≤ 2 * δ := by
    have hd : opFamilyDistSq D (fun q a₂ => heteroKron (((A q).postprocess Prod.snd).effect a₂) 1)
        (fun q a₂ => heteroKron 1 ((Q q).effect a₂)) ψ ≤ 2 * δ := by
      have := opFamilyDistSq_le_two_mul_consistencyDefect D
        (fun q => Measurement.leftPlacement ((A q).postprocess Prod.snd))
        (fun q => Measurement.rightPlacement (Q q)) ψ
      simp only [Measurement.leftPlacement_effect, Measurement.rightPlacement_effect] at this
      linarith
    refine le_trans (le_of_eq ?_) hd
    rw [opFamilyDistSq_reindex D f₂ _ _ ψ]
    refine opFamilyDistSq_congr D _ _ _ _ ψ (fun q ac => ?_) (fun _ _ => rfl)
    congr 1; rw [Measurement.postprocess_congrAlphabet]
    simp only [Measurement.postprocess_effect]
    exact Finset.sum_congr (Finset.filter_congr fun _ _ => by simp [eB, f₂, Prod.ext_iff]) fun _ _ => rfl
  have hc := op_dist_sq_commutator_right_le_explicit D AR BJ DR ψ (2 * δ)
    (fun q => Measurement.isProjective_congrAlphabet eB (A q) (hA q)) hBA hBD
  rw [opFamilyDistSq_reindex D eB _ _ ψ] at hc
  exact (opFamilyDistSq_congr D _ _ _ _ ψ (fun _ _ => rfl) (fun _ _ => rfl)).trans_le
    (hc.trans_eq (by ring))

private lemma consistencyDefect_pasted_le_marginal_add_pinched
    (D : Distribution ((X × Y₁) × Y₂)) (eval₁ : Γ₁ → Y₁ → R₁) (eval₂ : Γ₂ → Y₂ → R₂)
    (G₁ : X → Measurement Γ₁ ι) (G₂ : X → Measurement Γ₂ ι)
    (A : ((X × Y₁) × Y₂) → Measurement (R₁ × R₂) ι) (ψ : EuclideanSpace ℂ (ι × ι))
    (hψ : ‖ψ‖ = 1) (hG₂ : ∀ x, MIPStarRE.QPBT.Measurement.IsProjective (G₂ x)) :
    consistencyDefect D (fun q a => heteroKron ((A q).effect a) 1)
        (fun q a => heteroKron 1 (∑ g₁, ∑ g₂,
          if (eval₁ g₁ q.1.2, eval₂ g₂ q.2) = a then
            pastedMeasurement (G₁ q.1.1).effect (G₂ q.1.1).effect g₁ g₂ else 0)) ψ ≤
      consistencyDefect D (fun q a₂ => heteroKron (((A q).postprocess Prod.snd).effect a₂) 1)
        (fun q a₂ => heteroKron 1 (((G₂ q.1.1).postprocess (fun g => eval₂ g q.2)).effect a₂)) ψ +
      consistencyDefect D (fun q a₁ => heteroKron (((A q).postprocess Prod.fst).effect a₁) 1)
        (fun q a₁ => heteroKron 1 (∑ g, (G₂ q.1.1).effect g *
          ((G₁ q.1.1).postprocess (fun g' => eval₁ g' q.1.2)).effect a₁ *
          (G₂ q.1.1).effect g)) ψ := by
  classical
  let Pm (q : (X × Y₁) × Y₂) := (G₁ q.1.1).postprocess (fun g => eval₁ g q.1.2)
  let Qm (q : (X × Y₁) × Y₂) := (G₂ q.1.1).postprocess (fun g => eval₂ g q.2)
  let paste (q : (X × Y₁) × Y₂) a := ∑ g₁, ∑ g₂, if (eval₁ g₁ q.1.2, eval₂ g₂ q.2) = a then
    pastedMeasurement (G₁ q.1.1).effect (G₂ q.1.1).effect g₁ g₂ else 0
  let pinch (q : (X × Y₁) × Y₂) a₁ := ∑ g, (G₂ q.1.1).effect g * (Pm q).effect a₁ * (G₂ q.1.1).effect g
  have hpasteEq q a₁ a₂ : paste q (a₁, a₂) = ∑ g ∈ Finset.univ.filter (fun g => eval₂ g q.2 = a₂),
      (G₂ q.1.1).effect g * (Pm q).effect a₁ * (G₂ q.1.1).effect g := by
    simp only [paste, pastedMeasurement, Pm, Measurement.postprocess_effect]
    rw [Finset.sum_comm, Finset.sum_filter]
    refine Finset.sum_congr rfl fun g₂ _ => ?_
    by_cases h2 : eval₂ g₂ q.2 = a₂
    · simp only [h2, ite_true]; rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_filter]
      exact Finset.sum_congr rfl fun g₁ _ => by by_cases h1 : eval₁ g₁ q.1.2 = a₁ <;> simp [h1]
    · simp [h2]
  have hpinchSum q : (∑ a₁, pinch q a₁) = 1 := by
    simp only [pinch]; rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, ← Finset.sum_mul, (Pm q).sum_eq_one, mul_one]
    simp_rw [(hG₂ q.1.1 _).isIdempotentElem.eq]; exact (G₂ q.1.1).sum_eq_one
  let pasteM q := Measurement.ofSumEqOne (paste q)
    (fun ⟨a₁, a₂⟩ => by rw [hpasteEq]; exact Finset.sum_nonneg fun g _ =>
      conj_effect_nonneg (G₂ q.1.1) g ((Pm q).pos a₁))
    (by rw [Fintype.sum_prod_type]; simp_rw [hpasteEq]
        have h (a₁ : R₁) : (∑ a₂ : R₂, ∑ g ∈ Finset.univ.filter (fun g => eval₂ g q.2 = a₂),
            (G₂ q.1.1).effect g * (Pm q).effect a₁ * (G₂ q.1.1).effect g) = pinch q a₁ :=
          Finset.sum_fiberwise Finset.univ (fun g => eval₂ g q.2) _
        simp_rw [h]; exact hpinchSum q)
  let pinchM q := Measurement.ofSumEqOne (pinch q)
    (fun a₁ => Finset.sum_nonneg fun g _ => conj_effect_nonneg (G₂ q.1.1) g ((Pm q).pos a₁))
    (hpinchSum q)
  have hL := SandwichProduct.consistencyDefect_placed_eq_avg_point D A pasteM ψ
  have hR1 := SandwichProduct.consistencyDefect_placed_eq_avg_point D (fun q => (A q).postprocess Prod.snd) Qm ψ
  have hR2 := SandwichProduct.consistencyDefect_placed_eq_avg_point D (fun q => (A q).postprocess Prod.fst) pinchM ψ
  simp only [pasteM, pinchM, Measurement.ofSumEqOne] at hL hR2
  change consistencyDefect D (fun q a => heteroKron ((A q).effect a) 1)
      (fun q a => heteroKron 1 (paste q a)) ψ ≤ _
  rw [hL, hR1, hR2, ← avgOver_add]
  refine avgOver_mono D _ _ fun q => ?_
  have e0 := point_defect_eq (leftPlacedMeasurement (ιB := ι) (A q)) (rightPlacedMeasurement (ιA := ι) (pasteM q)) ψ
  have e1 := point_defect_eq (leftPlacedMeasurement (ιB := ι) ((A q).postprocess Prod.snd))
    (rightPlacedMeasurement (ιA := ι) (Qm q)) ψ
  have e2 := point_defect_eq (leftPlacedMeasurement (ιB := ι) ((A q).postprocess Prod.fst))
    (rightPlacedMeasurement (ιA := ι) (pinchM q)) ψ
  simp only [leftPlacedMeasurement, rightPlacedMeasurement, pasteM, pinchM, Measurement.ofSumEqOne] at e0 e1 e2
  simp_rw [placed_product_stateQForm_eq] at e0 e1 e2
  rw [e0, e1, e2, hψ, one_pow, Fintype.sum_prod_type]
  have hunit : (∑ a₁ : R₁, ∑ a₂ : R₂, stateQForm ψ (heteroKron ((A q).effect (a₁, a₂)) 1)) = 1 := by
    rw [← Fintype.sum_prod_type (f := fun a : R₁ × R₂ => stateQForm ψ (heteroKron ((A q).effect a) 1)),
      ← stateQForm_finset_sum, ← heteroKron_finset_sum_left,
      (A q).sum_eq_one, heteroKron_one_one, stateQForm_one_eq, hψ, one_pow]
  have hA1 (a₁ : R₁) : ((A q).postprocess Prod.fst).effect a₁ = ∑ a₂ : R₂, (A q).effect (a₁, a₂) := by
    rw [Measurement.postprocess_effect, Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => by simp
  have hA2 (a₂ : R₂) : ((A q).postprocess Prod.snd).effect a₂ = ∑ a₁ : R₁, (A q).effect (a₁, a₂) := by
    rw [Measurement.postprocess_effect, Finset.sum_filter, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun _ _ => by simp
  have hs1 : (∑ a₂ : R₂, stateQForm ψ (heteroKron (((A q).postprocess Prod.snd).effect a₂) ((Qm q).effect a₂))) =
      ∑ a₁ : R₁, ∑ a₂ : R₂, stateQForm ψ (heteroKron ((A q).effect (a₁, a₂)) ((Qm q).effect a₂)) := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a₂ _ => by
      rw [hA2, heteroKron_finset_sum_left, stateQForm_finset_sum]
  have hs2 : (∑ a₁ : R₁, stateQForm ψ (heteroKron (((A q).postprocess Prod.fst).effect a₁) (pinch q a₁))) =
      ∑ a₁ : R₁, ∑ a₂ : R₂, stateQForm ψ (heteroKron ((A q).effect (a₁, a₂)) (pinch q a₁)) :=
    Finset.sum_congr rfl fun a₁ _ => by rw [hA1, heteroKron_finset_sum_left, stateQForm_finset_sum]
  have hpt (a₁ : R₁) (a₂ : R₂) :
      stateQForm ψ (heteroKron ((A q).effect (a₁, a₂)) ((Qm q).effect a₂)) +
        stateQForm ψ (heteroKron ((A q).effect (a₁, a₂)) (pinch q a₁)) ≤
      stateQForm ψ (heteroKron ((A q).effect (a₁, a₂)) 1) +
        stateQForm ψ (heteroKron ((A q).effect (a₁, a₂)) (paste q (a₁, a₂))) := by
    have hdiff : (1 : Op ι) + paste q (a₁, a₂) - ((Qm q).effect a₂ + pinch q a₁) =
        ∑ g ∈ Finset.univ.filter (fun g => ¬ eval₂ g q.2 = a₂),
          (G₂ q.1.1).effect g * (1 - (Pm q).effect a₁) * (G₂ q.1.1).effect g := by
      have h1 : (1 : Op ι) = (∑ g ∈ Finset.univ.filter (fun g => eval₂ g q.2 = a₂), (G₂ q.1.1).effect g) +
          ∑ g ∈ Finset.univ.filter (fun g => ¬ eval₂ g q.2 = a₂), (G₂ q.1.1).effect g := by
        rw [Finset.sum_filter_add_sum_filter_not]; exact (G₂ q.1.1).sum_eq_one.symm
      have hpi : pinch q a₁ = (∑ g ∈ Finset.univ.filter (fun g => eval₂ g q.2 = a₂),
            (G₂ q.1.1).effect g * (Pm q).effect a₁ * (G₂ q.1.1).effect g) +
          ∑ g ∈ Finset.univ.filter (fun g => ¬ eval₂ g q.2 = a₂),
            (G₂ q.1.1).effect g * (Pm q).effect a₁ * (G₂ q.1.1).effect g :=
        (Finset.sum_filter_add_sum_filter_not _ _ _).symm
      have hr : (∑ g ∈ Finset.univ.filter (fun g => ¬ eval₂ g q.2 = a₂),
            (G₂ q.1.1).effect g * (1 - (Pm q).effect a₁) * (G₂ q.1.1).effect g) =
          (∑ g ∈ Finset.univ.filter (fun g => ¬ eval₂ g q.2 = a₂), (G₂ q.1.1).effect g) -
          ∑ g ∈ Finset.univ.filter (fun g => ¬ eval₂ g q.2 = a₂),
            (G₂ q.1.1).effect g * (Pm q).effect a₁ * (G₂ q.1.1).effect g := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun g _ => by
          rw [mul_sub, sub_mul, mul_one, (hG₂ q.1.1 g).isIdempotentElem.eq]
      simp only [Qm, Measurement.postprocess_effect]
      rw [hpasteEq, hr, hpi]; nth_rewrite 1 [h1]; abel
    have hm : stateQForm ψ (heteroKron ((A q).effect (a₁, a₂)) ((Qm q).effect a₂ + pinch q a₁)) ≤
        stateQForm ψ (heteroKron ((A q).effect (a₁, a₂)) (1 + paste q (a₁, a₂))) :=
      quadratic_form_mono (Matrix.le_iff.mpr <| by
        rw [← heteroKron_sub_right, hdiff]
        exact Matrix.nonneg_iff_posSemidef.mp (kronecker_nonneg ((A q).pos (a₁, a₂))
          (Finset.sum_nonneg fun g _ => conj_effect_nonneg (G₂ q.1.1) g
            (sub_nonneg.mpr (measurement_effect_le_one (Pm q) a₁))))) ψ
    simpa [heteroKron_add_right, stateQForm_add] using hm
  have hsum : (∑ a₁ : R₁, ∑ a₂ : R₂, stateQForm ψ (heteroKron ((A q).effect (a₁, a₂)) ((Qm q).effect a₂))) +
      (∑ a₁ : R₁, ∑ a₂ : R₂, stateQForm ψ (heteroKron ((A q).effect (a₁, a₂)) (pinch q a₁))) ≤
      (∑ a₁ : R₁, ∑ a₂ : R₂, stateQForm ψ (heteroKron ((A q).effect (a₁, a₂)) 1)) +
      (∑ a₁ : R₁, ∑ a₂ : R₂, stateQForm ψ (heteroKron ((A q).effect (a₁, a₂)) (paste q (a₁, a₂)))) := by
    simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun a₁ _ => Finset.sum_le_sum fun a₂ _ => hpt a₁ a₂
  rw [hs1, hs2]; linarith

private lemma consistencyDefect_pinched_le_marginal_add_sqrt
    (D : Distribution ((X × Y₁) × Y₂)) (G₂ : X → Measurement Γ₂ ι)
    (P A : ((X × Y₁) × Y₂) → Measurement R₁ ι) (ψ : EuclideanSpace ℂ (ι × ι)) (K : ℝ)
    (hD : D.IsProbability) (hψ : ‖ψ‖ = 1)
    (hA : ∀ q, MIPStarRE.QPBT.Measurement.IsProjective (A q))
    (hG₂ : ∀ x, MIPStarRE.QPBT.Measurement.IsProjective (G₂ x))
    (hK : avgOver D (fun q => ∑ a, ∑ g, ‖applyOperatorToState
      (heteroKron 1 ((P q).effect a * (G₂ q.1.1).effect g -
        (G₂ q.1.1).effect g * (P q).effect a)) ψ‖ ^ 2) ≤ K) :
    consistencyDefect D (fun q a => heteroKron ((A q).effect a) 1)
        (fun q a => heteroKron 1 (∑ g, (G₂ q.1.1).effect g * (P q).effect a * (G₂ q.1.1).effect g)) ψ ≤
      consistencyDefect D (fun q a => heteroKron ((A q).effect a) 1)
        (fun q a => heteroKron 1 ((P q).effect a)) ψ + Real.sqrt K := by
  classical
  let pinchM q := Measurement.ofSumEqOne
    (fun a => ∑ g, (G₂ q.1.1).effect g * (P q).effect a * (G₂ q.1.1).effect g)
    (fun a => Finset.sum_nonneg fun g _ => conj_effect_nonneg (G₂ q.1.1) g ((P q).pos a))
    (by rw [Finset.sum_comm]
        simp only [← Finset.mul_sum, ← Finset.sum_mul, (P q).sum_eq_one, mul_one]
        simp_rw [(hG₂ q.1.1 _).isIdempotentElem.eq]; exact (G₂ q.1.1).sum_eq_one)
  have e1 := consistencyDefect_eq_one_sub_overlap D
    (fun q => Measurement.leftPlacement (ιB := ι) (A q))
    (fun q => Measurement.rightPlacement (ιA := ι) (pinchM q)) ψ hD hψ
  have e2 := consistencyDefect_eq_one_sub_overlap D
    (fun q => Measurement.leftPlacement (ιB := ι) (A q))
    (fun q => Measurement.rightPlacement (ιA := ι) (P q)) ψ hD hψ
  simp only [Measurement.leftPlacement_effect, Measurement.rightPlacement_effect,
    pinchM, Measurement.ofSumEqOne] at e1 e2
  simp_rw [placed_product_stateQForm_eq] at e1 e2
  rw [e1, e2]
  have hpt (q : (X × Y₁) × Y₂) :
      |(∑ a, stateQForm ψ (heteroKron ((A q).effect a) ((P q).effect a))) -
        ∑ a, stateQForm ψ (heteroKron ((A q).effect a)
          (∑ g, (G₂ q.1.1).effect g * (P q).effect a * (G₂ q.1.1).effect g))| ≤
      Real.sqrt (∑ a, ∑ g, ‖applyOperatorToState (heteroKron 1
        ((P q).effect a * (G₂ q.1.1).effect g - (G₂ q.1.1).effect g * (P q).effect a)) ψ‖ ^ 2) := by
    let u (p : R₁ × Γ₂) := applyOperatorToState (heteroKron ((A q).effect p.1)
      ((P q).effect p.1 * (G₂ q.1.1).effect p.2 - (G₂ q.1.1).effect p.2 * (P q).effect p.1)) ψ
    let v (p : R₁ × Γ₂) := applyOperatorToState (heteroKron ((A q).effect p.1) ((G₂ q.1.1).effect p.2)) ψ
    have hterm (a : R₁) : (P q).effect a - (∑ g, (G₂ q.1.1).effect g * (P q).effect a * (G₂ q.1.1).effect g) =
        ∑ g, ((P q).effect a * (G₂ q.1.1).effect g - (G₂ q.1.1).effect g * (P q).effect a) *
          (G₂ q.1.1).effect g := by
      have h1 : (∑ g, (P q).effect a * (G₂ q.1.1).effect g) = (P q).effect a := by
        rw [← Finset.mul_sum, (G₂ q.1.1).sum_eq_one, mul_one]
      nth_rewrite 1 [← h1]; rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun g _ => by
        rw [sub_mul, mul_assoc ((P q).effect a), (hG₂ q.1.1 g).isIdempotentElem.eq]
    have hexp : (∑ a, stateQForm ψ (heteroKron ((A q).effect a) ((P q).effect a))) -
        (∑ a, stateQForm ψ (heteroKron ((A q).effect a)
          (∑ g, (G₂ q.1.1).effect g * (P q).effect a * (G₂ q.1.1).effect g))) =
        ∑ p : R₁ × Γ₂, stateQForm ψ (heteroKron ((A q).effect p.1)
          (((P q).effect p.1 * (G₂ q.1.1).effect p.2 -
            (G₂ q.1.1).effect p.2 * (P q).effect p.1) * (G₂ q.1.1).effect p.2)) := by
      rw [← Finset.sum_sub_distrib, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← stateQForm_sub, ← heteroKron_sub_right, hterm, heteroKron_finset_sum_right, stateQForm_finset_sum]
    have hv_mass : (∑ p : R₁ × Γ₂, ‖v p‖ ^ 2) ≤ 1 := by
      let M : Measurement (R₁ × Γ₂) (ι × ι) := Measurement.ofSumEqOne
        (fun p => heteroKron ((A q).effect p.1) ((G₂ q.1.1).effect p.2))
        (fun p => kronecker_nonneg ((A q).pos p.1) ((G₂ q.1.1).pos p.2))
        (by rw [Fintype.sum_prod_type]
            simp_rw [← heteroKron_finset_sum_right, (G₂ q.1.1).sum_eq_one,
              ← heteroKron_finset_sum_left, (A q).sum_eq_one, heteroKron_one_one])
      simpa [M, v, Measurement.ofSumEqOne, applyOperatorToState, hψ] using
        sum_norm_mul_apply_le (fun p => M.effect p) (1 : Op (ι × ι)) ψ
          (MIPStarRE.QPBT.measurement_sum_adjoint_mul_le_one M)
    have hcontr (a : R₁) (g : Γ₂) : ‖u (a, g)‖ ^ 2 ≤ ‖applyOperatorToState (heteroKron 1
        ((P q).effect a * (G₂ q.1.1).effect g - (G₂ q.1.1).effect g * (P q).effect a)) ψ‖ ^ 2 := by
      have hpr := Measurement.isProjective_leftPlacement (ιB := ι) (A q) (hA q) a
      simp only [Measurement.leftPlacement_effect] at hpr
      have hle : (heteroKron ((A q).effect a) (1 : Op ι))ᴴ * heteroKron ((A q).effect a) 1 ≤ 1 := by
        rw [hpr.isSelfAdjoint.isHermitian.eq, hpr.isIdempotentElem.eq]
        exact measurement_effect_le_one (Measurement.leftPlacement (ιB := ι) (A q)) a
      simpa [u, heteroKron_mul] using sum_norm_mul_apply_le
        (fun _ : Unit => heteroKron ((A q).effect a) (1 : Op ι))
        (heteroKron 1 ((P q).effect a * (G₂ q.1.1).effect g - (G₂ q.1.1).effect g * (P q).effect a))
        ψ (by simpa using hle)
    have hle_pt (p : R₁ × Γ₂) : |stateQForm ψ (heteroKron ((A q).effect p.1)
        (((P q).effect p.1 * (G₂ q.1.1).effect p.2 -
          (G₂ q.1.1).effect p.2 * (P q).effect p.1) * (G₂ q.1.1).effect p.2))| ≤ ‖u p‖ * ‖v p‖ := by
      rw [show heteroKron ((A q).effect p.1) (((P q).effect p.1 * (G₂ q.1.1).effect p.2 -
            (G₂ q.1.1).effect p.2 * (P q).effect p.1) * (G₂ q.1.1).effect p.2) =
          heteroKron ((A q).effect p.1) ((P q).effect p.1 * (G₂ q.1.1).effect p.2 -
            (G₂ q.1.1).effect p.2 * (P q).effect p.1) *
          heteroKron ((A q).effect p.1) ((G₂ q.1.1).effect p.2) by
        rw [heteroKron_mul, (hA q p.1).isIdempotentElem.eq], stateQForm_mul_eq]
      refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
      have hH : (heteroKron ((A q).effect p.1) ((P q).effect p.1 * (G₂ q.1.1).effect p.2 -
          (G₂ q.1.1).effect p.2 * (P q).effect p.1))ᴴ =
          -(heteroKron ((A q).effect p.1) ((P q).effect p.1 * (G₂ q.1.1).effect p.2 -
            (G₂ q.1.1).effect p.2 * (P q).effect p.1)) := by
        rw [heteroKron_conjTranspose, measurement_effect_hermitian,
          Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          measurement_effect_hermitian, measurement_effect_hermitian, ← heteroKron_neg_right]
        congr 1; abel
      rw [hH, show applyOperatorToState (-_) ψ = -u p by simp [u, applyOperatorToState], norm_neg]
    rw [hexp]
    calc _ ≤ ∑ p : R₁ × Γ₂, ‖u p‖ * ‖v p‖ :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => hle_pt p)
      _ ≤ Real.sqrt (∑ p, ‖u p‖ ^ 2) * Real.sqrt (∑ p, ‖v p‖ ^ 2) := by
          simpa using Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun p => ‖u p‖) (fun p => ‖v p‖)
      _ ≤ Real.sqrt (∑ p : R₁ × Γ₂, ‖applyOperatorToState (heteroKron 1
            ((P q).effect p.1 * (G₂ q.1.1).effect p.2 - (G₂ q.1.1).effect p.2 * (P q).effect p.1)) ψ‖ ^ 2) * 1 :=
          mul_le_mul (Real.sqrt_le_sqrt (Finset.sum_le_sum fun p _ => hcontr p.1 p.2))
            (by simpa using Real.sqrt_le_sqrt hv_mass) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = _ := by rw [mul_one, Fintype.sum_prod_type]
  have hj := MIPStarRE.LDT.Preliminaries.avgOver_abs_le_sqrt_of_pointwise D _ _ hpt
    (fun _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    hD.weight_sum_eq_one.le
  have := (le_abs_self _).trans (hj.trans (Real.sqrt_le_sqrt hK))
  rw [avgOver_sub] at this; linarith

private lemma abs_cross_move_gap_le (P : Measurement R₁ ι) (G opp : Measurement Γ₂ ι)
    (ψ : EuclideanSpace ℂ (ι × ι)) (hψ : ‖ψ‖ = 1) :
    |(∑ a, ∑ g, stateQForm ψ (heteroKron 1 (G.effect g * P.effect a * G.effect g * P.effect a))) -
      ∑ g, stateQForm ψ (heteroKron (opp.effect g) (∑ a, P.effect a * G.effect g * P.effect a))| ≤
      Real.sqrt (∑ g, ‖applyOperatorToState (heteroKron 1 (G.effect g) - heteroKron (opp.effect g) 1) ψ‖ ^ 2) := by
  let u (p : R₁ × Γ₂) := applyOperatorToState
    (heteroKron 1 (P.effect p.1) * (heteroKron 1 (G.effect p.2) - heteroKron (opp.effect p.2) 1)) ψ
  let v (p : R₁ × Γ₂) := applyOperatorToState (heteroKron 1 (G.effect p.2 * P.effect p.1)) ψ
  have hpt (a : R₁) (g : Γ₂) :
      stateQForm ψ (heteroKron 1 (G.effect g * P.effect a * G.effect g * P.effect a)) -
      stateQForm ψ (heteroKron (opp.effect g) (P.effect a * G.effect g * P.effect a)) =
      (inner ℂ (u (a, g)) (v (a, g))).re := by
    have e1 : heteroKron (1 : Op ι) (G.effect g * P.effect a * G.effect g * P.effect a) =
        heteroKron 1 (G.effect g * P.effect a) * heteroKron 1 (G.effect g * P.effect a) := by
      rw [heteroKron_mul, one_mul]; congr 1; simp [mul_assoc]
    have e2 : heteroKron (opp.effect g) (P.effect a * G.effect g * P.effect a) =
        heteroKron (opp.effect g) (P.effect a) * heteroKron 1 (G.effect g * P.effect a) := by
      rw [heteroKron_mul, mul_one]; congr 1; simp [mul_assoc]
    have h1 : (heteroKron (1 : Op ι) (G.effect g * P.effect a))ᴴ =
        heteroKron 1 (P.effect a * G.effect g) := by
      simp [heteroKron, Matrix.kronecker, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_mul,
        measurement_effect_hermitian]
    have h2 : (heteroKron (opp.effect g) (P.effect a))ᴴ = heteroKron (opp.effect g) (P.effect a) := by
      simp [heteroKron, Matrix.kronecker, Matrix.conjTranspose_kronecker, measurement_effect_hermitian]
    have hu : applyOperatorToState (heteroKron 1 (P.effect a * G.effect g)) ψ -
        applyOperatorToState (heteroKron (opp.effect g) (P.effect a)) ψ = u (a, g) := by
      simp [u, mul_sub, heteroKron_mul, applyOperatorToState]
    rw [e1, e2, stateQForm_mul_eq, stateQForm_mul_eq, h1, h2, ← Complex.sub_re, ← inner_sub_left, hu]
  have hexp : (∑ a, ∑ g, stateQForm ψ (heteroKron 1 (G.effect g * P.effect a * G.effect g * P.effect a))) -
      (∑ g, stateQForm ψ (heteroKron (opp.effect g) (∑ a, P.effect a * G.effect g * P.effect a))) =
      ∑ p : R₁ × Γ₂, (inner ℂ (u p) (v p)).re := by
    have hB : (∑ g, stateQForm ψ (heteroKron (opp.effect g) (∑ a, P.effect a * G.effect g * P.effect a))) =
        ∑ a, ∑ g, stateQForm ψ (heteroKron (opp.effect g) (P.effect a * G.effect g * P.effect a)) := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun g _ => by
        rw [heteroKron_finset_sum_right, stateQForm_finset_sum]
    rw [hB, ← Finset.sum_sub_distrib, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun a _ => by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun g _ => hpt a g
  have hU : (∑ p : R₁ × Γ₂, ‖u p‖ ^ 2) ≤ ∑ g, ‖applyOperatorToState
      (heteroKron 1 (G.effect g) - heteroKron (opp.effect g) 1) ψ‖ ^ 2 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    exact Finset.sum_le_sum fun g _ => by
      simpa [u] using sum_norm_mul_apply_le (fun a : R₁ => heteroKron (1 : Op ι) (P.effect a))
        (heteroKron 1 (G.effect g) - heteroKron (opp.effect g) 1) ψ (right_sum_adjoint_mul_le_one P)
  have hV : (∑ p : R₁ × Γ₂, ‖v p‖ ^ 2) ≤ 1 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    exact sum_norm_ordered_product_le_one G P ψ hψ
  rw [hexp]
  calc _ ≤ ∑ p, ‖u p‖ * ‖v p‖ := (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun p _ => (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _))
    _ ≤ Real.sqrt (∑ p, ‖u p‖ ^ 2) * Real.sqrt (∑ p, ‖v p‖ ^ 2) := by
        simpa using Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun p => ‖u p‖) (fun p => ‖v p‖)
    _ ≤ Real.sqrt _ * 1 := mul_le_mul (Real.sqrt_le_sqrt hU)
        (by simpa using Real.sqrt_le_sqrt hV) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := mul_one _

private lemma commutator_mass_eq_expansion (P : Measurement R₁ ι) (G : Measurement Γ₂ ι)
    (ψ : EuclideanSpace ℂ (ι × ι)) (hG : MIPStarRE.QPBT.Measurement.IsProjective G) :
    (∑ a, ∑ g, ‖applyOperatorToState (heteroKron 1
        (P.effect a * G.effect g - G.effect g * P.effect a)) ψ‖ ^ 2) =
      (∑ a, ∑ g, ‖applyOperatorToState (heteroKron 1 (P.effect a * G.effect g)) ψ‖ ^ 2) +
      (∑ a, stateQForm ψ (heteroKron 1 (P.effect a * P.effect a))) -
      2 * ∑ a, ∑ g, stateQForm ψ (heteroKron 1 (G.effect g * P.effect a * G.effect g * P.effect a)) := by
  have hpt (a : R₁) (g : Γ₂) : ‖applyOperatorToState (heteroKron 1
      (P.effect a * G.effect g - G.effect g * P.effect a)) ψ‖ ^ 2 =
      ‖applyOperatorToState (heteroKron 1 (P.effect a * G.effect g)) ψ‖ ^ 2 +
      stateQForm ψ (heteroKron 1 (P.effect a * G.effect g * P.effect a)) -
      2 * stateQForm ψ (heteroKron 1 (G.effect g * P.effect a * G.effect g * P.effect a)) := by
    have hsub (M N : Op (ι × ι)) : ‖applyOperatorToState (M - N) ψ‖ ^ 2 =
        ‖applyOperatorToState M ψ‖ ^ 2 + ‖applyOperatorToState N ψ‖ ^ 2 -
        2 * stateQForm ψ (Mᴴ * N) := by
      rw [show applyOperatorToState (M - N) ψ = applyOperatorToState M ψ - applyOperatorToState N ψ by
            simp [applyOperatorToState],
        norm_sub_sq (𝕜 := ℂ), stateQForm_mul_eq, Matrix.conjTranspose_conjTranspose]
      simp only [RCLike.re_to_complex]; ring
    rw [heteroKron_sub_right, hsub]; nth_rewrite 2 [norm_sq_apply_eq]
    have hH (A B : Op ι) (hA : Aᴴ = A) (hB : Bᴴ = B) :
        (heteroKron (1 : Op ι) (A * B))ᴴ = heteroKron 1 (B * A) := by
      simp [heteroKron, Matrix.kronecker, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_mul, hA, hB]
    rw [hH _ _ (measurement_effect_hermitian G g) (measurement_effect_hermitian P a),
      hH _ _ (measurement_effect_hermitian P a) (measurement_effect_hermitian G g),
      heteroKron_mul, heteroKron_mul, one_mul]
    congr 2
    · congr 1; rw [mul_assoc, ← mul_assoc (G.effect g), (hG g).isIdempotentElem.eq, mul_assoc]
    · congr 2; simp [mul_assoc]
  simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 2; refine Finset.sum_congr rfl fun a _ => ?_
  rw [← stateQForm_finset_sum, ← heteroKron_finset_sum_right]
  congr 2; rw [← Finset.sum_mul, ← Finset.mul_sum, G.sum_eq_one, mul_one]

private lemma consistencyDefect_placed_le_one {Q α ιA ιB : Type*}
    [Fintype Q] [DecidableEq Q] [Fintype α] [DecidableEq α]
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    (μ : Distribution Q) (A : Q → Measurement α ιA) (B : Q → Measurement α ιB)
    (ψ : EuclideanSpace ℂ (ιA × ιB)) (hμ : μ.IsProbability) (hψ : ‖ψ‖ = 1) :
    consistencyDefect μ (fun x a => heteroKron ((A x).effect a) 1)
      (fun x a => heteroKron 1 ((B x).effect a)) ψ ≤ 1 := by
  classical
  rw [SandwichProduct.consistencyDefect_placed_eq_avg_point]
  refine avgOver_le_of_weight_sum_le_one μ _ 1 hμ.weight_sum_eq_one.le zero_le_one fun x => ?_
  have hpt := point_defect_eq (leftPlacedMeasurement (ιB := ιB) (A x))
    (rightPlacedMeasurement (ιA := ιA) (B x)) ψ
  simp only [leftPlacedMeasurement, rightPlacedMeasurement, Measurement.ofSumEqOne] at hpt
  simp_rw [placed_product_stateQForm_eq] at hpt
  rw [hpt, hψ, one_pow, sub_le_self_iff]
  exact Finset.sum_nonneg fun a _ => stateQForm_nonneg _ (kronecker_nonneg ((A x).pos a) ((B x).pos a))

private lemma pasting_error_numeric (δ η : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    2 * δ + Real.sqrt (32 * δ +
      (2 * Real.sqrt (2 * δ) + 2 * δ + 2 * Real.sqrt (32 * δ) + 32 * δ) + 2 * η +
      2 * Real.sqrt (2 * ((δ + 2 * Real.sqrt (2 * δ)) + η)) +
      2 * Real.sqrt (2 * (δ + 2 * Real.sqrt (2 * δ)))) ≤
      115 * (η ^ (1 / 4 : ℝ) + δ ^ (1 / 8 : ℝ)) := by
  set u := δ ^ (1 / 8 : ℝ)
  set v := η ^ (1 / 4 : ℝ)
  have hu0 : 0 ≤ u := Real.rpow_nonneg hδ0 _
  have hv0 : 0 ≤ v := Real.rpow_nonneg hη0 _
  have hu1 : u ≤ 1 := Real.rpow_le_one hδ0 hδ1 (by norm_num)
  have hv1 : v ≤ 1 := Real.rpow_le_one hη0 hη1 (by norm_num)
  have hδu : δ = u ^ 8 := by rw [← Real.rpow_natCast u 8, ← Real.rpow_mul hδ0]; norm_num
  have hηv : η = v ^ 4 := by rw [← Real.rpow_natCast v 4, ← Real.rpow_mul hη0]; norm_num
  rw [hδu, hηv]
  have hu82 : u ^ 8 ≤ u ^ 2 := pow_le_pow_of_le_one hu0 hu1 (by norm_num)
  have hu84 : u ^ 8 ≤ u ^ 4 := pow_le_pow_of_le_one hu0 hu1 (by norm_num)
  have hu42 : u ^ 4 ≤ u ^ 2 := pow_le_pow_of_le_one hu0 hu1 (by norm_num)
  have hu81 : u ^ 8 ≤ u := by simpa using pow_le_pow_of_le_one hu0 hu1 (show 1 ≤ 8 by norm_num)
  have hv42 : v ^ 4 ≤ v ^ 2 := pow_le_pow_of_le_one hv0 hv1 (by norm_num)
  have sq_le (X B : ℝ) (hB : 0 ≤ B) (h : X ≤ B ^ 2) : Real.sqrt X ≤ B :=
    (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq hB)
  have h1 : Real.sqrt (2 * u ^ 8) ≤ 3 / 2 * u ^ 4 := sq_le _ _ (by positivity) (by nlinarith [pow_nonneg hu0 8])
  have h2 : Real.sqrt (32 * u ^ 8) ≤ 6 * u ^ 4 := sq_le _ _ (by positivity) (by nlinarith [pow_nonneg hu0 8])
  have h3 : Real.sqrt (2 * (u ^ 8 + 2 * Real.sqrt (2 * u ^ 8))) ≤ 3 * u ^ 2 :=
    sq_le _ _ (by positivity) (by nlinarith [pow_nonneg hu0 4])
  have h4 : Real.sqrt (2 * ((u ^ 8 + 2 * Real.sqrt (2 * u ^ 8)) + v ^ 4)) ≤ 3 * u ^ 2 + 2 * v ^ 2 :=
    sq_le _ _ (by positivity) (by nlinarith [pow_nonneg hu0 4, pow_nonneg hv0 4, mul_nonneg (sq_nonneg u) (sq_nonneg v)])
  have hsK : Real.sqrt (32 * u ^ 8 +
      (2 * Real.sqrt (2 * u ^ 8) + 2 * u ^ 8 + 2 * Real.sqrt (32 * u ^ 8) + 32 * u ^ 8) + 2 * v ^ 4 +
      2 * Real.sqrt (2 * ((u ^ 8 + 2 * Real.sqrt (2 * u ^ 8)) + v ^ 4)) +
      2 * Real.sqrt (2 * (u ^ 8 + 2 * Real.sqrt (2 * u ^ 8)))) ≤ 57 * u + 3 * v :=
    sq_le _ _ (by positivity) (by nlinarith [mul_nonneg hu0 hv0, sq_nonneg u, sq_nonneg v])
  nlinarith

private lemma pasting_error_homogeneous (D : Distribution ((X × Y₁) × Y₂))
    (eval₁ : Γ₁ → Y₁ → R₁) (eval₂ : Γ₂ → Y₂ → R₂)
    (G₁ : X → Measurement Γ₁ ι) (G₂ : X → Measurement Γ₂ ι)
    (A : ((X × Y₁) × Y₂) → Measurement (R₁ × R₂) ι)
    (ψ : EuclideanSpace ℂ (ι × ι)) (η δ : ℝ)
    (hD : D.IsProbability) (hψ : ‖ψ‖ = 1) (hη : 0 ≤ η) (hδ : 0 ≤ δ)
    (hG₂ : ∀ x, MIPStarRE.QPBT.Measurement.IsProjective (G₂ x))
    (hA : ∀ q, MIPStarRE.QPBT.Measurement.IsProjective (A q))
    (hcoll : HasConditionalCollisionBound D eval₂ η)
    (h₁ : consistencyDefect D (fun q a₁ => heteroKron (((A q).postprocess Prod.fst).effect a₁) 1)
      (fun q a₁ => heteroKron 1 (((G₁ q.1.1).postprocess (fun g => eval₁ g q.1.2)).effect a₁)) ψ ≤ δ)
    (h₂ : consistencyDefect D (fun q a₂ => heteroKron (((A q).postprocess Prod.snd).effect a₂) 1)
      (fun q a₂ => heteroKron 1 (((G₂ q.1.1).postprocess (fun g => eval₂ g q.2)).effect a₂)) ψ ≤ δ) :
    consistencyDefect D (fun q a => heteroKron ((A q).effect a) 1)
        (fun q a => heteroKron 1 (∑ g₁, ∑ g₂,
          if (eval₁ g₁ q.1.2, eval₂ g₂ q.2) = a then
            pastedMeasurement (G₁ q.1.1).effect (G₂ q.1.1).effect g₁ g₂ else 0)) ψ ≤
      115 * (η ^ (1 / 4 : ℝ) + δ ^ (1 / 8 : ℝ)) := by
  classical
  have hle1 : consistencyDefect D (fun q a => heteroKron ((A q).effect a) 1)
      (fun q a => heteroKron 1 (∑ g₁, ∑ g₂,
        if (eval₁ g₁ q.1.2, eval₂ g₂ q.2) = a then
          pastedMeasurement (G₁ q.1.1).effect (G₂ q.1.1).effect g₁ g₂ else 0)) ψ ≤ 1 := by
    let Bp (q : (X × Y₁) × Y₂) := (Measurement.ofSumEqOne
      (fun g : Γ₁ × Γ₂ => pastedMeasurement (G₁ q.1.1).effect (G₂ q.1.1).effect g.1 g.2)
      (pastedMeasurement_isMeasurement (G₁ q.1.1) (G₂ q.1.1) (hG₂ q.1.1)).1
      (pastedMeasurement_isMeasurement (G₁ q.1.1) (G₂ q.1.1) (hG₂ q.1.1)).2).postprocess
      (fun g => (eval₁ g.1 q.1.2, eval₂ g.2 q.2))
    have hBp (q : (X × Y₁) × Y₂) (a : R₁ × R₂) : (Bp q).effect a = ∑ g₁, ∑ g₂,
        if (eval₁ g₁ q.1.2, eval₂ g₂ q.2) = a then
          pastedMeasurement (G₁ q.1.1).effect (G₂ q.1.1).effect g₁ g₂ else 0 := by
      simp only [Bp, Measurement.postprocess_effect, Measurement.ofSumEqOne, Finset.sum_filter,
        Fintype.sum_prod_type]
    simpa only [hBp] using consistencyDefect_placed_le_one D A Bp ψ hD hψ
  rcases lt_or_ge 1 δ with hδgt | hδ1
  · have : (1 : ℝ) ≤ δ ^ (1 / 8 : ℝ) := by
      simpa using Real.rpow_le_rpow zero_le_one hδgt.le (by norm_num : (0 : ℝ) ≤ 1 / 8)
    nlinarith [Real.rpow_nonneg hη (1 / 4 : ℝ)]
  rcases lt_or_ge 1 η with hηgt | hη1
  · have : (1 : ℝ) ≤ η ^ (1 / 4 : ℝ) := by
      simpa using Real.rpow_le_rpow zero_le_one hηgt.le (by norm_num : (0 : ℝ) ≤ 1 / 4)
    nlinarith [Real.rpow_nonneg hδ (1 / 8 : ℝ)]
  -- Non-trivial regime: δ ≤ 1, η ≤ 1
  obtain ⟨Φ, hΦ1, hΦmul, hΦadj, hΦpos, hΦle⟩ := exists_schmidtMirror_family ψ
  let opp (x : X) : Measurement Γ₂ ι := Measurement.ofSumEqOne
    (fun g => Φ ((G₂ x).effect g))
    (fun g => Matrix.nonneg_iff_posSemidef.mpr
      (hΦpos _ (Matrix.nonneg_iff_posSemidef.mp ((G₂ x).pos g))))
    (by rw [← map_sum, (G₂ x).sum_eq_one, hΦ1])
  have hopp_proj (x : X) : MIPStarRE.QPBT.Measurement.IsProjective (opp x) := fun g =>
    ⟨by change Φ ((G₂ x).effect g) * Φ ((G₂ x).effect g) = Φ ((G₂ x).effect g)
        rw [← hΦmul, (hG₂ x g).isIdempotentElem.eq],
     by change (Φ ((G₂ x).effect g))ᴴ = Φ ((G₂ x).effect g)
        rw [← hΦadj, (hG₂ x g).isSelfAdjoint.isHermitian.eq]⟩
  let P (p : X × Y₁) := (G₁ p.1).postprocess (fun g => eval₁ g p.2)
  let Ac (q : (X × Y₁) × Y₂) := (A q).postprocess Prod.fst
  let Qm (q : (X × Y₁) × Y₂) := (G₂ q.1.1).postprocess (fun g => eval₂ g q.2)
  let Om (q : (X × Y₁) × Y₂) := (opp q.1.1).postprocess (fun g => eval₂ g q.2)
  have hAcproj (q : (X × Y₁) × Y₂) := SandwichProduct.postprocess_isProjective (A q) (hA q) Prod.fst
  have hQproj (q : (X × Y₁) × Y₂) := SandwichProduct.postprocess_isProjective (G₂ q.1.1) (hG₂ q.1.1) (fun g => eval₂ g q.2)
  have hOm_eff (q : (X × Y₁) × Y₂) (b : R₂) : (Om q).effect b = Φ ((Qm q).effect b) := by
    rw [Measurement.postprocess_effect, Measurement.postprocess_effect, map_sum]; rfl
  -- Schmidt mirror coarse consistency defect ≤ 2 δ ≤ δ + 2 √(2 δ)
  have hεc : consistencyDefect D (fun q b => heteroKron ((Om q).effect b) 1)
      (fun q b => heteroKron 1 ((Qm q).effect b)) ψ ≤ δ + 2 * Real.sqrt (2 * δ) := by
    have h2δ : consistencyDefect D (fun q b => heteroKron ((Om q).effect b) 1)
        (fun q b => heteroKron 1 ((Qm q).effect b)) ψ ≤ 2 * δ := by
      have hm : consistencyDefect D (fun q b => heteroKron ((Om q).effect b) 1)
          (fun q b => heteroKron 1 ((Qm q).effect b)) ψ ≤
          2 * consistencyDefect D (fun q b => heteroKron (((A q).postprocess Prod.snd).effect b) 1)
            (fun q b => heteroKron 1 ((Qm q).effect b)) ψ := by
        unfold consistencyDefect; simp_rw [consistency_term_eq_stateQForm]
        rw [← avgOver_const_mul]; refine avgOver_mono D _ _ fun q => ?_
        have h1 := point_distance_eq_two_defect_of_projective
          (Measurement.leftPlacement (ιB := ι) (Om q)) (Measurement.rightPlacement (ιA := ι) (Qm q)) ψ
          (Measurement.isProjective_leftPlacement _ (SandwichProduct.postprocess_isProjective _ (hopp_proj _) _))
          (Measurement.isProjective_rightPlacement _ (hQproj q))
        have h2 := point_distance_le_two_defect
          (Measurement.leftPlacement (ιB := ι) ((A q).postprocess Prod.snd))
          (Measurement.rightPlacement (ιA := ι) (Qm q)) ψ
        simp only [Measurement.leftPlacement_effect, Measurement.rightPlacement_effect] at h1 h2
        have hn : (∑ b, ‖applyOperatorToState (heteroKron ((Om q).effect b) 1 -
              heteroKron 1 ((Qm q).effect b)) ψ‖ ^ 2) ≤
            2 * ∑ b, ‖applyOperatorToState (heteroKron (((A q).postprocess Prod.snd).effect b) 1 -
              heteroKron 1 ((Qm q).effect b)) ψ‖ ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun b _ => ?_
          rw [hOm_eff]; exact hΦle _ _ (measurement_effect_hermitian _ _) (measurement_effect_hermitian _ _)
        linarith
      linarith
    have hs := Real.sq_sqrt (show 0 ≤ 2 * δ by positivity)
    nlinarith [Real.sqrt_nonneg (2 * δ), mul_nonneg hδ (sub_nonneg.mpr hδ1)]
  -- Fine mirror consistency defect ≤ (δ + 2 √(2 δ)) + η
  have hεf : consistencyDefect D (fun q g => heteroKron ((opp q.1.1).effect g) 1)
      (fun q g => heteroKron 1 ((G₂ q.1.1).effect g)) ψ ≤ (δ + 2 * Real.sqrt (2 * δ)) + η := by
    have hpt (q : (X × Y₁) × Y₂) :
        (∑ g, ∑ g', if g = g' then 0 else stateQForm ψ (heteroKron ((opp q.1.1).effect g) ((G₂ q.1.1).effect g'))) =
        (∑ r, ∑ r', if r = r' then 0 else stateQForm ψ (heteroKron ((Om q).effect r) ((Qm q).effect r'))) +
        ∑ g, ∑ g', if g = g' then 0 else if eval₂ g q.2 = eval₂ g' q.2 then
          stateQForm ψ (heteroKron ((opp q.1.1).effect g) ((G₂ q.1.1).effect g')) else 0 := by
      have hf := point_defect_eq (leftPlacedMeasurement (ιB := ι) (opp q.1.1))
        (rightPlacedMeasurement (ιA := ι) (G₂ q.1.1)) ψ
      have hc := point_defect_eq (leftPlacedMeasurement (ιB := ι) (Om q))
        (rightPlacedMeasurement (ιA := ι) (Qm q)) ψ
      simp only [leftPlacedMeasurement, rightPlacedMeasurement, Measurement.ofSumEqOne] at hf hc
      simp_rw [placed_product_stateQForm_eq] at hf hc
      rw [hf, hc, SandwichProduct.diagonal_postprocess_stateQForm_eq_pair_sum (opp q.1.1) (G₂ q.1.1) ψ]
      have hsp : (∑ g, ∑ g', if eval₂ g q.2 = eval₂ g' q.2 then
            stateQForm ψ (heteroKron ((opp q.1.1).effect g) ((G₂ q.1.1).effect g')) else 0) =
          (∑ g, stateQForm ψ (heteroKron ((opp q.1.1).effect g) ((G₂ q.1.1).effect g))) +
          ∑ g, ∑ g', if g = g' then 0 else if eval₂ g q.2 = eval₂ g' q.2 then
            stateQForm ψ (heteroKron ((opp q.1.1).effect g) ((G₂ q.1.1).effect g')) else 0 := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun g _ => ?_
        have : ∀ g', (if eval₂ g q.2 = eval₂ g' q.2 then
              stateQForm ψ (heteroKron ((opp q.1.1).effect g) ((G₂ q.1.1).effect g')) else 0) =
            (if g = g' then stateQForm ψ (heteroKron ((opp q.1.1).effect g) ((G₂ q.1.1).effect g')) else 0) +
            (if g = g' then 0 else if eval₂ g q.2 = eval₂ g' q.2 then
              stateQForm ψ (heteroKron ((opp q.1.1).effect g) ((G₂ q.1.1).effect g')) else 0) :=
          fun g' => by by_cases h : g = g' <;> simp [h]
        rw [Finset.sum_congr rfl fun g' _ => this g', Finset.sum_add_distrib]; simp
      linarith
    have hmass (p : X × Y₁) : (∑ g, ∑ g', if g = g' then 0 else
        stateQForm ψ (heteroKron ((opp p.1).effect g) ((G₂ p.1).effect g'))) ≤ 1 := by
      have hf := point_defect_eq (leftPlacedMeasurement (ιB := ι) (opp p.1))
        (rightPlacedMeasurement (ιA := ι) (G₂ p.1)) ψ
      simp only [leftPlacedMeasurement, rightPlacedMeasurement, Measurement.ofSumEqOne] at hf
      simp_rw [placed_product_stateQForm_eq] at hf
      rw [hf, hψ, one_pow, sub_le_self_iff]
      exact Finset.sum_nonneg fun g _ => stateQForm_nonneg ψ (kronecker_nonneg ((opp p.1).pos g) ((G₂ p.1).pos g))
    have havg := avgOver_collision_le D eval₂
      (fun p g g' => stateQForm ψ (heteroKron ((opp p.1).effect g) ((G₂ p.1).effect g'))) η hD hη
      (fun p g g' => stateQForm_nonneg ψ (kronecker_nonneg ((opp p.1).pos g) ((G₂ p.1).pos g')))
      hmass hcoll
    rw [SandwichProduct.consistencyDefect_placed_eq_avg_point D (fun q => opp q.1.1) (fun q => G₂ q.1.1) ψ,
      avgOver_congr D _ _ hpt, avgOver_add,
      ← SandwichProduct.consistencyDefect_placed_eq_avg_point D Om Qm ψ]
    linarith
  -- Convert consistency defects to opFamilyDistSq
  have hglf : opFamilyDistSq D (fun q g => heteroKron 1 ((G₂ q.1.1).effect g))
      (fun q g => heteroKron ((opp q.1.1).effect g) 1) ψ ≤ 2 * ((δ + 2 * Real.sqrt (2 * δ)) + η) := by
    rw [← opFamilyDistSq_symm]
    have := opFamilyDistSq_le_two_mul_consistencyDefect D
      (fun q => Measurement.leftPlacement (ιB := ι) (opp q.1.1))
      (fun q => Measurement.rightPlacement (ιA := ι) (G₂ q.1.1)) ψ
    simp only [Measurement.leftPlacement_effect, Measurement.rightPlacement_effect] at this; linarith
  have hglc : opFamilyDistSq D (fun q b => heteroKron 1 ((Qm q).effect b))
      (fun q b => heteroKron ((Om q).effect b) 1) ψ ≤ 2 * (δ + 2 * Real.sqrt (2 * δ)) := by
    rw [← opFamilyDistSq_symm]
    have := opFamilyDistSq_le_two_mul_consistencyDefect D
      (fun q => Measurement.leftPlacement (ιB := ι) (Om q))
      (fun q => Measurement.rightPlacement (ιA := ι) (Qm q)) ψ
    simp only [Measurement.leftPlacement_effect, Measurement.rightPlacement_effect] at this; linarith
  have hd : opFamilyDistSq D (fun q a => heteroKron ((Ac q).effect a) 1)
      (fun q a => heteroKron 1 ((P q.1).effect a)) ψ ≤ 2 * δ := by
    have := opFamilyDistSq_le_two_mul_consistencyDefect D
      (fun q => Measurement.leftPlacement (ιB := ι) (Ac q))
      (fun q => Measurement.rightPlacement (ιA := ι) (P q.1)) ψ
    simp only [Measurement.leftPlacement_effect, Measurement.rightPlacement_effect] at this; linarith
  have hK₀ := coarse_commutator_bound D eval₁ eval₂ G₁ G₂ A ψ δ hA h₁ h₂
  -- Step 3: ordered product mass ≥ 1 - (2√(2δ) + 2δ + 2√(32δ) + 32δ)
  let C1 (q : (X × Y₁) × Y₂) := ∑ a : R₁, ∑ b : R₂, ‖applyOperatorToState (heteroKron 1 ((P q.1).effect a * (Qm q).effect b)) ψ‖ ^ 2
  have hmass : 1 - (2 * Real.sqrt (2 * δ) + 2 * δ + 2 * Real.sqrt (32 * δ) + 32 * δ) ≤ avgOver D C1 := by
    let S (q : (X × Y₁) × Y₂) := ∑ a : R₁, ‖applyOperatorToState (heteroKron 1 ((P q.1).effect a)) ψ‖ ^ 2
    let dq (q : (X × Y₁) × Y₂) := ∑ a : R₁, ‖applyOperatorToState (heteroKron ((Ac q).effect a) 1 - heteroKron 1 ((P q.1).effect a)) ψ‖ ^ 2
    let kq (q : (X × Y₁) × Y₂) := ∑ ab : R₁ × R₂, ‖applyOperatorToState
      (heteroKron 1 ((P q.1).effect ab.1 * (Qm q).effect ab.2 - (Qm q).effect ab.2 * (P q.1).effect ab.1)) ψ‖ ^ 2
    have hAcmass q : (∑ a : R₁, ‖applyOperatorToState (heteroKron ((Ac q).effect a) 1) ψ‖ ^ 2) = 1 := by
      rw [sum_norm_sq_eq_of_isom _ ψ, hψ, one_pow]
      have hterm a : (heteroKron ((Ac q).effect a) (1 : Op ι))ᴴ * heteroKron ((Ac q).effect a) 1 =
          heteroKron ((Ac q).effect a) 1 := by
        rw [heteroKron_conjTranspose, Matrix.conjTranspose_one, heteroKron_mul, mul_one,
          measurement_effect_hermitian, (hAcproj q a).isIdempotentElem.eq]
      rw [Finset.sum_congr rfl fun a _ => hterm a, ← heteroKron_finset_sum_left, (Ac q).sum_eq_one,
        heteroKron_one_one]
    have hSle q : S q ≤ 1 := by
      simpa [S, applyOperatorToState, hψ] using sum_norm_mul_apply_le
        (fun a : R₁ => heteroKron (1 : Op ι) ((P q.1).effect a)) (1 : Op (ι × ι)) ψ
        (right_sum_adjoint_mul_le_one (P q.1))
    have hRv q : (∑ ab : R₁ × R₂, ‖applyOperatorToState
        (heteroKron 1 ((Qm q).effect ab.2 * (P q.1).effect ab.1)) ψ‖ ^ 2) = S q := by
      have hQsum : (∑ b : R₂, (heteroKron (1 : Op ι) ((Qm q).effect b))ᴴ * heteroKron 1 ((Qm q).effect b)) = 1 := by
        have hterm b : (heteroKron (1 : Op ι) ((Qm q).effect b))ᴴ * heteroKron 1 ((Qm q).effect b) =
            heteroKron 1 ((Qm q).effect b) := by
          rw [heteroKron_conjTranspose, Matrix.conjTranspose_one, heteroKron_mul, one_mul,
            measurement_effect_hermitian, (hQproj q b).isIdempotentElem.eq]
        rw [Finset.sum_congr rfl fun b _ => hterm b, ← heteroKron_finset_sum_right, (Qm q).sum_eq_one,
          heteroKron_one_one]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hsp b : applyOperatorToState (heteroKron 1 ((Qm q).effect b * (P q.1).effect a)) ψ =
          applyOperatorToState (heteroKron (1 : Op ι) ((Qm q).effect b))
            (applyOperatorToState (heteroKron 1 ((P q.1).effect a)) ψ) := by
        rw [show heteroKron (1 : Op ι) ((Qm q).effect b * (P q.1).effect a) =
            heteroKron 1 ((Qm q).effect b) * heteroKron 1 ((P q.1).effect a) by
          rw [heteroKron_mul, one_mul]]
        simp [applyOperatorToState, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
      simp_rw [hsp]; exact sum_norm_sq_eq_of_isom _ _ hQsum
    have hP1 q : 1 ≤ S q + 2 * Real.sqrt (dq q) + dq q := by
      have h := sum_norm_sq_perturb
        (fun a => applyOperatorToState (heteroKron 1 ((P q.1).effect a)) ψ)
        (fun a => applyOperatorToState (heteroKron ((Ac q).effect a) 1) ψ) (hSle q)
      rw [hAcmass q] at h
      have : (∑ a, ‖applyOperatorToState (heteroKron 1 ((P q.1).effect a)) ψ -
          applyOperatorToState (heteroKron ((Ac q).effect a) 1) ψ‖ ^ 2) = dq q :=
        Finset.sum_congr rfl fun a _ => by simp [applyOperatorToState, norm_sub_rev]
      rwa [this] at h
    have hP2 q : S q ≤ C1 q + 2 * Real.sqrt (kq q) + kq q := by
      have h := sum_norm_sq_perturb
        (fun ab : R₁ × R₂ => applyOperatorToState (heteroKron 1 ((P q.1).effect ab.1 * (Qm q).effect ab.2)) ψ)
        (fun ab : R₁ × R₂ => applyOperatorToState (heteroKron 1 ((Qm q).effect ab.2 * (P q.1).effect ab.1)) ψ)
        (by rw [Fintype.sum_prod_type]; exact sum_norm_ordered_product_le_one (P q.1) (Qm q) ψ hψ)
      rw [hRv q, Fintype.sum_prod_type] at h
      have : (∑ ab : R₁ × R₂, ‖applyOperatorToState (heteroKron 1 ((P q.1).effect ab.1 * (Qm q).effect ab.2)) ψ -
          applyOperatorToState (heteroKron 1 ((Qm q).effect ab.2 * (P q.1).effect ab.1)) ψ‖ ^ 2) = kq q :=
        Finset.sum_congr rfl fun ab _ => by simp [heteroKron_sub_right, applyOperatorToState]
      rwa [this] at h
    have hkavg : avgOver D kq ≤ 32 * δ := by
      simpa [kq, P, Qm, opFamilyDistSq, sub_zero] using hK₀
    have hdq : avgOver D dq ≤ 2 * δ := hd
    have hJd : avgOver D (fun q => Real.sqrt (dq q)) ≤ Real.sqrt (avgOver D dq) :=
      (le_abs_self _).trans (MIPStarRE.LDT.Preliminaries.avgOver_abs_le_sqrt_of_pointwise D _ dq
        (fun _ => by rw [abs_of_nonneg (Real.sqrt_nonneg _)])
        (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hD.weight_sum_eq_one.le)
    have hJk : avgOver D (fun q => Real.sqrt (kq q)) ≤ Real.sqrt (avgOver D kq) :=
      (le_abs_self _).trans (MIPStarRE.LDT.Preliminaries.avgOver_abs_le_sqrt_of_pointwise D _ kq
        (fun _ => by rw [abs_of_nonneg (Real.sqrt_nonneg _)])
        (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hD.weight_sum_eq_one.le)
    have hA1 := avgOver_mono D (fun _ => (1 : ℝ)) _ hP1
    have hA2 := avgOver_mono D S _ hP2
    rw [avgOver_const_of_isProbability D hD, avgOver_add, avgOver_add, avgOver_const_mul] at hA1
    rw [avgOver_add, avgOver_add, avgOver_const_mul] at hA2
    have hsd := Real.sqrt_le_sqrt hdq
    have hsk := Real.sqrt_le_sqrt hkavg
    linarith
  -- Step 5: fine commutator mass
  have hKfine : avgOver D (fun q => ∑ a, ∑ g, ‖applyOperatorToState (heteroKron 1
      ((P q.1).effect a * (G₂ q.1.1).effect g - (G₂ q.1.1).effect g * (P q.1).effect a)) ψ‖ ^ 2) ≤
      32 * δ + (2 * Real.sqrt (2 * δ) + 2 * δ + 2 * Real.sqrt (32 * δ) + 32 * δ) + 2 * η +
      2 * Real.sqrt (2 * ((δ + 2 * Real.sqrt (2 * δ)) + η)) +
      2 * Real.sqrt (2 * (δ + 2 * Real.sqrt (2 * δ))) := by
    let F1 (q : (X × Y₁) × Y₂) := ∑ a, ∑ g, ‖applyOperatorToState (heteroKron 1 ((P q.1).effect a * (G₂ q.1.1).effect g)) ψ‖ ^ 2
    let Sq (q : (X × Y₁) × Y₂) := ∑ a, stateQForm ψ (heteroKron 1 ((P q.1).effect a * (P q.1).effect a))
    let F3 (q : (X × Y₁) × Y₂) := ∑ a, ∑ g, stateQForm ψ (heteroKron 1 ((G₂ q.1.1).effect g * (P q.1).effect a * (G₂ q.1.1).effect g * (P q.1).effect a))
    let C3 (q : (X × Y₁) × Y₂) := ∑ a, ∑ b, stateQForm ψ (heteroKron 1 ((Qm q).effect b * (P q.1).effect a * (Qm q).effect b * (P q.1).effect a))
    let MF (q : (X × Y₁) × Y₂) := ∑ g, stateQForm ψ (heteroKron ((opp q.1.1).effect g) (∑ a, (P q.1).effect a * (G₂ q.1.1).effect g * (P q.1).effect a))
    let MC (q : (X × Y₁) × Y₂) := ∑ b, stateQForm ψ (heteroKron ((Om q).effect b) (∑ a, (P q.1).effect a * (Qm q).effect b * (P q.1).effect a))
    let glf (q : (X × Y₁) × Y₂) := ∑ g, ‖applyOperatorToState (heteroKron 1 ((G₂ q.1.1).effect g) - heteroKron ((opp q.1.1).effect g) 1) ψ‖ ^ 2
    let glc (q : (X × Y₁) × Y₂) := ∑ b, ‖applyOperatorToState (heteroKron 1 ((Qm q).effect b) - heteroKron ((Om q).effect b) 1) ψ‖ ^ 2
    have hsplit (q : (X × Y₁) × Y₂) : MC q - MF q = ∑ g, ∑ g', if g = g' then 0 else if eval₂ g q.2 = eval₂ g' q.2 then
        ∑ a, stateQForm ψ (heteroKron ((opp q.1.1).effect g')
          ((P q.1).effect a * (G₂ q.1.1).effect g * (P q.1).effect a)) else 0 := by
      let F (g g' : Γ₂) := ∑ a, stateQForm ψ (heteroKron ((opp q.1.1).effect g')
        ((P q.1).effect a * (G₂ q.1.1).effect g * (P q.1).effect a))
      have hMC : MC q = ∑ g', ∑ g, if eval₂ g q.2 = eval₂ g' q.2 then F g g' else 0 := by
        have hstep b : stateQForm ψ (heteroKron ((Om q).effect b) (∑ a, (P q.1).effect a * (Qm q).effect b * (P q.1).effect a)) =
            ∑ g', ∑ g, if eval₂ g' q.2 = b then if eval₂ g q.2 = b then F g g' else 0 else 0 := by
          have hmid : (∑ a, (P q.1).effect a * (Qm q).effect b * (P q.1).effect a) =
              ∑ g ∈ Finset.univ.filter (fun g => eval₂ g q.2 = b),
                ∑ a, (P q.1).effect a * (G₂ q.1.1).effect g * (P q.1).effect a := by
            simp only [Qm, Measurement.postprocess_effect, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
          simp only [Om]; rw [hmid, Measurement.postprocess_effect, heteroKron_finset_sum_left,
            stateQForm_finset_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun g' _ => ?_
          by_cases h' : eval₂ g' q.2 = b
          · simp only [h', ite_true, heteroKron_finset_sum_right, stateQForm_finset_sum, Finset.sum_filter]
            exact Finset.sum_congr rfl fun g _ => by
              by_cases hg : eval₂ g q.2 = b
              · simp [hg, heteroKron_finset_sum_right, stateQForm_finset_sum, F]
              · simp [hg, stateQForm, applyOperatorToState, heteroKron, Matrix.kronecker]
          · simp [h']
        simp only [MC, hstep]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun g' _ => ?_
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun g _ => by simp [Finset.sum_ite_eq]
      have hMF : MF q = ∑ g, F g g := Finset.sum_congr rfl fun g _ => by
        rw [heteroKron_finset_sum_right, stateQForm_finset_sum]
      rw [hMC, hMF]
      have hs : (∑ g', ∑ g, if eval₂ g q.2 = eval₂ g' q.2 then F g g' else 0) =
          (∑ g', F g' g') + ∑ g, ∑ g', if g = g' then 0 else if eval₂ g q.2 = eval₂ g' q.2 then F g g' else 0 := by
        have hstep (g' g : Γ₂) : (if eval₂ g q.2 = eval₂ g' q.2 then F g g' else 0) =
            (if g = g' then F g' g' else 0) + (if g = g' then 0 else if eval₂ g q.2 = eval₂ g' q.2 then F g g' else 0) := by
          by_cases h : g = g' <;> simp [h]
        rw [Finset.sum_congr rfl fun g' _ => Finset.sum_congr rfl fun g _ => hstep g' g]
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        rw [Finset.sum_comm (f := fun g' g => if g = g' then 0 else if eval₂ g q.2 = eval₂ g' q.2 then F g g' else 0)]
      linarith
    have hcol : avgOver D MC - avgOver D MF ≤ η := by
      let c (p : X × Y₁) (g g' : Γ₂) := ∑ a, stateQForm ψ (heteroKron ((opp p.1).effect g')
        ((P p).effect a * (G₂ p.1).effect g * (P p).effect a))
      rw [← avgOver_sub, avgOver_congr D _ _ hsplit]
      have hcnn (p : X × Y₁) (g g' : Γ₂) : 0 ≤ c p g g' :=
        Finset.sum_nonneg fun a _ => stateQForm_nonneg ψ
          (kronecker_nonneg ((opp p.1).pos g') (conj_effect_nonneg (P p) a ((G₂ p.1).pos g)))
      refine avgOver_collision_le D eval₂ c η hD hη hcnn (fun p => ?_) hcoll
      refine (Finset.sum_le_sum fun g _ => Finset.sum_le_sum fun g' _ =>
        show (if g = g' then 0 else c p g g') ≤ c p g g' by
          split_ifs <;> [exact hcnn p g g'; exact le_rfl]).trans ?_
      have hstep : (∑ g, ∑ g', ∑ a, stateQForm ψ (heteroKron ((opp p.1).effect g')
          ((P p).effect a * (G₂ p.1).effect g * (P p).effect a))) =
          stateQForm ψ (heteroKron (1 : Op ι) (∑ a, (P p).effect a * (P p).effect a)) := by
        rw [Finset.sum_congr rfl fun g _ => Finset.sum_comm, Finset.sum_comm]
        simp_rw [← stateQForm_finset_sum, ← heteroKron_finset_sum_left, (opp p.1).sum_eq_one,
          ← heteroKron_finset_sum_right]
        congr 2; exact Finset.sum_congr rfl fun a _ => by
          rw [← Finset.sum_mul, ← Finset.mul_sum, (G₂ p.1).sum_eq_one, mul_one]
      rw [hstep]
      have hS : (∑ a : R₁, (P p).effect a * (P p).effect a) ≤ 1 := by
        have := MIPStarRE.QPBT.measurement_sum_adjoint_mul_le_one (P p)
        simpa [measurement_effect_hermitian] using this
      refine (quadratic_form_mono (sub_nonneg.mp <| by
        rw [show (1 : Op (ι × ι)) - heteroKron 1 (∑ a, (P p).effect a * (P p).effect a) =
          heteroKron (1 : Op ι) (1 - ∑ a, (P p).effect a * (P p).effect a) by
            rw [heteroKron_sub_right, heteroKron_one_one]]
        exact kronecker_nonneg Matrix.PosSemidef.one.nonneg (sub_nonneg.mpr hS)) ψ).trans_eq ?_
      change stateQForm ψ 1 = 1; rw [stateQForm_one_eq, hψ, one_pow]
    have hJf : -Real.sqrt (avgOver D glf) ≤ avgOver D F3 - avgOver D MF ∧
        avgOver D F3 - avgOver D MF ≤ Real.sqrt (avgOver D glf) := abs_le.mp <| by
      rw [← avgOver_sub]
      exact MIPStarRE.LDT.Preliminaries.avgOver_abs_le_sqrt_of_pointwise D _ glf
        (fun q => abs_cross_move_gap_le (P q.1) (G₂ q.1.1) (opp q.1.1) ψ hψ)
        (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hD.weight_sum_eq_one.le
    have hJc : -Real.sqrt (avgOver D glc) ≤ avgOver D C3 - avgOver D MC ∧
        avgOver D C3 - avgOver D MC ≤ Real.sqrt (avgOver D glc) := abs_le.mp <| by
      rw [← avgOver_sub]
      exact MIPStarRE.LDT.Preliminaries.avgOver_abs_le_sqrt_of_pointwise D _ glc
        (fun q => abs_cross_move_gap_le (P q.1) (Qm q) (Om q) ψ hψ)
        (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hD.weight_sum_eq_one.le
    have hF1avg : avgOver D F1 ≤ 1 := (avgOver_mono D F1 (fun _ => 1) fun q =>
      sum_norm_ordered_product_le_one (P q.1) (G₂ q.1.1) ψ hψ).trans_eq
      (avgOver_const_of_isProbability D hD 1)
    have hK₀avg : avgOver D C1 + avgOver D Sq - 2 * avgOver D C3 ≤ 32 * δ := by
      rw [← avgOver_const_mul, ← avgOver_add, ← avgOver_sub]
      refine (avgOver_congr D _ _ fun q => (commutator_mass_eq_expansion (P q.1) (Qm q) ψ (hQproj q)).symm).trans_le ?_
      simpa [P, Qm, opFamilyDistSq, Fintype.sum_prod_type, sub_zero] using hK₀
    have hgoal : avgOver D (fun q => ∑ a, ∑ g, ‖applyOperatorToState (heteroKron 1
        ((P q.1).effect a * (G₂ q.1.1).effect g - (G₂ q.1.1).effect g * (P q.1).effect a)) ψ‖ ^ 2) =
        avgOver D F1 + avgOver D Sq - 2 * avgOver D F3 := by
      rw [avgOver_congr D _ _ fun q => commutator_mass_eq_expansion (P q.1) (G₂ q.1.1) ψ (hG₂ q.1.1),
        avgOver_sub, avgOver_add, avgOver_const_mul]
    have hsf := Real.sqrt_le_sqrt (show avgOver D glf ≤ _ from hglf)
    have hsc := Real.sqrt_le_sqrt (show avgOver D glc ≤ _ from hglc)
    linarith [hJf.1, hJf.2, hJc.1, hJc.2]
  have hpinch := consistencyDefect_pinched_le_marginal_add_sqrt D G₂ (fun q => P q.1) Ac ψ _
    hD hψ hAcproj hG₂ hKfine
  have hpaste := consistencyDefect_pasted_le_marginal_add_pinched D eval₁ eval₂ G₁ G₂ A ψ hψ hG₂
  have hnum := pasting_error_numeric δ η hδ hδ1 hη hη1
  linarith

end PastingCore

/-! ### Heterogeneous pasting -/

private lemma consistencyDefect_pad_eq {Q α ιA ιB : Type*}
    [Fintype Q] [DecidableEq Q] [Fintype α] [DecidableEq α]
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    (a₀ : ιA) (b₀ : ιB) (ψ : EuclideanSpace ℂ (ιA × ιB))
    (μ : Distribution Q) (M : Q → α → Op ιA) (N : Q → α → Op ιB) :
    consistencyDefect μ
        (fun x a => heteroKron (heteroKron (M x a) (1 : Op ιB)) (1 : Op (ιA × ιB)))
        (fun x a => heteroKron (1 : Op (ιA × ιB)) (heteroKron (1 : Op ιA) (N x a)))
        (WithLp.toLp 2 (fun p : (ιA × ιB) × (ιA × ιB) =>
          if p.1.2 = b₀ then if p.2.1 = a₀ then ψ (p.1.1, p.2.2) else 0 else 0)) =
      consistencyDefect μ (fun x a => heteroKron (M x a) (1 : Op ιB))
        (fun x a => heteroKron (1 : Op ιA) (N x a)) ψ := by
  unfold consistencyDefect
  simp_rw [consistency_term_eq_stateQForm, heteroKron_mul, mul_one, one_mul]
  congr 1; funext x; congr 1; funext a; congr 1; funext b; split_ifs
  · rfl
  · unfold stateQForm applyOperatorToState
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    apply congrArg Complex.re
    simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, heteroKron, Matrix.kronecker,
      Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Matrix.one_apply, Finset.sum_mul, apply_ite]

theorem pasting_error_heterogeneous_explicit :
    ∀ {X Y₁ Y₂ R₁ R₂ Γ₁ Γ₂ ιA ιB : Type*}
        [Fintype X] [DecidableEq X] [Fintype Y₁] [DecidableEq Y₁]
        [Fintype Y₂] [DecidableEq Y₂] [Fintype R₁] [DecidableEq R₁]
        [Fintype R₂] [DecidableEq R₂]
        [Fintype Γ₁] [DecidableEq Γ₁] [Fintype Γ₂] [DecidableEq Γ₂]
        [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
        (D : Distribution ((X × Y₁) × Y₂))
        (eval₁ : Γ₁ → Y₁ → R₁) (eval₂ : Γ₂ → Y₂ → R₂)
        (G₁ : X → Measurement Γ₁ ιB) (G₂ : X → Measurement Γ₂ ιB)
        (A : ((X × Y₁) × Y₂) → Measurement (R₁ × R₂) ιA)
        (ψ : EuclideanSpace ℂ (ιA × ιB)) (η δ : ℝ),
        D.IsProbability → ‖ψ‖ = 1 → 0 ≤ η → 0 ≤ δ →
        (∀ x, MIPStarRE.QPBT.Measurement.IsProjective (G₂ x)) →
        (∀ q, MIPStarRE.QPBT.Measurement.IsProjective (A q)) →
        HasConditionalCollisionBound D eval₂ η →
        consistencyDefect D
          (fun q a₁ => heteroKron (((A q).postprocess Prod.fst).effect a₁) 1)
          (fun q a₁ => heteroKron 1 (((G₁ q.1.1).postprocess
            (fun g => eval₁ g q.1.2)).effect a₁)) ψ ≤ δ →
        consistencyDefect D
          (fun q a₂ => heteroKron (((A q).postprocess Prod.snd).effect a₂) 1)
          (fun q a₂ => heteroKron 1 (((G₂ q.1.1).postprocess
            (fun g => eval₂ g q.2)).effect a₂)) ψ ≤ δ →
        consistencyDefect D (fun q a => heteroKron ((A q).effect a) 1)
          (fun q a => heteroKron 1 (∑ g₁ : Γ₁, ∑ g₂ : Γ₂,
            if (eval₁ g₁ q.1.2, eval₂ g₂ q.2) = a then
              pastedMeasurement (fun g => (G₁ q.1.1).effect g)
                (fun g => (G₂ q.1.1).effect g) g₁ g₂ else 0)) ψ ≤
          115 * (η ^ (1 / 4 : ℝ) + δ ^ (1 / 8 : ℝ)) := by
  classical
  intro X Y₁ Y₂ R₁ R₂ Γ₁ Γ₂ ιA ιB _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    D eval₁ eval₂ G₁ G₂ A ψ η δ hD hψ hη hδ hG₂ hA hcoll h₁ h₂
  obtain ⟨⟨a₀, b₀⟩⟩ : Nonempty (ιA × ιB) := by
    by_contra h; rw [not_nonempty_iff] at h
    have hz : ψ = 0 := Subsingleton.elim _ _; simp [hz] at hψ
  let ψ' : EuclideanSpace ℂ ((ιA × ιB) × (ιA × ιB)) :=
    WithLp.toLp 2 (fun p => if p.1.2 = b₀ then if p.2.1 = a₀ then ψ (p.1.1, p.2.2) else 0 else 0)
  have hψ' : ‖ψ'‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← hψ, EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    simp [ψ', Fintype.sum_prod_type, apply_ite]
  let A' q := Measurement.leftPlacement (ιB := ιB) (A q)
  let G₁' x := Measurement.rightPlacement (ιA := ιA) (G₁ x)
  let G₂' x := Measurement.rightPlacement (ιA := ιA) (G₂ x)
  have hpadded := pasting_error_homogeneous D eval₁ eval₂ G₁' G₂' A' ψ' η δ hD hψ' hη hδ
    (fun x => Measurement.isProjective_rightPlacement (G₂ x) (hG₂ x))
    (fun q => Measurement.isProjective_leftPlacement (A q) (hA q)) hcoll
    (by simpa only [A', G₁', ψ', ← Measurement.leftPlacement_postprocess,
          ← Measurement.rightPlacement_postprocess, Measurement.leftPlacement_effect,
          Measurement.rightPlacement_effect, consistencyDefect_pad_eq] using h₁)
    (by simpa only [A', G₂', ψ', ← Measurement.leftPlacement_postprocess,
          ← Measurement.rightPlacement_postprocess, Measurement.leftPlacement_effect,
          Measurement.rightPlacement_effect, consistencyDefect_pad_eq] using h₂)
  have hpaste (q : (X × Y₁) × Y₂) (a : R₁ × R₂) : (∑ g₁, ∑ g₂, if (eval₁ g₁ q.1.2, eval₂ g₂ q.2) = a then
      pastedMeasurement (G₁' q.1.1).effect (G₂' q.1.1).effect g₁ g₂ else 0) =
      heteroKron (1 : Op ιA) (∑ g₁, ∑ g₂, if (eval₁ g₁ q.1.2, eval₂ g₂ q.2) = a then
        pastedMeasurement (G₁ q.1.1).effect (G₂ q.1.1).effect g₁ g₂ else 0) := by
    simp only [G₁', G₂', Measurement.rightPlacement_effect, pastedMeasurement, heteroKron_mul, one_mul]
    simp_rw [heteroKron_finset_sum_right]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
      split_ifs <;> simp [heteroKron, Matrix.kronecker]
  simp_rw [hpaste] at hpadded
  simpa only [A', ψ', Measurement.leftPlacement_effect, consistencyDefect_pad_eq] using hpadded

noncomputable def heterogeneousPastingError (η δ : ℝ) : ℝ :=
  115 * (η ^ (1 / 4 : ℝ) + δ ^ (1 / 8 : ℝ))

theorem heterogeneous_pasting_error_is_poly_err₂ : IsPolyErr₂ heterogeneousPastingError :=
  ⟨115, 1 / 4, 1 / 8, by norm_num, by norm_num, by norm_num, fun η δ hη hδ =>
    ⟨mul_nonneg (by norm_num) (add_nonneg (Real.rpow_nonneg hη _) (Real.rpow_nonneg hδ _)), le_rfl⟩⟩

end MIPStarRE.QPBT
