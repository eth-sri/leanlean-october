/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Determinant.Minors
public import Mathlib.Basic.Real.Basic
import CCDN.Determinant.BlockDeterminant
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Complementary minors of an integral kernel

Suppose `K` generates all integral relations on the columns of `A`. Complete `K` to
an integral basis by lifting a basis of the column lattice. In this basis the matrix
obtained by appending coordinate projections to `A` is block triangular, giving both
the rank identity and the required lower bound on a maximal minor of `A`.
-/

@[expose] public section
namespace CCDN
open Matrix

/-- A nonzero minor of a basis of the kernel, multiplied by the common divisor of
the maximal minors of `A`, divides a nonzero complementary minor of `A`. -/
theorem complementary_minor {s N k : ℕ} (A : Matrix (Fin s) (Fin N) ℤ)
    (hA : LinearIndependent ℚ (A.map ((↑) : ℤ → ℚ)).row)
    (K : Matrix (Fin N) (Fin k) ℤ) (hz : A * K = 0)
    (hker : ∀ x, A *ᵥ x = 0 → ∃ y, K *ᵥ y = x)
    (p : Fin k → Fin N) (hp : (K.submatrix p id).det ≠ 0) :
    s + k = N ∧ ∃ c,
      (∀ w : Fin N → ℝ, (∑ i, w (c i)) + (∑ i, w (p i)) = ∑ i, w i) ∧ (A.submatrix id c).det ≠ 0 ∧
      Int.Matrix.minorGcd A * (K.submatrix p id).det ∣ (A.submatrix id c).det := by
  classical
  obtain ⟨B, R, C, hR, hC⟩ := integer_square_column_factorization A
  have hb : B.det ≠ 0 := by
    obtain ⟨c, hc⟩ := Int.Matrix.exists_minor hA
    have he : A.submatrix id c = B * R.submatrix id c := by rw [hR]; rfl
    rw [he, det_mul] at hc
    exact left_ne_zero_of_mul hc
  let W := fromCols C K
  have hw : Function.Bijective W.mulVecLin := by
    constructor
    · apply LinearMap.ker_eq_bot.mp
      rw [ker_mulVecLin_eq_bot_iff]
      intro x hx
      have hx₁ : x ∘ Sum.inl = 0 := by
        apply mulVec_injective_of_det_ne_zero hb
        have := congrArg (A *ᵥ ·) hx
        rw [mulVec_mulVec, show W = fromCols C K from rfl, mul_fromCols, hz, ← hC] at this
        simpa [fromCols_mulVec] using this
      have hx₂ : x ∘ Sum.inr = 0 := by
        apply mulVec_injective_of_det_ne_zero hp
        rw [mulVec_zero]
        rw [show W = fromCols C K from rfl, fromCols_mulVec, hx₁, mulVec_zero, zero_add] at hx
        exact funext fun i => congrFun hx (p i)
      exact funext fun i => by cases i with
        | inl j => exact congrFun hx₁ j
        | inr j => exact congrFun hx₂ j
    · intro x
      obtain ⟨y, hy⟩ := hker (x - C *ᵥ R *ᵥ x) (by
        rw [mulVec_sub, mulVec_mulVec (M := A), ← hC, mulVec_mulVec, ← hR, sub_self])
      exact ⟨Sum.elim (R *ᵥ x) y, by simp [W, hy]⟩
  have hdim : s + k = N := by
    simpa using (LinearEquiv.ofBijective W.mulVecLin hw).finrank_eq
  have hi : Function.Injective p := by
    intro i j h
    exact of_not_not fun hn => hp (det_zero_of_row_eq hn (congrArg K h))
  let q := Equiv.ofInjective p hi
  let u : Fin s ≃ {i // i ∉ Set.range p} := Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype_compl, ← Fintype.card_congr q, Fintype.card_fin,
      Fintype.card_fin, Fintype.card_fin]; omega)
  let e := (Equiv.sumComm _ _).trans ((q.sumCongr u).trans (Equiv.sumCompl (· ∈ Set.range p)))
  let c := e ∘ Sum.inl
  let P := (1 : Matrix (Fin N) (Fin N) ℤ).submatrix p id
  have hunit : IsUnit (W.submatrix e id).det := by
    apply (isUnit_iff_isUnit_det _).mp
    apply mulVec_surjective_iff_isUnit.mp
    intro x
    obtain ⟨y, hy⟩ := hw.2 (x ∘ e.symm)
    exact ⟨y, funext fun i => (congrFun hy (e i)).trans (congrArg x (e.symm_apply_apply i))⟩
  have hblock : (fromRows A P).submatrix id e = fromBlocks (A.submatrix id c)
      (A.submatrix id p) 0 1 := by
    have h : p = e ∘ Sum.inr := rfl
    ext (i|i) (j|j) <;> simp [P, c, h, Matrix.one_apply, e.injective.eq_iff]
  have he := congrArg Matrix.det (submatrix_mul_equiv (fromRows A P) W id e id)
  have hpk : P * K = K.submatrix p id := by
    ext i j; simp [P, Matrix.mul_apply, Matrix.one_apply]
  rw [det_mul, hblock, det_fromBlocks_zero₂₁, det_one, mul_one,
    submatrix_id_id, show W = fromCols C K from rfl, fromRows_mul_fromCols,
    hz, ← hC, hpk, det_fromBlocks_zero₁₂] at he
  refine ⟨hdim, c, fun w => ?_, left_ne_zero_of_mul (he.symm ▸ mul_ne_zero hb hp), ?_⟩
  · have h := e.sum_comp w; rw [Fintype.sum_sum_type] at h; exact h
  apply (hunit.dvd_mul_right).mp
  rw [he, hC]
  exact mul_dvd_mul_right (dvd_det_square_column_factor A C _ (Int.Matrix.minorGcd_dvd A)) _

end CCDN
