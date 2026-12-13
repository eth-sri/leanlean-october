module

public import GS.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Dimension.Finrank

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Matrix
open scoped BigOperators

namespace GS.CellRank

/-- Exact cell-rank characterization of `InA2`. -/
theorem two_factor_rank_criterion {n : ℕ} (b₁ b₂ : ℕ)
    (σ : Equiv.Perm (Fin n)) (A : Mat n) :
    InA2 b₁ b₂ (permMatrix σ) A ↔
      ∀ a b : ℕ,
        (Matrix.of fun i j : Fin n =>
          if a = i.val / b₂ ∧ b = j.val / b₁ then A i j else 0).rank ≤
        Fintype.card {t : Fin n // a = (σ t).val / b₂ ∧ b = t.val / b₁} := by
  let cell (a b : ℕ) : Mat n :=
    Matrix.of fun i j => if a = i.val / b₂ ∧ b = j.val / b₁ then A i j else 0
  let S (a b : ℕ) := {t : Fin n // a = (σ t).val / b₂ ∧ b = t.val / b₁}
  have hperm : ∀ (M : Mat n) i t, (M * permMatrix σ) i t = M i (σ t) := fun M i t => by
    simp [Matrix.mul_apply, permMatrix]
  constructor
  · rintro ⟨B₁, B₂, hB₁, hB₂, rfl⟩ a b
    let φ : Fin (Fintype.card (S a b)) ≃ S a b := (Fintype.equivFin (S a b)).symm
    let U : Matrix (Fin n) (Fin (Fintype.card (S a b))) ℝ :=
      Matrix.of fun i m => if a = i.val / b₂ then B₂ i (σ (φ m).1) else 0
    let V : Matrix (Fin (Fintype.card (S a b))) (Fin n) ℝ :=
      Matrix.of fun m j => if b = j.val / b₁ then B₁ (φ m).1 j else 0
    have hUV : cell a b = U * V := by
      ext i j; rw [Matrix.mul_apply]
      by_cases hij : a = i.val / b₂ ∧ b = j.val / b₁
      · rcases hij with ⟨ha, hb⟩
        simp only [cell, of_apply, ha, hb, and_self, ↓reduceIte, product2, U, V]
        rw [Matrix.mul_apply, Equiv.sum_comp φ (fun t : S a b => B₂ i (σ t.1) * B₁ t.1 j)]
        simp_rw [hperm]
        rw [← Finset.sum_subtype (Finset.univ.filter fun t : Fin n =>
          a = (σ t).val / b₂ ∧ b = t.val / b₁) (fun _ => by simp) (fun t => B₂ i (σ t) * B₁ t j)]
        symm; refine Finset.sum_subset (Finset.subset_univ _) fun t _ ht => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and_or] at ht
        rcases ht with h | h
        · rw [hB₂ i (σ t) (by dsimp; omega), zero_mul]
        · rw [hB₁ t j (by dsimp; omega), mul_zero]
      · simp only [cell, of_apply, hij, ↓reduceIte, U, V]
        refine (Finset.sum_eq_zero fun m _ => ?_).symm
        by_cases ha : a = i.val / b₂
        · simp [show b ≠ j.val / b₁ from fun hb => hij ⟨ha, hb⟩]
        · simp [ha]
    change (cell a b).rank ≤ Fintype.card (S a b)
    rw [hUV]; simpa using (Matrix.rank_mul_le_left U V).trans (Matrix.rank_le_width U)
  · intro hrank
    have hfac : ∀ a b : ℕ, ∃ U V : Mat n,
        (∀ i t, ¬ (a = (σ t).val / b₂ ∧ b = t.val / b₁) → U i t = 0) ∧
        (∀ t j, ¬ (a = (σ t).val / b₂ ∧ b = t.val / b₁) → V t j = 0) ∧
        cell a b = U * V := fun a b => by
      let M := cell a b
      let B := Module.finBasis ℝ (LinearMap.range M.mulVecLin)
      let r := Module.finrank ℝ (LinearMap.range M.mulVecLin)
      let φ : S a b ≃ Fin (Fintype.card (S a b)) := Fintype.equivFin (S a b)
      let idx (t : Fin n) : Option (Fin r) :=
        if ht : a = (σ t).val / b₂ ∧ b = t.val / b₁ then
          let m := φ ⟨t, ht⟩
          if hm : m.val < r then some ⟨m.val, hm⟩ else none
        else none
      let U : Mat n := Matrix.of fun i t => match idx t with | some m => (B m).1 i | none => 0
      let V : Mat n := Matrix.of fun t j => match idx t with
        | some m => B.repr ⟨M.mulVecLin (Pi.single j 1), ⟨_, rfl⟩⟩ m | none => 0
      refine ⟨U, V, fun i t ht => by simp [U, idx, ht], fun t j ht => by simp [V, idx, ht], ?_⟩
      ext i j; rw [Matrix.mul_apply]
      have hsum : ∑ t : Fin n, U i t * V t j =
          ∑ m : Fin r, B.repr ⟨M.mulVecLin (Pi.single j 1), ⟨_, rfl⟩⟩ m * (B m).1 i := by
        let f : Fin r → Fin n := fun m => (φ.symm ⟨m.val, lt_of_lt_of_le m.isLt (hrank a b)⟩).1
        have hf_idx : ∀ m : Fin r, idx (f m) = some m := fun m => by
          have ht := (φ.symm ⟨m.val, lt_of_lt_of_le m.isLt (hrank a b)⟩).2
          simp [idx, f, ht, m.isLt]
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
        · rw [Finset.sum_image fun m₁ _ m₂ _ h => by
            have := congrArg idx h; rw [hf_idx, hf_idx] at this; exact Option.some.inj this]
          exact Finset.sum_congr rfl fun m _ => by simp [U, V, hf_idx, mul_comm]
        · intro t _ ht
          cases hidx : idx t with
          | none => simp [U, hidx]
          | some m =>
            exfalso; apply ht; refine Finset.mem_image.mpr ⟨m, Finset.mem_univ _, ?_⟩
            dsimp only [idx] at hidx
            split_ifs at hidx with h1 h2
            have hm : m = ⟨(φ ⟨t, h1⟩).val, h2⟩ := (Option.some.inj hidx).symm
            simp [f, hm]
      rw [hsum]
      have hi := congrArg (fun v : LinearMap.range M.mulVecLin => v.1 i)
        (B.sum_repr ⟨M.mulVecLin (Pi.single j 1), ⟨_, rfl⟩⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul] at hi
      simpa [M, Matrix.mulVecLin_apply, Matrix.mulVec_single] using hi.symm
    choose U V hUz hVz hUV using hfac
    let B₂ : Mat n := Matrix.of fun i k =>
      if i.val / b₂ = k.val / b₂ then U (k.val / b₂) ((σ.symm k).val / b₁) i (σ.symm k) else 0
    let B₁ : Mat n := Matrix.of fun t j =>
      if t.val / b₁ = j.val / b₁ then V ((σ t).val / b₂) (t.val / b₁) t j else 0
    refine ⟨B₁, B₂, fun i j h => by simp [B₁, h], fun i j h => by simp [B₂, h], ?_⟩
    ext i j
    have hcell : cell (i.val / b₂) (j.val / b₁) i j = A i j := by simp [cell]
    rw [← hcell, hUV (i.val / b₂) (j.val / b₁), product2, Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hperm]; simp only [B₂, B₁, of_apply, Equiv.symm_apply_apply]
    by_cases ha : i.val / b₂ = (σ t).val / b₂
    · by_cases hb : j.val / b₁ = t.val / b₁
      · simp [ha, hb]
      · simp [hb, Ne.symm hb, hVz _ _ _ _ (by tauto)]
    · simp [ha, hUz _ _ _ _ (by tauto)]

end GS.CellRank
