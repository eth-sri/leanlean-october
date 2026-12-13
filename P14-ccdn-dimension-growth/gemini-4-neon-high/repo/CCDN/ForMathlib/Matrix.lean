/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank

/-! Minors and determinants of matrices. -/

@[expose] public section

namespace Matrix

theorem exists_fin_linearIndependent_row_span_eq
    {F ι ν : Type*} [Field F] [Fintype ν] (A : Matrix ι ν F) :
    ∃ (s : ℕ) (a : Fin s → ι), Function.Injective a ∧
      LinearIndependent F (A.submatrix a id).row ∧
      Submodule.span F (Set.range (A.submatrix a id).row) = Submodule.span F (Set.range A.row) := by
  classical
  obtain ⟨κ, a, ha, hs, hi⟩ := exists_linearIndependent' F A.row
  let : Finite κ := hi.finite; let : Fintype κ := Fintype.ofFinite κ
  let e := (Fintype.equivFin κ).symm
  refine ⟨Fintype.card κ, a ∘ e, ha.comp e.injective, hi.comp e e.injective, ?_⟩
  rw [show Set.range (A.submatrix (a ∘ e) id).row = Set.range (A.row ∘ a) from
    e.surjective.range_comp (A.row ∘ a), hs]

private theorem exists_rank_linearIndependent_rows
    {F ι ν : Type*} [Field F] [Fintype ν] (A : Matrix ι ν F) :
    ∃ a : Fin A.rank → ι, Function.Injective a ∧ LinearIndependent F (A.submatrix a id).row := by
  obtain ⟨s, a, ha, hi, hs⟩ := exists_fin_linearIndependent_row_span_eq A
  have hk : (A.submatrix a id).mulVecLin.ker = A.mulVecLin.ker := by
    ext v; simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]; constructor
    · intro hv; ext i
      have hm : A.row i ∈ Submodule.span F (Set.range (A.submatrix a id).row) :=
        hs ▸ Submodule.subset_span ⟨i, rfl⟩
      refine Submodule.span_induction (p := fun r _ => r ⬝ᵥ v = 0)
        (fun _ hr => by obtain ⟨j, rfl⟩ := hr; exact congrFun hv j) (by simp)
        (fun _ _ _ _ hx hy => by simp [add_dotProduct, hx, hy])
        (fun _ _ _ hx => by simp [smul_dotProduct, hx]) hm
    · intro hv; ext i; exact congrFun hv (a i)
  have h₁ := (A.submatrix a id).mulVecLin.finrank_range_add_finrank_ker
  have h₂ := A.mulVecLin.finrank_range_add_finrank_ker
  change (A.submatrix a id).rank + _ = _ at h₁; change A.rank + _ = _ at h₂
  rw [hi.rank_matrix, Fintype.card_fin, hk] at h₁
  obtain rfl : s = A.rank := by omega
  exact ⟨a, ha, hi⟩

theorem exists_det_submatrix_ne_zero_of_le_rank
    {F ι ν : Type*} [Field F] [Fintype ν] (A : Matrix ι ν F) (r : ℕ) (hr : r ≤ A.rank) :
    ∃ (a : Fin r → ι) (c : Fin r → ν), Function.Injective a ∧
      Function.Injective c ∧ (A.submatrix a c).det ≠ 0 := by
  obtain ⟨a, ha, hi⟩ := exists_rank_linearIndependent_rows A
  let b : Fin r → Fin A.rank := Fin.castLE hr
  have hli : LinearIndependent F (A.submatrix (a ∘ b) id).row := hi.comp b (Fin.castLE_injective hr)
  have hrT : (A.submatrix (a ∘ b) id)ᵀ.rank = r := by rw [rank_transpose, hli.rank_matrix, Fintype.card_fin]
  obtain ⟨c, hc, hcol⟩ := exists_rank_linearIndependent_rows (A.submatrix (a ∘ b) id)ᵀ
  let e := finCongr hrT
  refine ⟨a ∘ b, c ∘ e.symm, ha.comp (Fin.castLE_injective hr), hc.comp e.symm.injective, ?_⟩
  rw [← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det]
  exact linearIndependent_col_iff_isUnit.mp (hcol.comp e.symm e.symm.injective)

theorem le_rank_of_det_submatrix_ne_zero {R ι ν : Type*} [CommRing R] [IsDomain R] [Fintype ν]
    {k : ℕ} (A : Matrix ι ν R) (r : Fin k → ι) (c : Fin k → ν)
    (h : (A.submatrix r c).det ≠ 0) : k ≤ A.rank := by
  simpa only [rank_of_det_ne_zero h, Fintype.card_fin] using A.rank_submatrix_le r c

def HasNonzeroMinor {R ι ν : Type*} [CommRing R] (A : Matrix ι ν R) (r : ℕ) : Prop :=
  ∃ (a : Fin r → ι) (c : Fin r → ν), (A.submatrix a c).det ≠ 0

theorem hasNonzeroMinor_of_le_rank {F ι ν : Type*} [Field F] [Fintype ν] (A : Matrix ι ν F)
    {r : ℕ} (hr : r ≤ A.rank) : A.HasNonzeroMinor r :=
  let ⟨a, c, _, _, h⟩ := exists_det_submatrix_ne_zero_of_le_rank A r hr; ⟨a, c, h⟩

theorem det_blockDiagonal' {o R : Type*} {m' : o → Type*} [Fintype o] [DecidableEq o]
    [∀ i, Fintype (m' i)] [∀ i, DecidableEq (m' i)] [CommRing R]
    (M : ∀ i, Matrix (m' i) (m' i) R) : (blockDiagonal' M).det = ∏ i, (M i).det := by
  classical
  let _ : LinearOrder o := LinearOrder.lift' (Fintype.equivFin o) (Fintype.equivFin o).injective
  rw [(blockTriangular_blockDiagonal' M).det_fintype]
  refine Finset.prod_congr rfl fun i _ => ?_
  let e := (Equiv.sigmaSubtype (β := m') i).symm
  rw [← show ((blockDiagonal' M).toSquareBlock Sigma.fst i).submatrix e e = M i from
    Matrix.ext fun j k => blockDiagonal'_apply_eq M i j k, det_submatrix_equiv_self]

theorem dvd_det_sub_det_of_dvd_sub {s : ℕ} (A B : Matrix (Fin s) (Fin s) ℤ)
    (m : ℤ) (h : ∀ i j, m ∣ A i j - B i j) : m ∣ A.det - B.det := by
  let φ := Ideal.Quotient.mk (Ideal.span {m})
  have he : A.map φ = B.map φ := Matrix.ext fun i j => sub_eq_zero.mp <| by
    change φ (A i j) - φ (B i j) = 0; rw [← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (h i j))
  refine Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp ?_)
  change φ (A.det - B.det) = 0; rw [map_sub, φ.map_det, φ.map_det]
  change (A.map φ).det - (B.map φ).det = 0; rw [he, sub_self]

end Matrix
