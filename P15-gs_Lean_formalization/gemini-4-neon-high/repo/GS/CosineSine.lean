module

public import GS.Defs
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Matrix InnerProductSpace
open scoped BigOperators InnerProductSpace

namespace GS.CosineSine

section Unified
variable {𝕜 : Type*} [RCLike 𝕜]

lemma isU_fromBlocks_diag {n : ℕ} {U V : Matrix (Fin n) (Fin n) 𝕜} (hU : IsU U) (hV : IsU V) :
    IsU (fromBlocks U 0 0 V) :=
  isU_of_left <| by simp [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, hU.1, hV.1, ← Matrix.fromBlocks_one]

lemma cs_block_props {n : ℕ} {c s : Fin n → ℝ} (hcs : ∀ i, c i ^ 2 + s i ^ 2 = 1) :
    let dc : Matrix (Fin n) (Fin n) 𝕜 := diagonal (fun i => (c i : 𝕜))
    let ds : Matrix (Fin n) (Fin n) 𝕜 := diagonal (fun i => (s i : 𝕜))
    (fromBlocks dc (-ds) ds dc)ᴴ = fromBlocks dc ds (-ds) dc ∧
    dc * dc + ds * ds = 1 ∧ dc * ds = ds * dc ∧ IsU (fromBlocks dc (-ds) ds dc) := by
  intro dc ds
  have hHd : ∀ f : Fin n → ℝ, (diagonal (fun i => (f i : 𝕜)))ᴴ = diagonal (fun i => (f i : 𝕜)) := fun f => by
    ext i j; by_cases e : i = j <;> simp [e, Ne.symm]
  have hK : (fromBlocks dc (-ds) ds dc)ᴴ = fromBlocks dc ds (-ds) dc := by
    simp [dc, ds, Matrix.fromBlocks_conjTranspose, hHd]
  have h1 : dc * dc + ds * ds = 1 := by
    ext i j; by_cases e : i = j
    · subst e; simp only [dc, ds, Matrix.add_apply, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      have : (c i : 𝕜) ^ 2 + (s i : 𝕜) ^ 2 = 1 := by exact_mod_cast hcs i
      linear_combination this
    · simp [dc, ds, e]
  have h2 : dc * ds = ds * dc := by ext i j; by_cases e : i = j <;> simp [dc, ds, e, mul_comm]
  refine ⟨hK, h1, h2, isU_of_left ?_⟩
  rw [hK, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  exact Matrix.fromBlocks_inj.mpr ⟨h1, by simp [h2], by simp [h2], by rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, add_comm]; exact h1⟩

lemma exists_unitary_mul_diag {n : ℕ} (A : Matrix (Fin n) (Fin n) 𝕜) (d : Fin n → ℝ)
    (hA : Aᴴ * A = diagonal (fun i => ((d i : 𝕜) ^ 2))) :
    ∃ U : Matrix (Fin n) (Fin n) 𝕜, IsU U ∧ A = U * diagonal (fun i => (d i : 𝕜)) := by
  classical
  let e₀ := EuclideanSpace.basisFun (Fin n) 𝕜
  let f : Fin n → EuclideanSpace 𝕜 (Fin n) := fun j => ∑ k, A k j • e₀ k
  have hcoords (i j : Fin n) : ⟪e₀ i, f j⟫_𝕜 = A i j := by
    simp [f, inner_sum, inner_smul_right, orthonormal_iff_ite.mp e₀.orthonormal]
  have hgram (i j : Fin n) : ⟪f i, f j⟫_𝕜 = if i = j then (d i : 𝕜) ^ 2 else 0 := by
    calc ⟪f i, f j⟫_𝕜 = (Aᴴ * A) i j := by
          rw [← e₀.sum_inner_mul_inner (f i) (f j)]
          exact Finset.sum_congr rfl fun k _ => by rw [← inner_conj_symm (f i) (e₀ k), hcoords, hcoords]; rfl
      _ = _ := by rw [hA]; simp [Matrix.diagonal_apply]
  let v : Fin n → EuclideanSpace 𝕜 (Fin n) := fun j => (d j : 𝕜)⁻¹ • f j
  have hv : Orthonormal 𝕜 ({i | d i ≠ 0}.domRestrict v) := by
    rw [orthonormal_iff_ite]; intro i j
    change ⟪(d i : 𝕜)⁻¹ • f i, (d j : 𝕜)⁻¹ • f j⟫_𝕜 = _
    rw [inner_smul_left, inner_smul_right, hgram]
    by_cases hij : i = j
    · subst j; have hd : (d i : 𝕜) ≠ 0 := by exact_mod_cast i.property
      simp [hd, pow_two]
    · simp [hij, show (i : Fin n) ≠ (j : Fin n) from fun h => hij (Subtype.ext h)]
  obtain ⟨e, he⟩ := hv.exists_orthonormalBasis_extension_of_card_eq
    (by simp : Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin n)) = Fintype.card (Fin n))
  let U : Matrix (Fin n) (Fin n) 𝕜 := fun i j => ⟪e₀ i, e j⟫_𝕜
  refine ⟨U, isU_of_left ?_, ?_⟩
  · ext i j
    calc (Uᴴ * U) i j = ∑ k : Fin n, ⟪e i, e₀ k⟫_𝕜 * ⟪e₀ k, e j⟫_𝕜 := by
          rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun k _ => by
            simp only [U, Matrix.conjTranspose_apply, ← inner_conj_symm (e i) (e₀ k)]; rfl
      _ = ⟪e i, e j⟫_𝕜 := e₀.sum_inner_mul_inner _ _
      _ = (1 : Matrix (Fin n) (Fin n) 𝕜) i j := by simpa [Matrix.one_apply] using orthonormal_iff_ite.mp e.orthonormal i j
  · ext i j; simp only [Matrix.mul_diagonal]
    by_cases hd : d j = 0
    · have hfj : f j = 0 := inner_self_eq_zero (𝕜 := 𝕜).mp (by rw [hgram]; simp [hd])
      simp [hd, show A i j = 0 by rw [← hcoords i j, hfj, inner_zero_right]]
    · have hdk : (d j : 𝕜) ≠ 0 := by exact_mod_cast hd
      simp only [U, he j hd, v, inner_smul_right, hcoords]; rw [mul_comm, mul_inv_cancel_left₀ hdk]

lemma exists_thin_cs {n : ℕ} (A B : Matrix (Fin n) (Fin n) 𝕜)
    (h : Aᴴ * A + Bᴴ * B = 1) :
    ∃ (U₁ U₂ V : Matrix (Fin n) (Fin n) 𝕜) (c s : Fin n → ℝ),
      IsU U₁ ∧ IsU U₂ ∧ IsU V ∧ (∀ i, c i ^ 2 + s i ^ 2 = 1) ∧
      A * V = U₁ * diagonal (fun i => (c i : 𝕜)) ∧
      B * V = U₂ * diagonal (fun i => (s i : 𝕜)) := by
  have hH : (Aᴴ * A).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self A
  let V : Matrix (Fin n) (Fin n) 𝕜 := hH.eigenvectorUnitary
  let d : Fin n → ℝ := hH.eigenvalues
  have hV : IsU V := isU_of_left (by simpa [V, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hH.eigenvectorUnitary)
  have hAV : (A * V)ᴴ * (A * V) = diagonal (fun i => (d i : 𝕜)) := by
    simpa [Function.comp_def, Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose,
      V, d, Matrix.conjTranspose_mul, Matrix.mul_assoc] using hH.conjStarAlgAut_star_eigenvectorUnitary
  have hBV : (B * V)ᴴ * (B * V) = diagonal (fun i => ((1 - d i : ℝ) : 𝕜)) := by
    have hsum : (A * V)ᴴ * (A * V) + (B * V)ᴴ * (B * V) = 1 := by
      calc _ = Vᴴ * (Aᴴ * A + Bᴴ * B) * V := by simp [Matrix.conjTranspose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
        _ = 1 := by rw [h, Matrix.mul_one, hV.1]
    rw [hAV] at hsum; rw [eq_sub_of_add_eq' hsum]; ext i j; by_cases hij : i = j <;> simp [hij]
  have hnn : ∀ (X : Matrix (Fin n) (Fin n) 𝕜) (r : Fin n → ℝ),
      Xᴴ * X = diagonal (fun i => (r i : 𝕜)) → ∀ i, 0 ≤ r i := fun X r hX i => by
    have hi := congrArg RCLike.re (congrFun (congrFun hX i) i)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq, RCLike.ofReal_re, map_sum] at hi
    rw [← hi]; exact Finset.sum_nonneg fun j _ => by
      rw [RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]; exact sq_nonneg _
  have hc : ∀ i, Real.sqrt (d i) ^ 2 = d i := fun i => Real.sq_sqrt (hnn _ _ hAV i)
  have hs : ∀ i, Real.sqrt (1 - d i) ^ 2 = 1 - d i := fun i => Real.sq_sqrt (hnn _ _ hBV i)
  obtain ⟨U₁, hU₁, he₁⟩ := exists_unitary_mul_diag (A * V) (fun i => Real.sqrt (d i))
    (by rw [hAV]; congr 1; ext i; exact_mod_cast (hc i).symm)
  obtain ⟨U₂, hU₂, he₂⟩ := exists_unitary_mul_diag (B * V) (fun i => Real.sqrt (1 - d i))
    (by rw [hBV]; congr 1; ext i; exact_mod_cast (hs i).symm)
  exact ⟨U₁, U₂, V, _, _, hU₁, hU₂, hV, fun i => by linarith [hc i, hs i], he₁, he₂⟩

lemma exists_square_cs {n : ℕ}
    (Q : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) 𝕜) (hQ : IsU Q) :
    ∃ (U₁ U₂ V₁ V₂ : Matrix (Fin n) (Fin n) 𝕜) (c s : Fin n → ℝ),
      IsU U₁ ∧ IsU U₂ ∧ IsU V₁ ∧ IsU V₂ ∧ (∀ i, c i ^ 2 + s i ^ 2 = 1) ∧
      Q = fromBlocks U₁ 0 0 U₂ *
          fromBlocks (diagonal (fun i => (c i : 𝕜))) (-diagonal (fun i => (s i : 𝕜)))
                     (diagonal (fun i => (s i : 𝕜))) (diagonal (fun i => (c i : 𝕜))) *
          fromBlocks V₁ 0 0 V₂ := by
  let A := Q.toBlocks₁₁; let B := Q.toBlocks₁₂; let C := Q.toBlocks₂₁; let D := Q.toBlocks₂₂
  have hblocks : Q = fromBlocks A B C D := (Matrix.fromBlocks_toBlocks Q).symm
  have hfirst : Aᴴ * A + Cᴴ * C = 1 := by
    simpa [hblocks, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
      ← Matrix.fromBlocks_one] using congrArg Matrix.toBlocks₁₁ hQ.1
  obtain ⟨U₁, U₂, V, c, s, hU₁, hU₂, hV, hcs, he₁, he₂⟩ := exists_thin_cs A C hfirst
  let L := fromBlocks U₁ (0 : Matrix (Fin n) (Fin n) 𝕜) 0 U₂
  let T := fromBlocks V (0 : Matrix (Fin n) (Fin n) 𝕜) 0 (1 : Matrix (Fin n) (Fin n) 𝕜)
  let dc := diagonal (fun i => (c i : 𝕜)); let ds := diagonal (fun i => (s i : 𝕜))
  let K := fromBlocks dc (-ds) ds dc
  have hL : IsU L := isU_fromBlocks_diag hU₁ hU₂
  have hT : IsU T := isU_fromBlocks_diag hV isU_one
  obtain ⟨hKh, hcs_d, hcs_c, hK⟩ := cs_block_props (𝕜 := 𝕜) hcs
  have hR : Lᴴ * Q * T = fromBlocks dc (U₁ᴴ * B) ds (U₂ᴴ * D) := by
    rw [hblocks]
    have h1 : U₁ᴴ * (A * V) = dc := by rw [he₁, ← Matrix.mul_assoc, hU₁.1, Matrix.one_mul]
    have h2 : U₂ᴴ * (C * V) = ds := by rw [he₂, ← Matrix.mul_assoc, hU₂.1, Matrix.one_mul]
    simp [L, T, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, Matrix.mul_assoc, h1, h2]
  have hHo : IsU (Kᴴ * (Lᴴ * Q * T)) := hK.conjTranspose.mul ((hL.conjTranspose.mul hQ).mul hT)
  have hH : Kᴴ * (Lᴴ * Q * T) = fromBlocks 1 (dc * (U₁ᴴ * B) + ds * (U₂ᴴ * D)) 0 (-ds * (U₁ᴴ * B) + dc * (U₂ᴴ * D)) := by
    rw [hR, hKh, Matrix.fromBlocks_multiply]
    exact Matrix.fromBlocks_inj.mpr ⟨hcs_d, rfl, by simp [dc, ds, hcs_c], rfl⟩
  have hX : dc * (U₁ᴴ * B) + ds * (U₂ᴴ * D) = 0 := by
    simpa [hH, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
      ← Matrix.fromBlocks_one] using congrArg Matrix.toBlocks₁₂ hHo.1
  have hW : IsU (-ds * (U₁ᴴ * B) + dc * (U₂ᴴ * D)) := isU_of_left (by
    simpa [hH, hX, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
      ← Matrix.fromBlocks_one] using congrArg Matrix.toBlocks₂₂ hHo.1)
  refine ⟨U₁, U₂, Vᴴ, -ds * (U₁ᴴ * B) + dc * (U₂ᴴ * D), c, s, hU₁, hU₂, hV.conjTranspose, hW, hcs, ?_⟩
  have hH' : Kᴴ * (Lᴴ * Q * T) = fromBlocks 1 0 0 (-ds * (U₁ᴴ * B) + dc * (U₂ᴴ * D)) := by simpa [hX] using hH
  calc Q = (L * (K * Kᴴ) * Lᴴ) * Q * (T * Tᴴ) := by rw [hK.2, Matrix.mul_one, hL.2, Matrix.one_mul, hT.2, Matrix.mul_one]
    _ = L * K * (Kᴴ * (Lᴴ * Q * T) * Tᴴ) := by simp only [Matrix.mul_assoc]
    _ = L * K * fromBlocks Vᴴ 0 0 (-ds * (U₁ᴴ * B) + dc * (U₂ᴴ * D)) := by
          rw [hH']; simp [T, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]

theorem cs_exhaustion_RCLike {p : ℕ} {A : Matrix (Fin (2 * p)) (Fin (2 * p)) 𝕜} :
    (∃ B₁ B₂ B₃, Supp (·.val / p) B₁ ∧ Supp (·.val / 2) B₂ ∧ Supp (·.val / p) B₃ ∧
      IsU B₁ ∧ IsU B₂ ∧ IsU B₃ ∧
      A = B₃ * (pMat (scalarShuffle 2 p))ᴴ * B₂ * pMat (scalarShuffle 2 p) * B₁) ↔ IsU A := by
  let P : Matrix (Fin (2 * p)) (Fin (2 * p)) 𝕜 := pMat (scalarShuffle 2 p)
  have hP : IsU P := pMat_isU (scalarShuffle 2 p)
  refine ⟨fun ⟨_, _, _, _, _, _, h₁, h₂, h₃, hA⟩ => hA ▸ (((h₃.mul hP.conjTranspose).mul h₂).mul hP).mul h₁, fun hA => ?_⟩
  let e : Fin p ⊕ Fin p ≃ Fin (2 * p) :=
    { toFun := Sum.elim (fun i => ⟨i.val, by omega⟩) (fun i => ⟨p + i.val, by omega⟩)
      invFun := fun k => if h : k.val < p then Sum.inl ⟨k.val, h⟩ else Sum.inr ⟨k.val - p, by omega⟩
      left_inv := fun x => by cases x with | inl i => simp [i.isLt] | inr i => simp
      right_inv := fun k => by ext; dsimp; split_ifs with h <;> simp; omega }
  have hsub {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
      (f : α ≃ β) {X : Matrix β β 𝕜} (hX : IsU X) : IsU (X.submatrix f f) := isU_of_left <| by
    rw [show (X.submatrix f f)ᴴ = Xᴴ.submatrix f f from rfl, Matrix.submatrix_mul_equiv, hX.1]
    ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  let Q : Matrix (Fin p ⊕ Fin p) (Fin p ⊕ Fin p) 𝕜 := A.submatrix e e
  obtain ⟨U₁, U₂, V₁, V₂, c, s, hU₁, hU₂, hV₁, hV₂, hcs, hfac⟩ := exists_square_cs Q (hsub e hA)
  let L := fromBlocks U₁ 0 0 U₂; let R := fromBlocks V₁ 0 0 V₂
  let K := fromBlocks (diagonal (fun i => (c i : 𝕜))) (-diagonal (fun i => (s i : 𝕜)))
                      (diagonal (fun i => (s i : 𝕜))) (diagonal (fun i => (c i : 𝕜)))
  have hblk_p : ∀ (X Y : Matrix (Fin p) (Fin p) 𝕜),
      Supp (·.val / p) ((fromBlocks X 0 0 Y).submatrix e.symm e.symm) := fun X Y i j hij => by
    simp only [Matrix.submatrix_apply, e, Equiv.coe_fn_symm_mk]
    split_ifs with hi hj hj <;> try simp
    · exact absurd (by rw [Nat.div_eq_of_lt hi, Nat.div_eq_of_lt hj] : i.val / p = j.val / p) hij
    · have hd : ∀ k : Fin (2 * p), ¬ k.val < p → k.val / p = 1 := fun k hk =>
        Nat.div_eq_of_lt_le (by omega) (by omega)
      exact absurd (by rw [hd i hi, hd j hj] : i.val / p = j.val / p) hij
  have hB₂_supp : Supp (·.val / 2) (P * K.submatrix e.symm e.symm * Pᴴ) := fun i j hij => by
    simp only [P, pMat_conjTranspose, pMat_mul, mul_pMat, Matrix.submatrix_apply]
    have hsh : ∀ k : Fin (2 * p), e.symm ((scalarShuffle 2 p).symm k) =
        if k.val % 2 = 0 then Sum.inl ⟨k.val / 2, by omega⟩ else Sum.inr ⟨k.val / 2, by omega⟩ := fun k => by
      have hcast : ∀ {a b : ℕ} (h : a = b) (x : Fin b), ((Equiv.cast (congrArg Fin h)).symm x).val = x.val := by
        rintro _ _ rfl _; rfl
      have hval : ((scalarShuffle 2 p).symm k).val = (k.val % 2) * p + k.val / 2 := by
        simp only [scalarShuffle, Equiv.symm_trans_apply, Equiv.symm_symm, finProdFinEquiv,
          Equiv.coe_fn_mk, Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap_prod_mk,
          Equiv.coe_fn_symm_mk, Fin.divNat, Fin.modNat, Fin.val_mk]
        rw [hcast (Nat.mul_comm p 2) k]; ring
      by_cases h2 : k.val % 2 = 0
      · simp only [e, Equiv.coe_fn_symm_mk, h2, ite_true, show ((scalarShuffle 2 p).symm k).val < p by rw [hval, h2]; omega, dite_true]
        congr 1; ext; dsimp; rw [hval, h2]; omega
      · simp only [e, Equiv.coe_fn_symm_mk, h2, ite_false, show ¬ ((scalarShuffle 2 p).symm k).val < p by rw [hval, show k.val % 2 = 1 by omega]; omega, dite_false]
        congr 1; ext; dsimp; rw [hval, show k.val % 2 = 1 by omega]; omega
    rw [hsh i, hsh j]
    have hne : (⟨i.val / 2, by omega⟩ : Fin p) ≠ ⟨j.val / 2, by omega⟩ := fun h => hij (congrArg Fin.val h)
    split_ifs <;> simp [K, hne]
  refine ⟨R.submatrix e.symm e.symm, P * K.submatrix e.symm e.symm * Pᴴ, L.submatrix e.symm e.symm,
    hblk_p V₁ V₂, hB₂_supp, hblk_p U₁ U₂,
    hsub e.symm (isU_fromBlocks_diag hV₁ hV₂), (hP.mul (hsub e.symm (cs_block_props hcs).2.2.2)).mul hP.conjTranspose,
    hsub e.symm (isU_fromBlocks_diag hU₁ hU₂), ?_⟩
  have hA_eq : A = Q.submatrix e.symm e.symm := by ext i j; simp [Q]
  rw [hA_eq, hfac, ← Matrix.submatrix_mul_equiv _ _ _ e.symm, ← Matrix.submatrix_mul_equiv _ _ _ e.symm]
  calc L.submatrix e.symm e.symm * K.submatrix e.symm e.symm * R.submatrix e.symm e.symm
      = L.submatrix e.symm e.symm * ((Pᴴ * P) * K.submatrix e.symm e.symm * (Pᴴ * P)) *
          R.submatrix e.symm e.symm := by rw [hP.1, Matrix.one_mul, Matrix.mul_one]
    _ = _ := by simp only [P, Matrix.mul_assoc]

end Unified

end GS.CosineSine
