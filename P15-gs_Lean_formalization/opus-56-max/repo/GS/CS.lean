import GS.Refl
open Matrix
open scoped ComplexOrder
namespace GS
variable {𝕜 : Type*} [RCLike 𝕜] {p : ℕ}

/-- a square matrix with orthogonal columns is a unitary times a diagonal -/
theorem cols {G : Matrix (Fin p) (Fin p) 𝕜} {m : Fin p → ℝ} (h : star G * G = diagonal fun t => (m t : 𝕜)) :
    (∀ t, 0 ≤ m t) ∧ ∃ T ∈ unitary (Matrix (Fin p) (Fin p) 𝕜), G = T * diagonal fun t => ((√(m t) : ℝ) : 𝕜) := by
  have hm t : 0 ≤ m t := by
    have := (posSemidef_conjTranspose_mul_self G).diag_nonneg (i := t)
    rw [← star_eq_conjTranspose, h, diagonal_apply_eq] at this
    exact_mod_cast this
  let v t : EuclideanSpace 𝕜 (Fin p) := WithLp.toLp 2 fun i => ((√(m t) : ℝ) : 𝕜)⁻¹ * G i t
  have h s t : ∑ i, star (G i s) * G i t = if s = t then (m t : 𝕜) else 0 := (congr($h s t)).trans (by by_cases e : s = t <;> simp [e])
  have hv : Orthonormal 𝕜 ({t | m t ≠ 0}.domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨s, hs⟩ ⟨t, ht⟩
    have : inner 𝕜 (v s) (v t) = ((√(m s) : ℝ) : 𝕜)⁻¹ * ((√(m t) : ℝ) : 𝕜)⁻¹ * ∑ i, star (G i s) * G i t := by
      simp [v, PiLp.inner_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    refine this.trans ?_
    rw [h]
    by_cases e : s = t
    · subst e
      simp
      norm_cast
      rw [← mul_inv, Real.mul_self_sqrt (hm s), inv_mul_cancel₀ hs]
    · simp [e]
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  refine ⟨hm, _, (EuclideanSpace.basisFun _ 𝕜).toMatrix_orthonormalBasis_mem_unitary b, ?_⟩
  ext i t
  rw [mul_diagonal]
  change _ = b t i * _
  by_cases ht : m t = 0
  · have := h t t
    simp [ht, RCLike.conj_mul] at this
    norm_cast at this
    simpa [ht] using (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 this i (Finset.mem_univ i)
  · have h1 : ((√(m t) : ℝ) : 𝕜) ≠ 0 := by exact_mod_cast Real.sqrt_ne_zero'.2 ((hm t).lt_of_ne' ht)
    rw [hb t ht]
    simp [v]
    field_simp

theorem bd_unit {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂] {U : ι₂ → Matrix ι₁ ι₁ 𝕜} (h : ∀ t, U t ∈ unitary _) : blockDiagonal U ∈ unitary (Matrix (ι₁ × ι₂) (ι₁ × ι₂) 𝕜) := by
  simp only [Unitary.mem_iff, star_eq_conjTranspose] at h ⊢
  rw [blockDiagonal_conjTranspose, ← blockDiagonal_mul, ← blockDiagonal_mul, ← blockDiagonal_one]
  exact ⟨congrArg _ (funext fun t => (h t).1), congrArg _ (funext fun t => (h t).2)⟩

theorem cs' {M : Matrix (Fin 2 × Fin p) (Fin 2 × Fin p) 𝕜} (hM : M ∈ unitary _) : M ∈ Fam 𝕜 (Fin 2) (Fin p) := by
  let A i := M.submatrix (Prod.mk i) (Prod.mk 0)
  have h : star (A 0) * A 0 + star (A 1) * A 1 = 1 := by
    ext r s
    simpa [mul_apply, Fintype.sum_prod_type, one_apply, A] using congr($((Unitary.mem_iff.1 hM).1) (0, r) (0, s))
  have hH : (star (A 0) * A 0).IsHermitian := (posSemidef_conjTranspose_mul_self (A 0)).isHermitian
  let V : Matrix (Fin p) (Fin p) 𝕜 := hH.eigenvectorUnitary
  have hV : V ∈ unitary _ := hH.eigenvectorUnitary.2
  have ⟨V1, V2⟩ := Unitary.mem_iff.1 hV
  have a0 : star (A 0 * V) * (A 0 * V) = diagonal fun t => (hH.eigenvalues t : 𝕜) := by
    rw [star_mul, mul_assoc, ← mul_assoc _ _ V, ← mul_assoc]
    have := hH.conjStarAlgAut_star_eigenvectorUnitary
    simp [Unitary.conjStarAlgAut_apply] at this
    exact this
  have a1 : star (A 1 * V) * (A 1 * V) = diagonal fun t => ((1 - hH.eigenvalues t : ℝ) : 𝕜) := by
    have : star (A 0 * V) * (A 0 * V) + star (A 1 * V) * (A 1 * V) = 1 := by
      rw [star_mul, star_mul, mul_assoc, mul_assoc, ← mul_add, ← mul_assoc, ← mul_assoc, ← add_mul, h, one_mul, V1]
    rw [eq_sub_of_add_eq' this, a0]
    ext i j; by_cases h : i = j <;> simp [h, one_apply]
  obtain ⟨m0, T₀, u₀, h₀⟩ := cols a0
  obtain ⟨m1, T₁, u₁, h₁⟩ := cols a1
  let d : Fin 2 → Fin p → 𝕜 := ![fun t => (√(hH.eigenvalues t) : ℝ), fun t => (√(1 - hH.eigenvalues t) : ℝ)]
  have hT : ∀ i, A i * V = ![T₀, T₁] i * diagonal (d i) := Fin.forall_fin_two.2 ⟨h₀, h₁⟩
  let w := (blockDiagonal ![star V, 1]).submatrix Prod.swap Prod.swap
  let c := blockDiagonal fun t => (!![d 0 t, -d 1 t; d 1 t, d 0 t])
  let u := (blockDiagonal ![T₀, T₁]).submatrix Prod.swap Prod.swap
  have hu : u ∈ unitary _ := (unit_sub (Equiv.prodComm ..)).2 (bd_unit (Fin.forall_fin_two.2 ⟨u₀, u₁⟩))
  have hw : w ∈ unitary _ := (unit_sub (Equiv.prodComm ..)).2 (bd_unit (Fin.forall_fin_two.2 ⟨Unitary.star_mem hV, one_mem _⟩))
  have hc : c ∈ unitary _ := bd_unit fun t => by
    have : d 0 t * d 0 t + d 1 t * d 1 t = 1 := by
      simp only [d, cons_val_zero, cons_val_one]
      norm_cast
      rw [Real.mul_self_sqrt (m0 t), Real.mul_self_sqrt (m1 t)]
      ring
    have s i : (starRingEnd 𝕜) (d i t) = d i t := by fin_cases i <;> simp [d]
    refine Unitary.mem_iff.2 ⟨?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [mul_apply, s] <;> first | ring1 | linear_combination this
  have hN a s : (u * c * w) a (0, s) = M a (0, s) := by
    obtain ⟨i, r⟩ := a
    have := congr(($(hT i) * star V) r s)
    rw [mul_assoc, V2, mul_one, mul_apply] at this
    simp only [mul_diagonal] at this
    refine .trans ?_ this.symm
    simp [mul_apply, Fintype.sum_prod_type, u, c, w, blockDiagonal_apply]
    fin_cases i <;> rfl
  have hu' := mul_mem (mul_mem hu hc) hw
  have hQ : star (u * c * w) * M ∈ unitary _ := mul_mem (Unitary.star_mem hu') hM
  have sQ : Sp Prod.fst (star (u * c * w) * M) := fun i j h => unit_tri hQ (a := fun x => x.1) (fun ⟨i, r⟩ ⟨j, s⟩ h => by
    fin_cases i <;> fin_cases j <;> simp at h
    have := congr($((Unitary.mem_iff.1 hu').1) (1, r) (0, s))
    rw [mul_apply] at this ⊢
    simpa [hN] using this) i j (by simpa [Fin.ext_iff] using h)
  refine ⟨w * (star (u * c * w) * M), c, u, .mul (fun i j h => ?_) sQ, fun i j h => ?_, fun i j h => ?_, mul_mem hw hQ, hc, hu, ?_⟩
  · exact blockDiagonal_apply_ne _ _ _ h
  · exact blockDiagonal_apply_ne _ _ _ h
  · exact blockDiagonal_apply_ne _ _ _ h
  · rw [← mul_assoc, ← mul_assoc, (Unitary.mem_iff.1 hu').2, one_mul]

theorem cs_iff {p : ℕ} {M P : Matrix (Fin (2*p)) (Fin (2*p)) 𝕜} (hP : P = fun i j => if i = scalarShuffle 2 p j then 1 else 0) :
    (∃ B₁ B₂ B₃ : Matrix (Fin (2*p)) (Fin (2*p)) 𝕜, Sp (·.1 / p) B₁ ∧ Sp (·.1 / 2) B₂ ∧ Sp (·.1 / p) B₃ ∧
      B₁ ∈ unitary _ ∧ B₂ ∈ unitary _ ∧ B₃ ∈ unitary _ ∧ M = B₃ * Pᴴ * B₂ * P * B₁) ↔ M ∈ unitary _ :=
  (fam_iff hP).trans ⟨fun ⟨_, _, _, _, _, _, hw, hv, hu, h⟩ => (unit_sub _).1 (h ▸ mul_mem (mul_mem hu hv) hw), fun h => cs' ((unit_sub _).2 h)⟩
end GS
