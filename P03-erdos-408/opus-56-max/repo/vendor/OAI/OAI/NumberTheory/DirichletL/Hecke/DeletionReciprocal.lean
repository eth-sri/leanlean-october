module

public import OAI.NumberTheory.DirichletL.Hecke.DeletionBounds

public section

namespace OAI

open scoped Classical

namespace SevenEighths.HeckeDeletionReciprocal

open HeckeFamily HeckeFiniteDeletion HeckeReciprocal HeckeDeletionBounds

theorem reciprocal_eq_of_mask (χ ψ)
    (hmask : ∀ I, idealCoeff χ I =
      if IsCoprime I χ.modulus then idealCoeff ψ I else 0)
    {s } (hs : 0 < s.re) :
    reciprocal χ s = reciprocal ψ s * (factors χ.modulus ψ s)⁻¹ := by
  by_cases hχ : χ.residue = 1
  · simp only [reciprocal, ite_eq_left hχ, ite_eq_left ((principal_iff_of_mask χ ψ hmask).mp hχ)]
    rw [regularizedL_eq_of_mask χ ψ hmask hs]
    ring
  · simp only [reciprocal, ite_eq_right hχ, ite_eq_right (fun h => hχ ((principal_iff_of_mask χ ψ hmask).mpr h))]
    rw [LFunction_eq_of_mask_nonprincipal χ ψ hmask hχ hs, mul_inv]

theorem exists_primitive_reciprocal_reduction (σ ε : ℝ) (hσ : 0 < σ) (hε : 0 < ε) :
    ∃ C, 0 < C ∧ ∀ χ,
      ∃ ψ, FiniteFourier.IsPrimitiveOnIdeals ψ.residue ∧
        ψ.modulus.absNorm ≤ χ.modulus.absNorm ∧
        (∀ I, idealCoeff χ I =
          if IsCoprime I χ.modulus then idealCoeff ψ I else 0) ∧
        ∀ s, σ ≤ s.re →
          ‖reciprocal χ s‖ ≤ C*((radical χ.modulus).absNorm : ℝ)^ε * ‖reciprocal ψ s‖ := by
  obtain ⟨C, hC, hb⟩ := factors_radical_subpower_bound σ ε hσ hε
  refine ⟨C, hC, ?_⟩
  intro χ
  obtain ⟨ψ, _, hp, hn, hm⟩ := exists_primitive_character χ
  refine ⟨ψ, hp, hn, hm, ?_⟩
  intro s hs
  rw [reciprocal_eq_of_mask χ ψ hm (hσ.trans_le hs), norm_mul]
  have hf := hb χ.modulus ψ s hs
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left (show ‖(factors χ.modulus ψ s)⁻¹‖ ≤ C* (radical χ.modulus).absNorm ^ε by linarith [norm_nonneg (factors χ.modulus ψ s)]) (norm_nonneg (reciprocal ψ s))
