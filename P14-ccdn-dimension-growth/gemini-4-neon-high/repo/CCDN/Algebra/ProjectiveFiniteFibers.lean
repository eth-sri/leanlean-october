/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Algebra.ProjectiveSection
public import CCDN.Height.ProjectiveBox

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

theorem projective_linear_image_ne_zero_of_finite_zero_fiber
    {n r : ℕ} (I : Ideal (MvPolynomial (Fin (n + 1)) ℚ))
    (L : (Fin (n + 1) → ℚ) →ₗ[ℚ] (Fin r → ℚ)) (M : ℕ)
    (hfinite : ∀ s : Finset (Fin (n + 1) → ℚ), (∀ z ∈ s, z ∈ idealZeroLocus I) → (∀ z ∈ s, L z = 0) → s.card ≤ M)
    (x : ProjectivePoint n) (hx : x ∈ projectiveIdealZeroLocus I) : L x.rep ≠ 0 := by
  classical
  intro hzero
  let z : Fin (M + 1) → (Fin (n + 1) → ℚ) := fun j => (j.val + 1 : ℚ) • x.rep
  have hz (j : Fin (M + 1)) : z j ≠ 0 := smul_ne_zero (by positivity) x.rep_nonzero
  have hinj : Function.Injective z := fun _ _ hij => Fin.ext (by exact_mod_cast add_right_cancel (smul_left_injective ℚ x.rep_nonzero hij))
  have hh := hfinite (Finset.univ.image z)
    (fun _ hw => by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hw
      refine hx (z j) (hz j) ?_
      rw [← x.mk_rep, Projectivization.mk_eq_mk_iff']
      exact ⟨_, rfl⟩)
    (fun _ hw => by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hw; simp only [z, map_smul, hzero, smul_zero])
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hh; omega

theorem projective_linear_fiber_card_le
    {n m : ℕ} (I : Ideal (MvPolynomial (Fin (n + 1)) ℚ))
    (L : (Fin (n + 1) → ℚ) →ₗ[ℚ] (Fin (m + 1) → ℚ))
    (s : Finset (ProjectivePoint n)) (hs : ∀ x ∈ s, x ∈ projectiveIdealZeroLocus I)
    (hL : ∀ x ∈ s, L x.rep ≠ 0) (y : ProjectivePoint m)
    (he : ∀ (x) (hx : x ∈ s), Projectivization.mk ℚ (L x.rep) (hL x hx) = y) (M : ℕ)
    (hfinite : ∀ t : Finset (Fin (n + 1) → ℚ), (∀ z ∈ t, z ∈ idealZeroLocus I) → (∀ z ∈ t, L z = y.rep) → t.card ≤ M) :
    s.card ≤ M := by
  classical
  choose c hc using fun x : s => (Projectivization.mk_eq_mk_iff ℚ _ _ _ _).mp ((he x.val x.property).trans y.mk_rep.symm)
  let z : s → (Fin (n + 1) → ℚ) := fun x => (c x : ℚ)⁻¹ • x.val.rep
  have hz (x : s) : z x ≠ 0 := smul_ne_zero (inv_ne_zero (c x).ne_zero) x.val.rep_nonzero
  have hmk (x : s) : Projectivization.mk ℚ (z x) (hz x) = x.val := by
    rw [← x.val.mk_rep, Projectivization.mk_eq_mk_iff']; exact ⟨(c x : ℚ)⁻¹, rfl⟩
  have hinj : Function.Injective z := fun x x' heq => Subtype.ext (by
    rw [← hmk x, ← hmk x']; exact (Projectivization.mk_eq_mk_iff' ℚ _ _ _ _).mpr ⟨1, by simpa using heq.symm⟩)
  have hh := hfinite (Finset.univ.image z)
    (fun _ hw f hf => by obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hw; exact hs x.val x.property (z x) (hz x) (hmk x) f hf)
    (fun _ hw => by obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hw
                    dsimp only [z]; rw [map_smul, ← hc x]; change (c x : ℚ)⁻¹ • ((c x : ℚ) • y.rep) = y.rep
                    rw [smul_smul, inv_mul_cancel₀ (c x).ne_zero, one_smul])
  simpa only [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe] using hh

end
end CCDN
