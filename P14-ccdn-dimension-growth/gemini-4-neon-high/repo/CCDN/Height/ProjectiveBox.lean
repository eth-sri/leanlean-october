/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Height.Box
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization

/-! Rational projective points with the multiplicative height used by CCDN. -/

@[expose] public section
namespace CCDN
noncomputable section

abbrev ProjectivePoint (n : ℕ) := Projectivization ℚ (Fin (n + 1) → ℚ)

lemma projective_rep_height {n : ℕ} (x : ProjectivePoint n) : Height.mulHeight x.rep = x.mulHeight := by
  rw [← Projectivization.mulHeight_mk x.rep_nonzero, x.mk_rep]

theorem projective_height_finite (n : ℕ) (B : ℝ) :
    {x : ProjectivePoint n | x.mulHeight ≤ B}.Finite := by
  classical
  have hs : {v : {v : Fin (n + 1) → ℚ // v ≠ 0} | ∀ j, Height.mulHeight₁ (v.1 j) ≤ B}.Finite :=
    (Set.Finite.pi' fun _ => Northcott.finite_le B).preimage Subtype.val_injective.injOn
  refine (hs.image (Projectivization.mk' ℚ)).subset fun x hx => ?_
  obtain ⟨i, hi⟩ := Function.ne_iff.mp x.rep_nonzero
  change x.rep i ≠ 0 at hi
  let v : Fin (n + 1) → ℚ := fun j => x.rep j / x.rep i
  have hv0 : v ≠ 0 := fun h => by have := congrFun h i; simp [v, hi] at this
  refine ⟨⟨v, hv0⟩, fun j => ?_, ?_⟩
  · have h := Height.mulHeight_comp_le (![j, i] : Fin 2 → Fin (n + 1)) x.rep
    have he : x.rep ∘ ![j, i] = ![x.rep j, x.rep i] := funext fun k => by fin_cases k <;> rfl
    rw [Height.mulHeight₁_div_eq_mulHeight]; rw [he, projective_rep_height] at h; exact h.trans hx
  · rw [Projectivization.mk'_eq_mk, ← x.mk_rep, Projectivization.mk_eq_mk_iff']
    exact ⟨(x.rep i)⁻¹, funext fun j => by simp [v, div_eq_mul_inv, mul_comm]⟩

def projectivePoints {n : ℕ} (X : Set (ProjectivePoint n)) (B : ℝ) : Finset (ProjectivePoint n) := by
  classical
  exact (projective_height_finite n B).toFinset.filter fun x => x ∈ X

def projectiveCount {n : ℕ} (X : Set (ProjectivePoint n)) (B : ℝ) : ℕ :=
  (projectivePoints X B).card

lemma mem_projectivePoints {n : ℕ} {X : Set (ProjectivePoint n)} {B : ℝ} {x : ProjectivePoint n} :
    x ∈ projectivePoints X B ↔ x.mulHeight ≤ B ∧ x ∈ X := by
  classical
  simp [projectivePoints]

theorem projectiveCount_mono {n : ℕ} {X Y : Set (ProjectivePoint n)} {B C : ℝ}
    (hXY : X ⊆ Y) (hBC : B ≤ C) : projectiveCount X B ≤ projectiveCount Y C :=
  Finset.card_le_card fun _ hx => by
    obtain ⟨hB, hX⟩ := mem_projectivePoints.mp hx
    exact mem_projectivePoints.mpr ⟨hB.trans hBC, hXY hX⟩

lemma rationalPoint_ne_zero {n : ℕ} {x : IntPoint n} (hx : x ≠ 0) : rationalPoint x ≠ 0 := fun h =>
  hx <| funext fun i => by exact_mod_cast (show (x i : ℚ) = 0 from congrFun h i)

theorem projective_height_primitive {n : ℕ} (x : IntPoint (n + 1)) (hx : x ≠ 0)
    (hprimitive : Finset.univ.gcd x = 1) :
    (Projectivization.mk ℚ (rationalPoint x) (rationalPoint_ne_zero hx)).mulHeight =
      ((⨆ i, |x i| : ℤ) : ℝ) := by
  rw [Projectivization.mulHeight_mk]; exact Rat.mulHeight_eq_max_abs_of_gcd_eq_one hprimitive

end
end CCDN
