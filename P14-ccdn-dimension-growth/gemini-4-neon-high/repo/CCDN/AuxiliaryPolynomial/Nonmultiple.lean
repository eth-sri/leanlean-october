/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Height.ProjectiveZeroLocus

@[expose] public section

namespace CCDN

open MvPolynomial

structure IsBoxAuxiliary {n : ℕ} (f g : MvPolynomial (Fin n) ℤ) (B : ℝ) : Prop where
  ne_zero : g ≠ 0
  not_dvd : ¬ f ∣ g
  vanishes : ∀ x : IntPoint n, InBox x B → eval x f = 0 → eval x g = 0

structure IsPointAuxiliary {σ R ι : Type*} [CommRing R] (f g : MvPolynomial σ R) (M : ℕ)
    (z : ι → σ → R) : Prop where
  ne_zero : g ≠ 0
  isHomogeneous : g.IsHomogeneous M
  eval_eq_zero : ∀ i, eval (z i) g = 0
  not_dvd : ¬ f ∣ g

theorem isPointAuxiliary_iff {σ R ι : Type*} [CommRing R] {f g : MvPolynomial σ R} {M : ℕ}
    {z : ι → σ → R} : IsPointAuxiliary f g M z ↔
      g ≠ 0 ∧ g.IsHomogeneous M ∧ (∀ i, eval (z i) g = 0) ∧ ¬ f ∣ g :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩

theorem dvd_of_not_exists_isPointAuxiliary {σ R ι : Type*} [CommRing R]
    {f : MvPolynomial σ R} {M : ℕ} {z : ι → σ → R} (h : ¬ ∃ g, IsPointAuxiliary f g M z)
    (g : MvPolynomial σ R) (hg : g.IsHomogeneous M) (hz : ∀ i, eval (z i) g = 0) : f ∣ g := by
  by_cases hg0 : g = 0
  · simp [hg0]
  · by_contra hnd; exact h ⟨g, hg0, hg, hz, hnd⟩

structure IsProjectiveAuxiliary {n : ℕ} (f g : MvPolynomial (Fin (n + 1)) ℤ) (M : ℕ) (B : ℝ) :
    Prop where
  ne_zero : g ≠ 0
  isHomogeneous : g.IsHomogeneous M
  vanishes : ∀ x : ProjectivePoint n, x.mulHeight ≤ B →
    x ∈ projectiveZeroLocus (map (Int.castRingHom ℚ) f) →
    x ∈ projectiveZeroLocus (map (Int.castRingHom ℚ) g)
  not_dvd : ¬ f ∣ g

end CCDN
