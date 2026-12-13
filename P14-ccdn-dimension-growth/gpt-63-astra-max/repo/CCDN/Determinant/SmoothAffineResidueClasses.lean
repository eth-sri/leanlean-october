/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Height.Box
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.ZMod.Basic
import CCDN.Determinant.PlaneMultiplicity
import CCDN.Plane.FiniteFieldPolynomialZeros

/-! Smooth affine residue classes and their simultaneous cardinality
bound. The elementary d*p^(ambient-1) bound suffices when the number of
chosen primes is absorbed by a small power of the box size. -/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial Finset

/-- The nonsingular `𝔽_p`-points of the reduction modulo `p` of the affine hypersurface `f = 0`. -/
def SmoothAffineResidue {n : ℕ} (f : MvPolynomial (Fin n) ℤ) (p : ℕ) :=
  {a : Fin n → ZMod p //
    eval₂ (Int.castRingHom (ZMod p)) a f = 0 ∧
    ∃ j, eval a (pderiv j (map (Int.castRingHom (ZMod p)) f)) ≠ 0}

instance {n : ℕ} (f : MvPolynomial (Fin n) ℤ) (p : ℕ) [NeZero p] :
    Fintype (SmoothAffineResidue f p) := by
  unfold SmoothAffineResidue
  infer_instance

theorem smoothAffineResidue_card_le {n p : ℕ} [Fact p.Prime]
    (f : MvPolynomial (Fin (n + 1)) ℤ) :
    Fintype.card (SmoothAffineResidue f p) ≤ f.totalDegree * p ^ n := by
  let g := map (Int.castRingHom (ZMod p)) f
  by_cases hg : g = 0
  · have hempty : IsEmpty (SmoothAffineResidue f p) := by
      refine ⟨fun a => ?_⟩
      obtain ⟨j, hj⟩ := a.property.2
      grind
    simp
  · let φ : SmoothAffineResidue f p → {a : Fin (n + 1) → ZMod p // eval a g = 0} :=
      fun a => ⟨a.val, by simpa [g] using a.property.1⟩
    have hφ : Function.Injective φ := by
      intro a b h
      apply Subtype.ext
      grind
    have hcard := Fintype.card_le_of_injective φ hφ
    have hsz := finite_field_polynomial_zeros_mul_card g hg
    rw [Nat.card_eq_fintype_card, ZMod.card, Fintype.card_fin] at hsz
    have hdeg : g.totalDegree ≤ f.totalDegree := by
      change (map (Int.castRingHom (ZMod p)) f).totalDegree ≤ _
      rw [map_eq_eval₂Hom_C_comp]
      exact linear_eval₂_totalDegree_le _ X (fun j => le_of_eq (totalDegree_X j)) f
    have hbound := ((Nat.mul_le_mul_right p hcard).trans hsz).trans
      (Nat.mul_le_mul_right (p ^ (n + 1)) hdeg)
    rw [pow_succ, ← Nat.mul_assoc] at hbound
    exact le_of_mul_le_mul_right hbound (Fact.out : p.Prime).pos

end
end CCDN
