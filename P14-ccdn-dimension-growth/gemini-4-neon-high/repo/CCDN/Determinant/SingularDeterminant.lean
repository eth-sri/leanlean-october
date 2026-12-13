/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Determinant.SingularReduction
import CCDN.Determinant.PlaneMultiplicitySmooth
import CCDN.ForMathlib.MvPolynomial

@[expose] public section
namespace CCDN
noncomputable section
open Finset Real MvPolynomial

theorem singular_reduction_minorGcd_card_bound {s N p : ℕ} [Fact p.Prime] (hs : 0 < s)
    (f : MvPolynomial (Fin 2) ℤ) (g : Fin N → MvPolynomial (Fin 2) ℤ)
    (z : Fin s → Fin 2 → ℤ) (hz : ∀ i, eval (z i) f = 0)
    (hf : Irreducible (map (Int.castRingHom (ZMod p)) f))
    (hchar : f.totalDegree < p) :
    let m : ℕ := Nat.card (PlaneResidue f p) + f.totalDegree ^ 2 * (f.totalDegree - 1)
    0 < m ∧ ∃ e : ℕ, (s : ℝ) ^ 2 / (2 * m) - s ≤ e ∧
      (p : ℤ) ^ e ∣ Int.Matrix.minorGcd (Matrix.of fun i k => eval (z i) (g k)) := by
  dsimp only
  obtain ⟨hM, e, _, he, hdiv⟩ := singular_reduction_minorGcd hs f g z hf.ne_zero hz
  have hbound := planeTotalMultiplicity_le_card_add_correction f hf (MvPolynomial.totalDegree_pos_of_irreducible hf) hchar
  rw [← Nat.card_eq_fintype_card] at hbound
  exact ⟨hM.trans_le hbound, e,
    (sub_le_sub_right (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hbound) (by norm_num))) _).trans he, hdiv⟩

end
end CCDN
