module

public import PottsDiscontinuity.BetheAnsatz.WordCoefficients

/-!
# Swapping the two momenta at an ML edge

Only one edge coefficient changes: the two momenta occur nowhere else in rσ(w).
This algebraic identity does not require Bethe equations or division by coefficients.
-/

@[expose] public section

open Finset Complex Classical

namespace PottsDiscontinuity.BetheAnsatz

/-- The factor at one cyclic edge in the explicit word coefficient. -/
noncomputable def wordEdgeFactor {n : ℕ} (c : ℝ) (p : Fin (n + 1) → ℝ)
    (σ : Equiv.Perm (Fin (n + 1))) (w : Fin (n + 1) → Bool) (k : Fin (n + 1)) : ℂ :=
  if w k then
    (if w (finRotate _ k) then L c (z (p (σ (finRotate _ k)))) else 1)
  else (if w (finRotate _ k) then
    M c (z (p (σ k))) * L c (z (p (σ (finRotate _ k)))) - 1
    else M c (z (p (σ k))))

/-- Every edge other than the chosen ML edge ignores the two swapped momenta. -/
theorem wordEdgeFactor_swap_of_ne {n : ℕ} (c : ℝ) (p : Fin (n + 1) → ℝ)
    (σ : Equiv.Perm (Fin (n + 1))) (w : Fin (n + 1) → Bool)
    {a k : Fin (n + 1)} (ha : w a = false) (hb : w (finRotate (n + 1) a) = true)
    (hk : k ≠ a) :
    wordEdgeFactor c p (σ * Equiv.swap a (finRotate (n + 1) a)) w k =
      wordEdgeFactor c p σ w k := by
  have hnext  := fun he => hk ((finRotate _).injective he)
  grind [wordEdgeFactor, Equiv.Perm.mul_apply]

/-- Cross-multiplication form of the coefficient ratio at any cyclic ML edge. -/
theorem wordCoefficient_swap_cross {n : ℕ} (c : ℝ) (p : Fin (n + 1) → ℝ)
    (σ : Equiv.Perm (Fin (n + 1))) (w : Fin (n + 1) → Bool)
    {a : Fin (n + 1)} (ha : w a = false) (hb : w (finRotate (n + 1) a) = true) :
    wordCoefficient c p (σ * Equiv.swap a (finRotate (n + 1) a)) w *
        (M c (z (p (σ a))) * L c (z (p (σ (finRotate (n + 1) a)))) - 1) =
      wordCoefficient c p σ w *
        (M c (z (p (σ (finRotate (n + 1) a)))) * L c (z (p (σ a))) - 1) := by
  have hab : a ≠ finRotate _ a := by grind
  change (∏ k, wordEdgeFactor c p _ w k) * _ =
    (∏ k, wordEdgeFactor c p σ w k) * _
  rw [← univ.mul_prod_erase _ (mem_univ a),
    ← univ.mul_prod_erase _ (mem_univ a)]
  grind [wordEdgeFactor, Finset.prod_congr, wordEdgeFactor_swap_of_ne, Equiv.Perm.mul_apply]

/-- Swapping momenta is equivalent to swapping their two coordinates. -/
theorem planeWave_swap {n : ℕ} (p : Fin n → ℝ) (σ : Equiv.Perm (Fin n))
    (x : Fin n → ℤ) (a b : Fin n) :
    planeWave p (σ * Equiv.swap a b) x = planeWave p σ fun k => x (Equiv.swap a b k) := by
  unfold planeWave
  simpa  using
    Equiv.prod_comp (Equiv.swap a b) fun k =>
      Complex.exp (I * (p _) * (x (Equiv.swap a b k)))

/-- At an ordinary ML edge both selected coordinates are the same integer. -/
theorem wordPhase_adjacent_swap {N n : ℕ} (x : Fin (n + 1) → ℤ)
    (p : Fin (n + 1) → ℝ) (σ : Equiv.Perm (Fin (n + 1)))
    (w : Fin (n + 1) → Bool) (a : Fin n)
    (ha : w a.castSucc = false) (hb : w a.succ = true) :
    wordPhase (N := N) x p (σ * Equiv.swap a.castSucc a.succ) w =
      wordPhase (N := N) x p σ w := by
  change planeWave p _
    _ =
    planeWave p σ _
  grind [planeWave_swap, cyclicPredecessorPositions_succ]

end PottsDiscontinuity.BetheAnsatz
