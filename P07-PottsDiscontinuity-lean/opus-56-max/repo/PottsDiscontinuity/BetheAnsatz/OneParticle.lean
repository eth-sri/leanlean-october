module

public import PottsDiscontinuity.BetheAnsatz.Scattering
public import PottsDiscontinuity.SixVertex.TransferMatrix

/-!
# The coordinate Bethe Ansatz in the zero- and one-particle sectors

These are complete special cases of Theorem 3.1, with the actual transfer matrix and the
coordinate wave of `Defs`. The one-particle block has diagonal `2` and off-diagonal `c²`.
The regular case is a finite geometric sum; the zero-root case is the constant vector.
Neither case needs the restriction `n ≤ N / 2` or `c > 2`.

The final counterexample records a source correction: the companion paper's wraparound
transposition identity (9) requires `n ≥ 2`. For `n = 1` the transposition is the identity,
so the amplitude ratio is `1`, whereas the displayed right-hand side is `-1`.
-/

@[expose] public section

open Finset Complex Matrix

namespace PottsDiscontinuity.BetheAnsatz

open SixVertex Bethe

variable {N : ℕ}

/-- Block preservation after extending the real transfer matrix to complex scalars. -/
theorem complex_transfer_mulVec_supported (c : ℝ) (n : ℕ)
    (v : Finset (Fin N) → ℂ) (hv : ∀ s, s.card ≠ n → v s = 0)
    (x : Finset (Fin N)) (hx : x.card ≠ n) :
    ((transferMatrix N c).map (algebraMap ℝ ℂ) *ᵥ v) x = 0 := by
  grind [Matrix.mulVec, dotProduct, Finset.sum_eq_zero, Matrix.map_apply, transferMatrix_apply_eq_zero_of_card_ne]

@[simp] theorem coordinateWave_zero (Δ : ℝ) (p : Fin 0 → ℝ) (x : Fin 0 → ℤ) :
    coordinateWave Δ p x = 1 := by
  rw [coordinateWave, Fintype.sum_subsingleton _ (Equiv.refl _)]
  simp [amplitude, planeWave]

@[simp] theorem betheVector_zero (Δ : ℝ) (p : Fin 0 → ℝ) (x : Finset (Fin N)) :
    betheVector Δ p x = if x = ∅ then 1 else 0 := by
  classical
  simp [betheVector, extendByZero, blockWave]

@[simp] theorem eigenvalueRegular_zero (c : ℝ) (p : Fin 0 → ℝ) :
    eigenvalueRegular c p = 2 := by norm_num [eigenvalueRegular]

/-- Theorem 3.1 for the empty set of momenta, including extension by zero to every block. -/
theorem betheAnsatz_zero (N : ℕ) (c : ℝ) (p : Fin 0 → ℝ) :
    (transferMatrix N c).map (algebraMap ℝ ℂ) *ᵥ betheVector (anisotropy c) p =
      eigenvalueRegular c p • betheVector (N := N) (anisotropy c) p := by
  classical
  funext x
  by_cases hx : x = ∅
  · simp_all [Matrix.mulVec, dotProduct]
  have hcard : x.card ≠ (∅ : Finset (Fin N)).card := by
    grind
  have he := transferMatrix_apply_eq_zero_of_card_ne (c := c) hcard
  simp_all [Matrix.mulVec, dotProduct]

end PottsDiscontinuity.BetheAnsatz
