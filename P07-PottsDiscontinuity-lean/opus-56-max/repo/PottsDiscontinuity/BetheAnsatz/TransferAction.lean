module

public import PottsDiscontinuity.SixVertex.RowTransfer

/-!
# Splitting the transfer action into the two interlacing orientations

Companion paper, equation `eq:V_on_phi`. The diagonal is counted once in each orientation.
This finite identity precedes the cyclic gap reindexing and uses the actual entries of (1.5).
-/

@[expose] public section

open Finset Complex Matrix Classical

namespace PottsDiscontinuity.BetheAnsatz

open SixVertex

/-- The two weak interlacing orientations coincide only on the diagonal. -/
theorem interlacedLE_antisymm {N : ℕ} {x y : Finset (Fin N)}
    (hxy : InterlacedLE x y) (hyx : InterlacedLE y x) : x = y := by
  cases N with
  | zero => exact Subsingleton.elim _ _
  | succ m =>
    apply (eq_iff_Dd_zero x y).mpr
    grind [interlacedLE_iff, Dd]

/-- The entry (1.5) is the sum of its two oriented interlacing contributions. -/
theorem transferMatrix_eq_two_orientations {N : ℕ} (c : ℝ) (x y : Finset (Fin N)) :
    transferMatrix N c x y =
      (if InterlacedLE y x then c ^ (univ.filter fun i => Psi x i ≠ Psi y i).card else 0) +
      (if InterlacedLE x y then c ^ (univ.filter fun i => Psi x i ≠ Psi y i).card else 0) := by
  classical
  by_cases he : x = y
  · subst y
    have hi : InterlacedLE x x := by grind [interlacedLE_iff]
    norm_num [transferMatrix_apply_self, hi]
  grind [interlacedLE_antisymm, transferMatrix_apply, Interlaced]

end PottsDiscontinuity.BetheAnsatz
