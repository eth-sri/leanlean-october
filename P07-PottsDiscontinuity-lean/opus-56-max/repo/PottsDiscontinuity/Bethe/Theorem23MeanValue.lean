module

public import PottsDiscontinuity.Bethe.AsymptoticPartition
public import PottsDiscontinuity.Bethe.Theorem23Counting

/-! # Exact counting increments and cell mean values for Bethe solutions -/

@[expose] public section

open Set
open scoped BigOperators

namespace PottsDiscontinuity.Bethe

theorem betheCountingFunction_cell_increment {Δ : ℝ} {N k : ℕ} (hN : 0 < N)
    (p : Fin (k + 1) → ℝ) (hs : 2 * (k + 1) ≤ N)
    (hBE : DiscreteBetheEquation Δ N (k + 1) p) (j : Fin (k + 2)) :
    betheCountingFunction Δ N (k + 1) p (rootPartitionPoint (k + 1) p (by omega) j.succ) -
      betheCountingFunction Δ N (k + 1) p (rootPartitionPoint (k + 1) p (by omega) j.castSucc) =
        rootGapMultiplicity N (k + 1) hs j / N := by
  let f := betheCountingFunction Δ N _ p
  have hroot (i : Fin _) : f _ = discreteBetheIndex _ i / N :=
    betheCountingFunction_root_value hN p hBE i
  have hcast : (N + 1 - 2 * (k + 1) : ℕ) = N + 1 - 2 * ((k : ℝ) + 1) := by
    grind [Nat.cast_sub]
  by_cases hj0 : j.val = 0
  · have hj : j = 0 := Fin.ext hj0
    subst j
    have ha : rootPartitionPoint _ p (by omega) (0 : Fin _).castSucc =
        p (Fin.last k) - 2 * Real.pi := by
      rfl
    have hb : rootPartitionPoint _ p (by omega) (0 : Fin _).succ = p 0 := by
      rfl
    have hperiod := betheCountingFunction_period (Δ := Δ) hN p (p (Fin.last k) - 2 * Real.pi)
    rw [show p _ - 2 * Real.pi + 2 * Real.pi = p _ by ring] at hperiod
    have hminus : f (p (Fin.last k) - 2 * Real.pi) =
        f (p (Fin.last k)) - (N - (k + 1 : ℕ)) / N := by linarith
    change f _ - f _ = _
    rw [ha, hb, hminus, hroot, hroot]
    simp  [rootGapMultiplicity, hcast,
      discreteBetheIndex, Nat.cast_add, Nat.cast_one]
    ring
  · by_cases hjlast : j.val = k + 1
    · grind [rootPartitionPoint, betheCountingFunction_period, rootGapMultiplicity, discreteBetheIndex]
    grind [rootPartitionPoint, rootGapMultiplicity, discreteBetheIndex, Nat.cast_sub]

theorem exists_betheCountingDerivative_cell_mean {Δ : ℝ} (hΔ : Δ < -1)
    {N k : ℕ} (hN : 0 < N) (p : Fin (k + 1) → ℝ) (hp : p ∈ S_n (k + 1))
    (hs : 2 * (k + 1) ≤ N) (hBE : DiscreteBetheEquation Δ N (k + 1) p)
    (j : Fin (k + 2)) :
    ∃ ξ ∈ Ioo (rootPartitionPoint (k + 1) p (by omega) j.castSucc)
        (rootPartitionPoint (k + 1) p (by omega) j.succ),
      betheCountingDerivative Δ N (k + 1) p ξ = rootGapMultiplicity N (k + 1) hs j /
        (N * (rootPartitionPoint (k + 1) p (by omega) j.succ -
          rootPartitionPoint (k + 1) p (by omega) j.castSucc)) := by
  obtain ⟨ξ, hξ, hmean⟩ := exists_hasDerivAt_eq_slope
    _ (betheCountingDerivative Δ N _ p)
    (sub_pos.mp (rootPartition_gap_pos hp (by omega) j)) (continuous_iff_continuousAt.2 fun x => (hasDerivAt_betheCountingFunction hΔ N _ p x).continuousAt).continuousOn
    (by grind [hasDerivAt_betheCountingFunction])
  grind [betheCountingFunction_cell_increment]

end PottsDiscontinuity.Bethe
