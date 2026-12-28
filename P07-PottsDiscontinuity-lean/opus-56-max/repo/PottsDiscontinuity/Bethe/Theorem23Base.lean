module

public import PottsDiscontinuity.Bethe.Theorem23Inverse
public import PottsDiscontinuity.Bethe.Theorem23StrictGaps

/-! # The unique base fiber and its cyclic gap estimates -/

@[expose] public section

open Set
open scoped BigOperators

namespace PottsDiscontinuity.Bethe

noncomputable def discreteBaseCoordinates (N n : ℕ) : Fin (n / 2) → ℝ :=
  fun i => discreteBaseSolution N n (discreteHalfIndex n i)

theorem discreteCoordinateResidualInv_base_zero {N n : ℕ} (hN : 0 < N)
    (hs : 2 * n ≤ N) :
    discreteCoordinateResidualInv 0 N n (discreteBaseCoordinates N n) = 0 := by
  have hNc : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hlift : discreteSymLift n (discreteBaseCoordinates N n) = discreteBaseSolution N n :=
    discreteSymLift_coordinates _ (discreteBaseSolution_mem_S_n hN hs).2.2
  funext i
  have heq := (discreteBaseSolution_solves_at_infinity hN hs) (discreteHalfIndex n i)
  simp only [discreteCoordinateResidualInv, discreteBetheMapInv, thetaInv_zero, hlift]
  change discreteBaseSolution N n _ - _ = 0
  grind

/-- The base root is unique among all symmetric coordinate vectors, not merely
among the admissible configurations. -/
theorem discreteCoordinateResidualInv_base_unique {N n : ℕ} (hN : 0 < N)
    (hs : 2 * n ≤ N) :
    ∃! q : Fin (n / 2) → ℝ, discreteCoordinateResidualInv 0 N n q = 0 := by
  refine ⟨discreteBaseCoordinates N n, discreteCoordinateResidualInv_base_zero hN hs,
    fun q hq => ?_⟩
  have hnN : (n : ℝ) < N := by exact_mod_cast (by omega)
  have hb := discreteCoordinateResidualInv_base_zero hN hs
  dsimp only at hq
  rw [discreteCoordinateResidualInv_zero] at hq hb
  funext i
  have hqi := congrFun hq i
  grind

/-- Exact cyclic gaps of the explicit base solution. -/
theorem discreteBaseSolution_cyclic_gap {N k : ℕ} (_hN : 0 < N)
    (hs : 2 * (k + 1) ≤ N) (j : Fin (k + 2)) :
    rootPartitionPoint (k + 1) (discreteBaseSolution N (k + 1)) (by omega) j.succ -
      rootPartitionPoint (k + 1) (discreteBaseSolution N (k + 1)) (by omega) j.castSucc =
      2 * Real.pi * rootGapMultiplicity N (k + 1) hs j / (N - (k + 1 : ℕ)) := by
  have hden : (N - (k + 1) : ℕ) = (N : ℝ) - (k + 1 : ℕ) :=
    Nat.cast_sub (by omega)
  have hpos : 0 < (N : ℝ) - (k + 1) := by
    apply sub_pos.mpr
    exact_mod_cast (by omega)
  have hmass : (N + 1 - 2 * (k + 1) : ℕ) =
      N + 1 - 2 * ((k : ℝ) + 1) := by
    grind [Nat.cast_sub]
  by_cases hj0 : j.val = 0
  · have hj : j = 0 := Fin.ext hj0
    subst j
    have ha : rootPartitionPoint _ (discreteBaseSolution N _)
        (by omega) (0 : Fin (k + 2)).castSucc =
          discreteBaseSolution N _ (Fin.last k) - 2 * Real.pi := by
      rfl
    have hb : rootPartitionPoint _ (discreteBaseSolution N _)
        (by omega) (0 : Fin (k + 2)).succ = discreteBaseSolution N (k + 1) 0 := by
      rfl
    rw [ha, hb]
    simp  [rootGapMultiplicity, Fin.val_zero, true_or, ite_true,
      discreteBaseSolution, discreteBetheIndex, hden]
    grind
  · by_cases hjlast : j.val = k + 1
    · have hj : j = Fin.last _ := Fin.ext hjlast
      subst j
      have ha : rootPartitionPoint _ (discreteBaseSolution N _)
          (by omega) (Fin.last (k + 1)).castSucc = discreteBaseSolution N _ (Fin.last k) := by
        convert rootPartitionPoint_root (discreteBaseSolution N (k + 1)) (by omega)
          (Fin.last k) using 1
        congr 1
      have hb : rootPartitionPoint (k + 1) (discreteBaseSolution N (k + 1))
          (by omega) (Fin.last (k + 1)).succ = discreteBaseSolution N (k + 1) 0 + 2 * Real.pi := by
        convert rootPartitionPoint_end (discreteBaseSolution N (k + 1)) (by omega) using 1 <;> congr 1
      rw [ha, hb]
      simp  [rootGapMultiplicity, or_true, ite_true,
        discreteBaseSolution, discreteBetheIndex, Fin.val_zero, hden]
      grind
    grind [rootPartitionPoint, discreteBaseSolution, rootGapMultiplicity, discreteBetheIndex, Nat.cast_sub]

/-- The explicit base configuration is strictly inside the gap region used by
the bootstrap. -/
theorem discreteBaseCoordinates_strict_gaps {N k r : ℕ} (hN : 0 < N)
    (hs : 2 * (k + 1) ≤ N) (hcount : N = 2 * ((k + 1) + r))
    {c D : ℝ} (hc : c ≤ Real.pi) (hD : 8 * Real.pi * (2 * r + 1) < D)
    (j : Fin (k + 2)) :
    rootPartitionPoint (k + 1) (discreteSymLift (k + 1) (discreteBaseCoordinates N (k + 1)))
      (by omega) j.succ -
      rootPartitionPoint (k + 1) (discreteSymLift (k + 1) (discreteBaseCoordinates N (k + 1)))
      (by omega) j.castSucc ∈ Ioo (c / N) (D / N) := by
  have hlift : discreteSymLift _ (discreteBaseCoordinates N _) =
      discreteBaseSolution N _ := discreteSymLift_coordinates _ (discreteBaseSolution_mem_S_n hN hs).2.2
  rw [hlift, discreteBaseSolution_cyclic_gap hN hs]
  have hNc : (0 : ℝ) < N := by exact_mod_cast hN
  have hnN : (k + 1 : ℕ) < (N : ℝ) := by exact_mod_cast (by omega)
  have hden : 0 < (N : ℝ) - (k + 1 : ℕ) := by linarith
  have hhalf : N ≤ 2 * ((N : ℝ) - (k + 1 : ℕ)) := by
    have hh : 2 * ((k : ℝ) + 1) ≤ N := by exact_mod_cast hs
    push_cast
    linarith
  have hdenN : (N : ℝ) - (k + 1 : ℕ) ≤ N := by
    linarith
  constructor
  · have hlo : 2 * Real.pi / N ≤
        2 * Real.pi * rootGapMultiplicity N _ hs j / (N - (k + 1 : ℕ)) := by
      apply (div_le_div_iff₀ hNc hden).2
      have h₁ := mul_le_mul_of_nonneg_left hdenN (by positivity : 0 ≤ 2 * Real.pi)
      have h₂ := mul_le_mul_of_nonneg_left (one_le_rootGapMultiplicity hs j) (by positivity : 0 ≤ 2 * Real.pi * N)
      linarith
    exact (div_lt_div_of_pos_right (by grind [Real.pi_pos]) hNc).trans_le hlo
  have hu : 2 * Real.pi * rootGapMultiplicity N _ hs j /
      (N - (k + 1 : ℕ)) ≤ 4 * Real.pi * (2 * r + 1) / N := by
    apply (div_le_div_iff₀ hden hNc).2
    have h₁ := mul_le_mul_of_nonneg_left (rootGapMultiplicity_le_offset hs hcount j) (by positivity : 0 ≤ 2 * Real.pi * N)
    have h₂ := mul_le_mul_of_nonneg_left hhalf
      (by positivity : 0 ≤ 2 * Real.pi * (2 * r + 1))
    linarith
  exact hu.trans_lt (div_lt_div_of_pos_right (by
      have hpi : 0 < Real.pi * (2 * r + 1) := by positivity
      linarith) hNc)

end PottsDiscontinuity.Bethe
