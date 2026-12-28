module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

public section

namespace OAI.SevenEighths.InverseMoment

theorem fiber_energy_bound {ι κ } [DecidableEq κ]
    (s) (t) (p : ι → κ) (w : ι → ℝ)
    (D E : κ → ℝ) (hp : ∀ i ∈ s, p i ∈ t)
    (hE : ∀ j ∈ t, 0 ≤ E j)
    (hD : ∀ j ∈ t, ∑ i ∈ s with p i = j, w i ≤ D j) :
    ∑ i ∈ s, w i * E (p i) ≤ ∑ j ∈ t, D j * E j := by
  calc
    _ =
        _ :=
      (Finset.sum_fiberwise_of_maps_to hp _).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      grind
    _ ≤ _ :=
      Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (hD j hj) (hE j hj)

theorem finite_expansion_energy {κ ι } [DecidableEq ι]
    (rows) (terms) (active : κ → Finset ι)
    (w F : κ → ι → ℂ) (C)
    (hsub : ∀ k ∈ rows, active k ⊆ terms)
    (hw : ∀ k ∈ rows, ∀ i ∈ active k, ‖w k i‖ ≤ 1)
    (hcard : ∀ k ∈ rows, ((active k).card : ℝ) ≤ C) :
    ∑ k ∈ rows, ‖∑ i ∈ active k, w k i * F k i‖ ^ 2 ≤
      C * ∑ i ∈ terms, ∑ k ∈ rows, if i ∈ active k then ‖F k i‖ ^ 2 else 0 := by
  have hlocal (k : κ) (hk : k ∈ rows) :
      ‖∑ i ∈ active k, w k i * F k i‖ ^ 2 ≤
        C * ∑ i ∈ active k, ‖F k i‖ ^ 2 := (show ‖∑ i ∈ active k, w k i * F k i‖ ^ 2 ≤ (active k).card * ∑ i ∈ active k, ‖w k i * F k i‖ ^ 2 by
        calc
          _ ≤ _ :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
          _ ≤ _ := by
            simpa  using
              Finset.sum_mul_sq_le_sq_mul_sq (active k) (fun _ => 1)
                (fun i => ‖w k i * F k i‖)).trans (mul_le_mul (hcard k hk) (by
        apply Finset.sum_le_sum
        intro i hi
        apply pow_le_pow_left₀ (norm_nonneg _)
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hw k hk i hi))
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (le_trans (Nat.cast_nonneg _) (hcard k hk)))
  calc
    _ ≤ _ :=
      Finset.sum_le_sum hlocal
    _ = C * ∑ k ∈ rows, ∑ i ∈ active k, ‖F k i‖ ^ 2 := by rw [Finset.mul_sum]
    _ = C * ∑ k ∈ rows, ∑ i ∈ terms, if i ∈ active k then ‖F k i‖ ^ 2 else 0 := by
      congr 1
      apply Finset.sum_congr rfl
      intro k hk
      rw [← Finset.sum_filter]
      congr 1
      grind
    _ = _ := by rw [Finset.sum_comm]
