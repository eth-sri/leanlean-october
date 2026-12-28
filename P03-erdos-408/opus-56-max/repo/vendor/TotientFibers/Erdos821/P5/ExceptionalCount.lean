module

public import Erdos821.P5.Exceptional
public import Erdos821.P5.DiscreteMoments
public import Erdos821.P5.CoefficientSquare
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Data.Int.Star

public section

namespace Erdos821.P5Core

/-- A separated-point estimate loses at most three when sampling closed integer cells. -/
theorem three_class_sum_bound (E) (t : ℤ → ℝ) (v : ℝ → ℝ) (M)
    (hcell : ∀ k ∈ E, k ≤ t k ∧ t k ≤ k + 1)
    (hbound : ∀ J : Finset ℤ, J ⊆ E →
      (∀ k ∈ J, ∀ l ∈ J, k ≠ l → 1 ≤ |t k - t l|) →
      ∑ k ∈ J, v (t k) ≤ M) :
    ∑ k ∈ E, v (t k) ≤ 3 * M := by
  classical
  have hparts : ∑ i ∈ Finset.Ico (0 : ℤ) 3,
      ∑ k ∈ E.filter (fun k => k % 3 = i), v (t k) = ∑ k ∈ E, v (t k) := by
    apply Finset.sum_fiberwise_of_maps_to
    grind
  rw [← hparts]
  calc
    _ ≤ ∑ _i ∈ Finset.Ico (0 : ℤ) 3, M := by
      apply Finset.sum_le_sum
      intro i _
      apply hbound _ (Finset.filter_subset _ _)
      intro k hk l hl hkl
      obtain ⟨hkE, hkmod⟩ := Finset.mem_filter.mp hk
      obtain ⟨hlE, hlmod⟩ := Finset.mem_filter.mp hl
      have hgap : k + 3 ≤ l ∨ l + 3 ≤ k := by omega
      rcases hgap with hgap | hgap
      · have hgap' : (k : ℝ) + 3 ≤ l := by exact_mod_cast hgap
        grind
      · have hgap' : (l : ℝ) + 3 ≤ k := by exact_mod_cast hgap
        grind
    _ = _ := by norm_num
