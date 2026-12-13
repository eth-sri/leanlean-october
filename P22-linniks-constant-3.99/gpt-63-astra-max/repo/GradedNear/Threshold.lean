module

public import Mathlib

/-!
# The threshold form (paper Proposition 8.8)

If `(Σ a_j v_j)_+² ≤ Σ D_j a_j² + d (Σ a_j)²` for all `a ≥ 0`, with every `D_j > 0` and `d > 0`,
then some `τ ∈ [0, √d]` satisfies `Σ_j (v_j - τ)_+² / D_j ≤ 1 - τ² / d`.

The threshold is a zero of the continuous scalar function `t ↦ d Σ_j (v_j - t)_+ / D_j - t` on
`[0, b]`, found by the intermediate value theorem; the test vector
`a_j = (v_j - t)_+ / D_j` then turns the quadratic hypothesis into the threshold bound.
-/

public section

namespace GradedNear

open Finset

-- Compare nonnegative parts without a case split on the right hand side.
scoped notation:50 x:51 " ≤₊ " y:51 => x ≤ y ∨ x ≤ 0

scoped notation:max "Hinge " v:arg D:arg τ:arg => max 0 (v - τ) ^ 2 / D

-- `Threshold j : v, D, d` binds the entry index in the feature and diagonal.
scoped notation "Threshold " j:arg " : " v ", " D ", " d =>
  ∃ τ, 0 ≤ τ ∧ τ ≤ Real.sqrt d ∧ ∑ j, Hinge v D τ ≤ 1 - τ ^ 2 / d

theorem threshold_of_quadratic {ι : Type*} [Fintype ι] (v D : ι → ℝ) (d : ℝ)
    (hD : ∀ j, 0 < D j) (hd : 0 < d)
    (hq : ∀ a : ι → ℝ, (∀ j, 0 ≤ a j) →
      (max 0 (∑ j, a j * v j)) ^ 2 ≤ ∑ j, D j * a j ^ 2 + d * (∑ j, a j) ^ 2) :
    Threshold j : v j, D j, d := by
  let a t j := max 0 (v j - t) / D j
  let f t := d * ∑ j, a t j
  have ha t j : 0 ≤ a t j := by positivity [hD j]
  have hf t : 0 ≤ f t := mul_nonneg hd.le (sum_nonneg fun j _ => ha t j)
  have hb : f (f 0) ≤ f 0 := by unfold f a; gcongr <;> [grind; exact hf 0]
  obtain ⟨t, ht⟩ := intermediate_value_univ₂ (f := f) (by fun_prop) continuous_id hb (hf 0)
  simp only [f, id_eq] at ht
  have he j : a t j * v j = D j * a t j ^ 2 + t * a t j := by
    unfold a
    rw [max_def]; split <;> field
  have hdj j : D j * a t j ^ 2 = Hinge (v j) (D j) t := by unfold a; field_simp
  specialize hq _ (ha t)
  simp_rw [he, hdj, sum_add_distrib, ← mul_sum] at hq
  rw [sq (∑ j, a t j), ← mul_assoc, ht, eq_div_of_mul_eq hd.ne' ((mul_comm ..).trans ht), ← mul_div_assoc, ← sq] at hq
  have hp : 0 ≤ ∑ j, Hinge (v j) (D j) t := sum_nonneg fun j _ => by positivity [hD j]
  rw [max_eq_right (by positivity)] at hq
  refine ⟨t, ht ▸ hf t, Real.le_sqrt_of_sq_le ((div_le_one hd).mp ?_), ?_⟩ <;> nlinarith

/-- A threshold term `(v - τ)_+² / D` at `τ ≥ 0` increases with `v` and decreases with `D > 0`,
and it vanishes for `v ≤ 0`. -/
lemma term_le {v v' D D' τ : ℝ} (hv : v ≤₊ v') (hτ : 0 ≤ τ) (hD' : 0 < D')
    (hDD : D' ≤ D) : Hinge v D τ ≤ Hinge v' D' τ := by
  gcongr ?_ ^ 2 / ?_
  grind

end GradedNear
