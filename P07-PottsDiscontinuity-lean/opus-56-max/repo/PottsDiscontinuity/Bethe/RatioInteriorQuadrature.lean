module

public import PottsDiscontinuity.Bethe.AsymptoticOffsetControl
public import PottsDiscontinuity.Bethe.AsymptoticQuadrature

/-! # Interior-cell quadrature for varying root tests

Unlike Theorem 2.6's continuous fixed tests, the values attached to the
roots here may vary arbitrarily. The integral identity is exact; the last
root is omitted and will be estimated separately in applications.
-/

@[expose] public section

open Set MeasureTheory Finset
open scoped BigOperators

namespace PottsDiscontinuity.Bethe

/-- The piecewise constant interior quadrature test, zero off the interior
root cells. Its integral is the sum of the first `k` values divided by `N`. -/
noncomputable def ratioInteriorTest {k : ℕ} (N : ℕ) (p : Fin (k + 1) → ℝ)
    (_hp : p ∈ S_n (k + 1)) (v : Fin (k + 1) → ℝ) (x : ℝ) : ℝ :=
  ∑ j : Fin k, (Ico (p j.castSucc) (p j.succ)).indicator
    (fun _ => v j.castSucc / (N * (p j.succ - p j.castSucc))) x

theorem ratio_interiorTest_integrable {k N : ℕ} {p : Fin (k + 1) → ℝ}
    (hp : p ∈ S_n (k + 1)) (v : Fin (k + 1) → ℝ) :
    Integrable (ratioInteriorTest N p hp v) := by
  unfold ratioInteriorTest
  simp_all [integrable_finsetSum, integrable_indicator_iff]

theorem ratio_integral_interiorTest {k N : ℕ} (hN : 0 < N)
    {p : Fin (k + 1) → ℝ} (hp : p ∈ S_n (k + 1)) (v : Fin (k + 1) → ℝ) :
    (∫ x, ratioInteriorTest N p hp v x) = (∑ j : Fin k, v j.castSucc) / N := by
  unfold ratioInteriorTest
  rw [integral_finsetSum]
  · rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j hj
    rw [integral_indicator_const _ measurableSet_Ico, Real.volume_real_Ico, smul_eq_mul,
      max_eq_left (sub_pos.mpr (hp.2.1 (by simp))).le]
    have hgap := (sub_pos.mpr (hp.2.1 (show j.castSucc < j.succ by change j.val < j.val + 1; omega))).ne'
    grind
  simp_all [integrable_indicator_iff]

theorem ratio_interiorTest_on_cell {k N : ℕ} {p : Fin (k + 1) → ℝ}
    (hp : p ∈ S_n (k + 1)) (v : Fin (k + 1) → ℝ)
    (j : Fin k) {x : ℝ} (hx : p j.castSucc ≤ x ∧ x < p j.succ) :
    ratioInteriorTest N p hp v x = v j.castSucc / (N * (p j.succ - p j.castSucc)) := by
  unfold ratioInteriorTest
  rw [Finset.sum_eq_single j]
  · simp_all
  · intro l hl hlj
    apply indicator_of_notMem
    intro hcell
    rcases lt_or_gt_of_ne hlj with hlt | hgt
    · have he : p l.succ ≤ p j.castSucc := hp.2.1.monotone (by
        assumption)
      grind
    have he : p j.succ ≤ p l.castSucc := hp.2.1.monotone (by
      assumption)
    grind
  simp

theorem ratio_interiorTest_eq_density {k N : ℕ} {p : Fin (k + 1) → ℝ}
    (hp : p ∈ S_n (k + 1)) (hs : 2 * (k + 1) ≤ N) (v : Fin (k + 1) → ℝ)
    (j : Fin k) {x : ℝ} (hx : p j.castSucc ≤ x ∧ x < p j.succ) :
    ratioInteriorTest N p hp v x =
      v j.castSucc * rootStepDensity N (k + 1) p hp (by omega) hs x := by
  grind [ratio_interiorTest_on_cell, rootStepDensity_interior]

theorem ratio_interiorTest_outside {k N : ℕ} {p : Fin (k + 1) → ℝ}
    (hp : p ∈ S_n (k + 1)) (v : Fin (k + 1) → ℝ) {x : ℝ}
    (hx : x < p 0 ∨ p (Fin.last k) ≤ x) : ratioInteriorTest N p hp v x = 0 := by
  apply Finset.sum_eq_zero
  intro j hj
  apply indicator_of_notMem
  intro hcell
  rcases hx with hleft | hright
  · have he := hp.2.1.monotone (show 0 ≤ j.castSucc from Fin.zero_le _)
    grind
  have he := hp.2.1.monotone (show j.succ ≤ Fin.last k from Fin.le_last _)
  grind

theorem ratio_interiorTest_support {k N : ℕ} {p : Fin (k + 1) → ℝ}
    (hp : p ∈ S_n (k + 1)) (v : Fin (k + 1) → ℝ) {x : ℝ}
    (hx : x ∉ Icc (-Real.pi) Real.pi) : ratioInteriorTest N p hp v x = 0 := by
  apply ratio_interiorTest_outside hp v
  by_cases hlo : x < -Real.pi
  · exact Or.inl (hlo.trans (hp.1 0).1)
  have hhi : Real.pi < x := by
    grind
  exact Or.inr ((hp.1 _).2.le.trans hhi.le)

/-- A bounded root test times a bounded root density has a common compactly
supported majorant. This is the domination needed for moving-test limits. -/
theorem ratio_interiorTest_bound {k N : ℕ} {p : Fin (k + 1) → ℝ}
    (hp : p ∈ S_n (k + 1)) (hs : 2 * (k + 1) ≤ N)
    (v : Fin (k + 1) → ℝ) {B M : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hv : ∀ j, |v j| ≤ B)
    (hρ : ∀ x ∈ Icc (-Real.pi) Real.pi,
      rootStepDensity N (k + 1) p hp (by omega) hs x ≤ M) (x : ℝ) :
    |ratioInteriorTest N p hp v x| ≤ (Icc (-Real.pi) Real.pi).indicator (fun _ => B * M) x := by
  by_cases hx : x ∈ Icc (-Real.pi) Real.pi
  · rw [indicator_of_mem hx]
    by_cases hleft : x < p 0
    · grind [ratio_interiorTest_outside, mul_nonneg]
    by_cases hright : p (Fin.last k) ≤ x
    · grind [ratio_interiorTest_outside, mul_nonneg]
    obtain ⟨j, hj, hjx⟩ := exists_interior_root_cell (by positivity) p
      (by grind)
      (lt_of_not_ge hright)
    let i : Fin k := ⟨j.val, by omega⟩
    have hxcell : p i.castSucc ≤ x ∧ x < p i.succ := by
      assumption
    grind [ratio_interiorTest_eq_density, rootStepDensity_interior, mul_nonneg, Nat.cast_nonneg, mul_le_mul]
  simp_all [ratio_interiorTest_support]

end PottsDiscontinuity.Bethe
