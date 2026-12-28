module

public import PottsDiscontinuity.Bethe.Theorem23Comparison

/-! # Mesh bootstrap for compact continuation -/

@[expose] public section

open Set
open scoped BigOperators

namespace PottsDiscontinuity.Bethe

/-- The step-density error has a finite weighted supremum for every valid
configuration; boundedness is proved rather than imposed on solutions. -/
theorem rootStepDensity_error_bddAbove {Δ : ℝ} (hΔ : Δ < -1)
    {N n : ℕ} (p : Fin n → ℝ) (hp : p ∈ S_n n) (hn : 0 < n) (hs : 2 * n ≤ N) :
    BddAbove (range fun α : Icc (-Real.pi) Real.pi =>
      |Xi (lamOf Δ) α *
        (rootStepDensity N n p hp hn hs (kMap (lamOf Δ) α) - rho Δ (kMap (lamOf Δ) α))|) := by
  let c : Fin _ → ℝ := fun j => rootGapMultiplicity N n hs j /
    (N * (rootPartitionPoint n p hn j.succ - rootPartitionPoint n p hn j.castSucc))
  let B := ∑ j, |c j|
  have hstep (x : ℝ) : |rootStepDensity N n p hp hn hs x| ≤ B := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    grind [Finset.sum_le_sum]
  obtain ⟨X, hX, hupper⟩ := exists_uniform_Xi_upper_bound hΔ
  obtain ⟨M, hρ⟩ := rho_uniform_upper_bound hΔ
  refine ⟨X * (B + M), ?_⟩
  rintro _ ⟨α, rfl⟩
  grind [Xi_pos, lamOf_pos, rho_pos, mul_le_mul]

/-- For Bethe solutions a fixed mesh implies the `O(1/N)` density estimate.
The constant does not depend on any prior density error bound. -/
theorem exists_uniform_density_bound_of_Bethe_mesh (r : ℕ) {Δ₀ : ℝ}
    (hΔ₀ : Δ₀ < -1) (D : ℝ) (hD : 0 ≤ D) :
    ∃ K : ℝ, 0 < K ∧ ∀ (Δ : ℝ) (hΔ : Δ ≤ Δ₀), ∀ (N k : ℕ),
      N = 2 * ((k + 1) + r) → ∀ (p : Fin (k + 1) → ℝ) (hp : p ∈ S_n (k + 1))
      (hs : 2 * (k + 1) ≤ N), DiscreteBetheEquation Δ N (k + 1) p →
      (∀ j : Fin (k + 2), rootPartitionPoint (k + 1) p (by omega) j.succ -
        rootPartitionPoint (k + 1) p (by omega) j.castSucc ≤ D / N) →
      densityNorm Δ (lt_of_le_of_lt hΔ hΔ₀)
        (fun x => rootStepDensity N (k + 1) p hp (by omega) hs x - rho Δ x)
        (rootStepDensity_error_bddAbove (lt_of_le_of_lt hΔ hΔ₀) p hp (by omega) hs) ≤ K / N := by
  obtain ⟨m, hm, _, hctr⟩ := exists_uniform_counting_contraction hΔ₀
  obtain ⟨A, hA, hcmp⟩ := exists_uniform_step_counting_comparison hΔ₀
  obtain ⟨E, hE, hestimate⟩ := hctr r D hD
  let C := E + A * D
  refine ⟨C / m, by positivity, fun Δ hΔ N k hcount p hp hs hBE hmesh => ?_⟩
  let hb := rootStepDensity_error_bddAbove (hΔ.trans_lt hΔ₀) p hp (by omega) hs
  have hc := hcmp Δ hΔ N k p hp hs hBE D hD hb hmesh
  have ht := hestimate Δ hΔ N k p hp hs hcount hb hmesh
  have hmix : m * densityNorm Δ (hΔ.trans_lt hΔ₀)
      (fun x => rootStepDensity N _ p hp (by omega) hs x - rho Δ x) hb ≤ C / N := by
    grind
  have hh := (le_div_iff₀ hm).2 (by
    simpa  [mul_comm] using hmix)
  grind

end PottsDiscontinuity.Bethe
