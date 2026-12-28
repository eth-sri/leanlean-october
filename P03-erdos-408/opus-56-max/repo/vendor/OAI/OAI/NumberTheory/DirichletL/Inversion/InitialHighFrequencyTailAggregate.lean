module

public import OAI.NumberTheory.DirichletL.Inversion.InitialHighFrequencyTailSource

public section

namespace OAI.SevenEighths.InverseInitialHighFrequencyTail

open InverseInitialPhysicalMeasure

theorem original_source_norm_fibers
    {ι ρ } [DecidableEq ι]
    (S) (R) (f : Point ι→ρ→ℂ) (b : ρ→ℝ)
    (hb : ∀k∈sourceKeys S,∀r∈R,
      ‖∑h∈sourceFrequencies S k,f (sourcePoint k h) r‖≤b r) :
    ‖∑x∈S,∑r∈R,f x r‖≤((sourceKeys S).card:ℝ)* ∑r∈R,b r := by
  rw [source_sum_fibers]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑k∈sourceKeys S,∑r∈R,b r := by
      apply Finset.sum_le_sum
      intro k hk
      rw [Finset.sum_comm]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun r hr=>hb k hk r hr))
    _ = _ := by simp
