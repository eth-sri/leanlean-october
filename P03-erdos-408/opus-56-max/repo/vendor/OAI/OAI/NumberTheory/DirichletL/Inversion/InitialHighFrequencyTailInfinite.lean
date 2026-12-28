module

public import OAI.NumberTheory.DirichletL.Inversion.InitialHighFrequencyTailKernel

public section

namespace OAI.SevenEighths.InverseInitialHighFrequencyTail

theorem norm_tsum_of_finite_bound {α } (f : α→ℂ) (hf : Summable f) (B)
    (hb : ∀F,‖∑h∈F,f h‖≤B) : ‖∑'h,f h‖≤B := by
  exact le_of_tendsto hf.hasSum.norm (Filter.Eventually.of_forall hb)
