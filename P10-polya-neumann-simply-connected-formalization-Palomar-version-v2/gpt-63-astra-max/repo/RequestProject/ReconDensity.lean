module

public import RequestProject.ReconBasic


@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ComplexConjugate Real NNReal ENNReal

noncomputable section

namespace PolyaNeumann

/-! ### Approximation of `H¹` functions defined on a neighbourhood of `Ω̄` -/

/-- The mollifier sequence with radii `1/(k+1)`. -/
def stdBump (k : ℕ) : ContDiffBump (0 : ℂ) :=
  ⟨1 / ((k : ℝ) + 1) / 2, 1 / ((k : ℝ) + 1), by positivity,
    by have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
       linarith⟩

lemma stdBump_rOut (k : ℕ) : (stdBump k).rOut = 1 / ((k : ℝ) + 1) := rfl

lemma tendsto_stdBump_rOut : Tendsto (fun k => (stdBump k).rOut) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

end PolyaNeumann
end
