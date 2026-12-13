module

public import RequestProject.WeakConstancy

@[expose] public section

open MeasureTheory Filter Topology Metric Set
open scoped Manifold

noncomputable section

namespace PolyaNeumann

/-- The extension by zero of an element of `L²(Ω)` to a function on `ℂ`. -/
def extZero (Ω : Set ℂ) (u : L2 Ω) : ℂ → ℂ := Ω.indicator (fun z => u z)

/-- Mollification `(ρ ⋆ U)(x) = ∫ ρ(z) U(x - z) dz`. -/
def mollify (ρ : ℂ → ℝ) (U : ℂ → ℂ) : ℂ → ℂ :=
  convolution ρ U (ContinuousLinearMap.lsmul ℝ ℝ) volume

lemma memLp_extZero {Ω : Set ℂ} (hΩ : MeasurableSet Ω) (u : L2 Ω) :
    MemLp (extZero Ω u) 2 volume :=
  (memLp_indicator_iff_restrict hΩ).mpr (Lp.memLp u)

lemma mollify_eq_flip (ρ : ℂ → ℝ) (U : ℂ → ℂ) (x : ℂ) :
    mollify ρ U x = ∫ t, ρ (x - t) • U t := by
  rw [mollify, convolution_def]
  simp only [ContinuousLinearMap.lsmul_apply]
  rw [← integral_sub_left_eq_self (fun t => ρ t • U (x - t)) (μ := volume) x]
  simp

end PolyaNeumann
end
