module

public import RequestProject.Defs
@[expose] public section

open MeasureTheory Filter Topology Metric

noncomputable section

namespace PolyaNeumann

/-- The extension by zero of an `L²(Ω)` function is locally integrable on `ℂ`. -/
lemma locallyIntegrable_indicator_L2 {Ω : Set ℂ} (hΩ : MeasurableSet Ω) (u : L2 Ω) :
    LocallyIntegrable (Ω.indicator (fun z => u z)) volume :=
  ((memLp_indicator_iff_restrict hΩ).mpr (Lp.memLp u)).locallyIntegrable one_le_two

/-- The reflected, translated bump `t ↦ ρ(x - t)` as a complex test function. -/
def reflBump (φ : ContDiffBump (0 : ℂ)) (x : ℂ) : ℂ → ℂ :=
  fun t => ((φ.normed volume (x - t) : ℝ) : ℂ)

lemma reflBump_eq_zero (φ : ContDiffBump (0 : ℂ)) (x t : ℂ) (ht : t ∉ closedBall x φ.rOut) :
    reflBump φ x t = 0 := by
  have : x - t ∉ tsupport (φ.normed volume) := by
    rw [φ.tsupport_normed_eq]
    simpa [dist_comm, dist_eq_norm] using ht
  simp [reflBump, image_eq_zero_of_notMem_tsupport this]

lemma tsupport_reflBump_subset (φ : ContDiffBump (0 : ℂ)) (x : ℂ) :
    tsupport (reflBump φ x) ⊆ closedBall x φ.rOut := by
  refine closure_minimal (fun t ht => ?_) isClosed_closedBall
  by_contra h
  exact ht (reflBump_eq_zero φ x t h)

lemma testFunction_reflBump {Ω : Set ℂ} (φ : ContDiffBump (0 : ℂ)) (x : ℂ)
    (hx : closedBall x φ.rOut ⊆ Ω) : TestFunction Ω (reflBump φ x) := by
  refine ⟨?_, ?_, (tsupport_reflBump_subset φ x).trans hx⟩
  · exact Complex.ofRealCLM.contDiff.comp (φ.contDiff_normed.comp (contDiff_const.sub contDiff_id))
  · exact HasCompactSupport.intro (isCompact_closedBall x φ.rOut) (reflBump_eq_zero φ x)

end PolyaNeumann
end
