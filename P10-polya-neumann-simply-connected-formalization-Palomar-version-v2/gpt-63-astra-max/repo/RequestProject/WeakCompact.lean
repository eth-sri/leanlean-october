module

public import RequestProject.WeakConstancy
public import RequestProject.Finite

/-!
# Weak compactness in `L²`
-/

@[expose] public section

open MeasureTheory Filter Topology

noncomputable section

namespace PolyaNeumann

/-- **Weak sequential compactness of balls in a separable Hilbert space.** -/
theorem exists_weak_subseq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] (x : ℕ → H) (R : ℝ)
    (hx : ∀ n, ‖x n‖ ≤ R) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ y : H, ∀ z : H,
      Tendsto (fun n => inner ℂ z (x (φ n))) atTop (𝓝 (inner ℂ z y)) := by
  set s : Set (WeakDual ℂ H) := WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 R
  have hs := WeakDual.isSeqCompact_closedBall ℂ H 0 R
  have hmem : ∀ n, StrongDual.toWeakDual (InnerProductSpace.toDual ℂ H (x n)) ∈ s := by
    intro n
    simp [s, hx n]
  obtain ⟨a, -, φ, hφ, ht⟩ := hs hmem
  refine ⟨φ, hφ, (InnerProductSpace.toDual ℂ H).symm (WeakDual.toStrongDual a), fun z => ?_⟩
  have h1 := ((WeakDual.eval_continuous z).tendsto a).comp ht
  have h2 := (Complex.continuous_conj.tendsto _).comp h1
  convert h2 using 1
  · ext n
    simp only [Function.comp_apply]
    show _ = (starRingEnd ℂ) ((InnerProductSpace.toDual ℂ H (x (φ n))) z)
    rw [InnerProductSpace.toDual_apply_apply, inner_conj_symm]
  · rw [← inner_conj_symm]
    simp [InnerProductSpace.toDual_symm_apply]

/-- `L²(Ω)` is separable. -/
instance separableSpace_L2 (Ω : Set ℂ) : TopologicalSpace.SeparableSpace (L2 Ω) := by
  haveI : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  haveI : SecondCountableTopology (L2 Ω) := Lp.SecondCountableTopology
  infer_instance

end PolyaNeumann
end
