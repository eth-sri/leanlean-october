module

public import proofs.HordijkSteelThreshold.Infinite

@[expose] public section

namespace HordijkSteelThreshold
open Classical MeasureTheory ProbabilityTheory unitInterval RAF.Polymer RAF.Concrete

noncomputable def fixedPoolParameter (p : I) (k : ℕ) : I := σ ((σ p) ^ k)

end HordijkSteelThreshold

namespace RAFEmergenceApprox.Generic
open Classical MeasureTheory ProbabilityTheory unitInterval HordijkSteelThreshold
variable {X R : Type*} [Fintype X] [Fintype R]

noncomputable def colLaw (X : Type*) [Fintype X] (p : I) : Measure (X → Prop) :=
  Measure.pi (fun _ : X => ambientCoordLaw p)

instance colLaw_probability (p : I) : IsProbabilityMeasure (colLaw X p) := by
  unfold colLaw; infer_instance

noncomputable def law (p : R → I) : Measure (R → X → Prop) :=
  Measure.pi (fun r => colLaw X (p r))

instance law_probability (p : R → I) : IsProbabilityMeasure (law (X := X) p) := by
  unfold law; infer_instance

theorem colLaw_pool_map (p : I) (C : Finset X) :
    (colLaw X p).map (fun v => ∃ x ∈ C, v x) = ambientCoordLaw (fixedPoolParameter p C.card) := by
  have : IsProbabilityMeasure ((colLaw X p).map (fun v => ∃ x ∈ C, v x)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_of_finite _).aemeasurable).2 inferInstance
  refine ambientCoordLaw_ext ?_
  rw [map_apply_fin, show (fun v : X → Prop => ∃ x ∈ C, v x) ⁻¹' {False} = (C : Set X).pi fun _ => {False} by ext; simp,
    colLaw, Measure.pi_pi_finset]
  simp [ambientCoordLaw, fixedPoolParameter, ← ENNReal.coe_pow]; exact NNReal.eq (by simp)

end RAFEmergenceApprox.Generic
