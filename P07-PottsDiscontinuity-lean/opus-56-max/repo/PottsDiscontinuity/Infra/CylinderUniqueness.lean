module

public import Mathlib
public import PottsDiscontinuity.Frozen.Defs.IsPottsInfiniteVolumeLimit
public import PottsDiscontinuity.Frozen.Defs.IsRCInfiniteVolumeLimit

/-! # Uniqueness of cylinder limits

A finite measure on a product of countable discrete spaces is determined by its values on cylinders. -/

@[expose] public section

open MeasureTheory Filter Topology

namespace PottsDiscontinuity

/-- The atoms `{σ | ∀ x ∈ A, σ x = ξ x}`. -/
def cylinders (ι S : Type*) : Set (Set (ι → S)) := {s | ∃ (A : Finset ι) (ξ : ι → S), s = {σ | ∀ x ∈ A, σ x = ξ x}}

theorem isPiSystem_cylinders (ι S : Type*) : IsPiSystem (cylinders ι S) := by
  classical
  rintro _ ⟨A, ξ, rfl⟩ _ ⟨B, η, rfl⟩ ⟨σ, h, h'⟩
  refine ⟨A ∪ B, σ, Set.ext fun τ => ?_⟩
  simp only [Finset.mem_union, or_imp, forall_and]
  exact and_congr (forall₂_congr fun x hx => by rw [h x hx]) (forall₂_congr fun x hx => by rw [h' x hx])

theorem generateFrom_cylinders (ι S : Type*) [MeasurableSpace S] [MeasurableSingletonClass S] [Countable S] :
    MeasurableSpace.pi = MeasurableSpace.generateFrom (cylinders ι S) := by
  refine le_antisymm (iSup_le fun i => ?_) (MeasurableSpace.generateFrom_le ?_)
  · let := MeasurableSpace.generateFrom (cylinders ι S)
    exact (measurable_to_countable' (f := fun σ : ι → S => σ i) fun t => MeasurableSpace.measurableSet_generateFrom
      (show _ ∈ cylinders ι S from ⟨{i}, fun _ => t, by ext; simp⟩)).comap_le
  · rintro _ ⟨A, ξ, rfl⟩
    simp only [Set.ofPred_forall]
    exact A.measurableSet_biInter fun x _ => measurable_pi_apply x (measurableSet_singleton _)

theorem ext_of_cylinders {ι S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S] [Countable S]
    (μ ν : Measure (ι → S)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (ξ₀ : ι → S)
    (h : ∀ (A : Finset ι) (ξ : ι → S), μ {σ | ∀ x ∈ A, σ x = ξ x} = ν {σ | ∀ x ∈ A, σ x = ξ x}) : μ = ν := by
  refine ext_of_generate_finite _ (generateFrom_cylinders ι S) (isPiSystem_cylinders ι S) ?_ (by simpa using h ∅ ξ₀)
  rintro _ ⟨A, ξ, rfl⟩
  exact h A ξ

theorem rc_limit_unique (p : Set.Icc (0:ℝ) 1) (q : Set.Ioi (0:ℝ)) (i : Fin 2)
    (μ ν : Measure (squareLattice.edgeSet → Bool))
    (hμ : IsRCInfiniteVolumeLimit p q i μ) (hν : IsRCInfiniteVolumeLimit p q i ν) : μ = ν := by
  have := hμ.1
  have := hν.1
  exact ext_of_cylinders μ ν (fun _ => true) fun A ξ => (measureReal_eq_measureReal_iff).1 (tendsto_nhds_unique (hμ.2 A ξ) (hν.2 A ξ))

end PottsDiscontinuity
