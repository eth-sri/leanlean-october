module

public import PottsDiscontinuity.Frozen.Defs

@[expose] public section

namespace PottsDiscontinuity

open MeasureTheory Filter Topology
open scoped Classical

/-!
# The parameter `λ = arcosh(√q / 2)`

For `q > 4`, `λ = arcosh(√q/2)` is the unique `λ > 0` with `cosh λ = √q / 2`.
-/

theorem arcosh_pos_of_gt4 (q : ℝ) (hq : 4 < q) :
    0 < Real.arcosh (Real.sqrt q / 2) ∧ Real.cosh (Real.arcosh (Real.sqrt q / 2)) = Real.sqrt q / 2 := by
  have h2 : 2 < Real.sqrt q := by
    rw [show 2 = Real.sqrt 4 by
      norm_num]
    simpa
  exact ⟨Real.arcosh_pos (by linarith), Real.cosh_arcosh (by linarith)⟩

/-!
# Uniqueness of cylinder limits

A finite measure on a product of countable discrete spaces is determined by its values on the
cylinder atoms `{σ | ∀ x ∈ A, σ x = ξ x}`. Consequently the infinite-volume measures characterized
by `IsPottsInfiniteVolumeLimit` and `IsRCInfiniteVolumeLimit` are unique (author ruling R3).

Provenance: proofs first written by an independent statement reviewer in a transient check file
(2026-10-18) and moved here unchanged apart from layout.
-/

theorem ext_of_cylinders {ι S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S] [Countable S]
    (μ ν : Measure (ι → S)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (ξ₀ : ι → S)
    (h : ∀ (A : Finset ι) (ξ : ι → S),
      μ {σ | ∀ x ∈ A, σ x = ξ x} = ν {σ | ∀ x ∈ A, σ x = ξ x}) : μ = ν := by
  let C : Set (Set (ι → S)) := {s | ∃ (A : Finset ι) (ξ : ι → S), s = {σ | ∀ x ∈ A, σ x = ξ x}}
  have hmeas : ∀ (A : Finset ι) (ξ : ι → S), MeasurableSet {σ : ι → S | ∀ x ∈ A, σ x = ξ x} := by
    intro A ξ
    have : {σ : ι → S | ∀ x ∈ A, σ x = ξ x} = ⋂ x ∈ A, {σ | σ x = ξ x} := by
      ext σ; simp
    rw [this]
    refine MeasurableSet.biInter A.countable_toSet fun x _ => ?_
    have hx : MeasurableSet ((fun f : ι → S => f x) ⁻¹' {ξ x}) :=
      (measurable_pi_apply x) (measurableSet_singleton (ξ x))
    exact hx
  have hgen : (inferInstance : MeasurableSpace (ι → S)) = MeasurableSpace.generateFrom C := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
    · refine iSup_le fun i => ?_
      refine MeasurableSpace.comap_le_iff_le_map.2 ?_
      intro T hT
      have : (fun σ : ι → S => σ i) ⁻¹' T = ⋃ t : T, {σ : ι → S | σ i = t} := by
        ext σ; simp
      show MeasurableSet[MeasurableSpace.generateFrom C] ((fun σ : ι → S => σ i) ⁻¹' T)
      rw [this]
      refine MeasurableSet.iUnion fun t => ?_
      apply MeasurableSpace.measurableSet_generateFrom
      refine ⟨{i}, fun _ => t, ?_⟩
      simp
    · rintro s ⟨A, ξ, rfl⟩
      exact hmeas ..
  have hpi : IsPiSystem C := by
    rintro s ⟨A₁, ξ₁, rfl⟩ t ⟨A₂, ξ₂, rfl⟩ ⟨σ₀, h₁, h₂⟩
    refine ⟨A₁ ∪ A₂, fun x => if x ∈ A₁ then ξ₁ x else ξ₂ x, ?_⟩
    ext σ
    simp [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_union]
    grind
  refine MeasureTheory.ext_of_generate_finite C hgen hpi ?_ ?_
  · rintro s ⟨A, ξ, rfl⟩
    exact h ..
  · simpa using h ∅ ξ₀

theorem rc_limit_unique (p : Set.Icc 0 1) (q : Set.Ioi 0) (i : Fin 2)
    (μ ν : Measure (squareLattice.edgeSet → Bool))
    (hμ : IsRCInfiniteVolumeLimit p q i μ) (hν : IsRCInfiniteVolumeLimit p q i ν) : μ = ν := by
  obtain ⟨hμp, hμl⟩ := hμ
  obtain ⟨hνp, hνl⟩ := hν
  have := hμp
  have := hνp
  refine ext_of_cylinders μ ν (fun _ => true) ?_
  intro A ξ
  have := tendsto_nhds_unique (hμl A ξ) (hνl A ξ)
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 this

end PottsDiscontinuity
