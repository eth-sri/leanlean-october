module

public import Mathlib

/-! # Mixing from a generating `π`-system -/

@[expose] public section

open MeasureTheory Filter Topology Set

namespace PottsDiscontinuity

/-- Convergence of dominated measures to a multiple of `μ` can be checked on a `π`-system. -/
theorem tendsto_real_of_piSystem {Ω Γ : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {l : Filter Γ}
    {ν : Γ → Measure Ω} (hν : ∀ a, ν a ≤ μ) {c : ℝ} {C : Set (Set Ω)} (hgen : m = MeasurableSpace.generateFrom C)
    (hC : IsPiSystem C) (huniv : Tendsto (fun a => (ν a).real univ) l (𝓝 (c * μ.real univ)))
    (h : ∀ B ∈ C, Tendsto (fun a => (ν a).real B) l (𝓝 (c * μ.real B))) {B : Set Ω} (hB : MeasurableSet B) :
    Tendsto (fun a => (ν a).real B) l (𝓝 (c * μ.real B)) := by
  have hfin a : IsFiniteMeasure (ν a) := ⟨(hν a univ).trans_lt (measure_lt_top μ _)⟩
  induction B, hB using MeasurableSpace.induction_on_inter hgen hC with
  | empty => simp [tendsto_const_nhds]
  | basic B hB => exact h B hB
  | compl B hB ih =>
    simp only [measureReal_compl hB, mul_sub]
    exact huniv.sub ih
  | iUnion f hd hm ih =>
    have e (ρ : Measure Ω) [IsFiniteMeasure ρ] : ρ.real (⋃ i, f i) = ∑' i, ρ.real (f i) := by
      rw [measureReal_def, measure_iUnion hd hm, ENNReal.tsum_toReal_eq fun i => measure_ne_top _ _]; rfl
    simp only [e, ← tsum_mul_left]
    refine tendsto_tsum_of_dominated_convergence (bound := fun i => μ.real (f i)) ?_ ih (.of_forall fun a i => ?_)
    · exact ENNReal.summable_toReal (measure_iUnion hd hm ▸ measure_ne_top μ _)
    · rw [Real.norm_of_nonneg measureReal_nonneg]
      exact ENNReal.toReal_mono (measure_ne_top μ _) (hν a _)

/-- Asymptotic independence of all events along `l`. -/
def Mixing {Ω Γ : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (T : Γ → Ω → Ω) (l : Filter Γ) : Prop :=
  ∀ ⦃A B⦄, MeasurableSet A → MeasurableSet B → Tendsto (fun a => μ.real (A ∩ T a ⁻¹' B)) l (𝓝 (μ.real A * μ.real B))

theorem Mixing.zero_one {Ω Γ : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Γ → Ω → Ω} {l : Filter Γ}
    [l.NeBot] (h : Mixing μ T l) {s : Set Ω} (hs : MeasurableSet s) (hT : ∀ a, T a ⁻¹' s = s) : μ s = 0 ∨ μ sᶜ = 0 := by
  have h : μ.real s = _ := tendsto_nhds_unique (by simp [hT]) (h hs hs)
  rw [prob_compl_eq_zero_iff hs, ← measureReal_eq_zero_iff, ← ENNReal.toReal_eq_one_iff]
  exact (mul_left_eq_self₀.1 h.symm).symm

theorem Mixing.of_piSystem {Ω Γ : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {l : Filter Γ}
    {T : Γ → Ω → Ω} (hT : ∀ a, MeasurePreserving (T a) μ μ) {C : Set (Set Ω)} (hgen : m = MeasurableSpace.generateFrom C)
    (hC : IsPiSystem C) (h : ∀ A ∈ C, ∀ B ∈ C, Tendsto (fun a => μ.real (A ∩ T a ⁻¹' B)) l (𝓝 (μ.real A * μ.real B))) :
    Mixing μ T l := by
  have hCm B (hB : B ∈ C) : MeasurableSet B := hgen ▸ MeasurableSpace.measurableSet_generateFrom hB
  have h₁ A (hA : A ∈ C) B (hB : MeasurableSet B) : Tendsto (fun a => μ.real (A ∩ T a ⁻¹' B)) l (𝓝 (μ.real A * μ.real B)) := by
    have e a {B} (hB : MeasurableSet B) : ((μ.restrict A).map (T a)).real B = μ.real (A ∩ T a ⁻¹' B) := by
      rw [map_measureReal_apply (hT a).measurable hB, measureReal_restrict_apply ((hT a).measurable hB), inter_comm]
    simp only [← e _ hB]
    refine tendsto_real_of_piSystem (fun a => ?_) hgen hC ?_ (fun B hB => ?_) hB
    · exact (Measure.map_mono Measure.restrict_le_self (hT a).measurable).trans_eq (hT a).map_eq
    · simp [e _ MeasurableSet.univ, tendsto_const_nhds]
    · simpa only [e _ (hCm B hB)] using h A hA B hB
  intro A B hA hB
  have e a A : (μ.restrict (T a ⁻¹' B)).real A = μ.real (A ∩ T a ⁻¹' B) := by
    rw [measureReal_def, Measure.restrict_apply' ((hT a).measurable hB)]; rfl
  simp only [← e, mul_comm (μ.real A)]
  refine tendsto_real_of_piSystem (fun a => Measure.restrict_le_self) hgen hC ?_ (fun A hA => ?_) hA
  · simp [e, measureReal_def, (hT _).measure_preimage hB.nullMeasurableSet, tendsto_const_nhds]
  · simpa only [e, mul_comm] using h₁ A hA B hB

end PottsDiscontinuity
