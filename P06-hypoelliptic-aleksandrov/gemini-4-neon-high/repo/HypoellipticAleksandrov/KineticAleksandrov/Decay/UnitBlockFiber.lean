module

public import HypoellipticAleksandrov.KineticAleksandrov.MovingKernel
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.Comap
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Real

@[expose] public section
namespace HypoellipticAleksandrov.KineticAleksandrov.Decay
open PDE
open MeasureTheory Set

section
open scoped ENNReal
variable {d : ℕ} {Ω : Set (Vec d)} {γ : ℝ → Vec d}

section
variable (K : MovingFiberKernel Ω γ) {s T : ℝ} (hsT : s ≤ T)

/-- The kernel from fiber states at time `s` to ambient states: run the master kernel from
`s` to `T`. -/
noncomputable def continuationKernel :
    ProbabilityTheory.Kernel (EvolutionState Ω γ s) (EvolutionAmbientState d) :=
  ProbabilityTheory.Kernel.comap K.master (evolutionQueryOfState Ω γ s T hsT)
    (measurable_evolutionQueryOfState Ω γ s T hsT)

/-- The continued measure of `R`: the integral of the continuation kernel against `R`. -/
noncomputable def continuedMeasure
    (R : Measure (EvolutionState Ω γ s)) : Measure (EvolutionAmbientState d) :=
  R.bind (continuationKernel K hsT)

/-- Set-integral formula for the continued measure on measurable sets. -/
theorem continuedMeasure_apply
    (R : Measure (EvolutionState Ω γ s)) {A : Set (EvolutionAmbientState d)}
    (hA : MeasurableSet A) :
    continuedMeasure K hsT R A =
      ∫⁻ p, K.master (evolutionQueryOfState Ω γ s T hsT p) A ∂R :=
  Measure.bind_apply hA (continuationKernel K hsT).measurable.aemeasurable

/-- Any measure with the displayed set integrals is the continued measure. -/
theorem eq_continuedMeasure_of_apply
    (R : Measure (EvolutionState Ω γ s)) {E : Measure (EvolutionAmbientState d)}
    (hE : ∀ A : Set (EvolutionAmbientState d), MeasurableSet A →
      E A = ∫⁻ p, K.master (evolutionQueryOfState Ω γ s T hsT p) A ∂R) :
    E = continuedMeasure K hsT R :=
  Measure.ext fun A hA => (hE A hA).trans (continuedMeasure_apply K hsT R hA).symm

/-- The continued measure has at most the mass of the initial measure. -/
theorem continuedMeasure_univ_le
    (R : Measure (EvolutionState Ω γ s)) :
    continuedMeasure K hsT R univ ≤ R univ := by
  rw [continuedMeasure_apply K hsT R MeasurableSet.univ]
  calc ∫⁻ p, K.master (evolutionQueryOfState Ω γ s T hsT p) univ ∂R
      ≤ ∫⁻ _p, 1 ∂R := lintegral_mono fun p => K.mass_le_one _
    _ = R univ := by simp

end

/-- The continued measure of a finite measure is finite. -/
instance isFiniteMeasure_continuedMeasure (K : MovingFiberKernel Ω γ) {s T : ℝ}
    (hsT : s ≤ T) (R : Measure (EvolutionState Ω γ s)) [IsFiniteMeasure R] :
    IsFiniteMeasure (continuedMeasure K hsT R) :=
  ⟨(continuedMeasure_univ_le K hsT R).trans_lt (measure_lt_top R _)⟩

section
variable (K : MovingFiberKernel Ω γ) {s T : ℝ} (hsT : s ≤ T)

/-- Continuation is additive in the initial measure. -/
theorem continuedMeasure_add
    (R₁ R₂ : Measure (EvolutionState Ω γ s)) :
    continuedMeasure K hsT (R₁ + R₂) =
      continuedMeasure K hsT R₁ + continuedMeasure K hsT R₂ := by
  refine Measure.ext fun A hA => ?_
  rw [Measure.add_apply, continuedMeasure_apply K hsT _ hA,
    continuedMeasure_apply K hsT _ hA, continuedMeasure_apply K hsT _ hA,
    lintegral_add_measure]

/-- Continuation is monotone in the initial measure. -/
theorem continuedMeasure_mono
    {R R' : Measure (EvolutionState Ω γ s)} (h : R ≤ R') :
    continuedMeasure K hsT R ≤ continuedMeasure K hsT R' := by
  refine Measure.le_iff.mpr fun A hA => ?_
  rw [continuedMeasure_apply K hsT _ hA, continuedMeasure_apply K hsT _ hA]
  exact lintegral_mono' h le_rfl
end

end

section
open scoped ENNReal
/-- The first marginal of `E.withDensity (g ∘ Prod.fst)` is the first marginal of `E`
reweighted by `g`. -/
theorem map_fst_withDensity_comp_fst {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (E : Measure (α × β)) (g : α → ℝ≥0∞) (hg : Measurable g) :
    (E.withDensity (g ∘ Prod.fst)).map Prod.fst = (E.map Prod.fst).withDensity g := by
  ext A hA
  rw [Measure.map_apply measurable_fst hA, withDensity_apply _ (measurable_fst hA),
    withDensity_apply _ hA, Measure.restrict_map measurable_fst hA,
    lintegral_map hg measurable_fst]
  rfl

/-- One trimming step: a measure below the first marginal of a finite measure `E` is the
first marginal of a trimmed `F ≤ E`. -/
theorem exists_trimming_of_le_map_fst {d : ℕ}
    (E : Measure (EvolutionAmbientState d)) [IsFiniteMeasure E]
    (Θ : Measure (Vec d)) (hΘ : Θ ≤ E.map Prod.fst) :
    ∃ g : Vec d → ℝ≥0∞, Measurable g ∧ (∀ᵐ w ∂E.map Prod.fst, g w ≤ 1) ∧
      Θ = (E.map Prod.fst).withDensity g ∧
      (E.withDensity (g ∘ Prod.fst)).map Prod.fst = Θ ∧
      E.withDensity (g ∘ Prod.fst) ≤ E := by
  have : IsFiniteMeasure Θ := isFiniteMeasure_of_le _ hΘ
  have hac := Measure.absolutelyContinuous_of_le hΘ
  have hle : ∀ᵐ w ∂E.map Prod.fst, Θ.rnDeriv (E.map Prod.fst) w ≤ 1 := by
    filter_upwards [Measure.rnDeriv_le_one_of_le hΘ] with w hw using hw
  have hΘeq : Θ = (E.map Prod.fst).withDensity (Θ.rnDeriv (E.map Prod.fst)) :=
    (Measure.withDensity_rnDeriv_eq _ _ hac).symm
  have hmeas : Measurable (Θ.rnDeriv (E.map Prod.fst)) := Measure.measurable_rnDeriv _ _
  refine ⟨Θ.rnDeriv (E.map Prod.fst), hmeas, hle, hΘeq, ?_, ?_⟩
  · rw [map_fst_withDensity_comp_fst E _ hmeas]
    exact hΘeq.symm
  · have hae : ∀ᵐ x ∂E, (Θ.rnDeriv (E.map Prod.fst) ∘ Prod.fst) x ≤ 1 :=
      ae_of_ae_map measurable_fst.aemeasurable hle
    calc E.withDensity (Θ.rnDeriv (E.map Prod.fst) ∘ Prod.fst)
        ≤ E.withDensity (fun _ => 1) := withDensity_mono hae
      _ = E := withDensity_one
end

section
variable {d : ℕ} {D : Set (Vec d)}

/-- A supported ambient measure is exactly the pushforward of its valid-fiber comap. -/
theorem map_comap_evolutionState_eq
    {γ : ℝ → Vec d} (hD : MeasurableSet D) (s : ℝ)
    (μ : Measure (EvolutionAmbientState d))
    (hsupport : μ (evolutionStateSet D γ s)ᶜ = 0) :
    Measure.map (Subtype.val : EvolutionState D γ s → EvolutionAmbientState d)
      (μ.comap Subtype.val) = μ := by
  have he := MeasurableEmbedding.subtype_coe (measurableSet_evolutionStateSet (γ := γ) hD s)
  rw [he.map_comap, Subtype.range_coe]
  apply Measure.restrict_eq_self_of_ae_mem
  exact ae_iff.mpr hsupport

/-- The valid-fiber comap of a finite supported ambient measure has the same real mass. -/
theorem comap_evolutionState_real_univ
    {γ : ℝ → Vec d} (hD : MeasurableSet D) (s : ℝ)
    (μ : Measure (EvolutionAmbientState d)) [IsFiniteMeasure μ]
    (hsupport : μ (evolutionStateSet D γ s)ᶜ = 0) :
    (μ.comap (Subtype.val : EvolutionState D γ s → EvolutionAmbientState d)).real univ =
      μ.real univ := by
  have he := congrArg (fun ν : Measure (EvolutionAmbientState d) => ν.real univ)
    (map_comap_evolutionState_eq hD s μ hsupport)
  simpa only [map_measureReal_apply_of_aemeasurable
    measurable_subtype_coe.aemeasurable MeasurableSet.univ,
    preimage_univ] using he

end

end HypoellipticAleksandrov.KineticAleksandrov.Decay
