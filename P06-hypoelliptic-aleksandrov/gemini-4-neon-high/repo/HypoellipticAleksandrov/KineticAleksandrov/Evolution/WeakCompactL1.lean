module

public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.MeasureTheory.Integral.CompactlySupported
public import Mathlib.Topology.UrysohnsLemma
public import HypoellipticAleksandrov.KineticAleksandrov.MovingKernel
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.WeakCompactFinite
public import PDEFoundation.Ambient.EuclideanNorm
public import PDEFoundation.Geometry.EuclideanBall.Basic
public import PDEFoundation.Geometry.EuclideanBall.Topology
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov
open MeasureTheory

section
open HypoellipticAleksandrov Set
open scoped CompactlySupported ENNReal
section Fiber

variable {n : ℕ} {U : Set (EvolutionAmbientState n)} [LocallyCompactSpace U]

/-- The Riesz measure of a sup-norm bounded positive functional has mass at most one. -/
theorem rieszMeasure_univ_le_one (ℓ : C_c(U, ℝ) →ₚ[ℝ] ℝ)
    (hbd : ∀ (f : C_c(U, ℝ)) (c : ℝ), 0 ≤ c → (∀ x, |f x| ≤ c) → |ℓ f| ≤ c) :
    RealRMK.rieszMeasure ℓ univ ≤ 1 := by
  have hreg := RealRMK.regular_rieszMeasure ℓ
  rw [(Measure.Regular.innerRegular).measure_eq_iSup isOpen_univ]
  refine iSup_le fun K => iSup_le fun _ => iSup_le fun hKc => ?_
  obtain ⟨f, hf1, hfc, -, hf01⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hKc isOpen_univ (subset_univ K)
  let g : C_c(U, ℝ) := ⟨f, hfc⟩
  have hg : ∀ x, 0 ≤ g x := fun x => (hf01 x).1
  refine (RealRMK.rieszMeasure_le_of_eq_one ℓ hg hKc fun x hx => hf1 hx).trans ?_
  have hb := hbd g 1 zero_le_one fun x => by
    rw [abs_of_nonneg (hg x)]; exact (hf01 x).2
  calc ENNReal.ofReal (ℓ g) ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal (le_of_abs_le hb)
    _ = 1 := ENNReal.ofReal_one

/-- A subprobability measure with the integrals of the Riesz functional is the Riesz measure. -/
theorem eq_rieszMeasure_of_integral_eq (ℓ : C_c(U, ℝ) →ₚ[ℝ] ℝ)
    (μ' : Measure U) [IsFiniteMeasure μ'] (hint : ∀ f : C_c(U, ℝ), ∫ x, f x ∂μ' = ℓ f) :
    μ' = RealRMK.rieszMeasure ℓ :=
  Measure.ext_of_integral_eq_on_compactlySupported fun f => by
    rw [hint f, RealRMK.integral_rieszMeasure]

end Fiber
end

section
open Filter Topology
/-- Uniformly bounded measurable functions for a sigma-finite measure on a
countably generated measurable space have a subsequence converging against all L1 tests. -/
theorem exists_sigmaFinite_bounded_weak_subsequence
    {α : Type*} [MeasurableSpace α] [MeasurableSpace.CountablyGenerated α]
    (μ : Measure α) [SigmaFinite μ]
    (v : ℕ → α → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hv : ∀ j, AEStronglyMeasurable (v j) μ)
    (hb : ∀ j, ∀ᵐ x ∂μ, |v j x| ≤ C) :
    ∃ (u : α → ℝ) (ν : ℕ → ℕ), StrictMono ν ∧ AEStronglyMeasurable u μ ∧
      (∀ᵐ x ∂μ, |u x| ≤ C) ∧
      ∀ ψ : α → ℝ, Integrable ψ μ →
        Tendsto (fun j => ∫ x, v (ν j) x * ψ x ∂μ)
          atTop (nhds (∫ x, u x * ψ x ∂μ)) := by
  obtain ⟨ρ, hρ, hμρ, hρμ⟩ := exists_isFiniteMeasure_absolutelyContinuous μ
  let : IsFiniteMeasure ρ := hρ
  obtain ⟨u, ν, hν, hu, hub, ht⟩ := exists_finite_bounded_weak_subsequence ρ v C hC
    (fun j => (hv j).mono_ac hρμ) (fun j => hρμ.ae_le (hb j))
  refine ⟨u, ν, hν, hu.mono_ac hμρ, hμρ.ae_le hub, ?_⟩
  intro ψ hψ
  have hmeasure : ρ.withDensity (μ.rnDeriv ρ) = μ := by
    have h := Measure.rnDeriv_add_singularPart μ ρ
    simpa only [Measure.singularPart_eq_zero_of_ac hμρ, add_zero] using h
  let Ψ (x : α) := (μ.rnDeriv ρ x).toReal * ψ x
  have hΨ : Integrable Ψ ρ := by
    have h := (integrable_withDensity_iff_integrable_smul'
      (Measure.measurable_rnDeriv μ ρ) (Measure.rnDeriv_lt_top μ ρ)).mp
      (hmeasure.symm ▸ hψ)
    simpa using h
  have he (f : α → ℝ) : (∫ x, f x * ψ x ∂μ) = ∫ x, f x * Ψ x ∂ρ := by
    rw [← hmeasure, integral_withDensity_eq_integral_toReal_smul
      (Measure.measurable_rnDeriv μ ρ) (Measure.rnDeriv_lt_top μ ρ)]
    congr 1
    funext x
    simp only [smul_eq_mul]
    ring
  simpa only [← he] using ht Ψ hΨ
end

end HypoellipticAleksandrov.KineticAleksandrov
