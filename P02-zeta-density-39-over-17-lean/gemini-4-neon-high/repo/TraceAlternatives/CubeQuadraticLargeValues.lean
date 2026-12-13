module
public import DensityEnergyGM.SharpQuadraticLargeValues
public import TraceAlternatives.CubeCenteredTrace

@[expose] public section

set_option autoImplicit false
noncomputable section
open Finset
namespace Montgomery.RationalMoment
open GuthMaynard.Improvement

theorem finite_quadratic_large_value_cube (w : MathCollab.Density.ComparisonCutoff)
    {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ T t₀ N L : ℝ,
      2 ≤ T → 1 ≤ N → N ≤ L → Real.sqrt T ≤ L → L ≤ T →
      ∀ a : ℕ → ℂ, (∀ n ∈ amplifierSource N, ‖a n‖ ≤ 1) →
      ∀ (W : Finset ℝ) (V : ℝ), 0 ≤ V →
      (∀ t ∈ W, t ∈ Set.Icc t₀ (t₀+T)) →
      (∀ t ∈ W, V ≤ ‖boundedPolynomial N a t‖) →
      (∀ t ∈ W, ∀ u ∈ W, t ≠ u → 1 ≤ |t-u|) →
      (W.card:ℝ)^2*V^4 ≤ C*T^η*((N*L)^2+
        (N^3/L)*cubeCenteredBudget T L W.card (discreteAdditiveEnergy W)) :=
  finite_quadratic_large_value_of_trace w hη cubeCenteredBudget cubeCenteredBudget_nonneg
    (centered_trace_cube w.toReflectionCutoff (by positivity))

theorem finite_quadratic_large_value_cube_native (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ T t₀ N L : ℝ,
      2 ≤ T → 1 ≤ N → N ≤ L → Real.sqrt T ≤ L → L ≤ T →
      ∀ a : ℕ → ℂ, (∀ n ∈ amplifierSource N, ‖a n‖ ≤ 1) →
      ∀ (W : Finset ℝ) (V : ℝ), 0 ≤ V →
      (∀ t ∈ W, t ∈ Set.Icc t₀ (t₀+T)) →
      (∀ t ∈ W, V ≤ ‖boundedPolynomial N a t‖) →
      (∀ t ∈ W, ∀ u ∈ W, t ≠ u → 1 ≤ |t-u|) →
      (W.card:ℝ)^2*V^4 ≤ C*T^η*((N*L)^2+
        N^3*T/L*(W.card:ℝ)^(2/3:ℝ)*(discreteAdditiveEnergy W:ℝ)^(1/3:ℝ)+
        N^3*T^(1/3:ℝ)*(W.card:ℝ)^(2/3:ℝ)*(discreteAdditiveEnergy W:ℝ)^(1/3:ℝ)) := by
  obtain ⟨C,hC,hBound⟩ := finite_quadratic_large_value_cube MathCollab.Density.comparisonCutoff hη
  refine ⟨C,hC,fun T t₀ N L hT hN hNL hLs hLT a ha W V hV hW hLarge hSep => ?_⟩
  have hLp : 0 < L := (show 0 < N by linarith).trans_le hNL
  exact (hBound T t₀ N L hT hN hNL hLs hLT a ha W V hV hW hLarge hSep).trans_eq
    (by unfold cubeCenteredBudget; field_simp; ring)

end Montgomery.RationalMoment
