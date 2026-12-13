module
public import FiniteCubicLargeValues
public import GeneralCenteredMixedTrace

@[expose] public section

set_option autoImplicit false
noncomputable section
open Finset
namespace Montgomery.RationalMoment
open GuthMaynard.Improvement

theorem finite_cubic_large_value_general (w : MathCollab.Density.ComparisonCutoff)
    {K : ℕ} (hK : 1 ≤ K) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ T t₀ N L : ℝ,
      2 ≤ T → 1 ≤ N → N ≤ L → T^((4:ℝ)/5) ≤ L → L ≤ T →
      ∀ a : ℕ → ℂ, (∀ n ∈ amplifierSource N, ‖a n‖ ≤ 1) →
      ∀ (W : Finset ℝ) (V : ℝ), 0 ≤ V →
      (∀ t ∈ W, t ∈ Set.Icc t₀ (t₀+T)) →
      (∀ t ∈ W, V ≤ ‖boundedPolynomial N a t‖) →
      (∀ t ∈ W, ∀ u ∈ W, t ≠ u → 1 ≤ |t-u|) →
      (W.card:ℝ)^3*V^6 ≤ C*T^η*((N*L)^3+
        (N^4*T^2/L)*(W.card:ℝ)*Real.sqrt (W.card:ℝ)+
        N^4*T*Real.sqrt (W.card:ℝ)*Real.sqrt (discreteAdditiveEnergy W:ℝ)+
        N^4*adjacentCenteredBudget K T L W.card) := by
  obtain ⟨C,hC,hb⟩ := finite_cubic_large_value_of_mixed w hη (fun _ _ _ => True)
    (fun T L W => adjacentCenteredBudget K T L W.card)
    (fun T L W hT hL => adjacentCenteredBudget_nonneg K hT.le hL.le (Nat.cast_nonneg _))
    (by
      obtain ⟨D,hD,hm⟩ := centered_mixed_trace_general w.toReflectionCutoff hK (by positivity : 0 < η/2)
      exact ⟨D,hD,fun T t₀ L hT hL W _ => hm T t₀ L hT hL W⟩)
  exact ⟨C,hC,fun T t₀ N L hT hN hNL hLl hLu a ha W V hV => hb T t₀ N L hT hN hNL hLl hLu a ha W V hV trivial⟩

end Montgomery.RationalMoment
