module
public import QuadraticAmplifiedMoment
public import DensityEnergyGM.SharpCenteredTrace

@[expose] public section

set_option autoImplicit false
noncomputable section
open Finset
namespace Montgomery.RationalMoment
open GuthMaynard.Improvement

theorem finite_quadratic_large_value_of_trace (w : MathCollab.Density.ComparisonCutoff)
    {η : ℝ} (hη : 0 < η) (budget : ℝ → ℝ → ℝ → ℝ → ℝ)
    (hB0 : ∀ {T L R E : ℝ}, 0 ≤ T → 0 ≤ L → 0 ≤ R → 0 ≤ E → 0 ≤ budget T L R E)
    (htrace_ex : ∃ B : ℝ, 0 < B ∧ ∀ T t₀ L : ℝ, 2 ≤ T → Real.sqrt T ≤ L → ∀ W : Finset ℝ,
      (∀ t ∈ W, t ∈ Set.Icc t₀ (t₀+T)) → (∀ t ∈ W, ∀ u ∈ W, t ≠ u → 1 ≤ |t-u|) →
      ‖Matrix.trace (cutoffCenteredMatrix w.toReflectionCutoff L W *
        cutoffCenteredMatrix w.toReflectionCutoff L W)‖ ≤
        B*T^(η/2)*budget T L W.card (discreteAdditiveEnergy W)) :
    ∃ C : ℝ, 0 < C ∧ ∀ T t₀ N L : ℝ,
      2 ≤ T → 1 ≤ N → N ≤ L → Real.sqrt T ≤ L → L ≤ T →
      ∀ a : ℕ → ℂ, (∀ n ∈ amplifierSource N, ‖a n‖ ≤ 1) →
      ∀ (W : Finset ℝ) (V : ℝ), 0 ≤ V →
      (∀ t ∈ W, t ∈ Set.Icc t₀ (t₀+T)) →
      (∀ t ∈ W, V ≤ ‖boundedPolynomial N a t‖) →
      (∀ t ∈ W, ∀ u ∈ W, t ≠ u → 1 ≤ |t-u|) →
      (W.card:ℝ)^2*V^4 ≤ C*T^η*((N*L)^2+
        (N^3/L)*budget T L W.card (discreteAdditiveEnergy W)) := by
  have hδ : 0 < η/2 := by positivity
  obtain ⟨A,hA,hamp⟩ := finite_quadratic_amplified_moment w hδ
  obtain ⟨B,hB,htrace⟩ := htrace_ex
  refine ⟨A*(1+B),by positivity,?_⟩
  intro T t₀ N L hT hN hNL hLs hLT a ha W V hV hW hlarge hsep
  have hTp : 0 < T := by linarith
  have hLp : 0 < L := (show 0 < N by linarith).trans_le hNL
  have hb := hB0 hTp.le hLp.le (Nat.cast_nonneg W.card) (Nat.cast_nonneg (discreteAdditiveEnergy W))
  have ht' : (Matrix.trace (cutoffCenteredMatrix w.toReflectionCutoff L W^2)).re ≤
      B*T^(η/2)*budget T L W.card (discreteAdditiveEnergy W) :=
    (Complex.re_le_norm _).trans (by simpa only [pow_two] using htrace T t₀ L hT hLs W hW hsep)
  have hp : 1 ≤ T^(η/2) := Real.one_le_rpow (by linarith) hδ.le
  have he : T^(η/2)*T^(η/2)=T^η := by rw [← Real.rpow_add hTp]; congr 1; ring
  let X := (N*L)^2+(N^3/L)*budget T L W.card (discreteAdditiveEnergy W)
  have hbudget : (N*L)^2+(N^3/L)*
      (Matrix.trace (cutoffCenteredMatrix w.toReflectionCutoff L W^2)).re ≤ (1+B)*T^(η/2)*X := by
    calc _ ≤ (N*L)^2+(N^3/L)*(B*T^(η/2)*budget T L W.card (discreteAdditiveEnergy W)) := by gcongr
      _ ≤ T^(η/2)*(N*L)^2+(N^3/L)*(B*T^(η/2)*budget T L W.card (discreteAdditiveEnergy W)) := by
          gcongr; exact le_mul_of_one_le_left (sq_nonneg (N*L)) hp
      _ ≤ _ := by
          have h2 : 0 ≤ (N^3/L)*budget T L W.card (discreteAdditiveEnergy W) := by positivity
          have hi : (N*L)^2+B*((N^3/L)*budget T L W.card (discreteAdditiveEnergy W)) ≤ (1+B)*X := by
            dsimp [X]; nlinarith [mul_nonneg hB.le (sq_nonneg (N*L))]
          nlinarith [mul_le_mul_of_nonneg_left hi (Real.rpow_nonneg hTp.le (η/2))]
  calc _ ≤ _ := hamp T N L (by linarith) hN hNL hLT a ha W V hV hlarge hsep
    _ ≤ A*T^(η/2)*((1+B)*T^(η/2)*X) := mul_le_mul_of_nonneg_left hbudget (by positivity)
    _ = _ := by rw [← he]; ring

theorem finite_quadratic_large_value_sharp (w : MathCollab.Density.ComparisonCutoff)
    {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ T t₀ N L : ℝ,
      2 ≤ T → 1 ≤ N → N ≤ L → Real.sqrt T ≤ L → L ≤ T →
      ∀ a : ℕ → ℂ, (∀ n ∈ amplifierSource N, ‖a n‖ ≤ 1) →
      ∀ (W : Finset ℝ) (V : ℝ), 0 ≤ V →
      (∀ t ∈ W, t ∈ Set.Icc t₀ (t₀+T)) →
      (∀ t ∈ W, V ≤ ‖boundedPolynomial N a t‖) →
      (∀ t ∈ W, ∀ u ∈ W, t ≠ u → 1 ≤ |t-u|) →
      (W.card:ℝ)^2*V^4 ≤ C*T^η*((N*L)^2+
        (N^3/L)*sharpCenteredBudget T L W.card (discreteAdditiveEnergy W)) :=
  finite_quadratic_large_value_of_trace w hη sharpCenteredBudget sharpCenteredBudget_nonneg
    (centered_trace_sharp w.toReflectionCutoff (by positivity))

theorem finite_quadratic_large_value_sharp_native (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ T t₀ N L : ℝ,
      2 ≤ T → 1 ≤ N → N ≤ L → Real.sqrt T ≤ L → L ≤ T →
      ∀ a : ℕ → ℂ, (∀ n ∈ amplifierSource N, ‖a n‖ ≤ 1) →
      ∀ (W : Finset ℝ) (V : ℝ), 0 ≤ V →
      (∀ t ∈ W, t ∈ Set.Icc t₀ (t₀+T)) →
      (∀ t ∈ W, V ≤ ‖boundedPolynomial N a t‖) →
      (∀ t ∈ W, ∀ u ∈ W, t ≠ u → 1 ≤ |t-u|) →
      (W.card:ℝ)^2*V^4 ≤ C*T^η*((N*L)^2+
        N^3*T/L*(discreteAdditiveEnergy W:ℝ)^(1/2:ℝ)+
        N^3*T^(4/5:ℝ)*L^(-4/5:ℝ)*(W.card:ℝ)*(discreteAdditiveEnergy W:ℝ)^(1/4:ℝ)+
        N^3*T^(9/20:ℝ)*L^(-1/5:ℝ)*(W.card:ℝ)*(discreteAdditiveEnergy W:ℝ)^(1/4:ℝ)) := by
  obtain ⟨C,hC,hBound⟩ := finite_quadratic_large_value_sharp MathCollab.Density.comparisonCutoff hη
  refine ⟨C,hC,fun T t₀ N L hT hN hNL hLs hLT a ha W V hV hW hLarge hSep => ?_⟩
  have hLp : 0 < L := (show 0 < N by linarith).trans_le hNL
  have hFour : L^(1/5:ℝ)/L=L^(-4/5:ℝ) := by
    have h := (Real.rpow_sub hLp (1/5:ℝ) 1).symm; norm_num at h; simpa only [neg_div] using h
  have hOne : L^(4/5:ℝ)/L=L^(-1/5:ℝ) := by
    have h := (Real.rpow_sub hLp (4/5:ℝ) 1).symm; norm_num at h; simpa only [neg_div] using h
  exact (hBound T t₀ N L hT hN hNL hLs hLT a ha W V hV hW hLarge hSep).trans_eq
    (by unfold sharpCenteredBudget; rw [← hFour,← hOne]; ring)

end Montgomery.RationalMoment
