module
public import TraceAlternatives.UniversalCenteredShell
public import GeneralCenteredTrace

@[expose] public section

set_option autoImplicit false
noncomputable section
open Finset MeasureTheory
namespace Montgomery.RationalMoment

theorem centered_energy_universal (w : MathCollab.Density.ReflectionCutoff)
    {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ T t₀ L : ℝ, 2 ≤ T → Real.sqrt T ≤ L → ∀ W : Finset ℝ,
      (∀ t ∈ W, t ∈ Set.Icc t₀ (t₀+T)) →
      (∀ t ∈ W, ∀ u ∈ W, t ≠ u → 1 ≤ |t-u|) →
      (∑ t ∈ W, ∑ u ∈ W, ‖MathCollab.Density.hKernel w L (t-u)‖^2) ≤
        C*T^η*universalCenteredBudget T L W.card (discreteAdditiveEnergy W) := by
  obtain ⟨C,hC,hb⟩ := centered_energy_of_shell w (P := fun T L => 2 ≤ T ∧ Real.sqrt T ≤ L)
    (fun T L h => ⟨by linarith [h.1], (Real.one_le_sqrt.mpr (by linarith [h.1])).trans h.2⟩)
    (fun T L W => universalCenteredBudget T L W.card (discreteAdditiveEnergy W)) (c := 2) (by norm_num) hη
    (fun T L W h => universalCenteredBudget_nonneg (by linarith [h.1]) ((Real.sqrt_nonneg T).trans h.2)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (fun T t₀ L W h hW => card_sq_le_twice_universalCenteredBudget h.1 ((Real.sqrt_nonneg T).trans h.2) W hW)
    (by
      obtain ⟨C,B,hC,hB,hs⟩ := centered_shell_universal w (A := 2) (by norm_num) (by positivity : 0 < η/2)
      exact ⟨C,B,hC,hB,fun T t₀ L H h => hs T t₀ L H h.1 h.2⟩)
  exact ⟨C,hC,fun T t₀ L hT hL => hb T t₀ L ⟨hT,hL⟩⟩

theorem centered_trace_universal (w : MathCollab.Density.ReflectionCutoff)
    {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ T t₀ L : ℝ, 2 ≤ T → Real.sqrt T ≤ L → ∀ W : Finset ℝ,
      (∀ t ∈ W, t ∈ Set.Icc t₀ (t₀+T)) →
      (∀ t ∈ W, ∀ u ∈ W, t ≠ u → 1 ≤ |t-u|) →
      ‖Matrix.trace (cutoffCenteredMatrix w L W*cutoffCenteredMatrix w L W)‖ ≤
        C*T^η*universalCenteredBudget T L W.card (discreteAdditiveEnergy W) := by
  obtain ⟨C,hC,hbound⟩ := centered_energy_universal (reflectionSquare w) hη
  refine ⟨C,hC,fun T t₀ L hT hLs W hW hsep => ?_⟩
  rw [cutoff_centered_trace_identity,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)]
  exact hbound T t₀ L hT hLs W hW hsep

end Montgomery.RationalMoment
