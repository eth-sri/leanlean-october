module

public import OAI.NumberTheory.DirichletL.Moments.DivisorBoundary

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentSlotRatios

local notation "O" => ActualEisensteinCubic.O

section
variable (a b : ℝ)

def logWindow  := max |Real.log a| |Real.log b|

theorem logWindow_nonneg : 0 ≤ logWindow a b :=
  (abs_nonneg _).trans (le_max_left _ _)

end

variable {ι : Type*} [DecidableEq ι]

omit [DecidableEq ι] in
theorem frozen_subset_ratio_bound (entrance frozen) (hsub : frozen ⊆ entrance)
    (W : ι → ℝ → ℂ) (a b P : ι → ℝ) (v : ι → Ideal O) (Z) (hZ : 1 < Z)
    (ha : ∀ i ∈ entrance,0 < a i)
    (hs : ∀ i ∈ entrance,Function.support (W i) ⊆ Set.Icc (a i) (b i))
    (hW : ∀ i ∈ frozen,W i ((Ideal.absNorm (v i):ℝ)/P i) ≠ 0) :
    |∑ i ∈ frozen,Real.logb Z ((Ideal.absNorm (v i):ℝ)/P i)| ≤
      (∑ i ∈ entrance,logWindow (a i) (b i))/Real.log Z := by
  calc
    _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ :=
      Finset.sum_le_sum (fun i hi => show |Real.logb Z ((Ideal.absNorm (v i):ℝ)/ P i)| ≤ logWindow (a i) (b i)/Real.log Z by
          have ha := (ha i (hsub hi))
          have hw := (hs i (hsub hi)) (hW i hi)
          have hlow := Real.log_le_log ha hw.1
          rw [Real.logb,abs_div,abs_of_pos (Real.log_pos hZ)]
          exact div_le_div_of_nonneg_right (by
              apply abs_le.mpr
              constructor
              · dsimp only [logWindow]
                linarith [neg_abs_le (Real.log (a i)), le_max_left |Real.log (a i)| |Real.log (b i)|]
              · exact (Real.log_le_log (ha.trans_le hw.1) hw.2).trans ((le_abs_self _).trans (le_max_right _ _))) (Real.log_pos hZ).le)
    _ = _ := (Finset.sum_div _ _ _).symm
    _ ≤ _ := div_le_div_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun i _ _ => logWindow_nonneg _ _)) (Real.log_pos hZ).le
