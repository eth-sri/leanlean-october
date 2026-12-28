module

public import OAI.NumberTheory.DirichletL.Descent.DescentProfiles

public section

namespace OAI.SevenEighths.InverseMoment

open MeasureTheory FourierBridge JointLogSeparation

open scoped SchwartzMap FourierTransform

noncomputable section

theorem frequencyTwist_fourier_moment (J) (g) :
    ∃ C, 0 ≤ C ∧ ∀ θ,
      ∫ t : ℝ, (1 + ‖t‖)^J * ‖(𝓕 (frequencyTwist g θ)) t‖ ≤
        C * (1 + ‖θ‖)^(J + (volume : Measure ℝ).integrablePower) := by
  let K := J + (volume : Measure ℝ).integrablePower
  let D := twistSourceBound g K
  have hD : 0 ≤ D := by
      apply Finset.sum_nonneg
      intro i hi
      exact mul_nonneg (mul_nonneg (by positivity) (by positivity))
        (add_nonneg (derivativeSeminormSum_nonneg _ _ _) (derivativeSeminormSum_nonneg _ _ _))
  let C := (2 : ℝ)^J * (coefficientMomentBound 0 D + coefficientMomentBound J D)
  have hC : 0 ≤ C := mul_nonneg (by positivity) (add_nonneg
    (coefficientMomentBound_nonneg 0 D hD) (coefficientMomentBound_nonneg J D hD))
  refine ⟨C, hC, ?_⟩
  intro θ
  let H := (1 + ‖θ‖)^K
  have hH : 0 ≤ H := by positivity
  have hs : ∀ i ≤ K,
      (SchwartzMap.seminorm ℝ 0 i) (frequencyTwist g θ) +
        (SchwartzMap.seminorm ℝ (volume : Measure ℝ).integrablePower i) (frequencyTwist g θ) ≤ D * H := by
    intro i hi
    exact (show (SchwartzMap.seminorm ℝ 0 i) (frequencyTwist g θ) + (SchwartzMap.seminorm ℝ (volume : Measure ℝ).integrablePower i) (frequencyTwist g θ) ≤ profileSourceBound (frequencyTwist g θ) K by
        unfold profileSourceBound
        apply Finset.single_le_sum (s := Finset.range (K + 1)) (a := i)
          (f := fun k => (SchwartzMap.seminorm ℝ 0 k) (frequencyTwist g θ) +
            (SchwartzMap.seminorm ℝ volume.integrablePower k) (frequencyTwist g θ))
        · intro j hj
          positivity
        grind).trans
      (show profileSourceBound (frequencyTwist g θ) K ≤ twistSourceBound g K * (1 + ‖θ‖)^K by
          unfold profileSourceBound twistSourceBound
          rw [Finset.sum_mul]
          apply Finset.sum_le_sum
          intro i hi
          calc
            _ ≤ _ := by convert (add_le_add (frequencyTwist_seminorm_polynomial g θ 0 i)
                  (frequencyTwist_seminorm_polynomial g θ (volume : Measure ℝ).integrablePower i)) using 1 ; ring
            _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by simp) (Finset.mem_range_succ_iff.mp hi)) (mul_nonneg (mul_nonneg (by positivity) (by positivity))
                  (add_nonneg (derivativeSeminormSum_nonneg _ _ _) (derivativeSeminormSum_nonneg _ _ _))))
  have hlin (j : ℕ) : coefficientMomentBound j (D * H) = coefficientMomentBound j D * H := by
    unfold coefficientMomentBound
    ring
  simpa only [one_mul, hlin, add_mul, C, H, K, mul_assoc, mul_add] using uniform_fourier_one_plus_moment (frequencyTwist g θ) J 1 (D * H)
        (by norm_num) (mul_nonneg hD hH) (fun i hi => by grind)
