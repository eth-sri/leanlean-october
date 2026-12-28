module

public import OAI.NumberTheory.DirichletL.Moments.NaturalFixedRaySourceDegree

public section

namespace OAI

open scoped SchwartzMap

namespace SevenEighths.CenteredMomentFiniteProfileExceptional

open JointLogSeparation CompletedHeight CenteredMomentLattice EisensteinSchwartzPoisson

theorem normPowerProfile_source_control (a b) (ha : 0 < a)
    (S : Finset (ℕ × ℕ)) :
    ∃ n : ℕ, ∃ T : Finset (ℕ × ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ W : 𝓢(ℝ, ℂ), ∀ hs : Function.support (W : ℝ → ℂ) ⊆ Set.Icc a b,
      ∀ t : ℝ,
        S.sup (schwartzSeminormFamily ℝ ℝ ℂ)
          (normPowerProfile W a b ha hs (W.smooth ⊤) t) ≤
        C * T.sup (schwartzSeminormFamily ℝ ℝ ℂ) W * (1+‖t‖)^n := by
  obtain ⟨S₁,C₁,hC₁,h₁⟩ := schwartzCLM_finite_seminorm_control (fixedLogReturnCLM a b ha) S
  obtain ⟨n,S₂,C₂,hC₂,h₂⟩ := show ∃ n : ℕ, ∃ T : Finset (ℕ × ℕ), ∃ C : ℝ, 0 < C ∧ ∀ (g : 𝓢(ℝ, ℂ)) (t : ℝ), S₁.sup (schwartzSeminormFamily ℝ ℝ ℂ) (frequencyTwist g t) ≤ C * T.sup (schwartzSeminormFamily ℝ ℝ ℂ) g * (1 + ‖t‖)^n by
      let T := S₁.biUnion fun z => (Finset.range (z.2+1)).image fun i => (z.1,i)
      let c : ℕ × ℕ → ℝ := fun z => 2^z.2*(1+2*Real.pi)^z.2*(z.2+1)
      let C := 1 + ∑ z ∈ S₁, c z
      have hc (z) : 0 ≤ c z := by positivity
      refine ⟨S₁.sup Prod.snd,T,C,by positivity,?_⟩
      intro g t
      have hder (z) (hz : z ∈ S₁) : derivativeSeminormSum g z.1 z.2 ≤
          (z.2+1) * T.sup (schwartzSeminormFamily ℝ ℝ ℂ) g := by
        calc
          _ ≤ ∑ i ∈ Finset.range (z.2+1), T.sup (schwartzSeminormFamily ℝ ℝ ℂ) g := by
            apply Finset.sum_le_sum
            intro i hi
            apply Seminorm.le_finset_sup_apply (p := schwartzSeminormFamily ℝ ℝ ℂ) (i := (z.1,i))
            grind
          _ = _ := by simp
      apply Seminorm.finset_sup_apply_le (by positivity)
      intro z hz
      have hzC : c z ≤ C := by
        have := Finset.single_le_sum (fun z _ => hc z) hz
        linarith
      calc
        _ ≤ _ := frequencyTwist_seminorm_polynomial g t z.1 z.2
        _ ≤ c z * T.sup (schwartzSeminormFamily ℝ ℝ ℂ) g *
            (1+‖t‖)^z.2 := by
          dsimp only [c]
          exact (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hder z hz)
              (by positivity))
            (by positivity)).trans_eq (by ring)
        _ ≤ _ := by
          apply mul_le_mul
          · gcongr
          · exact pow_le_pow_right₀ (by simp) (Finset.le_sup hz)
          · positivity
          · positivity
  obtain ⟨T,C₃,hC₃,h₃⟩ := schwartzCLM_finite_seminorm_control
    (CubicReflectionKernel.logPullbackCLM a b) S₂
  refine ⟨n,T,C₁*C₂*C₃,by positivity,?_⟩
  intro W hs t
  have ht : (1+‖t/(2*Real.pi)‖)^n ≤ (1+‖t‖)^n := by
    gcongr
    rw [norm_div, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
    exact div_le_self (norm_nonneg _) (by linarith [Real.pi_gt_three])
  unfold normPowerProfile uniformTwistedSchwartz
  rw [show CubicReflectionKernel.logSchwartz W a b ha hs (W.smooth ⊤) = CubicReflectionKernel.logPullbackCLM a b W by
      ext u
      rw [CubicReflectionKernel.logSchwartz_apply,
        CubicReflectionKernel.logPullbackCLM_eq_actual a b ha W hs]]
  calc
    _ ≤ _ := h₁ _
    _ ≤ C₁ * (C₂ * (C₃ * T.sup (schwartzSeminormFamily ℝ ℝ ℂ) W) * (1+‖t‖)^n) := by
      apply mul_le_mul_of_nonneg_left _ hC₁.le
      exact (h₂ _ _).trans (mul_le_mul
        (mul_le_mul_of_nonneg_left (h₃ W) hC₂.le) ht (by positivity) (by positivity))
    _ = _ := by ring
