module

public import OAI.NumberTheory.DirichletL.Descent.CanonicalLongSource

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseMoment

open ActualEisensteinCubic CanonicalRowCompletion ConcretePrimeRowBridge CanonicalQuadraticSieve CanonicalCubeSeparation FirstPassCubeLabels

local notation "O"=>ActualEisensteinCubic.O

def actualLongCoefficient {ι }(p:ι→O)(Ψ)(m)(H₀ B ξ)
    (I:Ideal O)(v)  :=
  separatedCubeCoefficient
    (fun u:ι→₀ℕ=>reopenedCubeCoefficient H₀ (rowTwist Ψ m (idealGenerator I) 1)
      (Ideal.span {primeProduct p u.support u}))
    (fun u:ι→₀ℕ=>(Ideal.absNorm (Ideal.span {primeProduct p u.support u}))) B ξ v

theorem actualLongCoefficient_uniform (eps:ℝ)(heps:0<eps) :
    ∃C:ℝ,0<C ∧ ∀{ι:Type*}(p:ι→O)(_hp:∀i,p i≠0)(Ψ:O→*ℂ)(_hΨ:∀x,‖Ψ x‖≤1)
      (m:O)(H₀ B ξ:ℝ)(I:Ideal O)(v:ι→₀ℕ),0<B→
      B≤‖ConcreteTraceCRT.eisEmbedding (primeProduct p v.support v)‖^2→
      ‖ConcreteTraceCRT.eisEmbedding (primeProduct p v.support v)‖^2≤Real.exp 1*B→
      ‖actualLongCoefficient p Ψ m H₀ B ξ I v‖≤C*(Real.exp 1*B)^eps := by
  obtain ⟨C,hC,hbound⟩:=show ∃C:ℝ,0<C ∧ ∀(H₀:ℝ) (Ψ:ActualEisensteinCubic.O →* ℂ), (∀z,‖Ψ z‖≤1) → ∀B:Ideal ActualEisensteinCubic.O,B≠0 → ‖reopenedCubeCoefficient H₀ Ψ B‖ ≤ C*(Ideal.absNorm B:ℝ)^eps by
      obtain ⟨C,hC,hbound⟩ := show ∃ C : ℝ,0 < C ∧ ∀ (H₀ : ℝ) (B : Ideal OAI.CompletedGauss.O),B≠⊥ → ‖OAI.CompletedGauss.largeCubeCoefficient H₀ B‖ ≤ C*(Ideal.absNorm B : ℝ)^eps by
          obtain ⟨C,hC,hbound⟩ := IdealDivisorBound.ideal_divisor_small_power eps heps
          exact ⟨C,hC,fun H₀ B hB => (OAI.CompletedGauss.largeCubeCoefficient_norm_le H₀ B).trans (hbound B hB)⟩
      refine ⟨C,hC,?_⟩
      intro H₀ Ψ hΨ B hB
      rw [reopenedCubeCoefficient,norm_mul]
      calc
        _ ≤ _ :=
          mul_le_mul_of_nonneg_left (show ‖cubePhase Ψ B‖ ≤ 1 by
              by_cases hB : B=0
              · simp [hB,cubePhase]
              have hN : 0 < (Ideal.absNorm B:ℝ) := lt_of_lt_of_le zero_lt_one (OAI.CompletedGauss.norm_at_least_one B hB)
              rw [cubePhase,norm_mul,Complex.norm_natCast]
              calc
                _ ≤ _ :=
                  mul_le_mul_of_nonneg_left (show ‖OAI.CompletedGauss.cubeWeight Ψ B‖ ≤ 1/(Ideal.absNorm B:ℝ) by
                      change ‖star (FiniteGaussPhase.angularFactor (OAI.CompletedGauss.primaryGenerator B))^3*
                        Ψ _^3/(Ideal.absNorm B)‖ ≤ _
                      rw [norm_div,norm_mul,norm_pow,norm_pow,norm_star,Complex.norm_natCast]
                      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
                      exact (mul_le_of_le_one_left (by positivity)
                        (pow_le_one₀ (norm_nonneg _) (by
                            by_cases hz : OAI.CompletedGauss.primaryGenerator B=0
                            · simp [hz,FiniteGaussPhase.angularFactor]
                            · exact (FiniteGaussPhase.norm_angularFactor _ hz).le))).trans (pow_le_one₀ (norm_nonneg _) (hΨ _))) hN.le
                _ = 1 := by field_simp) (norm_nonneg _)
        _ ≤ _ := by simpa  using hbound H₀ B hB
  refine ⟨C*Real.exp (1/2),mul_pos hC (Real.exp_pos _),?_⟩
  intro ι p hp Ψ hΨ m H₀ B ξ I v hB hlo hhi
  rw [eisEmbedding_norm_sq_eq_absNorm_span] at hlo hhi
  unfold actualLongCoefficient
  linarith [show ‖separatedCubeCoefficient (fun u:ι→₀ℕ=>reopenedCubeCoefficient H₀ (rowTwist Ψ m (idealGenerator I) 1) (Ideal.span {primeProduct p u.support u})) (fun u=>(Ideal.absNorm (Ideal.span {primeProduct p u.support u}):ℝ)) B ξ v‖ ≤ C*(Real.exp 1*B)^eps *Real.exp (1/2) by
      unfold separatedCubeCoefficient
      rw [norm_mul]
      exact mul_le_mul ((hbound H₀ _
              (rowTwist_norm Ψ hΨ m (idealGenerator I) 1) _ (by
                  apply Ideal.span_singleton_eq_bot.not.mpr
                  exact Finset.prod_ne_zero_iff.mpr (fun i hi=>pow_ne_zero _ (hp i)))).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hhi heps.le) hC.le)) (by
          have ht := (cube_log_bin B _ hB hlo hhi).2
          rw [cubeFrequencyFactor_norm]
          gcongr)
        (norm_nonneg _) (by positivity)]

theorem actualLongCoefficient_complete
    (S:Finset (Ideal O))(D)(hbad:fixedBadPrimes⊆S)
    (Ψ)(m)(H₀ B ξ)(I)
    (v) :
    actualLongCoefficient (poolPrimary (InitialMeanSquare.outsideSquarefreeIdeals S D))
      Ψ (m*excludedGenerator S) H₀ B ξ I v=
    separatedCubeCoefficient
      (fun u=>reopenedCubeCoefficient H₀ (rowTwist Ψ (m*excludedGenerator S) (idealGenerator I) 1)
        (cubeIdeal (InitialMeanSquare.outsideSquarefreeIdeals S D) u))
      (fun u=>(Ideal.absNorm (cubeIdeal (InitialMeanSquare.outsideSquarefreeIdeals S D) u))) B ξ v := by
  simp only [actualLongCoefficient,cubeIdeal_eq_primeProduct_span _
    (InitialMeanSquare.outsideSquarefree_admissible S D hbad)]
