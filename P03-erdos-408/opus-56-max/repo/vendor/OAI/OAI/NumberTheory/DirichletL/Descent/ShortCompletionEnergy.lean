module

public import OAI.NumberTheory.DirichletL.Descent.ReopenedBins

public section

namespace OAI.SevenEighths.InverseMoment

open CompletedGauss CanonicalQuadraticSieve

local notation "O" => ActualEisensteinCubic.O

theorem markedShortCompletedSum_eq (Ψ) (W) (X H₀) (mark) :
    markedShortCompletedSum Ψ W X H₀ mark = ∑H∈shortCubeRange H₀,
      UniqueFactorizationMonoid.moebius H *cubeWeight Ψ H*
        markedCompletedT Ψ W (X/ Ideal.absNorm H ^3) (fun I=>mark (H^3*I)) := by
  unfold markedShortCompletedSum
  rw [tsum_eq_sum (s:=shortCubeRange H₀)]
  · exact Finset.sum_congr rfl (fun H hH => ite_eq_left ((mem_shortCubeRange H₀ H).mp hH).2)
  · intro H hH
    by_cases hz : H=0
    · simp [hz]
    · exact ite_eq_right (fun hn => hH ((mem_shortCubeRange H₀ H).mpr ⟨hz,hn⟩))

theorem marked_short_completed_energy {κ } [Fintype κ]
    (Ψ : κ → O →* ℂ) (hΨ : ∀k z,‖Ψ k z‖≤1)
    (mark : κ→Ideal O→ℂ) (W) (X H₀ A) (hA : 0≤A)
    (hcompleted : ∀H∈shortCubeRange H₀,
      ∑k,‖markedCompletedT (Ψ k) W (X/(Ideal.absNorm H:ℝ)^3) (fun I=>mark k (H^3*I))‖^2 ≤A) :
    ∑k,‖markedShortCompletedSum (Ψ k) W X H₀ (mark k)‖^2 ≤
      A*(256*(columnDyadicLength H₀+1:ℝ))^2 := by
  let S := shortCubeRange H₀
  let lengthScale : ℝ := ∑H∈S,1/(Ideal.absNorm H:ℝ)
  have hS (H : Ideal O) (hH : H∈S) : H≠0 := ((mem_shortCubeRange H₀ H).mp hH).1
  have hn (H : Ideal O) (hH : H∈S) : 0<(Ideal.absNorm H:ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (fun hz => hS H hH (Ideal.absNorm_eq_zero_iff.mp hz))
  have hL : 0≤lengthScale := by positivity
  have hb (k : κ) : ‖markedShortCompletedSum (Ψ k) W X H₀ (mark k)‖^2≤
      lengthScale*∑H∈S, 1/ Ideal.absNorm H *‖markedCompletedT (Ψ k) W (X/ Ideal.absNorm H ^3) (fun I=>mark k (H^3*I))‖^2 := by
    rw [markedShortCompletedSum_eq]
    apply (ideal_reciprocal_cauchy S hS _).trans
    apply mul_le_mul_of_nonneg_left _ hL
    apply Finset.sum_le_sum
    intro H hH
    rw [norm_mul]
    calc
      _ ≤ (Ideal.absNorm H:ℝ)*(1/(Ideal.absNorm H:ℝ) *‖markedCompletedT (Ψ k) W (X/(Ideal.absNorm H:ℝ)^3) (fun I=>mark k (H^3*I))‖)^2 := by
        gcongr
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (QuadraticInitialBound.norm_ideal_moebius_le_one H)).trans (by
            change ‖star (FiniteGaussPhase.angularFactor (primaryGenerator H))^3*(Ψ k) (primaryGenerator H)^3/(Ideal.absNorm H)‖≤_
            rw [norm_div,norm_mul,norm_pow,norm_pow,norm_star,Complex.norm_natCast]
            apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
            have h1 : ‖FiniteGaussPhase.angularFactor (primaryGenerator H)‖^3≤1 := by
              simpa  using pow_le_pow_left₀ (norm_nonneg _) (show ‖FiniteGaussPhase.angularFactor (primaryGenerator H)‖≤1 by
                  by_cases hz : primaryGenerator H=0
                  · simp [hz,FiniteGaussPhase.angularFactor]
                  · exact (FiniteGaussPhase.norm_angularFactor _ hz).le) 3
            have h2 : ‖(Ψ k) (primaryGenerator H)‖^3≤1 := by
              simpa  using pow_le_pow_left₀ (norm_nonneg _) ((hΨ k) _) 3
            nlinarith [pow_nonneg (norm_nonneg ((Ψ k) (primaryGenerator H))) 3])
      _ = _ := by grind
  exact (show ∑k,‖markedShortCompletedSum (Ψ k) W X H₀ (mark k)‖^2 ≤A*lengthScale^2 by
      calc
        _ ≤ _ :=
          Finset.sum_le_sum (fun k _ => hb k)
        _ = lengthScale*∑H∈S, 1/(Ideal.absNorm H:ℝ) *∑k,‖markedCompletedT (Ψ k) W (X/(Ideal.absNorm H:ℝ)^3) (fun I=>mark k (H^3*I))‖^2 := by
          rw [←Finset.mul_sum,Finset.sum_comm]
          congr 1
          apply Finset.sum_congr rfl
          intro H hH
          rw [←Finset.mul_sum]
        _ ≤ lengthScale*∑H∈S, 1/(Ideal.absNorm H:ℝ) *A := by
          gcongr with H hH
          grind
        _ = A*lengthScale^2 := by rw [←Finset.sum_mul]; grind).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL (finite_inverse_norm_sum S H₀ hS (fun H hH => ((mem_shortCubeRange H₀ H).mp hH).2.le)) 2) hA)
