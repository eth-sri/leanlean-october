module

public import OAI.NumberTheory.DirichletL.Descent.MarkedFourier

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseMoment

section
open scoped Classical
open CompletedGauss CanonicalRowCompletion

theorem markedCompletedT_monoid (Ψ φ : Eis →* ℂ) (W : ℝ → ℂ) (X : ℝ) :
    markedCompletedT Ψ W X (fun A => φ <| primaryGenerator A) = completedT (φ * Ψ) W X := by
  unfold markedCompletedT completedT
  apply tsum_congr
  intro I
  apply tsum_congr
  intro J
  change summand Ψ W X I J * φ (primaryGenerator <| I * J ^ 3) = _
  rw [summand_mul_fixed_twist, primaryGenerator_mul,
    show primaryGenerator (J ^ 3) = primaryGenerator J ^ 3 from map_pow primaryGeneratorHom J 3]
  exact mul_comm _ _

theorem whole_prime_mark_eq_mask_complement (p : Eis) (hp : Prime p)
    (A : EisIdeal) (hA : primaryGenerator A ≠ 0) :
    (if ⟮p⟯ ∣ A then (1 : ℂ) else 0) =
      1 - coprimalityMask p (primaryGenerator A) := by
  have hd : ⟮p⟯ ∣ A ↔ p ∣ primaryGenerator A := by
    calc
      _ ↔ _ := Ideal.dvd_iff_le
      _ ↔ ⟮primaryGenerator A⟯ ≤ ⟮p⟯ := by
        rw [primaryGenerator_spec A hA |>.1]
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
  change (if ⟮p⟯ ∣ A then (1 : ℂ) else 0) =
    1 - (if IsCoprime p <| primaryGenerator A then 1 else 0)
  rw [hp.coprime_iff_not_dvd]
  grind

theorem markedCompletedT_prime_product_twists {ι : Type*}
    (S : Finset ι) (p : ι → Eis) (hp : ∀ i ∈ S, Prime (p i))
    (Ψ : Eis →* ℂ) (W : ℝ → ℂ) (hW : HasCompactSupport W) (X : ℝ) (hX : 0 < X) :
    markedCompletedT Ψ W X
      (∏ i ∈ S, if ⟮p i⟯ ∣ · then 1 else 0) =
      ∑ T ∈ S.powerset, (-1 : ℂ) ^ T.card *
        completedT ((∏ i ∈ T, coprimalityMask (p i)) * Ψ) W X := by
  have he : markedCompletedT Ψ W X
      (∏ i ∈ S, if ⟮p i⟯ ∣ · then 1 else 0) =
      markedCompletedT Ψ W X (fun A =>
        ∑ T ∈ S.powerset, (-1 : ℂ) ^ T.card *
          (∏ i ∈ T, coprimalityMask (p i)) (primaryGenerator A)) := by
    apply markedCompletedT_congr_primary
    intro A hA
    calc
      _ = ∏ i ∈ S, (1 - coprimalityMask (p i) (primaryGenerator A)) := by
        apply Finset.prod_congr rfl
        intro i hi
        exact whole_prime_mark_eq_mask_complement (p i) (hp i hi) A hA
      _ = _ := by
        rw [Finset.prod_sub]
        simp
  rw [he, markedCompletedT_finset_sum S.powerset Ψ W hW X hX]
  apply Finset.sum_congr rfl
  intro T hT
  rw [markedCompletedT_const_mul, markedCompletedT_monoid]

end
open scoped Classical ContDiff
open CompletedGauss CanonicalRowCompletion CubicEisenstein
variable {ι : Type*}

variable (p : ι → Eis)

def markTwist (T : Finset ι) : Eis →* ℂ :=
  ∏ i ∈ T, coprimalityMask (p i)

theorem markTwist_norm (T : Finset ι) (x : Eis) : ‖markTwist p T x‖ ≤ 1 := by
  simp only [markTwist, MonoidHom.finsetProd_apply, norm_prod]
  exact Finset.prod_le_one₀ (fun i hi => norm_nonneg _) fun i hi => coprimalityMask_norm _ _

theorem markTwist_periodic (S T : Finset ι) (hTS : T ⊆ S) :
    CanonicalCoefficientClass.FactorsModulo ⟮∏ i ∈ S, p i⟯ <| markTwist p T := by
  intro x y hxy
  simp only [markTwist, MonoidHom.finsetProd_apply]
  apply Finset.prod_congr rfl
  intro i hi
  apply coprimalityMask_periodic (p i) x y
  apply Ideal.mem_span_singleton.mpr
  exact Finset.dvd_prod_of_mem p (hTS hi) |>.trans <| Ideal.mem_span_singleton.mp hxy

variable (S : Finset ι)

def markedThetaQuotient (Ψ : Eis →* ℂ) (c : Eis)
    (x : Eis ⧸ ⟮c⟯) : ℂ :=
  fixedThetaQuotient Ψ c x * ∏ i ∈ S, if p i ∣ Quotient.out x then 1 else 0

variable (hp : ∀ i ∈ S, Prime (p i)) (Ψ : Eis →* ℂ)
include hp

theorem markedThetaQuotient_twists (c : Eis)
    (x : Eis ⧸ ⟮c⟯) :
    markedThetaQuotient p S Ψ c x =
      ∑ T ∈ S.powerset, (-1 : ℂ) ^ T.card * fixedThetaQuotient (markTwist p T * Ψ) c x := by
  have hmark (i : ι) (hi : i ∈ S) :
      (if p i ∣ Quotient.out x then (1 : ℂ) else 0) =
        1 - coprimalityMask (p i) (Quotient.out x) := by
    change (if p i ∣ Quotient.out x then (1 : ℂ) else 0) =
      1 - (if IsCoprime (p i) <| Quotient.out x then 1 else 0)
    rw [hp i hi |>.coprime_iff_not_dvd]
    by_cases h : p i ∣ Quotient.out x <;> simp [h]
  unfold markedThetaQuotient
  rw [Finset.prod_congr rfl hmark, Finset.prod_sub]
  simp only [Finset.prod_const_one, mul_one, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro T hT
  rw [show markTwist p T * Ψ = Ψ * markTwist p T from mul_comm _ _]
  simp only [fixedThetaQuotient, fixedThetaTwist_mul, markTwist, MonoidHom.finsetProd_apply]
  ring

theorem markedCompletedT_canonical_reflection (hΨ : ∀ x, ‖Ψ x‖ ≤ 1)
    (Q : EisIdeal) (hperiod : CanonicalCoefficientClass.FactorsModulo Q Ψ)
    (c : Eis) (hc : c ≠ 0) [Fintype <| Eis ⧸ ⟮c⟯]
    (hcQ : ⟮c⟯ ≤ ⟮(9 : Eis)⟯ * (Q * ⟮∏ i ∈ S, p i⟯))
    (W : ℝ → ℂ) (hWcompact : HasCompactSupport W)
    (v0 v1 : ℝ) (hv0 : 0 < v0) (hWs : Function.support W ⊆ Set.Icc v0 v1)
    (hW : ContDiff ℝ ∞ W) (X : ℝ) (hX : 0 < X) :
    markedCompletedT Ψ W X (∏ i ∈ S, if ⟮p i⟯ ∣ · then 1 else 0) =
      thetaDerivativeScalar⁻¹ * ∑ h : Eis ⧸ ⟮c⟯,
        finiteAdditiveFourierCoeff (quotientTrace c hc) (markedThetaQuotient p S Ψ c) h *
          (finiteTwistCusp c hc h).smoothedKernel W X := by
  have hnorm (T : Finset ι) : ∀ x, ‖(markTwist p T * Ψ) x‖ ≤ 1 := by
    intro x
    rw [MonoidHom.mul_apply, norm_mul]
    exact mul_le_mul_of_nonneg_right (markTwist_norm p T x) (norm_nonneg _) |>.trans
      <| one_mul _ |>.le.trans <| hΨ x
  have hper (T : Finset ι) (hT : T ∈ S.powerset) :
      CanonicalCoefficientClass.FactorsModulo (Q * ⟮∏ i ∈ S, p i⟯)
        <| markTwist p T * Ψ := by
    intro x y hxy
    simp only [MonoidHom.mul_apply]
    rw [markTwist_periodic p S T (Finset.mem_powerset.mp hT) x y <| Ideal.mul_le_right hxy,
      hperiod x y <| Ideal.mul_le_left hxy]
  have hcoeff (h : Eis ⧸ ⟮c⟯) :
      finiteAdditiveFourierCoeff (quotientTrace c hc) (markedThetaQuotient p S Ψ c) h =
        ∑ T ∈ S.powerset, (-1 : ℂ) ^ T.card *
          finiteAdditiveFourierCoeff (quotientTrace c hc)
            (fixedThetaQuotient (markTwist p T * Ψ) c) h := by
    unfold finiteAdditiveFourierCoeff
    simp_rw [markedThetaQuotient_twists p S hp Ψ c]
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [Finset.sum_div, Finset.mul_sum, mul_div_assoc, mul_assoc]
  rw [markedCompletedT_prime_product_twists S p hp Ψ W hWcompact X hX]
  change (∑ T ∈ S.powerset, (-1 : ℂ) ^ T.card * completedT (markTwist p T * Ψ) W X) = _
  calc
    _ = ∑ T ∈ S.powerset, (-1 : ℂ) ^ T.card * (thetaDerivativeScalar⁻¹ *
        ∑ h : Eis ⧸ ⟮c⟯, finiteAdditiveFourierCoeff (quotientTrace c hc)
          (fixedThetaQuotient (markTwist p T * Ψ) c) h *
            (finiteTwistCusp c hc h).smoothedKernel W X) := by
      apply Finset.sum_congr rfl
      intro T hT
      rw [completedT_canonical_smoothed_reflection _ (hnorm T) _ (hper T hT)
        c hc hcQ W v0 v1 hv0 hWs hW X hX]
    _ = _ := by
      simp_rw [hcoeff]
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro h hh
      apply Finset.sum_congr rfl
      intro T hT
      ring

end OAI.SevenEighths.InverseMoment
