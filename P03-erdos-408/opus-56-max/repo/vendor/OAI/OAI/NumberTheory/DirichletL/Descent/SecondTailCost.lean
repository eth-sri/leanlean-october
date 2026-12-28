module

public import OAI.NumberTheory.DirichletL.Descent.MarkedTails

public section

namespace OAI.SevenEighths.InverseMoment

open ActualEisensteinCubic FirstPassCubeLabels SecondPassArithmetic

open ConcreteTraceCRT (eisEmbedding)

noncomputable section

local notation "O" => ActualEisensteinCubic.O

variable {ι : Type*} [DecidableEq ι]
  (p : ι → O) (hp : ∀ i, p i ≠ 0) [∀ i, (Ideal.span {p i}).IsMaximal]
  (hg : ∀ i, ConcretePrimeRowBridge.goodLambda ∉ Ideal.span {p i})
  (hinj : Function.Injective (fun i => Ideal.span {p i}))

include hp hinj

theorem residualTailCost_bounded_test
    (F G E) (hEG : E ⊆ G) (Ψ : O →* ℂ) (hΨ : ∀ a, ‖Ψ a‖ ≤ 1)
    (m c d : O) (Hcol : Finset ι → ℂ) (B Y H lengthScale P) (A)
    (hB : 0 ≤ B) (hY : 0 < Y) (hH : 0 ≤ H) (hP : 0 ≤ P) (hL : 1 ≤ lengthScale)
    (hcol : ∀ U, ‖Hcol U‖ ≤ B) (hsupport : ∀ U, Hcol U ≠ 0 → primeProductNorm p U ≤ lengthScale) :
    residualTailCost p hg F G Ψ Ψ m c d
      (fun S => Hcol (G∪S))
      (fun S => Hcol (G∪S))
      (primeSubsetGenerator (fun i => Ideal.span {p i}) E) Y H A P ≤
      if primeProductNorm p G ≤ lengthScale then
        (128*lengthScale)^2 * (B^2 *
          (Y*P*(1+lengthScale^3/Y)^2/(1+H)^A)) else 0 := by
  let C := B^2 * (Y*P*(1+lengthScale^3/Y)^2/(1+H)^A)
  have hC : 0 ≤ C := by positivity
  let w := residualPairWeight p hg Ψ Ψ m c d
    (fun S => Hcol (G∪S))
    (fun S => Hcol (G∪S))
  have hsupp (S T : Finset ι) (hw : w S T ≠ 0) :
      primeProductNorm p G ≤ lengthScale ∧ primeProductNorm p E ≤ lengthScale ∧
      primeProductNorm p S ≤ lengthScale ∧ primeProductNorm p T ≤ lengthScale := by
    obtain ⟨hS,hT⟩ := residualPairWeight_test_ne_zero p hg Ψ Ψ m c d _ _ S T hw
    have hGS := hsupport (G ∪ S) hS
    have hG := (primeProductNorm_mono p hp Finset.subset_union_left).trans hGS
    exact ⟨hG, (primeProductNorm_mono p hp hEG).trans hG,
      (primeProductNorm_mono p hp Finset.subset_union_right).trans hGS,
      (primeProductNorm_mono p hp Finset.subset_union_right).trans (hsupport (G ∪ T) hT)⟩
  by_cases hG : primeProductNorm p G ≤ lengthScale
  · rw [ite_eq_left hG]
    calc
      _ ≤ ∑ S ∈ (F\G).powerset, ∑ T ∈ (F\G).powerset,
          if primeProductNorm p S ≤ lengthScale ∧ primeProductNorm p T ≤ lengthScale then C else 0 := by
        unfold residualTailCost
        apply Finset.sum_le_sum
        intro S hS
        apply Finset.sum_le_sum
        intro T hT
        by_cases hd : Disjoint S T
        · rw [ite_eq_left hd]
          dsimp only
          by_cases hw : w S T = 0
          · change ‖w S T‖ * _ ≤ _
            rw [hw, norm_zero, zero_mul]
            positivity
          · obtain ⟨_,hE,hSn,hTn⟩ := hsupp S T hw
            rw [ite_eq_left ⟨hSn,hTn⟩]
            have hn2 : ‖eisEmbedding (∏ i : activeSupport T S, p i.val)‖^2 =
                primeProductNorm p S * primeProductNorm p T := active_norm_sq_disjoint p S T hd
            have hNe : 0 < ‖eisEmbedding (primeSubsetGenerator (fun i => Ideal.span {p i}) E)‖^2 :=
              SecondPassIntegration.elementNorm_pos _ (primeSubsetGenerator_ne_zero _ _)
            exact mul_le_mul (by
                simp only [residualPairWeight, norm_mul, norm_star, sourceSupportMobius_norm p hinj, one_mul]
                simpa only [pow_two] using mul_le_mul ((secondInputCoefficient_norm_le_test p hg Ψ hΨ m c d
                      (fun U => Hcol (G ∪ U)) S).trans (hcol _)) ((secondInputCoefficient_norm_le_test p hg Ψ hΨ m c d
                      (fun U => Hcol (G ∪ U)) T).trans (hcol _)) (norm_nonneg _) hB)
              (tail_radial_scalar_le Y
                    (‖eisEmbedding (primeSubsetGenerator (fun i => Ideal.span {p i}) E)‖^2)
                    (‖eisEmbedding (∏ i : activeSupport T S, p i.val)‖) lengthScale H P A hY hNe (by
                        have hpS := primeProductNorm_ge_one p hp S
                        have hpT := primeProductNorm_ge_one p hp T
                        have hpST : 1 ≤ primeProductNorm p S * primeProductNorm p T := one_le_mul_of_one_le_of_one_le hpS hpT
                        rw [← hn2] at hpST
                        nlinarith [norm_nonneg (eisEmbedding (∏ i : activeSupport T S, p i.val))]) hL (by
                        rw [primeSubsetGenerator_norm_eq_productNorm, hn2]
                        nlinarith [mul_le_mul hSn hTn (FirstPassCubeLabels.primeProductNorm_pos p hp T).le (zero_le_one.trans hL)]) hH hP) (by positivity) (sq_nonneg _)
        grind
      _ = _ :=
        sum_pair_indicator (F\G).powerset (fun S => primeProductNorm p S ≤ lengthScale) C
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) (boundedPrimeSupports_card p hinj (F\G) lengthScale hL) 2) hC
  · rw [ite_eq_right hG]
    exact (show residualTailCost p hg F G Ψ Ψ m c d (fun S => Hcol (G∪S)) (fun S => Hcol (G∪S)) (primeSubsetGenerator (fun i => Ideal.span {p i}) E) Y H A P = 0 by
        unfold residualTailCost
        apply Finset.sum_eq_zero
        intro S hS
        apply Finset.sum_eq_zero
        intro T hT
        by_cases hd : Disjoint S T
        · rw [ite_eq_left hd]
          change ‖w S T‖ * _ = 0
          rw [show w S T = 0 by grind, norm_zero, zero_mul]
        grind).le

theorem secondSourceTailCost_bounded_test
    (F) (Ψ : O →* ℂ) (hΨ : ∀ a, ‖Ψ a‖ ≤ 1)
    (m c d : O) (Hcol : Finset ι → ℂ) (B Y H lengthScale P) (A)
    (hB : 0 ≤ B) (hY : 0 < Y) (hH : 0 ≤ H) (hP : 0 ≤ P) (hL : 1 ≤ lengthScale)
    (hcol : ∀ U, ‖Hcol U‖ ≤ B) (hsupport : ∀ U, Hcol U ≠ 0 → primeProductNorm p U ≤ lengthScale) :
    ∑ G ∈ F.powerset, ∑ E : G.powerset, ‖secondSourceCommonCoefficient p hg Ψ m c d G E.val‖ *
      residualTailCost p hg F G Ψ Ψ m c d
        (fun S => Hcol (G∪S))
        (fun S => Hcol (G∪S))
        (primeSubsetGenerator (fun i => Ideal.span {p i}) E.val) Y H A P ≤
      (128*lengthScale)^4 * (B^2 * (Y*P*(1+lengthScale^3/Y)^2/(1+H)^A)) := by
  let C := B^2 * (Y*P*(1+lengthScale^3/Y)^2/(1+H)^A)
  have hC : 0 ≤ C := by positivity
  have h128 : 0 ≤ 128*lengthScale := by positivity
  calc
    _ ≤ ∑ G ∈ F.powerset, if primeProductNorm p G ≤ lengthScale then (128*lengthScale)^3*C else 0 := by
      apply Finset.sum_le_sum
      intro G hG
      by_cases hGn : primeProductNorm p G ≤ lengthScale
      · rw [ite_eq_left hGn]
        calc
          _ ≤ ∑ E : G.powerset, (128*lengthScale)^2*C := by
            apply Finset.sum_le_sum
            intro E hE
            have hr := residualTailCost_bounded_test p hp hg hinj F G E.val (Finset.mem_powerset.mp E.property)
              Ψ hΨ m c d Hcol B Y H lengthScale P A hB hY hH hP hL hcol hsupport
            rw [ite_eq_left hGn] at hr
            exact (mul_le_mul_of_nonneg_left hr (norm_nonneg _)).trans
              (by simpa  using mul_le_mul_of_nonneg_right (show ‖secondSourceCommonCoefficient p hg Ψ m c d G E.val‖ ≤ 1 by
                  have hN := primeProductNorm_ge_one p hp E.val
                  have hμ := sourceSupportMobius_norm p hinj E.val
                  change ‖(UniqueFactorizationMonoid.moebius (∏ i ∈ E.val, Ideal.span {p i}) : ℂ)‖ = 1 at hμ
                  simp only [secondSourceCommonCoefficient, norm_mul, norm_div,
                    Complex.norm_of_nonneg (sq_nonneg _), primeSubsetGenerator_norm_eq_productNorm,
                    Complex.norm_of_nonneg (FirstPassCubeLabels.primeProductNorm_pos p hp E.val).le, hμ]
                  exact (mul_le_of_le_one_left (div_nonneg zero_le_one (zero_le_one.trans hN))
                    (by simpa using pow_le_pow_left₀ (norm_nonneg _) ((secondInputCoefficient_norm_le p hg Ψ m c d G).trans (hΨ _)) 2)).trans ((div_le_one (by linarith)).mpr hN)) (mul_nonneg (sq_nonneg _) hC))
          _ = G.powerset.card*((128*lengthScale)^2*C) := by
            simp
          _ ≤ _ := mul_le_mul_of_nonneg_right (by
              simpa only [show boundedPrimeSupports p G lengthScale = G.powerset by
                  apply Finset.filter_eq_self.mpr
                  intro E hE
                  exact (primeProductNorm_mono p hp (Finset.mem_powerset.mp hE)).trans hGn] using boundedPrimeSupports_card p hinj G lengthScale hL) (mul_nonneg (sq_nonneg _) hC)
          _ = _ := by ring
      · rw [ite_eq_right hGn]
        apply Finset.sum_nonpos
        intro E hE
        have hr := residualTailCost_bounded_test p hp hg hinj F G E.val (Finset.mem_powerset.mp E.property)
          Ψ hΨ m c d Hcol B Y H lengthScale P A hB hY hH hP hL hcol hsupport
        rw [ite_eq_right hGn] at hr
        exact mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) hr
    _ = (boundedPrimeSupports p F lengthScale).card *((128*lengthScale)^3*C) := by
      rw [← Finset.sum_filter]
      simp only [boundedPrimeSupports, Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ :=
      mul_le_mul_of_nonneg_right (boundedPrimeSupports_card p hinj F lengthScale hL)
        (mul_nonneg (pow_nonneg h128 _) hC)
    _ = _ := by ring
