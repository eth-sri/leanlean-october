module

public import OAI.NumberTheory.DirichletL.Detector.RadialExchange
public import OAI.NumberTheory.DirichletL.Detector.CalibrationSupport

public section

namespace OAI.SevenEighths.ProbePhysical

open ActualEisensteinCubic EisensteinSchwartzPoisson

local notation "O" => ActualEisensteinCubic.O

local notation "Id" => Ideal O

lemma elementNorm_pos (a) (ha : a≠0) : 0<elementNorm a := by
  unfold elementNorm
  exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr
    (Ideal.span_singleton_eq_bot.not.mpr ha))

lemma actualCongruenceCoefficient_zero_frequency (S)
    (hS : ∀P∈S,P.IsMaximal) (hSne : S.Nonempty) (A s) (hA : A≠0) (hs : s≠0)
    (hcop : IsCoprime (calibrationForSet S hS).generator (A*s)) :
    actualCongruenceCoefficient (calibrationForSet S hS) A s hA 0=0 := by
  apply actualCongruenceCoefficient_zero_off_calibration S hS A s hA hs hcop
  intro hc
  obtain ⟨P,hP⟩ := hSne
  exact ((calibrationForSet_coprime_iff S hS 0).mp hc) P hP P.zero_mem

theorem actualFrequency_mellin_nonzero (C) (A s)
    (hA : A≠0) (hs : s≠0) (W : SchwartzMap ℝ ℂ) (a b) (ha : 0<a)
    (hW : Function.support W⊆Set.Icc a b) (K) (hK : 0<K) (σ) (hσ : 1<σ) :
    ∑'H : NonzeroFrequency,actualCongruenceCoefficient C A s hA H.val*
      paperRadialFourier W (K*elementNorm H.val/elementNorm (C.generator*A *s)) =
      verticalIntegral σ (fun z=>∑'H : NonzeroFrequency,
        actualCongruenceCoefficient C A s hA H.val*
        (K*elementNorm H.val/elementNorm (C.generator*A *s) :ℂ)^(-z)*
          mellin (paperRadialFourier W) z) := by
  let : Countable O := ActualEisensteinCubic.latticeCoordEquiv.injective.countable
  simpa  using radial_sum_exchange W a b ha hW σ (by linarith)
        (fun H : NonzeroFrequency=>actualCongruenceCoefficient C A s hA H.val)
        (fun H=>K*elementNorm H.val/elementNorm (C.generator*A *s)) (by
          intro H
          exact div_pos (mul_pos hK (elementNorm_pos H.val H.property))
            (elementNorm_pos _ (mul_ne_zero (mul_ne_zero C.generator_ne_zero hA) hs)))
        (by
            have hd : 0<elementNorm (C.generator*A *s) := by
              unfold elementNorm
              exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr
                (Ideal.span_singleton_eq_bot.not.mpr (mul_ne_zero (mul_ne_zero C.generator_ne_zero hA) hs)))
            have hr (H : NonzeroFrequency) :
                (K*elementNorm H.val/elementNorm (C.generator*A *s))^(-σ)=
                  (K/elementNorm (C.generator*A *s))^(-σ)* elementNorm H.val ^(-σ) := by
              rw [show K*elementNorm H.val/elementNorm (C.generator*A *s)=
                K/elementNorm (C.generator*A *s) *elementNorm H.val by ring]
              apply Real.mul_rpow (div_pos hK hd).le
              unfold elementNorm
              positivity
            simp only [hr]
            apply Summable.of_nonneg_of_le (fun H=>mul_nonneg (norm_nonneg _)
              (mul_nonneg (Real.rpow_nonneg (div_pos hK hd).le _) (Real.rpow_nonneg (by unfold elementNorm;positivity) _))) _ ((show Summable (fun H : NonzeroFrequency=> elementNorm H.val ^(-σ)) by
                  have he (H : NonzeroFrequency) : ‖frequencyWeight (σ:ℂ) H‖= elementNorm H.val ^(-σ) := by
                    have hH : 0<elementNorm H.val := by
                      unfold elementNorm
                      exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr
                        (Ideal.span_singleton_eq_bot.not.mpr H.property))
                    rw [frequencyWeight,Complex.norm_cpow_eq_rpow_re_of_pos hH]
                    simp
                  simpa only [he,Complex.ofReal_re] using frequencyWeight_summable_norm σ hσ).mul_left
                    (Ideal.absNorm (Ideal.span {s}) * Ideal.absNorm (Ideal.span {C.generator*A}) *
                      (K/elementNorm (C.generator*A *s))^(-σ)))
            intro H
            rw [←mul_assoc]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by
                  apply congruenceCoefficient_norm_le _ _ _ hs
                  · intro m
                    exact show ‖calibratedNumerator C A (OAI.GaussianShiftedPartition.representative (C.generator * A) m)‖≤1 by
                        let := ConcreteTraceCRT.finite_quotient_span C.generator_ne_zero
                        let : Fintype (O ⧸ Ideal.span {C.generator}) := Fintype.ofFinite _
                        rw [calibratedNumerator, norm_mul]
                        exact (mul_le_of_le_one_left (norm_nonneg _) (QuadraticInitialBound.norm_finite_character_le_one C.residue _)).trans (OAI.CanonicalRowCompletion.idealRowHom_norm _ _)
                  · intro d
                    exact OAI.CanonicalRowCompletion.idealRowHom_norm _ _)
                (Real.rpow_nonneg (div_pos hK hd).le _)) (Real.rpow_nonneg (by unfold elementNorm;positivity) _))

theorem actualFrequency_mellin (S) (hS : ∀P∈S,P.IsMaximal) (hSne : S.Nonempty)
    (A s) (hA : A≠0) (hs : s≠0)
    (hcop : IsCoprime (calibrationForSet S hS).generator (A*s))
    (W : SchwartzMap ℝ ℂ) (a b) (ha : 0<a)
    (hW : Function.support W⊆Set.Icc a b) (K) (hK : 0<K) (σ) (hσ : 1<σ) :
    let C := calibrationForSet S hS
    ∑'H : O,actualCongruenceCoefficient C A s hA H*
      paperRadialFourier W (K*elementNorm H/elementNorm (C.generator*A *s)) =
      verticalIntegral σ (fun z=>∑'H : NonzeroFrequency,
        actualCongruenceCoefficient C A s hA H.val*
        (K*elementNorm H.val/elementNorm (C.generator*A *s) :ℂ)^(-z)*
          mellin (paperRadialFourier W) z) := by
  dsimp only
  rw [←actualFrequency_mellin_nonzero _ A s hA hs W a b ha hW K hK σ hσ]
  symm
  apply Subtype.val_injective.tsum_eq
    (f:=fun H=>actualCongruenceCoefficient (calibrationForSet S hS) A s hA H*
      paperRadialFourier W (K*elementNorm H/elementNorm ((calibrationForSet S hS).generator*A *s)))
  intro H hH
  exact ⟨⟨H,by
      intro hz
      subst H
      exact hH (by grind [actualCongruenceCoefficient_zero_frequency])⟩,rfl⟩
