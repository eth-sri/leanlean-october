module

public import OAI.NumberTheory.DirichletL.Detector.GaussianTuple

public section

namespace OAI.SevenEighths.ProbePhysical

open ProbeCompleted ProbeRow CompletedGauss CubicEisenstein FourierBridge

local notation "O" => ActualEisensteinCubic.O

local notation "Id" => Ideal O

lemma gaussianAnnulus_norm_le_one (y) : ‖gaussianAnnulus y‖≤1 := by
  rw [gaussianAnnulus_norm]
  change Real.smoothTransition (2-y)-Real.smoothTransition (2-2*y)≤1
  linarith [Real.smoothTransition.le_one (2-y),Real.smoothTransition.nonneg (2-2*y)]

lemma gaussianAnnulus_scaled_square (N T) (hN : 0<N) (hT : 0<T) :
    N^2*‖gaussianAnnulus (N/T)‖≤4*T^2 := by
  by_cases hz : gaussianAnnulus (N/T)=0
  · rw [hz,norm_zero,mul_zero]
    positivity
  have hn' : N<2*T := (div_lt_iff₀ hT).mp (by
      by_contra hh
      exact hz (gaussianAnnulus_large _ (le_of_not_gt hh)))
  calc
    _ ≤ _ := mul_le_of_le_one_right (sq_nonneg _) (gaussianAnnulus_norm_le_one _)
    _ ≤ _ := by nlinarith

lemma gaussianFixedWindow_summand_crude (S) (D) (Ψ)
    (hΨ : ∀n,‖Ψ n‖≤1) (T t) (hT : 0<T) (I J) :
    ‖correctedSummand S D Ψ (CompletedHeight.normTwistedSource gaussianFixedWindow t) T I J‖≤
      4*T^2*rowMajorant 2 (I,J) := by
  by_cases hI : I=0
  · subst I
    simp only [correctedSummand,markedSummand,summand_zero_left,mul_zero,norm_zero]
    unfold rowMajorant
    positivity
  by_cases hJ : J=0
  · subst J
    simp only [correctedSummand,markedSummand,summand_zero_right,mul_zero,norm_zero]
    unfold rowMajorant
    positivity
  have hi : 0<Ideal.absNorm I := by
    exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hI)
  have hj : 0<Ideal.absNorm J := by
    exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hJ)
  have hN : 0< Ideal.absNorm I *(Ideal.absNorm J:ℝ)^3 := by positivity
  rw [show correctedSummand S D Ψ (CompletedHeight.normTwistedSource gaussianFixedWindow t) T I J= spectralSummand S D Ψ 2 I J* ((((Ideal.absNorm I:ℝ)*(Ideal.absNorm J:ℝ)^3:ℝ):ℂ)^2* (gaussianAnnulus ((Ideal.absNorm I:ℝ)*(Ideal.absNorm J:ℝ)^3/T)* logPhase t (Real.log ((Ideal.absNorm I:ℝ)*(Ideal.absNorm J:ℝ)^3/T)))) by
      have hi : (0:ℝ)<Ideal.absNorm I := by
        exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hI)
      have hj : (0:ℝ)<Ideal.absNorm J := by
        exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hJ)
      have hic : Ideal.absNorm I ≠0 := by exact_mod_cast hi.ne'
      have hjc : Ideal.absNorm J ≠0 := by exact_mod_cast hj.ne'
      unfold correctedSummand markedSummand CompletedGauss.summand spectralSummand fullIdealWeight
      rw [gaussianFixedWindow_Vstar_twist t _ (div_pos (mul_pos hi (pow_pos hj 3)) hT)]
      simp only [ite_eq_right hI,ite_eq_right hJ]
      norm_num only [show 3*2=6 by norm_num,Complex.cpow_neg,Complex.cpow_ofNat]
      push_cast
      field_simp,
    norm_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hN,
    norm_mul,logPhase_norm,mul_one]
  exact (mul_le_mul (by
      simpa  using
        spectralSummand_vertical_bound S D Ψ hΨ 2 0 (I,J)) (gaussianAnnulus_scaled_square _ T hN hT) (by positivity) (by unfold rowMajorant;positivity)).trans_eq (by ring)
