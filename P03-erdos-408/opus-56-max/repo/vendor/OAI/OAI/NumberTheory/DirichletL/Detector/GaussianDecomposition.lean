module

public import OAI.NumberTheory.DirichletL.Detector.GaussianWindows

public section

namespace OAI.SevenEighths.ProbePhysical

open ProbeCompleted CompletedGauss

local notation "O" => ActualEisensteinCubic.O

local notation "Id" => Ideal O

section
variable {α : Type*} (a : α→ℂ) (N : α→ℝ) (ha : Summable a) (hN : ∀p,a p≠0→1≤N p)
include ha hN

lemma annular_reassembly_summable :
    Summable (fun q : α×ℕ=>gaussianAnnulus (N q.1/ 2 ^q.2)*a q.1) := by
  have hs (p : α) : HasSum (fun j : ℕ=>‖gaussianAnnulus (N p/(2:ℝ)^j)*a p‖) ‖a p‖ := by
    by_cases hp : a p=0
    · simp only [hp,mul_zero,norm_zero]
      exact hasSum_zero
    · simpa only [norm_mul,one_mul] using (show HasSum (fun j : ℕ=>‖gaussianAnnulus (N p /(2:ℝ)^j)‖) 1 by
        simpa only [gaussianAnnulus_norm,Complex.one_re] using
          Complex.hasSum_re (gaussianAnnulus_partition (N p) (hN p hp))).mul_right ‖a p‖
  apply Summable.of_norm
  exact (summable_prod_of_nonneg (fun _=>norm_nonneg _)).mpr ⟨fun p=>(hs p).summable,by simpa only [fun p=>(hs p).tsum_eq] using ha.norm⟩

lemma annular_reassembly :
    ∑'j : ℕ,∑'p : α,gaussianAnnulus (N p/ 2 ^j)*a p =∑'p,a p := by
  rw [Summable.tsum_comm (f:=fun p=>fun j=>gaussianAnnulus (N p/2^j)*a p)
    (annular_reassembly_summable a N ha hN)]
  apply tsum_congr
  intro p
  by_cases hp : a p=0
  · simp [hp]
  · simpa  using ((gaussianAnnulus_partition (N p) (hN p hp)).mul_right (a p)).tsum_eq

end

variable (S : Finset Id) (D : Id) (Ψ : O→*ℂ)

section
variable (Z : ℝ)

lemma gaussian_dyadic_correctedSummand (hZ : 0<Z) (j) (I J) :
    correctedSummand S D Ψ (gaussianDyadicProfile Z j) (2 ^j) I J=
      gaussianAnnulus (Ideal.absNorm I * Ideal.absNorm J ^3/ 2 ^j)*
        correctedSummand S D Ψ gaussianCompletedProfile Z I J := by
  by_cases hI : I=0
  · subst I
    simp [correctedSummand,markedSummand,summand]
  by_cases hJ : J=0
  · subst J
    simp [correctedSummand,markedSummand,summand]
  have hN := mul_pos (show (0:ℝ)<Ideal.absNorm I by exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hI)) (pow_pos (show (0:ℝ)<Ideal.absNorm J by exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hJ)) 3)
  unfold correctedSummand markedSummand summand
  rw [gaussianDyadicProfile_Vstar _ _ _ (div_pos hN (by positivity)),
    gaussianCompleted_Vstar _ (div_pos hN hZ)]
  have he : 2^j*(Ideal.absNorm I * Ideal.absNorm J ^3/2^j)/Z=
      Ideal.absNorm I * Ideal.absNorm J ^3/Z := by
    field_simp
  grind

lemma gaussian_correctedSummand_norm_ge_one (I J)
    (h : correctedSummand S D Ψ gaussianCompletedProfile Z I J≠0) :
    1≤ Ideal.absNorm I *(Ideal.absNorm J:ℝ)^3 := by
  exact_mod_cast one_le_mul_of_one_le_of_one_le (Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr (by
          intro he
          subst I
          simp [correctedSummand,markedSummand,summand] at h))) (one_le_pow₀ (Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr (by
          intro he
          subst J
          simp [correctedSummand,markedSummand,summand] at h))))

end

theorem correctedGaussian_eq_tsum_dyadic
    (hΨ : ∀n,‖Ψ n‖≤1) (Z) (hZ : 0<Z) :
    correctedCompletedT S D Ψ gaussianCompletedProfile Z=
      ∑'j : ℕ,correctedCompletedT S D Ψ (gaussianDyadicProfile Z j) (2 ^j) := by
  unfold correctedCompletedT
  simp_rw [gaussian_dyadic_correctedSummand S D Ψ Z hZ]
  exact (annular_reassembly _ _ (gaussian_correctedSummand_summable S D Ψ hΨ Z hZ)
    (fun p=>gaussian_correctedSummand_norm_ge_one S D Ψ Z p.1 p.2)).symm
