module

public import OAI.NumberTheory.DirichletL.Moments.CanonicalFirst
public import OAI.NumberTheory.DirichletL.Moments.Scale

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentFirstScale

open CenteredMomentCanonicalFirst CenteredMomentCompleteCommon

local notation "O" => ActualEisensteinCubic.O

variable (I : Ideal O)

def firstNominalScale (J E : Ideal O) (K X)  :=
  Ideal.absNorm E * Ideal.absNorm (Ideal.span {activeConductor I J}) *X^2 /
    (K* Ideal.absNorm (commonPart I J) *(Ideal.absNorm (commonPart J I):ℝ))

theorem norm_pos (hI : I≠0) : 0<(Ideal.absNorm I:ℝ) := by
  exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hI)

variable (J : Ideal O)

theorem active_norm_pos :
    0<(Ideal.absNorm (Ideal.span {activeConductor I J}):ℝ) := by
  apply norm_pos
  exact Ideal.span_singleton_eq_bot.not.mpr (ActualEisensteinCubic.finitePrimeModulus_ne_zero _)

variable (E : Ideal O)

theorem firstNominalScale_pos (hE : E≠0) (K X)
    (hK : 0<K) (hX : 0<X) : 0<firstNominalScale I J E K X := by
  unfold firstNominalScale
  exact div_pos (mul_pos (mul_pos (norm_pos E hE) (active_norm_pos I J)) (sq_pos_of_pos hX))
    (mul_pos (mul_pos hK (norm_pos _ (commonPart_ne_zero I J))) (norm_pos _ (commonPart_ne_zero J I)))

theorem first_kernel_sector_lower (hI : I≠0) (hJ : J≠0) (hE : E≠0)
    (K X H HN Tsec) (hK : 0<K) (hX : 0<X) (hH : 0≤H)
    (hi : Ideal.absNorm I ≤Real.exp HN*X)
    (hj : Ideal.absNorm J ≤Real.exp HN*X)
    (hsec : firstNominalScale I J E K X≤Tsec) :
    Real.exp (-2*HN)/Tsec *H ≤
      K*H/(Ideal.absNorm E * Ideal.absNorm (Ideal.span {activeConductor I J}) *
        Ideal.absNorm (residualPart I J) * Ideal.absNorm (residualPart J I)) := by
  calc
    _ = _ := by rw [show -2*HN=-(2*HN) by ring,Real.exp_neg];ring
    _ ≤ _ :=
      div_le_div_of_nonneg_left hH (mul_pos (Real.exp_pos _) (firstNominalScale_pos I J E hE K X hK hX))
        (mul_le_mul_of_nonneg_left hsec (Real.exp_pos _).le)
    _ ≤ _ := show H/(Real.exp (2*HN)*firstNominalScale I J E K X) ≤ K*H/((Ideal.absNorm E:ℝ)*(Ideal.absNorm (Ideal.span {activeConductor I J}):ℝ)* (Ideal.absNorm (residualPart I J):ℝ)*(Ideal.absNorm (residualPart J I):ℝ)) by
        rw [show K*H/((Ideal.absNorm E:ℝ)*(Ideal.absNorm (Ideal.span {activeConductor I J}):ℝ)* (Ideal.absNorm (residualPart I J):ℝ)*(Ideal.absNorm (residualPart J I):ℝ)) = H/firstNominalScale I J E K X *(X^2/((Ideal.absNorm I:ℝ)*(Ideal.absNorm J:ℝ))) by
            have hc := norm_pos _ (commonPart_ne_zero I J)
            have hd := norm_pos _ (commonPart_ne_zero J I)
            have he := norm_pos E hE
            have hr := active_norm_pos I J
            have ha := norm_pos _ (residualPart_ne_zero I J)
            have hb := norm_pos _ (residualPart_ne_zero J I)
            rw [show (Ideal.absNorm I:ℝ)=(Ideal.absNorm (commonPart I J):ℝ)*(Ideal.absNorm (residualPart I J):ℝ) by exact_mod_cast absNorm_reconstruct I J hI,show (Ideal.absNorm J:ℝ)= Ideal.absNorm (commonPart J I) * Ideal.absNorm (residualPart J I) by exact_mod_cast absNorm_reconstruct J I hJ]
            unfold firstNominalScale
            field_simp]
        have hnJ := norm_pos J hJ
        have hh : Ideal.absNorm I * Ideal.absNorm J ≤Real.exp (2*HN)*X^2 := by
          calc
            _ ≤ _ := mul_le_mul hi hj hnJ.le (by positivity)
            _ = _ := by rw [show 2*HN=HN+HN by ring,Real.exp_add];ring
        calc
          _ = H/firstNominalScale I J E K X *(1/Real.exp (2*HN)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (by
              apply (div_le_div_iff₀ (Real.exp_pos _) (mul_pos (norm_pos I hI) hnJ)).mpr
              linarith) (div_nonneg hH (firstNominalScale_pos I J E hE K X hK hX).le)
