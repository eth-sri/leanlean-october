module

public import OAI.NumberTheory.DirichletL.Moments.ReflectionMass

@[expose] public noncomputable section

namespace OAI

open scoped Classical SchwartzMap

namespace SevenEighths.CenteredMomentCommonMaskExpansion

open HeckeFamily CenteredMomentReflectionDeletion CenteredMomentReflectionMass UniqueFactorizationMonoid

section
variable (χ : Character)

def naturalSlot (pool) (β : Ideal O→ℂ) (P)  :=
  (Real.sqrt P:ℂ)⁻¹ * ∑ I∈pool,idealCoeff χ I*β I

lemma deleted_prime (R) (hR : ∀ I∈R,Prime I)
    (I) (hI : Prime I) :
    idealCoeff (χ.excludePrimes R hR) I = if I∈R then 0 else idealCoeff χ I := by
  have h:=deleted_coefficient χ R hR ⟨I,hI.ne_zero⟩
  simpa only [show outside R I ↔ I∉R by
      constructor
      · intro h hi
        exact h I hi dvd_rfl
      · intro h J hj hd
        have he : J=I := (prime_dvd_prime_iff_eq (hR J hj) hI).mp hd
        grind,ite_not] using h

def plainCoefficient (D)  :=
  moebius (∏I∈D,I) *(idealCoeff χ (∏I∈D,I)/ Real.sqrt (Ideal.absNorm (∏I∈D,I)))

end

variable {α : Type*} [DecidableEq α]

section
variable (χ : Character) (R : Finset (Ideal O))

def signedCoefficient (D₁ D₂)
    (J) (pool : α→Finset (Ideal O)) (β : α→Ideal O→ℂ) (P : α→ℝ)  :=
  plainCoefficient χ D₁*plainCoefficient χ D₂*(-1)^J.card*
    ∏i∈J,naturalSlot χ (pool i∩R) (β i) (P i)

theorem simultaneous_deletion
    (hR : ∀ I∈R,Prime I) (W₁ W₂ : 𝓢(ℝ,ℂ)) (X₁ X₂)
    (hX₁ : 0<X₁) (hX₂ : 0<X₂) (F : Finset α)
    (pool) (hp : ∀i∈F,∀I∈pool i,Prime I)
    (β) (P) :
    HeckeDyadic.polynomial (χ.excludePrimes R hR) false W₁ X₁ 0 0 *
      HeckeDyadic.polynomial (χ.excludePrimes R hR) false W₂ X₂ 0 0 *
      ∏i∈F,naturalSlot (χ.excludePrimes R hR) (pool i) (β i) (P i) =
    ∑D₁∈R.powerset,∑D₂∈R.powerset,∑J∈F.powerset,
      signedCoefficient χ R D₁ D₂ J pool β P *
        (HeckeDyadic.polynomial χ false W₁ (X₁/(Ideal.absNorm (∏I∈D₁,I):ℝ)) 0 0 *
         HeckeDyadic.polynomial χ false W₂ (X₂/(Ideal.absNorm (∏I∈D₂,I):ℝ)) 0 0 *
         ∏i∈F\J,naturalSlot χ (pool i) (β i) (P i)) := by
  rw [normalized_finite_deletion_moebius χ R hR W₁ (schwartz_decayTwo W₁) X₁ hX₁,
    normalized_finite_deletion_moebius χ R hR W₂ (schwartz_decayTwo W₂) X₂ hX₂,show ∏i∈F,naturalSlot (χ.excludePrimes R hR) (pool i) (β i) (P i) = ∑J∈F.powerset,(-1)^J.card*(∏i∈J,naturalSlot χ (pool i∩R) (β i) (P i))* ∏i∈F\J,naturalSlot χ (pool i) (β i) (P i) by
        exact (Finset.prod_congr rfl (fun i hi=>show naturalSlot (χ.excludePrimes R hR) (pool i) (β i) (P i) = naturalSlot χ (pool i) (β i) (P i) - naturalSlot χ (pool i ∩R) (β i) (P i) by
            unfold naturalSlot
            rw [←mul_sub,show pool i ∩R=(pool i).filter (fun I=>I∈R) by grind,Finset.sum_filter,←Finset.sum_sub_distrib]
            congr 1
            apply Finset.sum_congr rfl
            grind [deleted_prime])).trans (by
            rw [show ∏i∈F,((fun i=>naturalSlot χ (pool i) (β i) (P i)) i-(fun i=>naturalSlot χ (pool i∩R) (β i) (P i)) i) =∏i∈F,(-(fun i=>naturalSlot χ (pool i∩R) (β i) (P i)) i +(fun i=>naturalSlot χ (pool i) (β i) (P i)) i) by grind,Finset.prod_add]
            simp only [Finset.prod_neg]), Finset.sum_mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro D₁ hD₁
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro D₂ hD₂
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro J hJ
  dsimp only [signedCoefficient,plainCoefficient]
  ring

end

def slotMass (R pool) (β : Ideal O→ℂ) (P)  :=
  (Real.sqrt P)⁻¹ * ∑I∈pool∩R,‖β I‖

lemma plainCoefficient_norm (χ) (D)
    (hD : ∀I∈D,Prime I) : ‖plainCoefficient χ D‖≤weight (∏I∈D,I) := by
  rw [plainCoefficient,subset_product_moebius D hD]
  simp only [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,norm_div,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (div_le_div_of_nonneg_right (idealCoeff_norm_le_one χ _) (Real.sqrt_nonneg _)).trans_eq
    (by simp only [weight,one_div])

section
variable (R : Finset (Ideal O))

lemma one_add_sum_weight :
    1+∑I∈R,weight I≤∏I∈R,(1+weight I) := by
  induction R using Finset.induction_on with
  | empty => simp
  | @insert I R hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi]
    have hw:=weight_nonneg I
    have hs:0≤∑J∈R,weight J:=Finset.sum_nonneg (fun J _=>weight_nonneg J)
    nlinarith

section
variable (hR : ∀I∈R,Prime I)
include hR

lemma deletion_le_euler :
    ∏I∈R,(1+weight I) ≤∏I∈R,localMass I := by
  apply Finset.prod_le_prod₀ (fun I hi=>by linarith [weight_nonneg I])
  intro I hi
  apply (le_div_iff₀ (sub_pos.mpr (prime_weight_lt_one I (hR I hi)))).mpr
  nlinarith [weight_nonneg I]

lemma euler_ge_one :
    1≤∏I∈R,localMass I :=
  (show 1≤∏I∈R,(1+weight I) by
    linarith [Finset.sum_nonneg (s:=R) (fun I _=>weight_nonneg I),one_add_sum_weight R]).trans
    (deletion_le_euler R hR)

end

section
variable (D₁ D₂ : Finset (Ideal O)) (J : Finset α)

def coefficientMajorant
    (pool : α→Finset (Ideal O)) (β : α→Ideal O→ℂ) (P : α→ℝ)  :=
  weight (∏I∈D₁,I)*weight (∏I∈D₂,I)*∏i∈J,slotMass R (pool i) (β i) (P i)

section
variable (b M : α→ℝ)

def uniformMajorant  :=
  weight (∏I∈D₁,I)*weight (∏I∈D₂,I)*
    ∏i∈J, Real.sqrt (max 1 (b i))*M i * ∑I∈R,weight I

omit [DecidableEq α] in
lemma uniformMajorant_nonneg (hM : ∀i∈J,0≤M i) :
    0≤uniformMajorant R D₁ D₂ J b M := by
  apply mul_nonneg (mul_nonneg (weight_nonneg _) (weight_nonneg _))
  exact Finset.prod_nonneg (fun i hi=>mul_nonneg
    (mul_nonneg (Real.sqrt_nonneg _) (hM i hi))
    (Finset.sum_nonneg (fun I _=>weight_nonneg I)))

end

end

end

omit [DecidableEq α] in
lemma signedCoefficient_uniform (χ : Character) (R) (hR : ∀I∈R,Prime I)
    (D₁ D₂) (hD₁ : D₁⊆R) (hD₂ : D₂⊆R) (J : Finset α)
    (pool : α→Finset (Ideal O)) (β : α→Ideal O→ℂ) (P b M : α→ℝ)
    (hp : ∀i∈J,∀I∈pool i,Prime I) (hP : ∀i∈J,0<P i) (hM : ∀i∈J,0≤M i)
    (hβ : ∀i∈J,∀I∈pool i,‖β i I‖≤M i)
    (hs : ∀i∈J,∀I∈pool i,β i I≠0 → (I.absNorm:ℝ)≤b i*P i) :
    ‖signedCoefficient χ R D₁ D₂ J pool β P‖≤uniformMajorant R D₁ D₂ J b M := by
  apply (show ‖signedCoefficient χ R D₁ D₂ J pool β P‖≤coefficientMajorant R D₁ D₂ J pool β P by
      simp only [signedCoefficient,norm_mul,norm_pow,norm_neg,norm_one,one_pow,mul_one,norm_prod]
      apply mul_le_mul
      · exact mul_le_mul (plainCoefficient_norm χ D₁ (fun I hi=>hR I (hD₁ hi)))
          (plainCoefficient_norm χ D₂ (fun I hi=>hR I (hD₂ hi))) (norm_nonneg _) (weight_nonneg _)
      · exact Finset.prod_le_prod₀ (fun i _=>norm_nonneg _) (fun i _=>by
          rw [naturalSlot,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
            abs_of_nonneg (Real.sqrt_nonneg _)]
          apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Real.sqrt_nonneg _))
          apply (norm_sum_le _ _).trans
          apply Finset.sum_le_sum
          intro I hi
          rw [norm_mul]
          exact mul_le_of_le_one_left (norm_nonneg _) (idealCoeff_norm_le_one χ I))
      · positivity
      · exact mul_nonneg (weight_nonneg _) (weight_nonneg _)).trans
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (weight_nonneg _) (weight_nonneg _))
  exact Finset.prod_le_prod₀ (fun i _=>by
      unfold slotMass
      positivity)
    (fun i hi=>by
        have hp := (hp i hi)
        have hP := (hP i hi)
        have hM := (hM i hi)
        have hβ := (hβ i hi)
        have hs := (hs i hi)
        unfold slotMass
        rw [Finset.mul_sum]
        calc
          _≤∑I∈ pool i ∩R, Real.sqrt (max 1 (b i))* M i *weight I :=
            Finset.sum_le_sum (fun I hi=>by
                by_cases hz : (β i) I=0
                · simp only [hz,norm_zero,mul_zero]
                  exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hM) (weight_nonneg _)
                calc
                  _≤_ :=
                    mul_le_mul (by
                        rw [weight,←div_eq_mul_inv,inv_eq_one_div,
                          div_le_div_iff₀ (Real.sqrt_pos.mpr hP) (Real.sqrt_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (hp I (Finset.mem_inter.mp hi).1).ne_zero)))]
                        simpa using by
                            rw [←Real.sqrt_mul (show 0≤max 1 (b i) by positivity)]
                            exact Real.sqrt_le_sqrt (((hs I (Finset.mem_inter.mp hi).1) hz).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hP.le))) (hβ I (Finset.mem_inter.mp hi).1) (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (weight_nonneg _))
                  _=_ := by ring)
          _=_ := (Finset.mul_sum _ _ _).symm
          _≤_ := mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun I hi hn=>weight_nonneg I))
            (mul_nonneg (Real.sqrt_nonneg _) hM))

omit [DecidableEq α] in
lemma uniformMajorant_mass (R : Finset (Ideal O)) (F : Finset α) (b M : α→ℝ) :
    ∑D₁∈R.powerset,∑D₂∈R.powerset,∑J∈F.powerset,uniformMajorant R D₁ D₂ J b M =
      (∏I∈R,(1+weight I))^2*
        ∏i∈F,(1+ Real.sqrt (max 1 (b i))*M i * ∑I∈R,weight I) := by
  simp only [uniformMajorant,←Finset.mul_sum]
  rw [←Finset.prod_one_add]
  simp only [←Finset.sum_mul]
  rw [←Finset.sum_mul_sum,deletion_mass]
  ring
