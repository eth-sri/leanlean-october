module

public import OAI.NumberTheory.DirichletL.Moments.HeckeHeight

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentHeckeSlots

open HeckeFamily CenteredMomentHeckeHeight CenteredMomentCounting CenteredMomentTwist

local notation "O" => ActualEisensteinCubic.O

section
variable (η : Character) (m A z : O)

def rowSlot (S)
    (β : Ideal O → ℂ) (t : ℝ)  :=
  ∑ P ∈ S, β P * (idealCoeff η P * CanonicalRowCompletion.idealRowHom (m^6*(A*z)) P) *
    Ideal.absNorm P ^(Complex.I*t)

theorem row_twisted_coefficient_norm (t : ℝ)
    (P : Ideal O) (hP : P ≠ 0) :
    ‖ idealCoeff η P * CanonicalRowCompletion.idealRowHom (m^6*(A*z)) P *
      (Ideal.absNorm P:ℂ)^(Complex.I*t)‖ ≤ 1 := by
  have hn : 0 < (Ideal.absNorm P:ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hP)
  rw [norm_mul, norm_mul, show (Ideal.absNorm P:ℂ)=(Ideal.absNorm P:ℝ) by simp,
    norm_real_imaginary_power _ t hn, mul_one]
  exact (mul_le_of_le_one_left (norm_nonneg _) (idealCoeff_norm_le_one η P)).trans
    (CanonicalRowCompletion.idealRowHom_norm _ _)

theorem rowSlot_bound (S)
    (β) (t H M : ℝ) (hH : 0 ≤ H) (hM : 0 ≤ M)
    (hβ : ∀ P ∈ S, ‖β P‖ ≤ M)
    (hN : ∀ P ∈ S, β P ≠ 0 → (Ideal.absNorm P:ℝ) ≤ H) :
    ‖rowSlot η m A z S β t‖ ≤ 128*M*H := by
  let f : Ideal O → ℂ := fun P => if P ∈ S then
    β P * (idealCoeff η P * CanonicalRowCompletion.idealRowHom (m^6*(A*z)) P) *
      Ideal.absNorm P ^(Complex.I*t) else 0
  have hf0 : f 0=0 := by grind
  rw [← show ∑' P, f P =rowSlot η m A z S β t by
      rw [tsum_eq_sum (s := S) (fun P hP => by grind)]
      unfold rowSlot
      exact Finset.sum_congr rfl (fun P hP => by grind)]
  exact norm_tsum_ideal_ball f H M hH hM hf0 (by
      intro P
      by_cases hP : P ∈ S
      · by_cases hP0 : P=0
        · rwa [hP0,hf0,norm_zero]
        · dsimp only [f]; rw [ite_eq_left hP, mul_assoc, norm_mul]
          exact (mul_le_mul (hβ P hP) (row_twisted_coefficient_norm η m A z t P hP0)
            (norm_nonneg _) hM).trans_eq (mul_one M)
      · simp only [f,ite_eq_right hP,norm_zero]; exact hM) (by grind)

end

variable {ι : Type*} [Fintype ι]

theorem whole_product_normalization (R : ℂ) (q : ι → ℂ) (k p : ι → ℝ)
    (D T L) (hD : 0 ≤ D) (hT : 0 < T) (hL : 0 < L)
    (_hk : ∀ i, 0 ≤ k i) (hp : ∀ i, 0 < p i)
    (hq : ∀ i, ‖q i‖ ≤ k i*p i)
    (hR : ‖(Real.sqrt T:ℂ)⁻¹*R‖ ≤ D*(Real.sqrt T/L)) :
    ‖(Real.sqrt (T*∏ i,p i):ℂ)⁻¹*(R*∏ i,q i)‖ ≤
      D*(∏ i,k i)*(Real.sqrt (T*∏ i,p i)/L) := by
  have hsT := Real.sqrt_pos.2 hT
  have hsTP := Real.sqrt_pos.2 (mul_pos hT (show 0 < ∏ i,p i from Finset.prod_pos (fun i _ => hp i)))
  rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hsT.le] at hR
  rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hsTP.le,norm_mul]
  calc
    _ ≤ _ :=
      mul_le_mul_of_nonneg_left (mul_le_mul (show ‖R‖ ≤ D*T/L by
          have h := mul_le_mul_of_nonneg_left hR hsT.le
          rw [← mul_assoc,mul_inv_cancel₀ hsT.ne',one_mul] at h
          grind) (show ‖∏ i,q i‖ ≤ (∏ i,k i)* ∏ i,p i by
          rw [norm_prod,← Finset.prod_mul_distrib]
          exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hq i)) (norm_nonneg _) (by positivity)) (inv_nonneg.mpr hsTP.le)
    _ = _ := by
      grind

def centeredSlotRow (η) (m A z) (W₁ W₂)
    (S : ι → Finset (Ideal O)) (β : ι → Ideal O → ℂ)
    (p : ι → ℝ) (t X₁ X₂ Y₁ Y₂ T)  :=
  (Real.sqrt (T*∏ i,p i):ℂ)⁻¹ *
    ((rowTwistedSum η m A z W₁ t X₁*rowTwistedSum η m A z W₂ t X₂-
      rowTwistedSum η m A z W₁ t Y₁*rowTwistedSum η m A z W₂ t Y₂)*
      ∏ i,rowSlot η m A z (S i) (β i) t)
