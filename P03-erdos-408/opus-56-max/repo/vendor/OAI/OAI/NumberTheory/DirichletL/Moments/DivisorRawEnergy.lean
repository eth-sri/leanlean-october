module

public import OAI.NumberTheory.DirichletL.Moments.DivisorRaw

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.CenteredMomentDivisorRawEnergy

open CenteredMomentDivisorAllocation CenteredMomentDivisorRectangle CenteredMomentDivisorRows CenteredMomentDivisorRaw CenteredMomentHeckeSlots CenteredMomentHeckeHeight HeckeFamily

local notation "O" => ActualEisensteinCubic.O

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem normalized_norm_sq (T) (hT : 0 < T) (x : ℂ) :
    ‖(Real.sqrt T:ℂ)⁻¹*x‖^2=‖x‖^2/T := by
  rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_pow,inv_pow,
    Real.sq_sqrt hT.le]
  ring

variable (η : Character) (m A z : O) (t : ℝ) (S : ι → Finset (Ideal O))

def residualCenteredRow (β : ι → Ideal O → ℂ) (P : ι → ℝ)
    (D) (a : Allocation D (Finset.univ : Finset (ι ⊕ Fin 2)))
    (W₁ W₂) (X₁ X₂ Y₁ Y₂ T)  :=
  centeredSlotRow η m A z W₁ W₂
    (fun i : liveIndices D a => S i) (fun i : liveIndices D a => β i)
    (fun i : liveIndices D a => P i) t
    (X₁/Ideal.absNorm (selectedPlain D a 0)) (X₂/Ideal.absNorm (selectedPlain D a 1))
    (Y₁/Ideal.absNorm (selectedPlain D a 0)) (Y₂/Ideal.absNorm (selectedPlain D a 1))
    (T/selectedNorm D a)

theorem allocated_raw_energy (hS : ∀ i,∀ I∈S i,Prime I)
    (β) (M P : ι → ℝ) (hM : ∀ i,0 ≤ M i) (hP : ∀ i,0 < P i)
    (hβ : ∀ i,∀ I∈S i,‖β i I‖ ≤ M i)
    (D) (a)
    (W₁ W₂) (b₁ b₂ X₁ X₂ Y₁ Y₂ T)
    (hW₁ : Function.support W₁ ⊆ Set.Iic b₁) (hW₂ : Function.support W₂ ⊆ Set.Iic b₂)
    (hX₁ : 0 < X₁) (hX₂ : 0 < X₂) (hY₁ : 0 < Y₁) (hY₂ : 0 < Y₂) (hT : 0 < T) :
    ‖(Real.sqrt (T*∏ i,P i):ℂ)⁻¹*
        allocatedRectangle η m A z t S β D a W₁ W₂ X₁ X₂ Y₁ Y₂‖^2 ≤
      (∏ i∈frozenIndices D a,M i)^2/formalReductionFactor D a P *
        ‖residualCenteredRow η m A z t S β P D a W₁ W₂ X₁ X₂ Y₁ Y₂ T‖^2 := by
  let R : ℂ :=
    rowTwistedSum η m A z W₁ t (X₁/Ideal.absNorm (selectedPlain D a 0))*
      rowTwistedSum η m A z W₂ t (X₂/Ideal.absNorm (selectedPlain D a 1))-
    rowTwistedSum η m A z W₁ t (Y₁/Ideal.absNorm (selectedPlain D a 0))*
      rowTwistedSum η m A z W₂ t (Y₂/Ideal.absNorm (selectedPlain D a 1))
  let L : ℂ := R*∏ i∈liveIndices D a,rowSlot η m A z (S i) (β i) t
  have htotal : 0 < T*∏ i,P i := mul_pos hT (Finset.prod_pos (fun i _ => hP i))
  rw [normalized_norm_sq _ htotal,show ‖residualCenteredRow η m A z t S β P D a W₁ W₂ X₁ X₂ Y₁ Y₂ T‖^2 = ‖L‖^2/rawRemaining D a T P by
      unfold residualCenteredRow centeredSlotRow
      rw [Finset.prod_coe_sort (liveIndices D a) P,
        Finset.prod_coe_sort (liveIndices D a) (fun i => rowSlot η m A z (S i) (β i) t)]
      exact normalized_norm_sq _ (mul_pos (div_pos hT (selectedNorm_pos D a))
            (Finset.prod_pos (fun i _ => hP i))) L]
  calc
    _ ≤ _ :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (show ‖allocatedRectangle η m A z t S β D a W₁ W₂ X₁ X₂ Y₁ Y₂‖ ≤ (∏ i∈frozenIndices D a,M i)*‖L‖ by
          apply (show ‖allocatedRectangle η m A z t S β D a W₁ W₂ X₁ X₂ Y₁ Y₂‖ ≤ ‖rowTwistedSum η m A z W₁ t (X₁/Ideal.absNorm (selectedPlain D a 0))* rowTwistedSum η m A z W₂ t (X₂/Ideal.absNorm (selectedPlain D a 1))- rowTwistedSum η m A z W₁ t (Y₁/Ideal.absNorm (selectedPlain D a 0))* rowTwistedSum η m A z W₂ t (Y₂/Ideal.absNorm (selectedPlain D a 1))‖ * ∏ i,‖rowSlot η m A z (S i) (fun I => if selectedSlot D a i∣I then β i I else 0) t‖ by
              rw [show allocatedRectangle η m A z t S β D a W₁ W₂ X₁ X₂ Y₁ Y₂ = OAI.SevenEighths.CenteredMomentDivisorTensor.allocationSign D Finset.univ a * OAI.SevenEighths.CenteredMomentHeckeExpansion.rowWeight η m A z t (selectedPlain D a 0*selectedPlain D a 1)* ((rowTwistedSum η m A z W₁ t (X₁/Ideal.absNorm (selectedPlain D a 0))* rowTwistedSum η m A z W₂ t (X₂/Ideal.absNorm (selectedPlain D a 1))- rowTwistedSum η m A z W₁ t (Y₁/Ideal.absNorm (selectedPlain D a 0))* rowTwistedSum η m A z W₂ t (Y₂/Ideal.absNorm (selectedPlain D a 1)))* ∏ i,rowSlot η m A z (S i) (fun I => if selectedSlot D a i∣I then β i I else 0) t) by
                  have hN (j : Fin 2) : (0:ℝ) < Ideal.absNorm (selectedPlain D a j) := by
                    exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr
                      (OAI.SevenEighths.CenteredMomentDivisorExtraction.selectedDivisor_ne_zero D Finset.univ a (Sum.inr j)))
                  unfold allocatedRectangle
                  rw [allocated_rectangle_reindex]
                  rw [OAI.SevenEighths.CenteredMomentHeckeExpansion.actual_slot_rectangle_sum η m A z S
                    (fun i I => if selectedSlot D a i∣I then β i I else 0) t W₁ W₂ b₁ b₂
                    _ _ _ _ hW₁ hW₂ (div_pos hX₁ (hN 0)) (div_pos hX₂ (hN 1))
                    (div_pos hY₁ (hN 0)) (div_pos hY₂ (hN 1))],norm_mul,norm_mul,OAI.SevenEighths.CenteredMomentDivisorTensor.allocationSign_norm,one_mul,norm_mul,norm_prod]
              apply mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (Finset.prod_nonneg (fun _ _ => norm_nonneg _)))
              exact row_twisted_coefficient_norm η m A z t _ (mul_ne_zero
                (OAI.SevenEighths.CenteredMomentDivisorExtraction.selectedDivisor_ne_zero D Finset.univ a (Sum.inr 0))
                (OAI.SevenEighths.CenteredMomentDivisorExtraction.selectedDivisor_ne_zero D Finset.univ a (Sum.inr 1)))).trans
          rw [norm_mul,norm_prod]
          linarith [mul_le_mul_of_nonneg_left (show ∏ i,‖rowSlot η m A z (S i) (fun I => if selectedSlot D a i∣I then β i I else 0) t‖ ≤ (∏ i∈frozenIndices D a,M i)*∏ i∈liveIndices D a,‖rowSlot η m A z (S i) (β i) t‖ by
              rw [← split_slot_product D a]
              apply mul_le_mul
              · apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
                intro i hi
                obtain ⟨P,hP⟩ := (Finset.mem_filter.mp hi).2
                exact OAI.SevenEighths.CenteredMomentDivisorSlots.selected_slot_bound η m A z t (selectedSlot D a i) P
                  (IdealMobiusDivisorSum.support_prime P.property) (Finset.dvd_prod_of_mem _ hP)
                  (S i) (hS i) (β i) (M i) (hM i) (hβ i)
              · apply le_of_eq
                apply Finset.prod_congr rfl
                grind [selected_live_slot]
              · positivity
              · exact Finset.prod_nonneg (fun i _ => hM i)) (norm_nonneg R)]) 2) htotal.le
    _ = _ := by
      rw [← raw_scale_identity D a T P,mul_pow]
      ring
