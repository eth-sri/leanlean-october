module

public import OAI.NumberTheory.DirichletL.Moments.DivisorEnergy

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentDivisorTensor
open scoped Classical
open IdealMobiusDivisorSum CenteredMomentDivisorAllocation CenteredMomentDivisorExtraction
variable {ι : Type*} [DecidableEq ι]

variable (D : EisIdeal) (s : Finset ι)

section
variable (a : Allocation D s)

def allocationSign : ℂ :=
  ∏ P : primeSupport D, (-1:ℂ)^((a P).val.card+1)

theorem allocationSign_norm :
    ‖allocationSign D s a‖=1 := by
  simp only [allocationSign,norm_prod,norm_pow,norm_neg,norm_one,one_pow,Finset.prod_const_one]

end

variable (v : ι → EisIdeal) (a : Allocation D s)

theorem allocationTerm_eq_ite :
    allocationTerm D s v a =
      if ∀ i ∈ s, selectedDivisor D s a i∣v i then allocationSign D s a else 0 := by
  by_cases hh : ∀ i ∈ s, selectedDivisor D s a i∣v i
  · rw [ite_eq_left hh]
    unfold allocationTerm allocationSign
    apply Finset.prod_congr rfl
    intro P hP
    have he : (∏ i ∈ (a P).val,if (P:EisIdeal)∣v i then (1:ℂ) else 0)=1 := by
      apply Finset.prod_eq_one
      intro i hi
      have his : i ∈ s := (Finset.mem_powerset.mp <| Finset.mem_of_mem_erase (a P).property) hi
      rw [ite_eq_left <| (Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ P,hi⟩)).trans <| hh i his]
    rw [he,mul_one]
  · rw [ite_eq_right hh]
    by_contra hn
    exact hh fun i _ => selectedDivisor_dvd D s v a hn i

theorem allocationTerm_eq_product :
    allocationTerm D s v a = allocationSign D s a*
      ∏ i ∈ s, if selectedDivisor D s a i∣v i then (1:ℂ) else 0 := by
  rw [allocationTerm_eq_ite]
  by_cases hh : ∀ i ∈ s, selectedDivisor D s a i∣v i
  · rw [ite_eq_left hh,Finset.prod_eq_one fun i hi => by rw [ite_eq_left <| hh i hi],mul_one]
  · rw [ite_eq_right hh]
    push Not at hh
    obtain ⟨i,hi,hnd⟩ := hh
    rw [Finset.prod_eq_zero hi <| by simp only [ite_eq_right hnd],mul_zero]

end OAI.SevenEighths.CenteredMomentDivisorTensor

namespace OAI.SevenEighths.CenteredMomentDivisorSlots
open scoped Classical
open CenteredMomentDivisorAllocation CenteredMomentDivisorExtraction CenteredMomentHeckeExpansion
open CenteredMomentHeckeSlots HeckeFamily
variable {ι : Type*} [DecidableEq ι]

section
variable (η : Character) (m A z : Eis) (t : ℝ) (D P : EisIdeal) (hP : Prime P) (hPD : P∣D)
  (S : EisIdeals) (hS : ∀ I ∈ S, Prime I) (β : EisIdeal → ℂ)
include hP hPD hS

theorem selected_slot_exact :
    rowSlot η m A z S (fun I => if D∣I then β I else 0) t =
      if P ∈ S ∧ D∣P then β P*rowWeight η m A z t P else 0 := by
  rw [rowSlot_eq_weight]
  have hz (I : EisIdeal) (hI : I ∈ S) (hne : I ≠ P) :
      (if D∣I then β I else 0)*rowWeight η m A z t I=0 := by
    simp only [ite_eq_right fun hd => hne (prime_dvd_prime_iff_eq hP (hS I hI) |>.mp <| hPD.trans hd).symm,zero_mul]
  by_cases hmem : P ∈ S
  · rw [Finset.sum_eq_single P hz fun h => h hmem |>.elim]
    grind
  · rw [Finset.sum_eq_zero fun I hI => hz I hI fun he => hmem <| he ▸ hI]
    simp only [hmem,false_and,ite_false]

theorem selected_slot_bound (M : ℝ) (hM : 0 ≤ M) (hβ : ∀ I ∈ S, ‖β I‖ ≤ M) :
    ‖rowSlot η m A z S (fun I => if D∣I then β I else 0) t‖ ≤ M := by
  rw [selected_slot_exact η m A z t D P hP hPD S hS β]
  split_ifs with h
  · rw [norm_mul]
    exact mul_le_mul (hβ P h.1) (row_twisted_coefficient_norm η m A z t P hP.ne_zero)
      (norm_nonneg _) hM |>.trans_eq <| mul_one M
  · simpa using hM

end

theorem selectedDivisor_empty (D : EisIdeal) (s : Finset ι) (a : Allocation D s) (i : ι)
    (he : selectedPrimes D s a i=∅) : selectedDivisor D s a i=1 := by
  simp only [selectedDivisor,he,Finset.prod_empty]

end OAI.SevenEighths.CenteredMomentDivisorSlots

namespace OAI.SevenEighths.CenteredMomentDivisorBoundary
open scoped Classical
variable {ι : Type*} [DecidableEq ι]

theorem divisor_dyad_card (Ds : EisIdeals) (T : ℝ) (hT : 1 ≤ T)
    (hD : ∀ D ∈ Ds,D ≠ 0) (hN : ∀ D ∈ Ds,𝒩 D < 2*T) :
    (Ds.card:ℝ) ≤ 256*T := by
  have h := DescentFiberCost.finite_ideal_count_real Ds (2*T) (by linarith) hD
    fun D hD => hN D hD |>.le
  linarith

end OAI.SevenEighths.CenteredMomentDivisorBoundary

namespace OAI.SevenEighths.CenteredMomentDivisorRectangle
open scoped Classical
open CenteredMomentDivisorAllocation CenteredMomentDivisorExtraction CenteredMomentDivisorTensor
open CenteredMomentHeckeExpansion CenteredMomentMask CenteredMomentRectangle HeckeFamily
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def factorTuple (v : ι → EisIdeal) (I J : EisIdeal) : (ι ⊕ Fin 2) → EisIdeal :=
  Sum.elim v fun j => if j=0 then I else J

section
variable (D : EisIdeal) (a : Allocation D (Finset.univ : Finset (ι ⊕ Fin 2)))

def selectedPlain
    (j : Fin 2) : EisIdeal := selectedDivisor D Finset.univ a <| Sum.inr j

def selectedSlot
    (i : ι) : EisIdeal := selectedDivisor D Finset.univ a <| Sum.inl i

theorem allocationTerm_rectangle (v : ι → EisIdeal) (I J : EisIdeal) :
    allocationTerm D Finset.univ (factorTuple v I J) a =
      allocationSign D Finset.univ a *
        (∏ i,if selectedSlot D a i ∣ v i then (1:ℂ) else 0)*
        (if selectedPlain D a 0 ∣ I then 1 else 0)*
        (if selectedPlain D a 1 ∣ J then 1 else 0) := by
  rw [allocationTerm_eq_product,Fintype.prod_sum_type,Fin.prod_univ_two]
  simp only [factorTuple,Sum.elim_inl,Sum.elim_inr,ite_true,show (1:Fin 2) ≠ 0 by decide,ite_false,
    selectedPlain,selectedSlot]
  simp only [mul_assoc]
  rfl

end

theorem double_selected_reindex (D₁ D₂ : EisIdeal) (h₁ : D₁ ≠ 0) (h₂ : D₂ ≠ 0)
    (F : EisIdeal → EisIdeal → ℂ) :
    (∑' I : EisIdeal,∑' J : EisIdeal,
      (if D₁∣I then (1:ℂ) else 0)*(if D₂∣J then 1 else 0)*F I J) =
      ∑' I : EisIdeal,∑' J : EisIdeal,F (D₁*I) (D₂*J) := by
  have he (I J : EisIdeal) :
      (if D₁∣I then (1:ℂ) else 0)*(if D₂∣J then 1 else 0)*F I J =
        if D₁∣I then (if D₂∣J then F I J else 0) else 0 := by
    split_ifs <;> simp
  simp_rw [he]
  have hi (I : EisIdeal) :
      (∑' J : EisIdeal,if D₁∣I then (if D₂∣J then F I J else 0) else 0) =
        if D₁∣I then (∑' J : EisIdeal,if D₂∣J then F I J else 0) else 0 := by
    split_ifs <;> simp
  simp_rw [hi]
  rw [tsum_ideal_divisible D₁ h₁]
  exact tsum_congr fun I => tsum_ideal_divisible D₂ h₂ <| F <| D₁*I

theorem allocated_rectangle_reindex (η : Character) (m A z : Eis) (t : ℝ)
    (S : ι → EisIdeals) (β : ι → EisIdeal → ℂ)
    (D : EisIdeal) (a : Allocation D (Finset.univ : Finset (ι ⊕ Fin 2)))
    (W₁ W₂ : ℝ → ℂ) (X₁ X₂ Y₁ Y₂ : ℝ) :
    (∑ v : (i : ι) → S i,(∏ i,β i (v i))*
      ∑' I : EisIdeal,∑' J : EisIdeal,
        allocationTerm D Finset.univ (factorTuple (fun i => v i) I J) a *
          rowWeight η m A z t ((∏ i,(v i:EisIdeal))*I*J)*
          idealRectangle W₁ W₂ X₁ X₂ Y₁ Y₂ I J) =
      allocationSign D Finset.univ a *
        rowWeight η m A z t (selectedPlain D a 0*selectedPlain D a 1)*
        ∑ v : (i : ι) → S i,
          (∏ i,if selectedSlot D a i ∣ (v i:EisIdeal) then β i <| v i else 0)*
          ∑' I : EisIdeal,∑' J : EisIdeal,
            rowWeight η m A z t ((∏ i,(v i:EisIdeal))*I*J)*
            idealRectangle W₁ W₂
              (X₁/Ideal.absNorm (selectedPlain D a 0)) (X₂/Ideal.absNorm (selectedPlain D a 1))
              (Y₁/Ideal.absNorm (selectedPlain D a 0)) (Y₂/Ideal.absNorm (selectedPlain D a 1)) I J := by
  let F (v : (i : ι) → S i) (I J : EisIdeal) :=
    rowWeight η m A z t ((∏ i,(v i:EisIdeal))*I*J)*idealRectangle W₁ W₂ X₁ X₂ Y₁ Y₂ I J
  have he (v : (i : ι) → S i) (I J : EisIdeal) :
      allocationTerm D Finset.univ (factorTuple (fun i => v i) I J) a *
          rowWeight η m A z t ((∏ i,(v i:EisIdeal))*I*J)*
          idealRectangle W₁ W₂ X₁ X₂ Y₁ Y₂ I J =
      allocationSign D Finset.univ a * (∏ i,if selectedSlot D a i∣(v i:EisIdeal) then (1:ℂ) else 0)*
        ((if selectedPlain D a 0∣I then (1:ℂ) else 0)*
          (if selectedPlain D a 1∣J then 1 else 0)*F v I J) := by
    rw [allocationTerm_rectangle]
    dsimp only [F]
    ring
  have hint (v : (i : ι) → S i) :
      (∑' I : EisIdeal,∑' J : EisIdeal,
        allocationTerm D Finset.univ (factorTuple (fun i => v i) I J) a *
          rowWeight η m A z t ((∏ i,(v i:EisIdeal))*I*J)*
          idealRectangle W₁ W₂ X₁ X₂ Y₁ Y₂ I J) =
      allocationSign D Finset.univ a * (∏ i,if selectedSlot D a i∣(v i:EisIdeal) then (1:ℂ) else 0)*
        (∑' I : EisIdeal,∑' J : EisIdeal,F v (selectedPlain D a 0*I) (selectedPlain D a 1*J)) := by
    simp_rw [he]
    rw [← double_selected_reindex (selectedPlain D a 0) (selectedPlain D a 1)
      (selectedDivisor_ne_zero D Finset.univ a <| Sum.inr 0)
      (selectedDivisor_ne_zero D Finset.univ a <| Sum.inr 1) <| F v,← tsum_mul_left]
    apply tsum_congr
    intro I
    exact tsum_mul_left
  simp_rw [hint]
  have hβ (v : (i : ι) → S i) :
      (∏ i,β i (v i))*(allocationSign D Finset.univ a*
        (∏ i,if selectedSlot D a i∣(v i:EisIdeal) then (1:ℂ) else 0)) =
      allocationSign D Finset.univ a *
        (∏ i,if selectedSlot D a i∣(v i:EisIdeal) then β i <| v i else 0) := by
    rw [mul_left_comm,← Finset.prod_mul_distrib]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    split_ifs <;> simp
  simp_rw [← mul_assoc]
  simp only [← mul_assoc] at hβ
  simp_rw [hβ]
  simp only [mul_assoc]
  rw [← Finset.mul_sum]
  rw [common_extracted_slot_rectangle η m A z S
    (fun i I => if selectedSlot D a i∣I then β i I else 0) t
    W₁ W₂ X₁ X₂ Y₁ Y₂ (selectedPlain D a 0) <| selectedPlain D a 1]
  simp only [mul_assoc]

end OAI.SevenEighths.CenteredMomentDivisorRectangle

namespace OAI.SevenEighths.CenteredMomentDivisorRows
open scoped Classical
open CenteredMomentDivisorAllocation CenteredMomentDivisorExtraction CenteredMomentDivisorTensor
open CenteredMomentDivisorRectangle CenteredMomentHeckeExpansion CenteredMomentHeckeHeight
open CenteredMomentHeckeSlots CenteredMomentRectangle HeckeFamily
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable (η : Character) (m A z : Eis) (t : ℝ) (S : ι → EisIdeals) (β : ι → EisIdeal → ℂ)
  (D : EisIdeal) (a : Allocation D (Finset.univ : Finset (ι ⊕ Fin 2))) (W₁ W₂ : ℝ → ℂ)

def allocatedRectangle (X₁ X₂ Y₁ Y₂ : ℝ) : ℂ :=
  ∑ v : (i : ι) → S i,(∏ i,β i (v i))*
    ∑' I : EisIdeal,∑' J : EisIdeal,
      allocationTerm D Finset.univ (factorTuple (fun i => v i) I J) a *
        rowWeight η m A z t ((∏ i,(v i:EisIdeal))*I*J)*
        idealRectangle W₁ W₂ X₁ X₂ Y₁ Y₂ I J

variable (b₁ b₂ X₁ X₂ Y₁ Y₂ : ℝ) (hW₁ : Function.support W₁ ⊆ Set.Iic b₁)
  (hW₂ : Function.support W₂ ⊆ Set.Iic b₂) (hX₁ : 0 < X₁) (hX₂ : 0 < X₂) (hY₁ : 0 < Y₁)
  (hY₂ : 0 < Y₂)
include hW₁ hW₂ hX₁ hX₂ hY₁ hY₂

theorem allocatedRectangle_eq_rows :
    allocatedRectangle η m A z t S β D a W₁ W₂ X₁ X₂ Y₁ Y₂ =
      allocationSign D Finset.univ a *
        rowWeight η m A z t (selectedPlain D a 0*selectedPlain D a 1)*
        ((rowTwistedSum η m A z W₁ t (X₁/Ideal.absNorm (selectedPlain D a 0))*
          rowTwistedSum η m A z W₂ t (X₂/Ideal.absNorm (selectedPlain D a 1))-
          rowTwistedSum η m A z W₁ t (Y₁/Ideal.absNorm (selectedPlain D a 0))*
          rowTwistedSum η m A z W₂ t (Y₂/Ideal.absNorm (selectedPlain D a 1)))*
          ∏ i,rowSlot η m A z (S i) (fun I => if selectedSlot D a i∣I then β i I else 0) t) := by
  have hN (j : Fin 2) : (0:ℝ) < Ideal.absNorm (selectedPlain D a j) := by
    exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr
      <| selectedDivisor_ne_zero D Finset.univ a <| Sum.inr j
  unfold allocatedRectangle
  rw [allocated_rectangle_reindex,
    actual_slot_rectangle_sum η m A z S
    (fun i I => if selectedSlot D a i∣I then β i I else 0) t W₁ W₂ b₁ b₂
    _ _ _ _ hW₁ hW₂ (div_pos hX₁ <| hN 0) (div_pos hX₂ <| hN 1)
    (div_pos hY₁ <| hN 0) <| div_pos hY₂ <| hN 1]

theorem allocatedRectangle_norm_le :
    ‖allocatedRectangle η m A z t S β D a W₁ W₂ X₁ X₂ Y₁ Y₂‖ ≤
      ‖rowTwistedSum η m A z W₁ t (X₁/Ideal.absNorm (selectedPlain D a 0))*
        rowTwistedSum η m A z W₂ t (X₂/Ideal.absNorm (selectedPlain D a 1))-
        rowTwistedSum η m A z W₁ t (Y₁/Ideal.absNorm (selectedPlain D a 0))*
        rowTwistedSum η m A z W₂ t (Y₂/Ideal.absNorm (selectedPlain D a 1))‖ *
        ∏ i,‖rowSlot η m A z (S i) (fun I => if selectedSlot D a i∣I then β i I else 0) t‖ := by
  rw [allocatedRectangle_eq_rows η m A z t S β D a W₁ W₂ b₁ b₂ _ _ _ _
    hW₁ hW₂ hX₁ hX₂ hY₁ hY₂,norm_mul,norm_mul,allocationSign_norm,one_mul,norm_mul,norm_prod]
  apply mul_le_of_le_one_left <| mul_nonneg (norm_nonneg _) <| Finset.prod_nonneg fun _ _ => norm_nonneg _
  exact row_twisted_coefficient_norm η m A z t _ <| mul_ne_zero
    (selectedDivisor_ne_zero D Finset.univ a <| Sum.inr 0)
    <| selectedDivisor_ne_zero D Finset.univ a <| Sum.inr 1

end OAI.SevenEighths.CenteredMomentDivisorRows
