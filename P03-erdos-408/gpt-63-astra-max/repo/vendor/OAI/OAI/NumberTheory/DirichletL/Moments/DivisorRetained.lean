module

public import OAI.NumberTheory.DirichletL.Moments.DivisorRows
public import Mathlib.Algebra.FiniteSupport.Basic
public import OAI.NumberTheory.DirichletL.Moments.RetainedProfile

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentDivisorFullMask
open scoped Classical
open CenteredMomentDivisorAllocation CenteredMomentDivisorRectangle CenteredMomentDivisorRows
open CenteredMomentHeckeExpansion CenteredMomentRectangle HeckeFamily

theorem annular_hasFiniteSupport (W : ℝ → ℂ) (b X : ℝ) (hX : 0 < X)
    (hs : Function.support W ⊆ Set.Iic b) :
    (fun I : EisIdeal => W <| 𝒩 I/X).HasFiniteSupport := by
  apply Ideal.finite_setOfPred_absNorm_le (S := Eis) (Nat.ceil <| b*X) |>.subset
  intro I hI
  exact_mod_cast div_le_iff₀ hX |>.mp (hs hI) |>.trans <| Nat.le_ceil <| b*X

theorem rectangle_hasFiniteSupport (W₁ W₂ : ℝ → ℂ) (b₁ b₂ X₁ X₂ Y₁ Y₂ : ℝ)
    (hW₁ : Function.support W₁ ⊆ Set.Iic b₁) (hW₂ : Function.support W₂ ⊆ Set.Iic b₂)
    (hX₁ : 0 < X₁) (hX₂ : 0 < X₂) (hY₁ : 0 < Y₁) (hY₂ : 0 < Y₂) :
    (fun v : EisIdeal × EisIdeal => idealRectangle W₁ W₂ X₁ X₂ Y₁ Y₂ v.1 v.2).HasFiniteSupport := by
  have h₁ := annular_hasFiniteSupport W₁ b₁ X₁ hX₁ hW₁ |>.union
    <| annular_hasFiniteSupport W₁ b₁ Y₁ hY₁ hW₁
  apply h₁.prod (annular_hasFiniteSupport W₂ b₂ X₂ hX₂ hW₂ |>.union
    <| annular_hasFiniteSupport W₂ b₂ Y₂ hY₂ hW₂) |>.subset
  intro v hv
  constructor
  · by_contra hn
    simp only [Set.mem_union,Function.mem_support,not_or,not_not] at hn
    exact hv <| by simp only [idealRectangle,hn.1,hn.2,zero_mul,sub_self]
  · by_contra hn
    simp only [Set.mem_union,Function.mem_support,not_or,not_not] at hn
    exact hv <| by simp only [idealRectangle,hn.1,hn.2,mul_zero,sub_self]

theorem rectangle_tsum_sum {α : Type*} [Fintype α]
    (f : α → EisIdeal → EisIdeal → ℂ)
    (W₁ W₂ : ℝ → ℂ) (b₁ b₂ X₁ X₂ Y₁ Y₂ : ℝ)
    (hW₁ : Function.support W₁ ⊆ Set.Iic b₁) (hW₂ : Function.support W₂ ⊆ Set.Iic b₂)
    (hX₁ : 0 < X₁) (hX₂ : 0 < X₂) (hY₁ : 0 < Y₁) (hY₂ : 0 < Y₂) :
    (∑' I : EisIdeal,∑' J : EisIdeal,
      ∑ a, f a I J*idealRectangle W₁ W₂ X₁ X₂ Y₁ Y₂ I J) =
      ∑ a,∑' I : EisIdeal,∑' J : EisIdeal,f a I J*idealRectangle W₁ W₂ X₁ X₂ Y₁ Y₂ I J := by
  have hs (a : α) : Summable fun v : EisIdeal × EisIdeal =>
      f a v.1 v.2*idealRectangle W₁ W₂ X₁ X₂ Y₁ Y₂ v.1 v.2 :=
    summable_of_hasFiniteSupport <| rectangle_hasFiniteSupport W₁ W₂ b₁ b₂ X₁ X₂ Y₁ Y₂
      hW₁ hW₂ hX₁ hX₂ hY₁ hY₂ |>.mul_right _
  have hi (I : EisIdeal) := Summable.tsum_finsetSum fun a (_ : a ∈ Finset.univ) => hs a |>.prod_factor I
  simp_rw [hi]
  exact Summable.tsum_finsetSum fun a (_ : a ∈ Finset.univ) => hs a |>.prod

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem factorTuple_product (v : ι → EisIdeal) (I J : EisIdeal) :
    (∏ i,factorTuple v I J i)=(∏ i,v i)*I*J := by
  rw [Fintype.prod_sum_type,Fin.prod_univ_two]
  simp only [factorTuple,Sum.elim_inl,Sum.elim_inr,ite_true,
    show (1:Fin 2) ≠ 0 by decide,ite_false,mul_assoc]

theorem full_mask_eq_allocated_rectangles (η : Character) (m A z : Eis) (t : ℝ)
    (S : ι → EisIdeals) (β : ι → EisIdeal → ℂ) (D : EisIdeal) (hD : Squarefree D)
    (W₁ W₂ : ℝ → ℂ) (b₁ b₂ X₁ X₂ Y₁ Y₂ : ℝ)
    (hW₁ : Function.support W₁ ⊆ Set.Iic b₁) (hW₂ : Function.support W₂ ⊆ Set.Iic b₂)
    (hX₁ : 0 < X₁) (hX₂ : 0 < X₂) (hY₁ : 0 < Y₁) (hY₂ : 0 < Y₂) :
    (∑ v : (i : ι) → S i,(∏ i,β i (v i))*
      ∑' I : EisIdeal,∑' J : EisIdeal,
        (if D∣(∏ i,(v i:EisIdeal))*I*J then (1:ℂ) else 0)*
          rowWeight η m A z t ((∏ i,(v i:EisIdeal))*I*J)*
          idealRectangle W₁ W₂ X₁ X₂ Y₁ Y₂ I J) =
      ∑ a : Allocation D (Finset.univ : Finset (ι ⊕ Fin 2)),
        allocatedRectangle η m A z t S β D a W₁ W₂ X₁ X₂ Y₁ Y₂ := by
  have he (v : (i : ι) → S i) (I J : EisIdeal) :
      (if D∣(∏ i,(v i:EisIdeal))*I*J then (1:ℂ) else 0) =
        ∑ a : Allocation D (Finset.univ : Finset (ι ⊕ Fin 2)),
          allocationTerm D Finset.univ (factorTuple (fun i => v i) I J) a := by
    rw [← factorTuple_product]
    exact squarefree_mask_allocation D hD Finset.univ _
  simp_rw [he,Finset.sum_mul]
  simp_rw [rectangle_tsum_sum _ W₁ W₂ b₁ b₂ X₁ X₂ Y₁ Y₂ hW₁ hW₂ hX₁ hX₂ hY₁ hY₂]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  rfl

end OAI.SevenEighths.CenteredMomentDivisorFullMask

namespace OAI.SevenEighths.CenteredMomentDivisorRaw
open scoped Classical
open CenteredMomentDivisorAllocation CenteredMomentDivisorExtraction CenteredMomentDivisorSlots
open CenteredMomentDivisorRectangle CenteredMomentHeckeSlots HeckeFamily
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section
variable (D : EisIdeal) (a : Allocation D (Finset.univ : Finset (ι ⊕ Fin 2)))

def frozenIndices : Finset ι :=
  Finset.univ.filter fun i => selectedPrimes D Finset.univ a (Sum.inl i) |>.Nonempty

def liveIndices : Finset ι :=
  Finset.univ.filter fun i => ¬(selectedPrimes D Finset.univ a <| Sum.inl i).Nonempty

end

theorem split_slot_product {M : Type*} [CommMonoid M] (D : EisIdeal)
    (a : Allocation D (Finset.univ : Finset (ι ⊕ Fin 2))) (f : ι → M) :
    (∏ i∈frozenIndices D a,f i)*(∏ i∈liveIndices D a,f i)=∏ i,f i :=
  Finset.prod_filter_mul_prod_filter_not _ _ _

section
variable (η : Character) (m A z : Eis) (t : ℝ) (D : EisIdeal)
  (a : Allocation D (Finset.univ : Finset (ι ⊕ Fin 2)))

theorem selected_live_slot
    (i : ι) (hi : i ∈ liveIndices D a) (S : EisIdeals) (β : EisIdeal → ℂ) :
    rowSlot η m A z S (fun I => if selectedSlot D a i∣I then β I else 0) t =
      rowSlot η m A z S β t := by
  simp only [selectedSlot,selectedDivisor_empty D Finset.univ a (Sum.inl i)
    <| Finset.not_nonempty_iff_eq_empty.mp (Finset.mem_filter.mp hi).2,one_dvd,ite_true]

theorem selected_frozen_slot_bound
    (i : ι) (hi : i ∈ frozenIndices D a) (S : EisIdeals)
    (hS : ∀ I∈S,Prime I) (β : EisIdeal → ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hβ : ∀ I∈S,‖β I‖ ≤ M) :
    ‖rowSlot η m A z S (fun I => if selectedSlot D a i∣I then β I else 0) t‖ ≤ M := by
  obtain ⟨P,hP⟩ := Finset.mem_filter.mp hi |>.2
  exact selected_slot_bound η m A z t (selectedSlot D a i) P
    (IdealMobiusDivisorSum.support_prime P.property) (Finset.dvd_prod_of_mem _ hP)
    S hS β M hM hβ

theorem selected_slot_product_bound
    (S : ι → EisIdeals) (hS : ∀ i,∀ I∈S i,Prime I)
    (β : ι → EisIdeal → ℂ) (M : ι → ℝ) (hM : ∀ i,0 ≤ M i)
    (hβ : ∀ i,∀ I∈S i,‖β i I‖ ≤ M i) :
    (∏ i,‖rowSlot η m A z (S i) (fun I => if selectedSlot D a i∣I then β i I else 0) t‖) ≤
      (∏ i∈frozenIndices D a,M i)*∏ i∈liveIndices D a,‖rowSlot η m A z (S i) (β i) t‖ := by
  rw [← split_slot_product D a]
  apply mul_le_mul
  · apply Finset.prod_le_prod₀ fun _ _ => norm_nonneg _
    intro i hi
    exact selected_frozen_slot_bound η m A z t D a i hi (S i) (hS i) (β i) (M i) (hM i) <| hβ i
  · apply le_of_eq
    apply Finset.prod_congr rfl
    intro i hi
    rw [selected_live_slot η m A z t D a i hi]
  · positivity
  · exact Finset.prod_nonneg fun i _ => hM i

end

variable (D : EisIdeal) (a : Allocation D (Finset.univ : Finset (ι ⊕ Fin 2)))

def selectedNorm : ℝ :=
  𝒩 (selectedPlain D a 0)*𝒩 (selectedPlain D a 1)

theorem selectedNorm_pos :
    0 < selectedNorm D a := by
  apply mul_pos <;> exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr
    <| selectedDivisor_ne_zero D Finset.univ a _

def rawRemaining
    (T : ℝ) (P : ι → ℝ) : ℝ := T/selectedNorm D a*∏ i∈liveIndices D a,P i

def formalReductionFactor
    (P : ι → ℝ) : ℝ := selectedNorm D a*∏ i∈frozenIndices D a,P i

theorem raw_scale_identity (T : ℝ) (P : ι → ℝ) :
    rawRemaining D a T P*formalReductionFactor D a P=T*∏ i,P i := by
  unfold rawRemaining formalReductionFactor
  rw [← split_slot_product D a P]
  field_simp [selectedNorm_pos D a |>.ne']

end OAI.SevenEighths.CenteredMomentDivisorRaw

namespace OAI.SevenEighths.CenteredMomentDivisorRowEnergy
open scoped Classical
open CenteredMomentDivisorAllocation CenteredMomentDivisorRows CenteredMomentDivisorFullMask
open CenteredMomentDivisorEnergy CenteredMomentHeckeExpansion CenteredMomentRectangle HeckeFamily
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def maskedRectangle (η : Character) (m A z : Eis) (t : ℝ)
    (S : ι → EisIdeals) (β : ι → EisIdeal → ℂ) (D : EisIdeal)
    (W₁ W₂ : ℝ → ℂ) (X₁ X₂ Y₁ Y₂ : ℝ) : ℂ :=
  ∑ v : (i : ι) → S i,(∏ i,β i (v i))*
    ∑' I : EisIdeal,∑' J : EisIdeal,
      (if D∣(∏ i,(v i:EisIdeal))*I*J then (1:ℂ) else 0)*
        rowWeight η m A z t ((∏ i,(v i:EisIdeal))*I*J)*
        idealRectangle W₁ W₂ X₁ X₂ Y₁ Y₂ I J

theorem actual_allocated_energy (N : ℕ) (hslots : Fintype.card ι ≤ N)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ,0 < C ∧ ∀ (η : Character) (m A : Eis) (t : ℝ)
      (S : ι → EisIdeals) (β : ι → EisIdeal → ℂ)
      (D : EisIdeal),Squarefree D → ∀ (W₁ W₂ : ℝ → ℂ) (b₁ b₂ X₁ X₂ Y₁ Y₂ : ℝ),
      Function.support W₁ ⊆ Set.Iic b₁ → Function.support W₂ ⊆ Set.Iic b₂ →
      0 < X₁ → 0 < X₂ → 0 < Y₁ → 0 < Y₂ →
      ∀ (rows : Finset Eis) (ω : Eis → ℝ),(∀ z ∈ rows,0 ≤ ω z) →
      (∑ z ∈ rows,ω z*‖maskedRectangle η m A z t S β D W₁ W₂ X₁ X₂ Y₁ Y₂‖^2) ≤
        C*𝒩 D^ε*
          ∑ a : Allocation D (Finset.univ : Finset (ι ⊕ Fin 2)),
            ∑ z ∈ rows,ω z*‖allocatedRectangle η m A z t S β D a W₁ W₂ X₁ X₂ Y₁ Y₂‖^2 := by
  obtain ⟨C,hC,hcard⟩ := allocation_card_small_power (ι := ι ⊕ Fin 2) (N+2) (by omega) ε hε
  refine ⟨C,hC,?_⟩
  intro η m A t S β D hD W₁ W₂ b₁ b₂ X₁ X₂ Y₁ Y₂ hW₁ hW₂ hX₁ hX₂ hY₁ hY₂ rows ω hω
  have hc : (Finset.univ : Finset (ι ⊕ Fin 2)).card ≤ N+2 := by
    simpa only [Finset.card_univ,Fintype.card_sum,Fintype.card_fin] using Nat.add_le_add_right hslots 2
  have hrow (z : Eis) :
      ‖maskedRectangle η m A z t S β D W₁ W₂ X₁ X₂ Y₁ Y₂‖^2 ≤
        (Fintype.card <| Allocation D (Finset.univ : Finset (ι ⊕ Fin 2)):ℝ)*
          ∑ a : Allocation D (Finset.univ : Finset (ι ⊕ Fin 2)),
            ‖allocatedRectangle η m A z t S β D a W₁ W₂ X₁ X₂ Y₁ Y₂‖^2 := by
    unfold maskedRectangle
    rw [full_mask_eq_allocated_rectangles η m A z t S β D hD W₁ W₂ b₁ b₂
      _ _ _ _ hW₁ hW₂ hX₁ hX₂ hY₁ hY₂]
    exact le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2) (by simpa using
        (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun _a : Allocation D (Finset.univ : Finset (ι ⊕ Fin 2)) => (1:ℝ))
          (‖allocatedRectangle η m A z t S β D · W₁ W₂ X₁ X₂ Y₁ Y₂‖)))
  calc
    _ ≤ (Fintype.card <| Allocation D (Finset.univ : Finset (ι ⊕ Fin 2)):ℝ)*
        ∑ a : Allocation D (Finset.univ : Finset (ι ⊕ Fin 2)),
          ∑ z ∈ rows,ω z*‖allocatedRectangle η m A z t S β D a W₁ W₂ X₁ X₂ Y₁ Y₂‖^2 :=
      le_of_le_of_eq (Finset.sum_le_sum fun z hz => mul_le_mul_of_nonneg_left (hrow z) <| hω z hz) <| by
      simp_rw [mul_left_comm (ω _) _,Finset.mul_sum]
      rw [Finset.sum_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right (hcard D hD.ne_zero Finset.univ hc)
      <| Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun z hz => mul_nonneg (hω z hz) <| sq_nonneg _

end OAI.SevenEighths.CenteredMomentDivisorRowEnergy

namespace OAI.SevenEighths.CenteredMomentDivisorRawEnergy
open scoped Classical
open CenteredMomentDivisorAllocation CenteredMomentDivisorRectangle CenteredMomentDivisorRows
open CenteredMomentDivisorRaw CenteredMomentHeckeSlots CenteredMomentHeckeHeight HeckeFamily
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem normalized_norm_sq (T : ℝ) (hT : 0 < T) (x : ℂ) :
    ‖(Real.sqrt T:ℂ)⁻¹*x‖^2=‖x‖^2/T := by
  rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg <| Real.sqrt_nonneg _,mul_pow,inv_pow,
    Real.sq_sqrt hT.le]
  ring

variable (η : Character) (m A z : Eis) (t : ℝ) (S : ι → EisIdeals)
  (hS : ∀ i,∀ I∈S i,Prime I) (β : ι → EisIdeal → ℂ)

def residualCenteredRow (P : ι → ℝ)
    (D : EisIdeal) (a : Allocation D (Finset.univ : Finset (ι ⊕ Fin 2)))
    (W₁ W₂ : ℝ → ℂ) (X₁ X₂ Y₁ Y₂ T : ℝ) : ℂ :=
  centeredSlotRow η m A z W₁ W₂
    (fun i : liveIndices D a => S i) (fun i : liveIndices D a => β i)
    (fun i : liveIndices D a => P i) t
    (X₁/Ideal.absNorm (selectedPlain D a 0)) (X₂/Ideal.absNorm (selectedPlain D a 1))
    (Y₁/Ideal.absNorm (selectedPlain D a 0)) (Y₂/Ideal.absNorm (selectedPlain D a 1))
    <| T/selectedNorm D a

include hS in
theorem allocated_raw_energy (M P : ι → ℝ) (hM : ∀ i,0 ≤ M i) (hP : ∀ i,0 < P i)
    (hβ : ∀ i,∀ I∈S i,‖β i I‖ ≤ M i)
    (D : EisIdeal) (a : Allocation D (Finset.univ : Finset (ι ⊕ Fin 2)))
    (W₁ W₂ : ℝ → ℂ) (b₁ b₂ X₁ X₂ Y₁ Y₂ T : ℝ)
    (hW₁ : Function.support W₁ ⊆ Set.Iic b₁) (hW₂ : Function.support W₂ ⊆ Set.Iic b₂)
    (hX₁ : 0 < X₁) (hX₂ : 0 < X₂) (hY₁ : 0 < Y₁) (hY₂ : 0 < Y₂) (hT : 0 < T) :
    ‖(Real.sqrt <| T*∏ i,P i:ℂ)⁻¹*
        allocatedRectangle η m A z t S β D a W₁ W₂ X₁ X₂ Y₁ Y₂‖^2 ≤
      (∏ i∈frozenIndices D a,M i)^2/formalReductionFactor D a P *
        ‖residualCenteredRow η m A z t S β P D a W₁ W₂ X₁ X₂ Y₁ Y₂ T‖^2 := by
  let R : ℂ :=
    rowTwistedSum η m A z W₁ t (X₁/Ideal.absNorm (selectedPlain D a 0))*
      rowTwistedSum η m A z W₂ t (X₂/Ideal.absNorm (selectedPlain D a 1))-
    rowTwistedSum η m A z W₁ t (Y₁/Ideal.absNorm (selectedPlain D a 0))*
      rowTwistedSum η m A z W₂ t (Y₂/Ideal.absNorm (selectedPlain D a 1))
  let L : ℂ := R*∏ i∈liveIndices D a,rowSlot η m A z (S i) (β i) t
  have hn : ‖allocatedRectangle η m A z t S β D a W₁ W₂ X₁ X₂ Y₁ Y₂‖ ≤
      (∏ i∈frozenIndices D a,M i)*‖L‖ := by
    apply allocatedRectangle_norm_le η m A z t S β D a W₁ W₂ b₁ b₂
      _ _ _ _ hW₁ hW₂ hX₁ hX₂ hY₁ hY₂ |>.trans
    have hh := mul_le_mul_of_nonneg_left
      (selected_slot_product_bound η m A z t D a S hS β M hM hβ) <| norm_nonneg R
    dsimp only [L]
    rw [norm_mul,norm_prod]
    convert hh using 1 ; ring
  have hraw : 0 < rawRemaining D a T P := mul_pos (div_pos hT <| selectedNorm_pos D a)
    <| Finset.prod_pos fun i _ => hP i
  have hformal : 0 < formalReductionFactor D a P := mul_pos (selectedNorm_pos D a)
    <| Finset.prod_pos fun i _ => hP i
  have htotal : 0 < T*∏ i,P i := mul_pos hT <| Finset.prod_pos fun i _ => hP i
  have hres : ‖residualCenteredRow η m A z t S β P D a W₁ W₂ X₁ X₂ Y₁ Y₂ T‖^2 =
      ‖L‖^2/rawRemaining D a T P := by
    unfold residualCenteredRow centeredSlotRow
    rw [Finset.prod_coe_sort (liveIndices D a) P,
      Finset.prod_coe_sort (liveIndices D a) fun i => rowSlot η m A z (S i) (β i) t]
    exact normalized_norm_sq _ hraw L
  rw [normalized_norm_sq _ htotal,hres]
  calc
    _ ≤ ((∏ i∈frozenIndices D a,M i)*‖L‖)^2/(T*∏ i,P i) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hn 2) htotal.le
    _ = _ := by
      rw [← raw_scale_identity D a T P,mul_pow]
      field_simp [hraw.ne',hformal.ne']

end OAI.SevenEighths.CenteredMomentDivisorRawEnergy

namespace OAI.SevenEighths.CenteredMomentRetainedEnergy
open scoped Classical
open CenteredMomentHeckeSlots CenteredMomentHeckeHeight CenteredMomentRetainedProfile
open CenteredMomentDivisorRawEnergy HeckeFamily
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable (η : Character) (m A z : Eis) (W₁ W₂ : ℝ → ℂ) (S : ι → EisIdeals)
  (β : ι → EisIdeal → ℂ) (P : ι → ℝ)

section
variable (t X₁ X₂ : ℝ)

def positiveSlotRow : ℂ :=
  (Real.sqrt <| X₁*X₂*∏ i,P i:ℂ)⁻¹ *
    (rowTwistedSum η m A z W₁ t X₁*rowTwistedSum η m A z W₂ t X₂*
      ∏ i,rowSlot η m A z (S i) (β i) t)

def retainedPositiveRow : ℂ :=
  positiveSlotRow η m A z (dilated W₁ <| clipDilation X₁) (dilated W₂ <| clipDilation X₂)
    S β P t (clippedScale X₁) <| clippedScale X₂

end

variable (hP : ∀ i,0 < P i)
include hP

omit [DecidableEq ι] in
theorem retained_rectangle_raw_energy (t X₁ X₂ T : ℝ) (hX₁ : 0 < X₁) (hX₂ : 0 < X₂) (hT : 0 < T) :
    ‖(Real.sqrt <| T*∏ i,P i:ℂ)⁻¹*
      (rowTwistedSum η m A z W₁ t X₁*rowTwistedSum η m A z W₂ t X₂*
        ∏ i,rowSlot η m A z (S i) (β i) t)‖^2 =
      clippedScale X₁*clippedScale X₂/T*‖retainedPositiveRow η m A z W₁ W₂ S β P t X₁ X₂‖^2 := by
  have hp : 0 < ∏ i,P i := Finset.prod_pos fun i _ => hP i
  have hc₁ : 0 < clippedScale X₁ := zero_lt_one.trans_le <| clippedScale_ge_one _
  have hc₂ : 0 < clippedScale X₂ := zero_lt_one.trans_le <| clippedScale_ge_one _
  unfold retainedPositiveRow positiveSlotRow
  rw [normalized_norm_sq _ <| mul_pos hT hp,normalized_norm_sq _ <| mul_pos (mul_pos hc₁ hc₂) hp,
    clipped_rowTwistedSum η m A z W₁ t X₁ hX₁,clipped_rowTwistedSum η m A z W₂ t X₂ hX₂]
  field_simp

omit [DecidableEq ι] in
theorem retained_rectangle_uniform_energy (b₁ b₂ t X₁ X₂ : ℝ) (hX₁ : 0 < X₁) (hX₂ : 0 < X₂)
    (hs₁ : Function.support W₁ ⊆ Set.Iic b₁) (hs₂ : Function.support W₂ ⊆ Set.Iic b₂) :
    ‖positiveSlotRow η m A z W₁ W₂ S β P t X₁ X₂‖^2 ≤
      max 1 b₁*max 1 b₂*‖retainedPositiveRow η m A z W₁ W₂ S β P t X₁ X₂‖^2 := by
  have hB : 0 ≤ max 1 b₁*max 1 b₂ := mul_nonneg
    (zero_le_one.trans <| le_max_left _ _) <| zero_le_one.trans <| le_max_left _ _
  by_cases h₁ : X₁*b₁ < 1
  · unfold positiveSlotRow
    rw [strict_subunit_rowTwistedSum_zero η m A z W₁ b₁ t X₁ hX₁ hs₁ h₁,zero_mul,zero_mul,mul_zero,norm_zero,zero_pow <| by decide]
    positivity
  by_cases h₂ : X₂*b₂ < 1
  · unfold positiveSlotRow
    rw [strict_subunit_rowTwistedSum_zero η m A z W₂ b₂ t X₂ hX₂ hs₂ h₂,mul_zero,zero_mul,mul_zero,norm_zero,zero_pow <| by decide]
    positivity
  have hr : clippedScale X₁*clippedScale X₂/(X₁*X₂) ≤ max 1 b₁*max 1 b₂ := by
    simpa only [clipDilation,div_mul_div_comm] using (mul_le_mul (clipDilation_le b₁ X₁ hX₁ <| le_of_not_gt h₁)
      (clipDilation_le b₂ X₂ hX₂ <| le_of_not_gt h₂)
      (zero_le_one.trans <| clipDilation_ge_one _ hX₂) <| zero_le_one.trans <| le_max_left _ _)
  unfold positiveSlotRow
  rw [retained_rectangle_raw_energy η m A z W₁ W₂ S β P hP t X₁ X₂ (X₁*X₂) hX₁ hX₂ <| mul_pos hX₁ hX₂]
  gcongr

omit [DecidableEq ι] in
theorem centered_to_retained_uniform_energy (b₁ b₂ t X₁ X₂ Y₁ Y₂ T : ℝ)
    (hX₁ : 0 < X₁) (hX₂ : 0 < X₂) (hY₁ : 0 < Y₁) (hY₂ : 0 < Y₂)
    (hX : X₁*X₂=T) (hY : Y₁*Y₂=T)
    (hs₁ : Function.support W₁ ⊆ Set.Iic b₁) (hs₂ : Function.support W₂ ⊆ Set.Iic b₂) :
    ‖centeredSlotRow η m A z W₁ W₂ S β P t X₁ X₂ Y₁ Y₂ T‖^2 ≤
      2*(max 1 b₁*max 1 b₂)*
        (‖retainedPositiveRow η m A z W₁ W₂ S β P t X₁ X₂‖^2+
         ‖retainedPositiveRow η m A z W₁ W₂ S β P t Y₁ Y₂‖^2) := by
  rw [show centeredSlotRow η m A z W₁ W₂ S β P t X₁ X₂ Y₁ Y₂ T =
      positiveSlotRow η m A z W₁ W₂ S β P t X₁ X₂-
      positiveSlotRow η m A z W₁ W₂ S β P t Y₁ Y₂ by
    unfold centeredSlotRow positiveSlotRow
    rw [hX,hY]
    ring]
  have hx := retained_rectangle_uniform_energy η m A z W₁ W₂ S β P hP b₁ b₂ t X₁ X₂ hX₁ hX₂ hs₁ hs₂
  have hy := retained_rectangle_uniform_energy η m A z W₁ W₂ S β P hP b₁ b₂ t Y₁ Y₂ hY₁ hY₂ hs₁ hs₂
  have hh := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le
    (positiveSlotRow η m A z W₁ W₂ S β P t X₁ X₂)
    <| positiveSlotRow η m A z W₁ W₂ S β P t Y₁ Y₂) 2
  nlinarith [sq_nonneg (‖positiveSlotRow η m A z W₁ W₂ S β P t X₁ X₂‖-
    ‖positiveSlotRow η m A z W₁ W₂ S β P t Y₁ Y₂‖)]

end OAI.SevenEighths.CenteredMomentRetainedEnergy

namespace OAI.SevenEighths.CenteredMomentDivisorRetained
open scoped Classical
open CenteredMomentDivisorAllocation CenteredMomentDivisorExtraction CenteredMomentDivisorRectangle
open CenteredMomentDivisorRows CenteredMomentDivisorRaw CenteredMomentDivisorRawEnergy
open CenteredMomentRetainedEnergy HeckeFamily
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable (η : Character) (m A z : Eis) (t : ℝ) (S : ι → EisIdeals)
  (hS : ∀ i,∀ I∈S i,Prime I) (β : ι → EisIdeal → ℂ)

def allocatedPositiveRow (P : ι → ℝ)
    (D : EisIdeal) (a : Allocation D (Finset.univ : Finset (ι ⊕ Fin 2)))
    (W₁ W₂ : ℝ → ℂ) (X₁ X₂ : ℝ) : ℂ :=
  retainedPositiveRow η m A z W₁ W₂ (fun i : liveIndices D a => S i)
    (fun i : liveIndices D a => β i) (fun i : liveIndices D a => P i) t
    (X₁/Ideal.absNorm (selectedPlain D a 0)) <| X₂/Ideal.absNorm (selectedPlain D a 1)

include hS in
theorem allocated_to_retained_energy (M P : ι → ℝ) (hM : ∀ i,0 ≤ M i) (hP : ∀ i,0 < P i)
    (hβ : ∀ i,∀ I∈S i,‖β i I‖ ≤ M i)
    (D : EisIdeal) (a : Allocation D (Finset.univ : Finset (ι ⊕ Fin 2)))
    (W₁ W₂ : ℝ → ℂ) (b₁ b₂ X₁ X₂ Y₁ Y₂ T : ℝ)
    (hW₁ : Function.support W₁ ⊆ Set.Iic b₁) (hW₂ : Function.support W₂ ⊆ Set.Iic b₂)
    (hX₁ : 0 < X₁) (hX₂ : 0 < X₂) (hY₁ : 0 < Y₁) (hY₂ : 0 < Y₂)
    (hX : X₁*X₂=T) (hY : Y₁*Y₂=T) :
    ‖(Real.sqrt <| T*∏ i,P i:ℂ)⁻¹*
        allocatedRectangle η m A z t S β D a W₁ W₂ X₁ X₂ Y₁ Y₂‖^2 ≤
      2*(max 1 b₁*max 1 b₂)*(∏ i∈frozenIndices D a,M i)^2/formalReductionFactor D a P *
        (‖allocatedPositiveRow η m A z t S β P D a W₁ W₂ X₁ X₂‖^2+
         ‖allocatedPositiveRow η m A z t S β P D a W₁ W₂ Y₁ Y₂‖^2) := by
  have hT : 0 < T := hX ▸ mul_pos hX₁ hX₂
  have hN (j : Fin 2) : (0:ℝ) < Ideal.absNorm (selectedPlain D a j) := by
    exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr
      <| selectedDivisor_ne_zero D Finset.univ a <| Sum.inr j
  have hx : X₁/Ideal.absNorm (selectedPlain D a 0)*(X₂/Ideal.absNorm (selectedPlain D a 1))=
      T/selectedNorm D a := by rw [div_mul_div_comm,hX]; rfl
  have hy : Y₁/Ideal.absNorm (selectedPlain D a 0)*(Y₂/Ideal.absNorm (selectedPlain D a 1))=
      T/selectedNorm D a := by rw [div_mul_div_comm,hY]; rfl
  have hr := allocated_raw_energy η m A z t S hS β M P hM hP hβ D a W₁ W₂
    b₁ b₂ X₁ X₂ Y₁ Y₂ T hW₁ hW₂ hX₁ hX₂ hY₁ hY₂ hT
  have hc := centered_to_retained_uniform_energy η m A z W₁ W₂
    (fun i : liveIndices D a => S i) (fun i : liveIndices D a => β i)
    (fun i : liveIndices D a => P i) (fun i => hP i) b₁ b₂ t _ _ _ _ _
    (div_pos hX₁ <| hN 0) (div_pos hX₂ <| hN 1) (div_pos hY₁ <| hN 0) (div_pos hY₂ <| hN 1)
    hx hy hW₁ hW₂
  have hF : 0 < formalReductionFactor D a P := mul_pos (selectedNorm_pos D a)
    <| Finset.prod_pos fun i _ => hP i
  have hh := mul_le_mul_of_nonneg_left hc <| div_nonneg (sq_nonneg <| ∏ i∈frozenIndices D a,M i) hF.le
  apply hr.trans
  convert hh using 1 <;> simp only [residualCenteredRow,allocatedPositiveRow] ; ring

end OAI.SevenEighths.CenteredMomentDivisorRetained
