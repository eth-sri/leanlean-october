module

public import OAI.NumberTheory.DirichletL.Moments.DivisorRetained

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentSlotRatios
open scoped Classical

def logWindow (a b : ℝ) : ℝ := max |Real.log a| |Real.log b|

theorem logWindow_nonneg (a b : ℝ) : 0 ≤ logWindow a b :=
  abs_nonneg _ |>.trans <| le_max_left _ _

theorem slot_log_ratio_bound (W : ℝ → ℂ) (a b P Z : ℝ) (I : EisIdeal)
    (ha : 0 < a) (hZ : 1 < Z)
    (hs : Function.support W ⊆ Set.Icc a b)
    (hW : W (𝒩 I/P) ≠ 0) :
    |Real.logb Z <| 𝒩 I/P| ≤ logWindow a b/Real.log Z := by
  have hw := hs hW
  have hr := ha.trans_le hw.1
  have hlow := Real.log_le_log ha hw.1
  have habs : |Real.log <| 𝒩 I/P| ≤ logWindow a b := by
    apply abs_le.mpr
    constructor
    · have h := neg_abs_le <| Real.log a
      have hm := le_max_left |Real.log a| |Real.log b|
      dsimp only [logWindow]
      linarith
    · exact Real.log_le_log hr hw.2 |>.trans <| le_abs_self _ |>.trans <| le_max_right _ _
  rw [Real.logb,abs_div,abs_of_pos <| Real.log_pos hZ]
  bound

variable {ι : Type*} [DecidableEq ι]

omit [DecidableEq ι] in
theorem frozen_subset_ratio_bound (entrance frozen : Finset ι) (hsub : frozen ⊆ entrance)
    (W : ι → ℝ → ℂ) (a b P : ι → ℝ) (v : ι → EisIdeal) (Z : ℝ) (hZ : 1 < Z)
    (ha : ∀ i ∈ entrance,0 < a i)
    (hs : ∀ i ∈ entrance,Function.support (W i) ⊆ Set.Icc (a i) (b i))
    (hW : ∀ i ∈ frozen,W i (𝒩 (v i)/P i) ≠ 0) :
    |∑ i ∈ frozen,Real.logb Z (𝒩 (v i)/P i)| ≤
      (∑ i ∈ entrance,logWindow (a i) (b i))/Real.log Z := le_trans
    (le_trans
      (Finset.abs_sum_le_sum_abs _ _)
      <| Finset.sum_le_sum fun i hi => slot_log_ratio_bound (W i) (a i) (b i) (P i) Z (v i)
        (ha i <| hsub hi) hZ (hs i <| hsub hi) <| hW i hi)
    <| le_of_eq_of_le
      (Finset.sum_div _ _ _).symm
      <| div_le_div_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg hsub
      fun i _ _ => logWindow_nonneg (a i) <| b i) (Real.log_pos hZ).le

end OAI.SevenEighths.CenteredMomentSlotRatios

namespace OAI.SevenEighths.CenteredMomentDivisorWitness
open scoped Classical
open CenteredMomentDivisorAllocation CenteredMomentDivisorExtraction CenteredMomentDivisorRectangle
open CenteredMomentDivisorRows CenteredMomentDivisorRaw CenteredMomentRectangle HeckeFamily
open IdealMobiusDivisorSum
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem exists_tsum_term {α : Type*} (f : α → ℂ) (h : (∑' x,f x) ≠ 0) :
    ∃ x,f x ≠ 0 := by
  by_contra hn
  push Not at hn
  exact h <| by simp only [hn,tsum_zero]

theorem allocated_nonzero_witness (η : Character) (m A z : Eis) (t : ℝ)
    (S : ι → EisIdeals) (β : ι → EisIdeal → ℂ)
    (D : EisIdeal) (a : Allocation D (Finset.univ : Finset (ι ⊕ Fin 2)))
    (W₁ W₂ : ℝ → ℂ) (X₁ X₂ Y₁ Y₂ : ℝ)
    (hne : allocatedRectangle η m A z t S β D a W₁ W₂ X₁ X₂ Y₁ Y₂ ≠ 0) :
    ∃ (v : (i : ι) → S i) (I J : EisIdeal),
      allocationTerm D Finset.univ (factorTuple (fun i => v i) I J) a ≠ 0 ∧
      (∀ i,β i (v i) ≠ 0) ∧ idealRectangle W₁ W₂ X₁ X₂ Y₁ Y₂ I J ≠ 0 := by
  obtain ⟨v,_,hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨hβ,ht⟩ := mul_ne_zero_iff.mp hv
  obtain ⟨I,hI⟩ := exists_tsum_term _ ht
  obtain ⟨J,hJ⟩ := exists_tsum_term _ hI
  have hh := mul_ne_zero_iff.mp hJ
  exact ⟨v,I,J,mul_ne_zero_iff.mp hh.1 |>.1,
    fun i => Finset.prod_ne_zero_iff.mp hβ i <| Finset.mem_univ i,hh.2⟩

variable (D : EisIdeal)

section
variable (a : Allocation D (Finset.univ : Finset (ι ⊕ Fin 2)))

def actualExtracted (v : ι → EisIdeal) : EisIdeal :=
  selectedPlain D a 0*selectedPlain D a 1*∏ i∈frozenIndices D a,v i

private theorem prime_dvd_selectedPlain (j : Fin 2) (P : primeSupport D)
    (hP : P ∈ selectedPrimes D Finset.univ a (Sum.inr j)) :
    (P : EisIdeal) ∣ selectedPlain D a j := by
  apply Finset.dvd_prod_of_mem <;> assumption

end

section
variable (hD : Squarefree D) (a : Allocation D (Finset.univ : Finset (ι ⊕ Fin 2)))
  (v : ι → EisIdeal)

include hD in
theorem divisor_dvd_actualExtracted (I J : EisIdeal)
    (hn : allocationTerm D Finset.univ (factorTuple v I J) a ≠ 0) :
    D ∣ actualExtracted D a v := by
  apply squarefree_dvd_iff D _ hD |>.mpr
  intro P hP
  let PP : primeSupport D := ⟨P,hP⟩
  obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp (a PP).property).1
  have hmem : PP ∈ selectedPrimes D Finset.univ a i :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ PP,hi⟩
  cases i with
  | inl i =>
      exact dvd_mul_of_dvd_right (selected_divides_factor D Finset.univ (factorTuple v I J) a hn PP (Sum.inl i) hi |>.trans <| Finset.dvd_prod_of_mem v (a := i) (s := frozenIndices D a) <| Finset.mem_filter.mpr ⟨Finset.mem_univ i,⟨PP,hmem⟩⟩) _
  | inr j =>
      have hd := prime_dvd_selectedPlain D a j PP hmem
      fin_cases j
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _

theorem actualExtracted_ne_zero (hv : ∀ i,v i ≠ 0) : actualExtracted D a v ≠ 0 :=
  mul_ne_zero (mul_ne_zero (selectedDivisor_ne_zero D Finset.univ a <| Sum.inr 0)
    <| selectedDivisor_ne_zero D Finset.univ a <| Sum.inr 1)
    <| Finset.prod_ne_zero_iff.mpr fun i _ => hv i

end

theorem actualExtracted_norm_boundary (hD : Squarefree D)
    (a : Allocation D (Finset.univ : Finset (ι ⊕ Fin 2)))
    (v : ι → EisIdeal) (hv : ∀ i,v i ≠ 0) (I J : EisIdeal)
    (hn : allocationTerm D Finset.univ (factorTuple v I J) a ≠ 0) :
    𝒩 D ≤ selectedNorm D a*∏ i∈frozenIndices D a,𝒩 (v i) := by
  simpa only [actualExtracted,map_mul,map_prod,Nat.cast_mul,Nat.cast_prod,selectedNorm] using
    (show 𝒩 D ≤ Ideal.absNorm (actualExtracted D a v) by exact_mod_cast (Nat.le_of_dvd (Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr
      <| actualExtracted_ne_zero D a v hv) <| map_dvd Ideal.absNorm <| divisor_dvd_actualExtracted D hD a v I J hn))

end OAI.SevenEighths.CenteredMomentDivisorWitness

namespace OAI.SevenEighths.CenteredMomentDivisorActualBoundary
open scoped Classical
open CenteredMomentDivisorAllocation CenteredMomentDivisorRows CenteredMomentDivisorRaw
open CenteredMomentDivisorWitness CenteredMomentSlotRatios HeckeFamily
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem selected_log_identity (D : EisIdeal)
    (a : Allocation D (Finset.univ : Finset (ι ⊕ Fin 2)))
    (v : ι → EisIdeal) (hv : ∀ i,v i ≠ 0) (P : ι → ℝ) (hP : ∀ i,0 < P i) (Z : ℝ) :
    Real.logb Z (selectedNorm D a*∏ i∈frozenIndices D a,𝒩 (v i:EisIdeal)) =
      Real.logb Z (formalReductionFactor D a P)+
        ∑ i∈frozenIndices D a,Real.logb Z (𝒩 (v i:EisIdeal)/P i) := by
  have hn (i : ι) : 𝒩 (v i:EisIdeal) ≠ 0 :=
    Nat.cast_ne_zero.mpr <| Ideal.absNorm_eq_zero_iff.not.mpr <| hv i
  unfold formalReductionFactor
  rw [Real.logb_mul (selectedNorm_pos D a).ne' <| Finset.prod_ne_zero_iff.mpr fun i _ => hn i,
    Real.logb_mul (selectedNorm_pos D a).ne' <| Finset.prod_ne_zero_iff.mpr fun i _ => hP i |>.ne',
    Real.logb_prod _ _ fun i _ => hn i,Real.logb_prod _ _ fun i _ => hP i |>.ne']
  simp_rw [Real.logb_div (hn _) (hP _).ne']
  simp

variable (η : Character) (m A z : Eis) (t : ℝ) (S : ι → EisIdeals)
  (hS : ∀ i,∀ I∈S i,Prime I) (β : ι → EisIdeal → ℂ) (ν : ι → EisIdeal → ℂ) (W : ι → ℝ → ℂ)
  (lo hi P : ι → ℝ) (hlo : ∀ i,0 < lo i) (hP : ∀ i,0 < P i)
  (hW : ∀ i,Function.support (W i) ⊆ Set.Icc (lo i) (hi i))
  (hβW : ∀ i I,β i I ≠ 0 → W i (𝒩 I/P i) ≠ 0) (D : EisIdeal) (hD : Squarefree D)
  (a : Allocation D (Finset.univ : Finset (ι ⊕ Fin 2))) (W₁ W₂ : ℝ → ℂ) (X₁ X₂ Y₁ Y₂ Z : ℝ)
  (hZ : 1 < Z)
include hS hlo hP hW hD hZ

include hβW in
theorem nonzero_row_formal_boundary
    (hne : allocatedRectangle η m A z t S β D a W₁ W₂ X₁ X₂ Y₁ Y₂ ≠ 0) :
    Real.logb Z 𝒩 D ≤ Real.logb Z (formalReductionFactor D a P)+
      (∑ i,logWindow (lo i) (hi i))/Real.log Z := by
  obtain ⟨v,I,J,ha,hβ,hrect⟩ := allocated_nonzero_witness η m A z t S β D a
    W₁ W₂ X₁ X₂ Y₁ Y₂ hne
  have hv (i : ι) := hS i (v i) (v i).property |>.ne_zero
  have hb := actualExtracted_norm_boundary D hD a (fun i => v i) hv I J ha
  have hl := Real.logb_le_logb_of_le hZ (by
    exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr hD.ne_zero) hb
  rw [selected_log_identity D a (fun i => v i) hv P hP Z] at hl
  have hr : |∑ i∈frozenIndices D a,Real.logb Z (𝒩 (v i:EisIdeal)/P i)| ≤
      (∑ i,logWindow (lo i) (hi i))/Real.log Z := by
    apply frozen_subset_ratio_bound (ι := ι) Finset.univ (frozenIndices D a) (Finset.subset_univ _)
      W lo hi P (fun i => (v i:EisIdeal)) Z hZ
    · intro i _
      exact hlo i
    · intro i _
      exact hW i
    · intro i _
      exact hβW i (v i) <| hβ i
  grind

theorem original_nonzero_row_formal_boundary
    (hne : allocatedRectangle η m A z t S
      (fun i I => ν i I*W i (𝒩 I/P i)) D a W₁ W₂ X₁ X₂ Y₁ Y₂ ≠ 0) :
    Real.logb Z 𝒩 D ≤ Real.logb Z (formalReductionFactor D a P)+
      (∑ i,logWindow (lo i) (hi i))/Real.log Z :=
  nonzero_row_formal_boundary η m A z t S hS _ W lo hi P hlo hP hW
    (fun _i _I h => mul_ne_zero_iff.mp h |>.2) D hD a W₁ W₂ X₁ X₂ Y₁ Y₂ Z hZ hne

end OAI.SevenEighths.CenteredMomentDivisorActualBoundary

namespace OAI.SevenEighths.CenteredMomentActiveAllocation
open scoped Classical
open HeckeFamily CenteredMomentDivisorAllocation CenteredMomentDivisorRows CenteredMomentDivisorRaw
open CenteredMomentDivisorRawEnergy CenteredMomentDivisorRowEnergy CenteredMomentDivisorRetained
open CenteredMomentSlotRatios CenteredMomentDivisorActualBoundary
variable {ι:Type*} [Fintype ι] [DecidableEq ι]

section
variable (η:Character)

section
variable (m A:Eis) (t:ℝ) (S:ι→EisIdeals) (β:ι→EisIdeal→ℂ) (D:EisIdeal) (W₁ W₂:ℝ→ℂ)
  (X₁ X₂ Y₁ Y₂:ℝ)

def activeAllocations :
    Finset <| Allocation D (Finset.univ:Finset (ι⊕Fin 2)) :=
  Finset.univ.filter fun a=>∃z:Eis,allocatedRectangle η m A z t S β D a W₁ W₂ X₁ X₂ Y₁ Y₂≠0

theorem inactive_zero (a:Allocation D (Finset.univ:Finset (ι⊕Fin 2)))
    (ha:a∉activeAllocations η m A t S β D W₁ W₂ X₁ X₂ Y₁ Y₂) (z:Eis) :
    allocatedRectangle η m A z t S β D a W₁ W₂ X₁ X₂ Y₁ Y₂=0 := by
  by_contra hn
  exact ha <| Finset.mem_filter.mpr ⟨Finset.mem_univ _,z,hn⟩

end

theorem masked_eq_active_allocations (m A z:Eis) (t:ℝ)
    (S:ι→EisIdeals) (β:ι→EisIdeal→ℂ) (D:EisIdeal) (hD:Squarefree D)
    (W₁ W₂:ℝ→ℂ) (b₁ b₂ X₁ X₂ Y₁ Y₂:ℝ)
    (hs₁:Function.support W₁⊆Set.Iic b₁) (hs₂:Function.support W₂⊆Set.Iic b₂)
    (hX₁:0<X₁) (hX₂:0<X₂) (hY₁:0<Y₁) (hY₂:0<Y₂) :
    maskedRectangle η m A z t S β D W₁ W₂ X₁ X₂ Y₁ Y₂=
      ∑a∈activeAllocations η m A t S β D W₁ W₂ X₁ X₂ Y₁ Y₂,
        allocatedRectangle η m A z t S β D a W₁ W₂ X₁ X₂ Y₁ Y₂ := by
  unfold maskedRectangle
  rw [CenteredMomentDivisorFullMask.full_mask_eq_allocated_rectangles η m A z t S β D hD
    W₁ W₂ b₁ b₂ X₁ X₂ Y₁ Y₂ hs₁ hs₂ hX₁ hX₂ hY₁ hY₂]
  symm
  exact Finset.sum_subset (Finset.subset_univ _) fun a _ ha=>inactive_zero η m A t S β D
    W₁ W₂ X₁ X₂ Y₁ Y₂ a ha z

end

section
variable (N : ℕ) (hslots : Fintype.card ι ≤ N) (ε : ℝ) (hε : 0 < ε)
include hslots hε

theorem active_allocated_energy :
    ∃ C : ℝ,0 < C ∧ ∀ (η : Character) (m A : Eis) (t : ℝ)
      (S : ι → EisIdeals) (β : ι → EisIdeal → ℂ)
      (D : EisIdeal),Squarefree D → ∀ (W₁ W₂ : ℝ → ℂ) (b₁ b₂ X₁ X₂ Y₁ Y₂ : ℝ),
      Function.support W₁ ⊆ Set.Iic b₁ → Function.support W₂ ⊆ Set.Iic b₂ →
      0 < X₁ → 0 < X₂ → 0 < Y₁ → 0 < Y₂ →
      ∀ (rows : Finset Eis) (ω : Eis → ℝ),(∀ z ∈ rows,0 ≤ ω z) →
      (∑ z ∈ rows,ω z*‖maskedRectangle η m A z t S β D W₁ W₂ X₁ X₂ Y₁ Y₂‖^2) ≤
        C*𝒩 D^ε*
          ∑ a ∈ activeAllocations η m A t S β D W₁ W₂ X₁ X₂ Y₁ Y₂,
            ∑ z ∈ rows,ω z*‖allocatedRectangle η m A z t S β D a W₁ W₂ X₁ X₂ Y₁ Y₂‖^2 := by
  obtain ⟨C,hC,hbase⟩:=actual_allocated_energy (ι:=ι) N hslots ε hε
  refine ⟨C,hC,?_⟩
  intro η m A t S β D hD W₁ W₂ b₁ b₂ X₁ X₂ Y₁ Y₂ hs₁ hs₂ hX₁ hX₂ hY₁ hY₂ rows ω hω
  apply hbase η m A t S β D hD W₁ W₂ b₁ b₂ X₁ X₂ Y₁ Y₂ hs₁ hs₂ hX₁ hX₂ hY₁ hY₂ rows ω hω |>.trans_eq
  congr 1
  symm
  apply Finset.sum_subset <| Finset.subset_univ _
  intro a ha hn
  simp only [inactive_zero η m A t S β D W₁ W₂ X₁ X₂ Y₁ Y₂ a hn,norm_zero,zero_pow (by norm_num:2≠0),mul_zero,Finset.sum_const_zero]

theorem active_raw_to_retained_energy :
    ∃ C : ℝ,0 < C ∧ ∀ (η : Character) (m A : Eis) (t : ℝ)
      (S : ι → EisIdeals),(∀ i,∀ I∈S i,Prime I) →
      ∀ (β : ι → EisIdeal → ℂ) (M P : ι → ℝ),(∀ i,0 ≤ M i) → (∀ i,0 < P i) →
      (∀ i,∀ I∈S i,‖β i I‖ ≤ M i) → ∀ (D : EisIdeal),Squarefree D →
      ∀ (W₁ W₂ : ℝ → ℂ) (b₁ b₂ X₁ X₂ Y₁ Y₂ T : ℝ),
      Function.support W₁ ⊆ Set.Iic b₁ → Function.support W₂ ⊆ Set.Iic b₂ →
      0 < X₁ → 0 < X₂ → 0 < Y₁ → 0 < Y₂ → X₁*X₂=T → Y₁*Y₂=T →
      ∀ (rows : Finset Eis) (ω : Eis → ℝ),(∀ z∈rows,0 ≤ ω z) →
      (∑ z∈rows,ω z*‖(Real.sqrt <| T*∏ i,P i:ℂ)⁻¹*
        maskedRectangle η m A z t S β D W₁ W₂ X₁ X₂ Y₁ Y₂‖^2) ≤
      C*𝒩 D^ε*
        ∑ a ∈ activeAllocations η m A t S β D W₁ W₂ X₁ X₂ Y₁ Y₂,
          2*(max 1 b₁*max 1 b₂)*(∏ i∈frozenIndices D a,M i)^2/formalReductionFactor D a P*
          ∑ z∈rows,ω z*
            (‖allocatedPositiveRow η m A z t S β P D a W₁ W₂ X₁ X₂‖^2+
             ‖allocatedPositiveRow η m A z t S β P D a W₁ W₂ Y₁ Y₂‖^2) := by
  obtain ⟨C,hC,hbase⟩ := active_allocated_energy (ι := ι) N hslots ε hε
  refine ⟨C,hC,?_⟩
  intro η m A t S hS β M P hM hP hβ D hD W₁ W₂ b₁ b₂ X₁ X₂ Y₁ Y₂ T
    hW₁ hW₂ hX₁ hX₂ hY₁ hY₂ hX hY rows ω hω
  have htotal : 0 < T*∏ i,P i := mul_pos (hX ▸ mul_pos hX₁ hX₂) <| Finset.prod_pos fun i _ => hP i
  have hh := hbase η m A t S β D hD W₁ W₂ b₁ b₂ X₁ X₂ Y₁ Y₂
    hW₁ hW₂ hX₁ hX₂ hY₁ hY₂ rows (ω ·/(T*∏ i,P i))
    fun z hz => div_nonneg (hω z hz) htotal.le
  have he (z : Eis) (x : ℂ) : ω z/(T*∏ i,P i)*‖x‖^2 =
      ω z*‖(Real.sqrt <| T*∏ i,P i:ℂ)⁻¹*x‖^2 := by
    rw [normalized_norm_sq _ htotal]
    ring
  simp_rw [he] at hh
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ <| mul_nonneg hC.le <| Real.rpow_nonneg (Nat.cast_nonneg _) _
  apply Finset.sum_le_sum
  intro a ha
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro z hz
  convert (mul_le_mul_of_nonneg_left
    (allocated_to_retained_energy η m A z t S hS β M P hM hP hβ D a W₁ W₂
      b₁ b₂ X₁ X₂ Y₁ Y₂ T hW₁ hW₂ hX₁ hX₂ hY₁ hY₂ hX hY) <| hω z hz) using 1 ; ring

end

theorem active_formal_boundary (η : Character) (m A : Eis) (t : ℝ)
    (S : ι → EisIdeals) (hS : ∀ i,∀ I∈S i,Prime I)
    (ν : ι → EisIdeal → ℂ) (W : ι → ℝ → ℂ) (lo hi P : ι → ℝ)
    (hlo : ∀ i,0 < lo i) (hP : ∀ i,0 < P i)
    (hW : ∀ i,Function.support (W i) ⊆ Set.Icc (lo i) (hi i))
    (D : EisIdeal) (hD : Squarefree D)
    (a : Allocation D (Finset.univ : Finset (ι ⊕ Fin 2)))
    (W₁ W₂ : ℝ → ℂ) (X₁ X₂ Y₁ Y₂ Z : ℝ) (hZ : 1 < Z)
    (hactive : a∈activeAllocations η m A t S
      (fun i I => ν i I*W i (𝒩 I/P i)) D W₁ W₂ X₁ X₂ Y₁ Y₂) :
    Real.logb Z 𝒩 D ≤ Real.logb Z (formalReductionFactor D a P)+
      (∑ i,logWindow (lo i) (hi i))/Real.log Z := by
  obtain ⟨z,hz⟩:=Finset.mem_filter.mp hactive |>.2
  exact original_nonzero_row_formal_boundary η m A z t S hS ν W lo hi P hlo hP hW
    D hD a W₁ W₂ X₁ X₂ Y₁ Y₂ Z hZ hz

end OAI.SevenEighths.CenteredMomentActiveAllocation

namespace OAI.SevenEighths.CenteredMomentActiveDivisorShell
open scoped Classical
open HeckeFamily CenteredMomentActiveAllocation CenteredMomentDivisorAllocation
open CenteredMomentDivisorRaw CenteredMomentSlotRatios

structure Source (ι:Type*) [Fintype ι] where
  η : Character
  m : Eis
  A : Eis
  t : ℝ
  slots : ι→EisIdeals
  prime : ∀i,∀I∈slots i,Prime I
  ν : ι→EisIdeal→ℂ
  W : ι→ℝ→ℂ
  lo : ι→ℝ
  hi : ι→ℝ
  P : ι→ℝ
  lo_pos : ∀i,0<lo i
  P_pos : ∀i,0<P i
  support : ∀i,Function.support (W i)⊆Set.Icc (lo i) (hi i)
  W₁ : ℝ→ℂ
  W₂ : ℝ→ℂ
  X₁ : ℝ
  X₂ : ℝ
  Y₁ : ℝ
  Y₂ : ℝ

variable {ι:Type*} [Fintype ι] [DecidableEq ι]

section
variable (s:Source ι)

def Source.active (D:EisIdeal) : Finset <| Allocation D (Finset.univ:Finset (ι⊕Fin 2)) :=
  activeAllocations s.η s.m s.A s.t s.slots
    (fun i I=>s.ν i I*s.W i (𝒩 I/s.P i)) D s.W₁ s.W₂ s.X₁ s.X₂ s.Y₁ s.Y₂

def Source.allowance (Z:ℝ) : ℝ :=
  (∑i,logWindow (s.lo i) (s.hi i))/Real.log Z

theorem Source.active_boundary (D:EisIdeal) (hD:Squarefree D)
    (a:Allocation D (Finset.univ:Finset (ι⊕Fin 2))) (ha:a∈s.active D) (Z:ℝ) (hZ:1<Z) :
    Real.logb Z 𝒩 D≤Real.logb Z (formalReductionFactor D a s.P)+s.allowance Z :=
  active_formal_boundary s.η s.m s.A s.t s.slots s.prime s.ν s.W s.lo s.hi s.P s.lo_pos s.P_pos
    s.support D hD a s.W₁ s.W₂ s.X₁ s.X₂ s.Y₁ s.Y₂ Z hZ ha

end

theorem reciprocal_sqrt_log (Z x y:ℝ) (hZ:1<Z) (hx:0<x) (hy:0<y) :
    1/Real.sqrt (x*y)=Z^(-(Real.logb Z x+Real.logb Z y)/2) := by
  have hz :=zero_lt_one.trans hZ
  calc
    _=(x*y)^(-(1/2:ℝ)):=by rw [Real.sqrt_eq_rpow,one_div,Real.rpow_neg <| mul_nonneg hx.le hy.le]
    _=(Z^(Real.logb Z x+Real.logb Z y))^(-(1/2:ℝ)):=by
      rw [Real.rpow_add hz,Real.rpow_logb hz hZ.ne' hx,Real.rpow_logb hz hZ.ne' hy]
  rw [←Real.rpow_mul hz.le]; congr 1; ring

theorem Source.active_pair_weight {κ:Type*} [Fintype κ] [DecidableEq κ]
    (s:Source ι) (v:Source κ) (D:EisIdeal) (hD:Squarefree D)
    (a:Allocation D (Finset.univ:Finset (ι⊕Fin 2)))
    (b:Allocation D (Finset.univ:Finset (κ⊕Fin 2)))
    (ha:a∈s.active D) (hb:b∈v.active D) (Z:ℝ) (hZ:1<Z) :
    1/Real.sqrt (formalReductionFactor D a s.P*formalReductionFactor D b v.P)≤
      Z^((s.allowance Z+v.allowance Z)/2)/𝒩 D := by
  have hs:0<formalReductionFactor D a s.P:=
    mul_pos (selectedNorm_pos D a) <| Finset.prod_pos fun i _=>s.P_pos i
  have hv:0<formalReductionFactor D b v.P:=
    mul_pos (selectedNorm_pos D b) <| Finset.prod_pos fun i _=>v.P_pos i
  have hn:0<𝒩 D:=by
    exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr hD.ne_zero
  rw [reciprocal_sqrt_log Z _ _ hZ hs hv]
  have hl:=s.active_boundary D hD a ha Z hZ
  have hr:=v.active_boundary D hD b hb Z hZ
  have he:-(Real.logb Z (formalReductionFactor D a s.P)+Real.logb Z (formalReductionFactor D b v.P))/2≤
      (s.allowance Z+v.allowance Z)/2-Real.logb Z 𝒩 D:=by linarith
  have hp:=Real.rpow_le_rpow_of_exponent_le hZ.le he
  rwa [Real.rpow_sub <| zero_lt_one.trans hZ,
    Real.rpow_logb (zero_lt_one.trans hZ) hZ.ne' hn] at hp

end OAI.SevenEighths.CenteredMomentActiveDivisorShell

namespace OAI.SevenEighths.CenteredMomentUniformDivisorShell
open scoped Classical
open CenteredMomentActiveDivisorShell CenteredMomentSlotRatios

theorem subset_allowance {ι:Type*} [Fintype ι] [DecidableEq ι]
    (J:Finset ι) (s:Source J) (lo hi:ι→ℝ) (hlo:∀i:J,s.lo i=lo i) (hhi:∀i:J,s.hi i=hi i)
    (Z:ℝ) (hZ:1<Z) : s.allowance Z≤(∑i,logWindow (lo i) (hi i))/Real.log Z := by
  unfold Source.allowance
  simp_rw [hlo,hhi]
  rw [Finset.sum_coe_sort J fun i =>logWindow (lo i) <| hi i]
  apply div_le_div_of_nonneg_right _ (Real.log_pos hZ).le
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _=>logWindow_nonneg _ _

theorem numerical_allowance (Z H:ℝ) (hZ:1<Z) : Z^(H/Real.log Z)=Real.exp H := by
  rw [Real.rpow_def_of_pos <| zero_lt_one.trans hZ]
  congr 1
  field_simp [Real.log_pos hZ |>.ne']

end OAI.SevenEighths.CenteredMomentUniformDivisorShell
