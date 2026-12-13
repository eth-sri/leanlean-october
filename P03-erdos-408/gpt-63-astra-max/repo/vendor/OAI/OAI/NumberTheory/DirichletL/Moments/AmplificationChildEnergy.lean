module

public import OAI.NumberTheory.DirichletL.Moments.SecondSourcePoisson
public import OAI.NumberTheory.DirichletL.Moments.DivisorRetained
public import OAI.NumberTheory.DirichletL.Moments.CommonRawCost

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentAmplificationLiveMask
open scoped Classical
open CenteredMomentSourceLiveColumn CenteredMomentSourceProfileMass CenteredMomentSourceMass
open CenteredMomentAddedZeroUniform CenteredMomentCommonAllocationSum
open CenteredMomentOriginalChildEnergy CenteredMomentCommonProfile
variable {ι : Type*} [Fintype ι]

local instance : DecidableEq (ι ⊕ Fin 2) := Classical.decEq _

section
variable (S : Finset <| Tuple ι) (R : EisIdeal) (ν : ι → EisIdeal → ℂ) (Wslot : ι → ℝ → ℂ)
  (P : ι → ℝ) (W₁ W₂ : ℝ → ℂ) (X₁ X₂ Y₁ Y₂ : ℝ)

theorem profile_mask (B₁ B₂ s : EisIdeal) (v : Tuple ι) :
    profileCoefficient R ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂ s v=
      profileCoefficient R ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂ 1 v*
        (if s∣finiteTupleProduct v then 1 else 0) := by
  simp only [profileCoefficient,one_dvd,ite_true,mul_one]

theorem column_mask (B₁ B₂ s I : EisIdeal) :
    finiteColumnCoefficient S
      (profileCoefficient R ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂ s) I=
      finiteColumnCoefficient S
        (profileCoefficient R ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂ 1) I*
          (if s∣I then 1 else 0) := by
  unfold finiteColumnCoefficient
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro v hv
  rw [profile_mask,Finset.mem_filter.mp hv |>.2]

end

def maskedLiveProfile (B : Tuple ι) (C R s : EisIdeal)
    (ν : ι → EisIdeal → ℂ) (Wslot : ι → ℝ → ℂ) (P : ι → ℝ)
    (W₁ W₂ : ℝ → ℂ) (X₁ X₂ Y₁ Y₂ : ℝ) (B₁ B₂ : EisIdeal) :
    Tuple (liveIndices B) → ℂ :=
  profileCoefficient (R*C) (fun i : liveIndices B => ν i.val)
    (fun i => Wslot i.val) (fun i => P i.val) W₁ W₂ X₁ X₂ Y₁ Y₂
    (B₁*B (Sum.inr 0)) (B₂*B (Sum.inr 1)) s

theorem original_masked_live_column (S : (ι ⊕ Fin 2) → EisIdeals)
    (hS : ∀ i,∀ I∈S i,I≠0) (hp : ∀ i,∀ I∈S <| Sum.inl i,Prime I)
    (C R s I : EisIdeal) (hC : C≠0) (hI : I≠0) (hsc : IsCoprime s C)
    (ν : ι → EisIdeal → ℂ) (Wslot : ι → ℝ → ℂ) (P : ι → ℝ)
    (W₁ W₂ : ℝ → ℂ) (X₁ X₂ Y₁ Y₂ : ℝ) (B₁ B₂ : EisIdeal) :
    (if IsCoprime C I then finiteColumnCoefficient (Fintype.piFinset S)
      (profileCoefficient R ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂ s) <| C*I else 0)=
      ∑ B : actualAllocations S C,frozenCoefficient B C R ν Wslot P*
        finiteColumnCoefficient (liveBox S B (allocation_data S C B (Finset.mem_filter.mp B.property).1).1)
          (maskedLiveProfile B C R s ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂) I := by
  have he := original_source_punctured_column S hS hp C R 1 I hC hI (one_dvd C)
    ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂
  rw [column_mask,hsc.dvd_mul_left_iff]
  have hh := congrArg (·*(if s∣I then 1 else 0)) he
  rw [Finset.sum_mul] at hh
  convert hh using 1
  · split_ifs <;> simp
  · apply Finset.sum_congr rfl
    intro B hB
    rw [maskedLiveProfile,column_mask]
    dsimp only [liveProfile]
    ring

end OAI.SevenEighths.CenteredMomentAmplificationLiveMask

namespace OAI.SevenEighths.CenteredMomentGaussNormalization
open scoped Classical SchwartzMap
open CanonicalQuadraticSieve CenteredMomentGaussEnergy CenteredMomentOriginalChildEnergy
open CenteredMomentSourceRow

section
variable {α : Type*} (S : Finset α) (a : α → Eis) (ha : ∀ i,Supported ⟮a i⟯)
  (c : α → ℂ)

theorem gaussPolynomial_const_mul (d : ℂ) (z : Eis) :
    gaussPolynomial S a ha (d*c ·) z=d*gaussPolynomial S a ha c z := by
  simp only [gaussPolynomial,Finset.mul_sum,mul_assoc]

variable (d : ℂ) (T : ℝ) (hT : 0<T) (W : 𝒮ℂ) (K : ℝ)

theorem gaussEnergy_const_mul :
    gaussEnergy S a ha (d*c ·) W K=((‖d‖^2:ℝ):ℂ)*gaussEnergy S a ha c W K := by
  simp only [gaussEnergy,gaussPolynomial_const_mul,norm_mul,mul_pow,Complex.ofReal_mul,mul_assoc,tsum_mul_left]

include hT in
theorem gaussEnergy_central :
    (gaussEnergy S a ha ((Real.sqrt T:ℂ)⁻¹*c ·) W K).re=
      (gaussEnergy S a ha c W K).re/T := by
  rw [gaussEnergy_const_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg <| Real.sqrt_nonneg _,inv_pow,Real.sq_sqrt hT.le]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,div_eq_mul_inv,mul_comm]

end

theorem sourceGaussEnergy_nonneg (Q : EisIdeals) (c f : EisIdeal → ℂ)
    (W : 𝒮ℂ) (K : ℝ) (hK : 0<K)
    (hW : ∀ z : Eis,0≤(W <| ‖ConcreteTraceCRT.eisEmbedding z‖^2/K).re) :
    0≤(sourceGaussEnergy Q c f W K).re := by
  have hs := CenteredMomentSmoothedWindowEnergy.gaussEnergy_hasSum_re Finset.univ
    (sourceGenerator Q) (sourceGenerator_supported Q) (fun I => c I*f I) W K hK
  change 0≤(gaussEnergy Finset.univ (sourceGenerator Q) (sourceGenerator_supported Q) _ W K).re
  rw [←hs.tsum_eq]
  exact tsum_nonneg fun z => mul_nonneg (sq_nonneg _) <| hW z

end OAI.SevenEighths.CenteredMomentGaussNormalization

namespace OAI.SevenEighths.CenteredMomentAmplificationAllocationCost
open scoped Classical
open CenteredMomentCommonAllocationSum IdealMobiusDivisorSum CenteredMomentCommonSectors
variable {ι : Type*} [Fintype ι]

section
variable (S : (ι ⊕ Fin 2) → EisIdeals) (P : EisIdeal) (hP : P≠0) (k : ℕ)
  (hslot : ∀ i,∀ I∈S <| Sum.inl i,I≠0 ∧ IsCoprime P I)
include hP hslot

section
variable (B : actualAllocations S <| P^k)

theorem allocation_slot_one (i : ι) : B.val (Sum.inl i)=1 := by
  letI : DecidableEq (ι ⊕ Fin 2) := Classical.decEq _
  obtain ⟨v,hv,hvB⟩ := Finset.mem_image.mp (Finset.mem_filter.mp B.property).1
  have hi := Fintype.mem_piFinset.mp hv <| Sum.inl i
  have hd := hslot i (v <| Sum.inl i) hi
  have he := congrFun hvB <| Sum.inl i
  have hc : IsCoprime (P^k) <| v <| Sum.inl i := hd.2.pow_left
  have hh := supportExtract_of_disjoint (v <| Sum.inl i) (primeSupport <| P^k)
    (IdealCoprimeSieveOperator.primeSupport_disjoint_iff (pow_ne_zero k hP) hd.1 |>.mpr hc).symm
  exact he.symm.trans hh

theorem allocation_plain_product : B.val (Sum.inr 0)*B.val (Sum.inr 1)=P^k := by
  have he := Finset.mem_filter.mp B.property |>.2
  rw [Fintype.prod_sum_type,show (∏ i : ι,B.val (Sum.inl i))=1 by
    simp only [allocation_slot_one S P hP k hslot B,Finset.prod_const_one],one_mul,
    Fin.prod_univ_two] at he
  exact he

end

theorem allocation_plain_injective :
    Function.Injective fun B : actualAllocations S <| P^k => B.val <| Sum.inr 0 := by
  intro B D he
  have hb := allocation_plain_product S P hP k hslot B
  have hd := allocation_plain_product S P hP k hslot D
  have he1 : B.val (Sum.inr 1)=D.val (Sum.inr 1) := by
    apply mul_left_cancel₀ <| allocation_data S (P^k) B (Finset.mem_filter.mp B.property).1 |>.1 <| Sum.inr 0
    exact hb.trans hd.symm |>.trans (congrArg (·*D.val (Sum.inr 1)) he.symm)
  apply Subtype.ext
  funext i
  cases i with
  | inl i => rw [allocation_slot_one S P hP k hslot B,allocation_slot_one S P hP k hslot D]
  | inr i => fin_cases i <;> assumption

end

variable (S : (ι ⊕ Fin 2) → EisIdeals) (P : EisIdeal) (hP : Prime P) (k : ℕ)
include hP

theorem idealDivisors_prime_power_card :
    (idealDivisors <| P^k).card≤k+1 := by
  exact Finset.card_le_card (by
    intro I hI
    obtain ⟨j,hj,he⟩ := dvd_prime_pow hP k |>.mp <| mem_idealDivisors (pow_ne_zero k hP.ne_zero) |>.mp hI
    have heq : I=P^j := dvd_antisymm he.dvd he.symm.dvd
    exact Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr <| by omega,heq.symm⟩) |>.trans <| (Finset.card_image_le).trans_eq <| Finset.card_range <| k+1

theorem actual_amplification_allocations_card
    (hslot : ∀ i,∀ I∈S <| Sum.inl i,I≠0 ∧ IsCoprime P I) :
    (actualAllocations S <| P^k).card≤k+1 := by
  let f : actualAllocations S (P^k) → idealDivisors (P^k) := fun B =>
    ⟨B.val <| Sum.inr 0,mem_idealDivisors (pow_ne_zero k hP.ne_zero) |>.mpr
      ⟨B.val <| Sum.inr 1,allocation_plain_product S P hP.ne_zero k hslot B |>.symm⟩⟩
  have hh := Fintype.card_le_of_injective f <| by
    intro B D he
    exact allocation_plain_injective S P hP.ne_zero k hslot <| congrArg Subtype.val he
  simp only [Fintype.card_coe] at hh
  exact hh.trans <| idealDivisors_prime_power_card P hP k

end OAI.SevenEighths.CenteredMomentAmplificationAllocationCost

namespace OAI.SevenEighths.CenteredMomentAmplificationLiveEnergy
open scoped Classical SchwartzMap
open CanonicalQuadraticSieve CenteredMomentGaussEnergy CenteredMomentSourceRow
open CenteredMomentSourceLiveColumn CenteredMomentSourceProfileMass CenteredMomentSourceMass
open CenteredMomentAddedZeroUniform CenteredMomentCommonAllocationSum CenteredMomentFirstSectors
open CenteredMomentLiveDomain CenteredMomentSourceSmoothedAllocation
open CenteredMomentOriginalChildEnergy CenteredMomentAmplificationLiveMask
variable {ι : Type*} [Fintype ι]

local instance : DecidableEq (ι ⊕ Fin 2) := Classical.decEq _

variable (S : (ι ⊕ Fin 2) → EisIdeals) (hS : ∀ i,∀ I∈S i,I≠0)
  (hp : ∀ i,∀ I∈S <| Sum.inl i,Prime I)
include hS hp

theorem masked_live_gaussEnergy
    (B : Tuple ι) (hB : ∀ i,B i≠0) (C R s : EisIdeal) (hC : Supported C)
    (hlabel : B∈allocationLabels S C) (hprod : finiteTupleProduct B=C)
    (ν : ι → EisIdeal → ℂ) (Wslot : ι → ℝ → ℂ) (P : ι → ℝ)
    (W₁ W₂ : ℝ → ℂ) (X₁ X₂ Y₁ Y₂ : ℝ) (B₁ B₂ : EisIdeal) (f : EisIdeal → ℂ)
    (W : 𝒮ℂ) (K : ℝ) :
    let c := finiteColumnCoefficient (liveBox S B hB)
      <| maskedLiveProfile B C R s ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂
    let Q := residualPool C hC.1 <| finiteColumns <| Fintype.piFinset S
    let T := finiteColumns <| liveBox S B hB
    gaussEnergy Finset.univ (sourceGenerator Q) (sourceGenerator_supported Q)
      (fun I : supportedColumns Q => c I*f I) W K=
      gaussEnergy Finset.univ (sourceGenerator T) (sourceGenerator_supported T)
        (fun I : supportedColumns T => c I*f I) W K := by
  dsimp only
  have he (I : EisIdeal) : finiteColumnCoefficient (liveBox S B hB)
      (maskedLiveProfile B C R s ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂) I=
      finiteColumnCoefficient (liveBox S B hB)
        (liveProfile B C R ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂) I*
          (if s∣I then 1 else 0) := column_mask _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  simp_rw [he,mul_assoc]
  exact live_gaussEnergy S hS hp B hB C R hC hlabel hprod ν Wslot P W₁ W₂
    X₁ X₂ Y₁ Y₂ B₁ B₂ (fun I => (if s∣I then 1 else 0)*f I) W K

theorem original_masked_child_energy
    (C R s : EisIdeal) (hC : Supported C) (hsc : IsCoprime s C)
    (ν : ι → EisIdeal → ℂ) (Wslot : ι → ℝ → ℂ) (P : ι → ℝ)
    (W₁ W₂ : ℝ → ℂ) (X₁ X₂ Y₁ Y₂ : ℝ) (B₁ B₂ : EisIdeal)
    (f : EisIdeal → ℂ) (W : 𝒮ℂ) (K : ℝ) (hK : 0<K)
    (hW : ∀ z : Eis,0≤(W <| ‖ConcreteTraceCRT.eisEmbedding z‖^2/K).re) :
    (sourceGaussEnergy (residualPool C hC.1 <| finiteColumns <| Fintype.piFinset S)
      (fun I => if IsCoprime C I then finiteColumnCoefficient (Fintype.piFinset S)
        (profileCoefficient R ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂ s) <| C*I else 0) f W K).re≤
      (actualAllocations S C |>.card:ℝ)*∑ B : actualAllocations S C,
        ‖frozenCoefficient B C R ν Wslot P‖^2*
          (sourceGaussEnergy
            (finiteColumns <| liveBox S B (allocation_data S C B (Finset.mem_filter.mp B.property).1).1)
            (finiteColumnCoefficient
              (liveBox S B (allocation_data S C B (Finset.mem_filter.mp B.property).1).1)
              <| maskedLiveProfile B C R s ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂) f W K).re := by
  let Q := residualPool C hC.1 <| finiteColumns <| Fintype.piFinset S
  let b := fun B : actualAllocations S C => frozenCoefficient B C R ν Wslot P
  let d := fun (B : actualAllocations S C) (I : supportedColumns Q) =>
    finiteColumnCoefficient (liveBox S B (allocation_data S C B (Finset.mem_filter.mp B.property).1).1)
      (maskedLiveProfile B C R s ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂) I*f I
  have he (I : supportedColumns Q) :
      (if IsCoprime C (I:EisIdeal) then finiteColumnCoefficient (Fintype.piFinset S)
        (profileCoefficient R ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂ s) <| C*I else 0)*f I=
      ∑ B,b B*d B I := by
    rw [original_masked_live_column S hS hp C R s I hC.1
      (Finset.mem_filter.mp I.property).2.1 hsc ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂,Finset.sum_mul]
    simp only [b,d,mul_assoc]
  have h := smoothed_allocation_energy Finset.univ (sourceGenerator Q) (sourceGenerator_supported Q) b d W K hK hW
  have he' := funext he
  change (gaussEnergy Finset.univ (sourceGenerator Q) (sourceGenerator_supported Q) _ W K).re≤_
  rw [he']
  apply h.trans_eq
  rw [Fintype.card_coe]
  apply congrArg ((actualAllocations S C |>.card:ℝ)*·)
  apply Finset.sum_congr rfl
  intro B hB
  exact congrArg (fun x : ℂ => ‖frozenCoefficient B C R ν Wslot P‖^2*x.re)
    <| masked_live_gaussEnergy S hS hp B
    (allocation_data S C B (Finset.mem_filter.mp B.property).1).1 C R s hC
    (Finset.mem_filter.mp B.property).1 (Finset.mem_filter.mp B.property).2
    ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂ f W K

end OAI.SevenEighths.CenteredMomentAmplificationLiveEnergy

namespace OAI.SevenEighths.CenteredMomentAmplificationAllocationScale
open scoped Classical
open CenteredMomentAmplificationAllocationCost CenteredMomentCommonAllocationSum
open CenteredMomentCommonProfile CenteredMomentSourceLiveColumn CenteredMomentCommonRawScale
open CenteredMomentAddedZeroUniform
variable {ι : Type*} [Fintype ι]

variable (S : (ι ⊕ Fin 2) → EisIdeals) (P : EisIdeal) (hP : P≠0) (k : ℕ)
  (hslot : ∀ i,∀ I∈S <| Sum.inl i,I≠0 ∧ IsCoprime P I) (B : actualAllocations S <| P^k)
include hP hslot

theorem all_slots_live : liveIndices (B : Tuple ι)=Finset.univ := by
  apply Finset.filter_eq_self.mpr
  intro i hi
  apply allocation_slot_one <;> assumption

section
variable (R : EisIdeal) (ν : ι → EisIdeal → ℂ) (Wslot : ι → ℝ → ℂ) (scale : ι → ℝ)

theorem frozenCoefficient_exact :
    frozenCoefficient B (P^k) R ν Wslot scale=(if IsCoprime (P^k) R then 1 else 0) := by
  unfold frozenCoefficient
  rw [show Finset.univ.filter (fun i => B.val (Sum.inl i)≠1)=∅ by
    apply Finset.filter_eq_empty_iff.mpr
    intro i hi
    exact not_not_intro <| allocation_slot_one S P hP k hslot B i,Finset.prod_empty,one_mul]

theorem frozenCoefficient_norm_le :
    ‖frozenCoefficient B (P^k) R ν Wslot scale‖≤1 := by
  rw [frozenCoefficient_exact S P hP k hslot B R ν Wslot scale]
  split_ifs <;> simp

end

variable (scale : ι → ℝ)

theorem rawReduction_exact :
    rawReduction B scale=𝒩 P^k := by
  unfold rawReduction plainNorm frozenScale
  simp only [allocation_slot_one S P hP k hslot B,ite_true,Finset.prod_const_one,mul_one]
  rw [← Nat.cast_mul,← map_mul,allocation_plain_product S P hP k hslot B,map_pow,Nat.cast_pow]

theorem remainingRaw_exact (Traw : ℝ) :
    remainingRaw B Traw scale=(Traw*∏ i,scale i)/𝒩 P^k := by
  have he := raw_scale_identity B (allocation_data S (P^k) B (Finset.mem_filter.mp B.property).1).1 Traw scale
  rw [rawReduction_exact S P hP k hslot B scale] at he
  exact (eq_div_iff (pow_ne_zero k <| by
    exact_mod_cast Ideal.absNorm_eq_zero_iff.not.mpr hP)).mpr he

end OAI.SevenEighths.CenteredMomentAmplificationAllocationScale

namespace OAI.SevenEighths.CenteredMomentAmplificationChildEnergy
open scoped Classical SchwartzMap
open CanonicalQuadraticSieve CenteredMomentSourceLiveColumn CenteredMomentSourceProfileMass
open CenteredMomentSourceMass CenteredMomentCommonAllocationSum CenteredMomentFirstSectors
open CenteredMomentOriginalChildEnergy CenteredMomentAmplificationLiveMask
open CenteredMomentAmplificationLiveEnergy CenteredMomentAmplificationAllocationScale
open CenteredMomentAmplificationAllocationCost CenteredMomentGaussNormalization
variable {ι : Type*} [Fintype ι]

local instance : DecidableEq (ι ⊕ Fin 2) := Classical.decEq _

theorem actual_amplification_child_energy (S : (ι ⊕ Fin 2) → EisIdeals)
    (hS : ∀ i,∀ I∈S i,I≠0) (hp : ∀ i,∀ I∈S <| Sum.inl i,Prime I)
    (Q R s : EisIdeal) (hQ : Prime Q) (hQs : Supported Q) (k : ℕ)
    (hslot : ∀ i,∀ I∈S <| Sum.inl i,I≠0 ∧ IsCoprime Q I)
    (hsc : IsCoprime s <| Q^k)
    (ν : ι → EisIdeal → ℂ) (Wslot : ι → ℝ → ℂ) (P : ι → ℝ)
    (W₁ W₂ : ℝ → ℂ) (X₁ X₂ Y₁ Y₂ : ℝ) (B₁ B₂ : EisIdeal)
    (f : EisIdeal → ℂ) (W : 𝒮ℂ) (K : ℝ) (hK : 0<K)
    (hW : ∀ z : Eis,0≤(W <| ‖ConcreteTraceCRT.eisEmbedding z‖^2/K).re) :
    (sourceGaussEnergy (residualPool (Q^k) (pow_ne_zero k hQ.ne_zero) <| finiteColumns <| Fintype.piFinset S)
      (fun I => if IsCoprime (Q^k) I then finiteColumnCoefficient (Fintype.piFinset S)
        (profileCoefficient R ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂ s) <| Q^k*I else 0) f W K).re≤
      (k+1:ℝ)*∑ B : actualAllocations S (Q^k),
        (sourceGaussEnergy
            (finiteColumns <| liveBox S B (allocation_data S (Q^k) B (Finset.mem_filter.mp B.property).1).1)
            (finiteColumnCoefficient
              (liveBox S B (allocation_data S (Q^k) B (Finset.mem_filter.mp B.property).1).1)
              <| maskedLiveProfile B (Q^k) R s ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂) f W K).re := by
  have hsPow : ∀ n : ℕ,Supported <| Q^n := by
    intro n
    induction n with
    | zero => exact CenteredMomentAddedZero.supported_one_ideal
    | succ n ih => rw [pow_succ,supported_mul_iff];exact ⟨ih,hQs⟩
  have he := original_masked_child_energy S hS hp (Q^k) R s (hsPow k) hsc ν Wslot P
    W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂ f W K hK hW
  let E : actualAllocations S (Q^k) → ℝ := fun B =>
    sourceGaussEnergy
      (finiteColumns <| liveBox S B (allocation_data S (Q^k) B (Finset.mem_filter.mp B.property).1).1)
      (finiteColumnCoefficient
        (liveBox S B (allocation_data S (Q^k) B (Finset.mem_filter.mp B.property).1).1)
        <| maskedLiveProfile B (Q^k) R s ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂) f W K |>.re
  have hE (B : actualAllocations S <| Q^k) : 0≤E B := sourceGaussEnergy_nonneg _ _ _ W K hK hW
  have hc : (actualAllocations S (Q^k) |>.card:ℝ)≤(k+1:ℝ) := by
    exact_mod_cast actual_amplification_allocations_card S Q hQ k hslot
  have hf (B : actualAllocations S <| Q^k) :
      ‖frozenCoefficient B (Q^k) R ν Wslot P‖^2≤1 := by
    have hh := frozenCoefficient_norm_le S Q hQ.ne_zero k hslot B R ν Wslot P
    nlinarith [norm_nonneg (frozenCoefficient B (Q^k) R ν Wslot P)]
  exact he.trans <| mul_le_mul hc
    (Finset.sum_le_sum fun B _ => mul_le_of_le_one_left (hE B) <| hf B)
    (Finset.sum_nonneg fun B _ => mul_nonneg (sq_nonneg _) <| hE B) <| by positivity

end OAI.SevenEighths.CenteredMomentAmplificationChildEnergy
