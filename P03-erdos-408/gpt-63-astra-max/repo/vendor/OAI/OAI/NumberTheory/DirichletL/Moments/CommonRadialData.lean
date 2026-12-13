module

public import OAI.NumberTheory.DirichletL.Moments.CoreFloor
public import OAI.NumberTheory.DirichletL.Moments.SecondLiveEnergy

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentSourceRectangle
open scoped Classical
open ActualEisensteinCubic HeckeFamily CenteredMomentHeckeExpansion CenteredMomentRectangle
open CenteredMomentSourceMass CenteredMomentSourceProfileMass CenteredMomentAddedZeroUniform
open CenteredMomentFirstSectors CenteredMomentSourceLiveColumn CenteredMomentCommonProfile
variable {ι : Type*} [Fintype ι]

section
variable (slots : ι→EisIdeals) (S₁ S₂ : EisIdeals)

def tuplePools :
    (ι⊕Fin 2)→EisIdeals := Sum.elim slots fun j=>if j=0 then S₁ else S₂

def tuplePool : Finset <| Tuple ι :=
  Fintype.piFinset <| tuplePools slots S₁ S₂

end

section
variable (v : ι→EisIdeal) (I J : EisIdeal)

def pack : Tuple ι :=
  Sum.elim v fun j=>if j=0 then I else J

omit [Fintype ι] in
@[simp] theorem pack_slot (i : ι) :
    pack v I J (Sum.inl i)=v i := rfl

omit [Fintype ι] in
@[simp] theorem pack_left :
    pack v I J (Sum.inr 0)=I := rfl

omit [Fintype ι] in
@[simp] theorem pack_right :
    pack v I J (Sum.inr 1)=J := rfl

theorem pack_product :
    finiteTupleProduct (pack v I J)=(∏ i,v i)*I*J := by
  simp only [finiteTupleProduct,Fintype.prod_sum_type,pack_slot,Fin.prod_univ_two,
    pack_left,pack_right,mul_assoc]

end

section
variable (slots : ι→EisIdeals) (S₁ S₂ : EisIdeals)

def tuplePoolEquiv :
    tuplePool slots S₁ S₂ ≃ ((∀ i,slots i)×S₁×S₂) where
  toFun v := ((fun i=>⟨v.val <| Sum.inl i,Fintype.mem_piFinset.mp v.property <| Sum.inl i⟩),
    ⟨v.val <| Sum.inr 0,by simpa [tuplePools] using Fintype.mem_piFinset.mp v.property <| Sum.inr 0⟩,
    ⟨v.val <| Sum.inr 1,by simpa [tuplePools] using Fintype.mem_piFinset.mp v.property <| Sum.inr 1⟩)
  invFun v := ⟨pack (fun i=>v.1 i) v.2.1 v.2.2,by
    apply Fintype.mem_piFinset.mpr
    intro i
    cases i with
    | inl i => exact v.1 i |>.property
    | inr j => fin_cases j <;> simp [pack,tuplePools]⟩
  left_inv v := by
    apply Subtype.ext
    funext i
    cases i with
    | inl i => rfl
    | inr j => fin_cases j <;> rfl
  right_inv v := rfl

theorem sum_tuplePool (f : Tuple ι→ℂ) :
    (∑ v∈tuplePool slots S₁ S₂,f v)=
      ∑ v : (∀ i,slots i),∑ I : S₁,∑ J : S₂,f (pack (fun i=>v i) I J) := by
  rw [← Finset.sum_coe_sort (tuplePool slots S₁ S₂) f]
  have he := tuplePoolEquiv slots S₁ S₂ |>.symm.sum_comp fun v =>f v
  change (∑ x : ((∀ i,slots i)×S₁×S₂),f (pack (x.1 ·) x.2.1 x.2.2))=
    (∑ v : tuplePool slots S₁ S₂,f v) at he
  simpa only [Fintype.sum_prod_type] using he.symm

end

theorem finite_column_regroup (S : Finset <| Tuple ι) (β : Tuple ι→ℂ) (w : EisIdeal→ℂ) :
    (∑ I∈finiteColumns S,finiteColumnCoefficient S β I*w I)=
      ∑ v∈S,β v*w (finiteTupleProduct v) := by
  simp only [finiteColumnCoefficient,Finset.sum_mul]
  exact Eq.trans (by
      apply Finset.sum_congr rfl
      intro I hI
      apply Finset.sum_congr rfl
      intro v hv
      rw [Finset.mem_filter.mp hv |>.2])
    <| Finset.sum_fiberwise_of_maps_to (fun v hv=>Finset.mem_image.mpr ⟨v,hv,rfl⟩) _

def PlainCoverage (S : EisIdeals) (W : ℝ→ℂ) (B : EisIdeal) (X Y : ℝ) : Prop :=
  ∀ I, W (𝒩 (B*I)/X)≠0 ∨ W (𝒩 (B*I)/Y)≠0 → I∈S

section
variable (S₁ : EisIdeals) (S₂ : EisIdeals) (W₁ W₂ : ℝ→ℂ) (B₁ B₂ : EisIdeal)
  (X₁ X₂ Y₁ Y₂ : ℝ)

theorem rectangle_zero_left
    (h : PlainCoverage S₁ W₁ B₁ X₁ Y₁) (I J : EisIdeal) (hI : I∉S₁) :
    idealRectangle W₁ W₂ X₁ X₂ Y₁ Y₂ (B₁*I) (B₂*J)=0 := by
  have hx : W₁ (𝒩 (B₁*I)/X₁)=0 := by
    by_contra hn;exact hI <| h I <| Or.inl hn
  simp only [idealRectangle,hx,show W₁ (𝒩 (B₁*I)/Y₁)=0 by
    by_contra hn;exact hI <| h I <| Or.inr hn,zero_mul,sub_self]

theorem rectangle_zero_right
    (h : PlainCoverage S₂ W₂ B₂ X₂ Y₂) (I J : EisIdeal) (hJ : J∉S₂) :
    idealRectangle W₁ W₂ X₁ X₂ Y₁ Y₂ (B₁*I) (B₂*J)=0 := by
  have hx : W₂ (𝒩 (B₂*J)/X₂)=0 := by
    by_contra hn;exact hJ <| h J <| Or.inl hn
  simp only [idealRectangle,hx,show W₂ (𝒩 (B₂*J)/Y₂)=0 by
    by_contra hn;exact hJ <| h J <| Or.inr hn,mul_zero,sub_self]

end

theorem finite_plain_rectangle (S₁ S₂ : EisIdeals) (W₁ W₂ : ℝ→ℂ)
    (B₁ B₂ : EisIdeal) (X₁ X₂ Y₁ Y₂ : ℝ)
    (h₁ : PlainCoverage S₁ W₁ B₁ X₁ Y₁) (h₂ : PlainCoverage S₂ W₂ B₂ X₂ Y₂)
    (f : EisIdeal→EisIdeal→ℂ) :
    (∑ I : S₁,∑ J : S₂,f I J*idealRectangle W₁ W₂ X₁ X₂ Y₁ Y₂ (B₁*I) (B₂*J))=
      ∑' I : EisIdeal,∑' J : EisIdeal,f I J*idealRectangle W₁ W₂ X₁ X₂ Y₁ Y₂ (B₁*I) (B₂*J) := by
  symm
  rw [tsum_eq_sum (s := S₁)]
  · rw [← Finset.sum_coe_sort S₁ fun I=>∑' J : EisIdeal,
      f I J*idealRectangle W₁ W₂ X₁ X₂ Y₁ Y₂ (B₁*I) (B₂*J)]
    apply Finset.sum_congr rfl
    intro I hI
    rw [tsum_eq_sum (s := S₂)]
    · exact Finset.sum_coe_sort S₂ _ |>.symm
    · intro J hJ
      rw [rectangle_zero_right S₂ W₁ W₂ B₁ B₂ X₁ X₂ Y₁ Y₂ h₂ I J hJ,mul_zero]
  · intro I hI
    simp only [rectangle_zero_left S₁ W₁ W₂ B₁ B₂ X₁ X₂ Y₁ Y₂ h₁ I _ hI,mul_zero,tsum_zero]

section
variable (η : Character) (m A z : Eis) (t : ℝ) (slots : ι→EisIdeals)

def fullMaskedRectangle (ν Wslot : ι→EisIdeal→ℂ)
    (R L : EisIdeal) (W₁ W₂ : ℝ→ℂ) (X₁ X₂ Y₁ Y₂ : ℝ) (B₁ B₂ : EisIdeal) : ℂ :=
  ∑ v : (∀ i,slots i),(∏ i,ν i (v i)*Wslot i (v i))*
    ∑' I : EisIdeal,∑' J : EisIdeal,
      (if IsCoprime ((∏ i,(v i:EisIdeal))*I*J) R then (1:ℂ) else 0)*
      (if L∣(∏ i,(v i:EisIdeal))*I*J then (1:ℂ) else 0)*
      rowWeight η m A z t ((∏ i,(v i:EisIdeal))*I*J)*
      idealRectangle W₁ W₂ X₁ X₂ Y₁ Y₂ (B₁*I) (B₂*J)

theorem source_polynomial_eq_full_masked_rectangle (S₁ S₂ : EisIdeals)
    (R L : EisIdeal) (ν : ι→EisIdeal→ℂ) (Wslot : ι→ℝ→ℂ) (P : ι→ℝ)
    (W₁ W₂ : ℝ→ℂ) (X₁ X₂ Y₁ Y₂ : ℝ) (B₁ B₂ : EisIdeal)
    (h₁ : PlainCoverage S₁ W₁ B₁ X₁ Y₁) (h₂ : PlainCoverage S₂ W₂ B₂ X₂ Y₂) :
    (∑ I∈finiteColumns <| tuplePool slots S₁ S₂,
      finiteColumnCoefficient (tuplePool slots S₁ S₂)
        (profileCoefficient R ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂ L) I * rowWeight η m A z t I)=
      fullMaskedRectangle η m A z t slots ν (fun i I=>Wslot i <| 𝒩 I/P i)
        R L W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂ := by
  rw [finite_column_regroup,sum_tuplePool]
  unfold fullMaskedRectangle
  apply Finset.sum_congr rfl
  intro v hv
  rw [← finite_plain_rectangle S₁ S₂ W₁ W₂ B₁ B₂ X₁ X₂ Y₁ Y₂ h₁ h₂]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro I hI
  apply Finset.sum_congr rfl
  intro J hJ
  simp only [profileCoefficient,pack_product,pack_slot,pack_left,pack_right]
  ring

end

theorem plainCoverage_residualPool (S : EisIdeals) (W : ℝ→ℂ)
    (B C : EisIdeal) (hC : C≠0) (X Y : ℝ) (h : PlainCoverage S W B X Y) :
    PlainCoverage (residualPool C hC S) W (B*C) X Y := by
  intro I hi
  apply mem_residualPool C hC S I |>.mpr
  apply h <| C*I
  simpa only [mul_assoc] using hi

def plainSupportPool (b X Y : ℝ) : EisIdeals := idealBall (b*X)∪idealBall (b*Y)

theorem plainSupportPool_coverage (W : ℝ→ℂ) (b X Y : ℝ)
    (hW₀ : W 0=0) (hs : Function.support W⊆Set.Iic b) (hX : 0<X) (hY : 0<Y) :
    PlainCoverage (plainSupportPool b X Y) W 1 X Y := by
  intro I hi
  simp only [one_mul] at hi
  have cover (Q : ℝ) (hQ : 0<Q) (hne : W (𝒩 I/Q)≠0) :
      I∈idealBall (b*Q) := by
    apply mem_idealBall _ _ |>.mpr
    constructor
    · intro hI
      subst I
      apply hne
      simp [*]
    · exact div_le_iff₀ hQ |>.mp <| hs hne
  obtain hi|hi := hi
  · exact Finset.mem_union_left _ <| cover X hX hi
  · exact Finset.mem_union_right _ <| cover Y hY hi

theorem liveBox_eq_tuplePool (S : (ι⊕Fin 2)→EisIdeals) (B : Tuple ι)
    (hB : ∀ i,B i≠0) :
    liveBox S B hB = tuplePool
      (fun i : liveIndices B=>residualPool (B <| Sum.inl i.val) (hB _) <| S <| Sum.inl i.val)
      (residualPool (B <| Sum.inr 0) (hB _) <| S <| Sum.inr 0)
      (residualPool (B <| Sum.inr 1) (hB _) <| S <| Sum.inr 1) := by
  ext v
  simp only [liveBox,tuplePool,Fintype.mem_piFinset]
  constructor <;> intro h i
  all_goals
    cases i with
    | inl i => exact h <| Sum.inl i
    | inr j =>
      fin_cases j
      · exact h <| Sum.inr 0
      · exact h <| Sum.inr 1

end OAI.SevenEighths.CenteredMomentSourceRectangle

namespace OAI.SevenEighths.CenteredMomentSourceRectangleMask
open scoped Classical
open HeckeFamily CanonicalRowCompletion CanonicalQuadraticSieve ConcretePrimeRowBridge
open CenteredMomentSourceRow CenteredMomentHeckeExpansion CenteredMomentSourceRectangle
open CenteredMomentDivisorRowEnergy CenteredMomentExtraction

theorem rowWeight_ideal_mask (η : Character) (m A z : Eis) (t : ℝ)
    (hmLam : goodLambda∣m) (hm2 : (2:Eis)∣m) (R I : EisIdeal) :
    (if IsCoprime I R then (1:ℂ) else 0)*rowWeight η m A z t I=
      rowWeight η (m*idealGenerator R) A z t I := by
  by_cases hI : Supported I
  · have hm : (m*idealGenerator R)^6*(A*z)=idealGenerator R^6*(m^6*(A*z)) := by ring
    change (if IsCoprime I R then (1:ℂ) else 0)*
      (idealCoeff η I*idealRowHom (m^6*(A*z)) I*(Ideal.absNorm I:ℂ)^(Complex.I*t))=
      idealCoeff η I*idealRowHom ((m*idealGenerator R)^6*(A*z)) I*(Ideal.absNorm I:ℂ)^(Complex.I*t)
    rw [hm,idealRowHom_argument_mul (idealGenerator R^6) (m^6*(A*z)) I,
      idealRowHom_sixth_mask (idealGenerator R) I hI,span_idealGenerator]
    ring
  · rw [rowWeight_zero_of_not_supported η m A z t hmLam hm2 I hI,
      rowWeight_zero_of_not_supported η (m*idealGenerator R) A z t
        (hmLam.trans <| dvd_mul_right _ _) (hm2.trans <| dvd_mul_right _ _) I hI,mul_zero]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (η : Character) (m A z : Eis) (t : ℝ)
  (hmLam : goodLambda∣m) (hm2 : (2:Eis)∣m) (slots : ι→EisIdeals)
include hmLam hm2

theorem fullMaskedRectangle_eq_maskedRectangle (ν Wslot : ι→EisIdeal→ℂ)
    (R L : EisIdeal) (W₁ W₂ : ℝ→ℂ) (X₁ X₂ Y₁ Y₂ : ℝ) (B₁ B₂ : EisIdeal) :
    fullMaskedRectangle η m A z t slots ν Wslot R L W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂=
      maskedRectangle η (m*idealGenerator R) A z t slots
        (fun i I=>ν i I*Wslot i I) L W₁ W₂
        (X₁/Ideal.absNorm B₁) (X₂/Ideal.absNorm B₂)
        (Y₁/Ideal.absNorm B₁) (Y₂/Ideal.absNorm B₂) := by
  unfold fullMaskedRectangle maskedRectangle
  apply Finset.sum_congr <| by ext;simp
  intro v hv
  congr 1
  apply tsum_congr
  intro I
  apply tsum_congr
  intro J
  rw [idealRectangle_extract,
    mul_right_comm (if IsCoprime _ R then (1:ℂ) else 0) _,rowWeight_ideal_mask η m A z t hmLam hm2]
  ring

theorem source_polynomial_eq_maskedRectangle (S₁ S₂ : EisIdeals)
    (R L : EisIdeal) (ν : ι→EisIdeal→ℂ) (Wslot : ι→ℝ→ℂ) (P : ι→ℝ)
    (W₁ W₂ : ℝ→ℂ) (X₁ X₂ Y₁ Y₂ : ℝ) (B₁ B₂ : EisIdeal)
    (h₁ : PlainCoverage S₁ W₁ B₁ X₁ Y₁) (h₂ : PlainCoverage S₂ W₂ B₂ X₂ Y₂) :
    (∑ I∈CenteredMomentSourceMass.finiteColumns <| tuplePool slots S₁ S₂,
      CenteredMomentSourceMass.finiteColumnCoefficient (tuplePool slots S₁ S₂)
        (CenteredMomentSourceProfileMass.profileCoefficient R ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂ L) I * rowWeight η m A z t I)=
      maskedRectangle η (m*idealGenerator R) A z t slots
        (fun i I=>ν i I*Wslot i (𝒩 I/P i)) L W₁ W₂
        (X₁/Ideal.absNorm B₁) (X₂/Ideal.absNorm B₂)
        (Y₁/Ideal.absNorm B₁) (Y₂/Ideal.absNorm B₂) :=
  source_polynomial_eq_full_masked_rectangle η m A z t slots S₁ S₂ R L ν Wslot P
    W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂ h₁ h₂ |>.trans
    <| fullMaskedRectangle_eq_maskedRectangle η m A z t hmLam hm2 slots ν _ R L W₁ W₂
      X₁ X₂ Y₁ Y₂ B₁ B₂

end OAI.SevenEighths.CenteredMomentSourceRectangleMask

namespace OAI.SevenEighths.CenteredMomentRestrictedSourceNormalization
open scoped Classical SchwartzMap
open CanonicalQuadraticSieve CenteredMomentRestrictedSource CenteredMomentSourceLiveColumn
open CenteredMomentSourceProfileMass CenteredMomentSourceMass CenteredMomentCommonAllocationSum
open CenteredMomentFirstSectors CenteredMomentCommonRawScale
variable {ι : Type*} [Fintype ι]

local instance : DecidableEq (ι ⊕ Fin 2) := Classical.decEq _

theorem normalized_restricted_child_energy (S : (ι ⊕ Fin 2) → EisIdeals)
    (hS : ∀ i,∀ I∈S i,I≠0) (hp : ∀ i,∀ I∈S <| Sum.inl i,Prime I)
    (C R s : EisIdeal) (hC : Supported C) (hsC : s∣C)
    (ν : ι → EisIdeal → ℂ) (Wslot : ι → ℝ → ℂ) (P : ι → ℝ)
    (W₁ W₂ : ℝ → ℂ) (X₁ X₂ Y₁ Y₂ : ℝ) (B₁ B₂ : EisIdeal)
    (Traw : ℝ) (hTraw : 0<Traw) (hP : ∀ i,0<P i)
    (f : EisIdeal → ℂ) (keep : Eis → Prop) (W : 𝒮ℂ) (K : ℝ) (hK : 0<K)
    (hW : ∀ z : Eis,0≤(W <| ‖ConcreteTraceCRT.eisEmbedding z‖^2/K).re) :
    sourceRestrictedEnergy keep (residualPool C hC.1 <| finiteColumns <| Fintype.piFinset S)
      (fun I => if IsCoprime C I then finiteColumnCoefficient (Fintype.piFinset S)
        (profileCoefficient R ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂ s) <| C*I else 0) f W K/(Traw*∏ i,P i)≤
      (actualAllocations S C |>.card:ℝ)*∑ B : actualAllocations S C,
        ‖frozenCoefficient B C R ν Wslot P‖^2/rawReduction B P*
          (sourceRestrictedEnergy keep
            (finiteColumns <| liveBox S B (allocation_data S C B (Finset.mem_filter.mp B.property).1).1)
            (finiteColumnCoefficient
              (liveBox S B (allocation_data S C B (Finset.mem_filter.mp B.property).1).1)
              <| liveProfile B C R ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂) f W K/remainingRaw B Traw P) := by
  have h := original_restricted_child_energy S hS hp C R s hC hsC ν Wslot P W₁ W₂
    X₁ X₂ Y₁ Y₂ B₁ B₂ f keep W K hK hW
  have htotal : 0<Traw*∏ i,P i := mul_pos hTraw <| Finset.prod_pos fun i _ => hP i
  apply div_le_div_of_nonneg_right h htotal.le |>.trans_eq
  rw [mul_div_assoc,Finset.sum_div]
  apply congrArg ((actualAllocations S C |>.card:ℝ)*·)
  apply Finset.sum_congr rfl
  intro B hB
  have hb := allocation_data S C B (Finset.mem_filter.mp B.property).1 |>.1
  have hr := raw_scale_identity B hb Traw P
  grind

end OAI.SevenEighths.CenteredMomentRestrictedSourceNormalization

namespace OAI.SevenEighths.CenteredMomentSourceRectangleEnergy
open scoped Classical SchwartzMap
open HeckeFamily ConcretePrimeRowBridge CenteredMomentSourceRow CenteredMomentHeckeExpansion
open CenteredMomentSecondHeightFamily CenteredMomentRestrictedDomain CenteredMomentRestrictedSource
open CenteredMomentRestrictedEnergy CenteredMomentRowNorm CenteredMomentHeckeColumnWindow
open CenteredMomentSourceRectangle CenteredMomentSourceMass CenteredMomentSourceProfileMass
open CenteredMomentDivisorRowEnergy

theorem height_source_row (η : Character) (t : ℝ) (S : EisIdeals)
    (β : EisIdeal→ℂ) (z : Eis) :
    rowPolynomial Finset.univ (sourceGenerator S)
      (fun I : supportedColumns S=>β I*heightCoeff η t I) z=
      ∑ I∈S,β I*rowWeight η fixedBadMask 1 z t I := by
  rw [source_rowPolynomial S (fun I=>β I*heightCoeff η t I) z]
  exact Eq.trans (by
      apply Finset.sum_congr rfl
      intro I hI
      rw [heightCoeff_eq_fixed_rowWeight η t I (Finset.mem_filter.mp hI).2,
        rowWeight_split η fixedBadMask 1 z t I]
      ring)
    <| Finset.sum_filter_of_ne fun I hI hn => by
      by_contra hs
      apply hn
      rw [rowWeight_zero_of_not_supported η fixedBadMask 1 z t
        (dvd_mul_right _ _) (dvd_mul_left _ _) I hs,mul_zero]

theorem source_restricted_energy_eq_rectangle {ι : Type*} [Fintype ι] [DecidableEq ι]
    (η : Character) (t : ℝ) (keep : Eis→Prop)
    (slots : ι→EisIdeals) (S₁ S₂ : EisIdeals)
    (R L : EisIdeal) (ν : ι→EisIdeal→ℂ) (Wslot : ι→ℝ→ℂ) (P : ι→ℝ)
    (W₁ W₂ : ℝ→ℂ) (X₁ X₂ Y₁ Y₂ : ℝ) (B₁ B₂ : EisIdeal)
    (h₁ : PlainCoverage S₁ W₁ B₁ X₁ Y₁) (h₂ : PlainCoverage S₂ W₂ B₂ X₂ Y₂)
    (W : 𝒮ℂ) (K : ℝ) :
    sourceRestrictedEnergy keep (finiteColumns <| tuplePool slots S₁ S₂)
      (finiteColumnCoefficient (tuplePool slots S₁ S₂)
        <| profileCoefficient R ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂ L)
      (heightCoeff η t) W K=
      ∑' z : Eis,if keep z then
        ‖maskedRectangle η (fixedBadMask*idealGenerator R) 1 z t slots
          (fun i I=>ν i I*Wslot i (𝒩 I/P i)) L W₁ W₂
          (X₁/Ideal.absNorm B₁) (X₂/Ideal.absNorm B₂)
          (Y₁/Ideal.absNorm B₁) <| Y₂/Ideal.absNorm B₂‖^2*
        (W <| ‖ConcreteTraceCRT.eisEmbedding z‖^2/K).re else 0 := by
  unfold sourceRestrictedEnergy restrictedEnergy
  apply tsum_congr
  intro z
  rw [height_source_row,
    CenteredMomentSourceRectangleMask.source_polynomial_eq_maskedRectangle
    η fixedBadMask 1 z t (dvd_mul_right _ _) (dvd_mul_left _ _)
    slots S₁ S₂ R L ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂ h₁ h₂]

end OAI.SevenEighths.CenteredMomentSourceRectangleEnergy

namespace OAI.SevenEighths.CenteredMomentRadialSourceDictionary
open scoped Classical
open CenteredMomentEligibleEnergy CenteredMomentRadialEligibleEnergy CenteredMomentSourceRectangle
open CenteredMomentSourceRectangleEnergy CenteredMomentSourceMass CenteredMomentSourceProfileMass
open CenteredMomentRestrictedSource CenteredMomentSecondHeightFamily
open CenteredMomentHeckeColumnWindow ConcretePrimeRowBridge

theorem actual_source_energy {ι:Type*} [Fintype ι] [DecidableEq ι]
    (s:Data ι) (r:Radial) (S₁ S₂:EisIdeals) (R L B₁ B₂:EisIdeal)
    (X₁ X₂ Y₁ Y₂:ℝ)
    (hm:s.m=fixedBadMask*idealGenerator R) (hA:s.A=1)
    (hX₁:s.X₁=X₁/Ideal.absNorm B₁) (hX₂:s.X₂=X₂/Ideal.absNorm B₂)
    (hY₁:s.Y₁=Y₁/Ideal.absNorm B₁) (hY₂:s.Y₂=Y₂/Ideal.absNorm B₂)
    (hcov₁:PlainCoverage S₁ s.W₁ B₁ X₁ Y₁) (hcov₂:PlainCoverage S₂ s.W₂ B₂ X₂ Y₂) :
    sourceRestrictedEnergy r.keep (finiteColumns <| tuplePool s.slots S₁ S₂)
      (finiteColumnCoefficient (tuplePool s.slots S₁ S₂)
        <| profileCoefficient R s.ν s.W s.P s.W₁ s.W₂ X₁ X₂ Y₁ Y₂ B₁ B₂ L)
      (heightCoeff s.η s.t) r.profile r.scale/(s.X₁*s.X₂*∏i,s.P i)=energy s r L := by
  rw [source_restricted_energy_eq_rectangle s.η s.t r.keep s.slots S₁ S₂ R L
    s.ν s.W s.P s.W₁ s.W₂ X₁ X₂ Y₁ Y₂ B₁ B₂ hcov₁ hcov₂ r.profile r.scale]
  unfold energy
  rw [←tsum_div_const]
  apply tsum_congr
  intro z
  rw [CenteredMomentDivisorRawEnergy.normalized_norm_sq _ <| mul_pos (mul_pos s.X₁_pos s.X₂_pos)
    <| Finset.prod_pos fun i _=>s.P_pos i]
  have hc:s.coefficient=(fun i I=>s.ν i I*s.W i (𝒩 I/s.P i)):=rfl
  rw [hc]
  dsimp only [Radial.weight]
  grind

end OAI.SevenEighths.CenteredMomentRadialSourceDictionary

namespace OAI.SevenEighths.CenteredMomentCanonicalRetainedSource
open scoped Classical
open CenteredMomentFirstSectors CenteredMomentSourceRectangle CenteredMomentSourceLiveColumn
open CenteredMomentCommonProfile CenteredMomentAddedZeroUniform
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable (S : (ι⊕Fin 2)→EisIdeals) (B : Tuple ι) (hB : ∀ j,B j≠0)

omit [DecidableEq ι] in

theorem live_residual_pool (i : liveIndices B) :
    residualPool (B <| Sum.inl i.val) (hB _) (S <| Sum.inl i.val)=S (Sum.inl i.val) := by
  ext I
  rw [mem_residualPool,Finset.mem_filter.mp i.property |>.2,one_mul]

omit [DecidableEq ι] in
theorem liveBox_original_pools :
    liveBox S B hB=tuplePool (fun i:liveIndices B=>S <| Sum.inl i.val)
      (residualPool (B <| Sum.inr 0) (hB _) <| S <| Sum.inr 0)
      (residualPool (B <| Sum.inr 1) (hB _) <| S <| Sum.inr 1) := by
  rw [liveBox_eq_tuplePool]
  simp_rw [live_residual_pool]

end OAI.SevenEighths.CenteredMomentCanonicalRetainedSource

namespace OAI.SevenEighths.CenteredMomentCommonRadialData
open scoped Classical
open CenteredMomentEligibleEnergy CenteredMomentSourceRectangle CenteredMomentCommonAllocationSum
open CenteredMomentCommonProfile CenteredMomentSecondHeightFamily ConcretePrimeRowBridge
variable {ι:Type*} [Fintype ι] [DecidableEq ι]

structure Input (ι:Type*) [Fintype ι] extends Data ι where
  plain₁ : EisIdeals
  plain₂ : EisIdeals
  plain₁_ne : ∀I∈plain₁,I≠0
  plain₂_ne : ∀I∈plain₂,I≠0
  coverage₁ : PlainCoverage plain₁ W₁ 1 X₁ Y₁
  coverage₂ : PlainCoverage plain₂ W₂ 1 X₂ Y₂
  ν_bound : ∀i I,‖ν i I‖≤1
  W_bound : ∀i x,‖W i x‖≤M i
  lower : ℝ
  upper : ℝ
  lower_pos : 0<lower
  lower_le : ∀i,lower≤lo i
  upper_ge : ∀i,hi i≤upper

variable (s:Input ι)

def Input.pools : (ι⊕Fin 2)→EisIdeals :=
  Sum.elim s.slots fun j=>if j=0 then s.plain₁ else s.plain₂

omit [DecidableEq ι] in
lemma Input.pools_ne (j:ι⊕Fin 2) : ∀I∈s.pools j,I≠0 := by
  cases j with
  | inl i => exact fun I hI=>s.prime i I hI |>.ne_zero
  | inr j =>
    fin_cases j
    · exact s.plain₁_ne
    · exact s.plain₂_ne

omit [DecidableEq ι] in
lemma Input.slot_support (i:ι) : Function.support (s.W i)⊆Set.Icc s.lower s.upper :=
  fun _x hx=>⟨s.lower_le i |>.trans (s.support i hx).1,(s.support i hx |>.2).trans <| s.upper_ge i⟩

section
variable (C:EisIdeal) (B:actualAllocations s.pools C) (j:ι⊕Fin 2)

omit [DecidableEq ι] in
lemma alloc_ne : B.val j≠0 :=
  allocation_data s.pools C B (Finset.mem_filter.mp B.property).1 |>.1 j

omit [DecidableEq ι] in
lemma alloc_norm_pos : (0:ℝ)<Ideal.absNorm (B.val j) := by
  exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr <| alloc_ne s C B j

end

variable (C R:EisIdeal) (B:actualAllocations s.pools C)

def commonData : Data <| liveIndices B.val where
  η:=s.η
  m:=fixedBadMask*idealGenerator (R*C)
  A:=1
  t:=s.t
  slots:=fun i=>s.slots i.val
  prime:=fun i I hI=>s.prime i.val I hI
  ν:=fun i=>s.ν i.val
  W:=fun i=>s.W i.val
  lo:=fun i=>s.lo i.val
  hi:=fun i=>s.hi i.val
  P:=fun i=>s.P i.val
  lo_pos:=fun i=>s.lo_pos i.val
  P_pos:=fun i=>s.P_pos i.val
  support:=fun i=>s.support i.val
  W₁:=s.W₁
  W₂:=s.W₂
  X₁:=s.X₁/Ideal.absNorm (B.val <| Sum.inr 0)
  X₂:=s.X₂/Ideal.absNorm (B.val <| Sum.inr 1)
  Y₁:=s.Y₁/Ideal.absNorm (B.val <| Sum.inr 0)
  Y₂:=s.Y₂/Ideal.absNorm (B.val <| Sum.inr 1)
  M:=fun i=>s.M i.val
  M_ge_one:=fun i=>s.M_ge_one i.val
  coefficient_bound:=fun i I hI=>s.coefficient_bound i.val I hI
  b₁:=s.b₁
  b₂:=s.b₂
  support₁:=s.support₁
  support₂:=s.support₂
  X₁_pos:=div_pos s.X₁_pos <| alloc_norm_pos s C B _
  X₂_pos:=div_pos s.X₂_pos <| alloc_norm_pos s C B _
  Y₁_pos:=div_pos s.Y₁_pos <| alloc_norm_pos s C B _
  Y₂_pos:=div_pos s.Y₂_pos <| alloc_norm_pos s C B _
  same_product:=by rw [div_mul_div_comm,div_mul_div_comm,s.same_product]
  rows:=∅
  weight:=fun _=>0
  weight_nonneg:=by simp

omit [DecidableEq ι] in
lemma common_profile_le :
    (commonData s C R B).profileFactor≤s.toData.profileFactor := by
  unfold Data.profileFactor
  change 2*(max 1 s.b₁*max 1 s.b₂)*(∏i:liveIndices B.val,s.M i.val)^2≤_
  rw [Finset.prod_coe_sort]
  apply mul_le_mul_of_nonneg_left _ <| by positivity
  apply pow_le_pow_left₀ <| Finset.prod_nonneg fun i _=>zero_le_one.trans <| s.M_ge_one i
  exact Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ _)
    (fun i _=>zero_le_one.trans <| s.M_ge_one i) fun i _ _=>s.M_ge_one i

end OAI.SevenEighths.CenteredMomentCommonRadialData
