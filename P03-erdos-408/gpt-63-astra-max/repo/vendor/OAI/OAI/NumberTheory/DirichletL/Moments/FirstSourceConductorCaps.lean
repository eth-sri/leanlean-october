module

public import OAI.NumberTheory.DirichletL.Moments.FirstPhysicalSourceDyadicWindowEnergy
public import OAI.NumberTheory.DirichletL.Moments.AmplificationRadicalChoice
public import OAI.NumberTheory.DirichletL.Moments.AmplificationChildSourceCaps
public import OAI.NumberTheory.DirichletL.Moments.SecondRadicalBudget

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentFirstAllocationGaussEnergy
open scoped Classical SchwartzMap
open HeckeFamily CanonicalQuadraticSieve CenteredMomentFirstAmplificationChoice
open CenteredMomentFirstPhysicalSource CenteredMomentSourceRow CenteredMomentCommonAllocationSum
open CenteredMomentSourceLiveColumn CenteredMomentCommonRawScale CenteredMomentAddedZeroUniform
open CenteredMomentGaussEnergy CenteredMomentSmoothedWindowEnergy CenteredMomentOriginalChildEnergy
open CenteredMomentHeckeColumnWindow
variable {ι : Type*} [Fintype ι]

section
variable (D : OriginalData ι)

def commonEnergy (C : EisIdeal) (hC : Supported C)
    (τ : Character) (t : ℝ) (L : EisIdeal) (W : 𝒮ℂ) (K : ℝ) : ℝ :=
  ∑' z : Eis, ‖commonGauss D C hC τ t L z‖^2 *
    (W <| ‖ConcreteTraceCRT.eisEmbedding z‖^2/K).re

section
variable (C L : EisIdeal) (B : actualAllocations D.S C) (τ : Character) (t : ℝ) (W : 𝒮ℂ)
  (K : ℝ)

def allocatedEnergy : ℝ :=
  sourceGaussEnergy (allocatedData D C L B).columns
    (allocatedData D C L B).beta (heightCoeff τ t) W K |>.re

lemma allocated_hasSum (hK : 0<K) :
    HasSum (fun z : Eis =>
      ‖gaussPolynomial Finset.univ (sourceGenerator (allocatedData D C L B).columns)
        (sourceGenerator_supported _) (fun I => (allocatedData D C L B).beta I * heightCoeff τ t I) z‖^2 *
      (W <| ‖ConcreteTraceCRT.eisEmbedding z‖^2/K).re)
      <| allocatedEnergy D C L B τ t W K :=
  gaussEnergy_hasSum_re _ _ _ _ W K hK

lemma allocated_nonneg (hK : 0<K)
    (hW : ∀ z : Eis, 0≤(W <| ‖ConcreteTraceCRT.eisEmbedding z‖^2/K).re) :
    0≤allocatedEnergy D C L B τ t W K := by
  rw [← allocated_hasSum D C L B τ t W K hK |>.tsum_eq]
  exact tsum_nonneg fun z => mul_nonneg (sq_nonneg _) <| hW z

end

theorem common_energy_allocation
    (hS : ∀ i, ∀ I∈D.S i, I≠0) (hp : ∀ i, ∀ I∈D.S <| Sum.inl i, Prime I)
    (C : EisIdeal) (hC : Supported C) (hseed : D.s∣C)
    (τ : Character) (t : ℝ) (L : EisIdeal) (W : 𝒮ℂ) (K : ℝ) (hK : 0<K)
    (hW : ∀ z : Eis, 0≤(W <| ‖ConcreteTraceCRT.eisEmbedding z‖^2/K).re) :
    commonEnergy D C hC τ t L W K ≤
      (actualAllocations D.S C |>.card:ℝ) * ∑ B : actualAllocations D.S C,
        ‖frozenCoefficient B.val C D.R D.nu D.slot D.lengths‖^2 * allocatedEnergy D C L B τ t W K := by
  unfold commonEnergy
  apply Real.tsum_le_of_sum_le fun z => mul_nonneg (sq_nonneg _) <| hW z
  intro rows
  calc
    _ ≤ ∑ z∈rows, (actualAllocations D.S C |>.card:ℝ) * ∑ B : actualAllocations D.S C,
        ‖frozenCoefficient B.val C D.R D.nu D.slot D.lengths‖^2 *
          (‖gaussPolynomial Finset.univ (sourceGenerator (allocatedData D C L B).columns)
            (sourceGenerator_supported _) (fun I => (allocatedData D C L B).beta I * heightCoeff τ t I) z‖^2 *
          (W <| ‖ConcreteTraceCRT.eisEmbedding z‖^2/K).re) := by
      apply Finset.sum_le_sum
      intro z hz
      rw [common_gauss_allocation D hS hp C hC hseed τ t L z]
      have hc := mul_le_mul_of_nonneg_right
        (CubicEisenstein.norm_sum_sq_le_card Finset.univ
          fun B =>
            frozenCoefficient B.val C D.R D.nu D.slot D.lengths *
              gaussPolynomial Finset.univ (sourceGenerator (allocatedData D C L B).columns)
                (sourceGenerator_supported _) (fun I => (allocatedData D C L B).beta I * heightCoeff τ t I) z)
        <| hW z
      simpa only [Finset.card_univ,Fintype.card_coe,norm_mul,mul_pow,Finset.sum_mul,mul_assoc] using hc
    _ = (actualAllocations D.S C |>.card:ℝ) * ∑ B : actualAllocations D.S C,
        ‖frozenCoefficient B.val C D.R D.nu D.slot D.lengths‖^2 *
          ∑ z∈rows, ‖gaussPolynomial Finset.univ (sourceGenerator (allocatedData D C L B).columns)
            (sourceGenerator_supported _) (fun I => (allocatedData D C L B).beta I * heightCoeff τ t I) z‖^2 *
            (W <| ‖ConcreteTraceCRT.eisEmbedding z‖^2/K).re := by
      rw [← Finset.mul_sum,Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ <| Nat.cast_nonneg _
      apply Finset.sum_le_sum
      intro B hB
      apply mul_le_mul_of_nonneg_left _ <| sq_nonneg _
      exact sum_le_hasSum rows (fun z _ => mul_nonneg (sq_nonneg _) <| hW z)
        <| allocated_hasSum D C L B τ t W K hK

def rawVolume : ℝ :=
  D.X₁*D.X₂/(𝒩 D.B₁*Ideal.absNorm D.B₂) * ∏ i,D.lengths i

lemma rawVolume_pos (hX₁ : 0<D.X₁) (hX₂ : 0<D.X₂)
    (hB₁ : D.B₁≠0) (hB₂ : D.B₂≠0) (hP : ∀ i,0<D.lengths i) : 0<rawVolume D := by
  apply mul_pos (div_pos (mul_pos hX₁ hX₂) _)
    <| Finset.prod_pos fun i _ => hP i
  exact mul_pos (CenteredMomentFirstScale.norm_pos _ hB₁) <| CenteredMomentFirstScale.norm_pos _ hB₂

variable (C L : EisIdeal) (B : actualAllocations D.S C) (hB₁ : D.B₁≠0) (hB₂ : D.B₂≠0)
include hB₁ hB₂

lemma allocated_rawVolume_mul :
    rawVolume (allocatedData D C L B) * rawReduction B.val D.lengths = rawVolume D := by
  have hB := allocation_data D.S C B.val (Finset.mem_filter.mp B.property).1 |>.1
  have hv := remainingRaw_source B.val hB D.B₁ D.B₂ hB₁ hB₂ (D.X₁*D.X₂) D.lengths
  change _ = rawVolume (allocatedData D C L B) at hv
  rw [← hv]
  exact raw_scale_identity B.val hB _ D.lengths

lemma allocated_rawVolume (hP : ∀ i,0<D.lengths i) :
    rawVolume (allocatedData D C L B) = rawVolume D / rawReduction B.val D.lengths := by
  exact eq_div_iff (rawReduction_pos B.val
    (allocation_data D.S C B.val (Finset.mem_filter.mp B.property).1).1 D.lengths hP).ne' |>.mpr <| allocated_rawVolume_mul D C L B hB₁ hB₂

end

def frozenControl (B : Tuple ι) (M : ι → ℝ) : ℝ :=
  ∏ i∈Finset.univ.filter fun i => B (Sum.inl i)≠1,M i

section
variable (N : ℕ) (a b : ℝ) (ha : 0<a) (D : OriginalData ι) (hcard : Fintype.card ι≤N)
  (C : EisIdeal) (hC : C≠0) (B : actualAllocations D.S C) (M : ι → ℝ) (_hM : ∀ i,0≤M i)
  (hM : ∀ i,0≤M i) (hP : ∀ i,0<D.lengths i) (hν : ∀ i I,‖D.nu i I‖≤1)
include hν

include _hM in
lemma frozen_norm_bound (hW : ∀ i x,‖D.slot i x‖≤M i) :
    ‖frozenCoefficient B.val C D.R D.nu D.slot D.lengths‖≤frozenControl B.val M := by
  unfold frozenCoefficient frozenControl
  rw [norm_mul]
  apply mul_le_of_le_one_right (norm_nonneg _) (by split_ifs <;> simp) |>.trans
  rw [norm_prod]
  apply Finset.prod_le_prod₀ fun i _ => norm_nonneg _
  intro i hi
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hν i _) |>.trans <| hW i _

include ha hcard hC hM hP in
theorem frozen_normalized_bound (hWnorm : ∀ i x,‖D.slot i x‖≤M i)
    (hW : ∀ i,Function.support (D.slot i)⊆Set.Icc a b) :
    ‖frozenCoefficient B.val C D.R D.nu D.slot D.lengths‖^2/rawReduction B.val D.lengths ≤
      max 1 b^N/𝒩 C*frozenControl B.val M^2 := by
  have hB := allocation_data D.S C B.val (Finset.mem_filter.mp B.property).1 |>.1
  have hR := rawReduction_pos B.val hB D.lengths hP
  have hN := CenteredMomentFirstScale.norm_pos C hC
  by_cases hz : frozenCoefficient B.val C D.R D.nu D.slot D.lengths=0
  · rw [hz,norm_zero,zero_pow (by decide : 2≠0),zero_div]
    positivity
  · have hm := frozen_norm_bound D C B M hM hν hWnorm
    have hh := actual_reduction_norm B.val hB C D.R
      (Finset.mem_filter.mp B.property).2 D.nu D.slot D.lengths hP a b ha hW hz |>.2
    have hi : (1:ℝ)/rawReduction B.val D.lengths ≤ max 1 b^N/𝒩 C := by
      apply div_le_div_iff₀ hR hN |>.mpr
      simpa only [one_mul] using hh.trans <| mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (le_max_left _ _) hcard) hR.le
    calc
      _ ≤ frozenControl B.val M^2*(1/rawReduction B.val D.lengths) :=
        le_of_le_of_eq (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hm _) hR.le) <| by ring
      _ ≤ _ :=
        mul_le_mul_of_nonneg_left hi <| sq_nonneg _
      _ = _ := by ring

end

theorem normalized_common_energy_allocation (D : OriginalData ι)
    (hS : ∀ i,∀ I∈D.S i,I≠0) (hp : ∀ i,∀ I∈D.S <| Sum.inl i,Prime I)
    (C : EisIdeal) (hC : Supported C) (hseed : D.s∣C)
    (τ : Character) (t : ℝ) (L : EisIdeal) (W : 𝒮ℂ) (K : ℝ) (hK : 0<K)
    (hW : ∀ z : Eis,0≤(W <| ‖ConcreteTraceCRT.eisEmbedding z‖^2/K).re)
    (hX₁ : 0<D.X₁) (hX₂ : 0<D.X₂) (hB₁ : D.B₁≠0) (hB₂ : D.B₂≠0)
    (hP : ∀ i,0<D.lengths i) :
    commonEnergy D C hC τ t L W K / rawVolume D ≤
      (actualAllocations D.S C |>.card:ℝ) * ∑ B : actualAllocations D.S C,
        ‖frozenCoefficient B.val C D.R D.nu D.slot D.lengths‖^2/rawReduction B.val D.lengths *
          (allocatedEnergy D C L B τ t W K/rawVolume (allocatedData D C L B)) := by
  have he := div_le_div_of_nonneg_right
    (common_energy_allocation D hS hp C hC hseed τ t L W K hK hW) (rawVolume_pos D hX₁ hX₂ hB₁ hB₂ hP).le
  apply he.trans_eq
  rw [mul_div_assoc,Finset.sum_div]
  apply congrArg ((actualAllocations D.S C |>.card:ℝ)*·)
  apply Finset.sum_congr rfl
  intro B hB
  have hR := rawReduction_pos B.val
    (allocation_data D.S C B.val (Finset.mem_filter.mp B.property).1).1 D.lengths hP
  rw [allocated_rawVolume D C L B hB₁ hB₂ hP]
  field_simp

end OAI.SevenEighths.CenteredMomentFirstAllocationGaussEnergy

namespace OAI.SevenEighths.CenteredMomentFirstMaskedFamily
open scoped Classical
open HeckeFamily CanonicalQuadraticSieve ConcretePrimeRowBridge CompletedGauss RayFourExpansion
open CenteredMomentFirstIdealFamily CenteredMomentFirstColumns CenteredMomentCanonicalFirst
open CenteredMomentHeckeExpansion CenteredMomentHeckeColumnWindow CenteredMomentSourceRow
open ActualEisensteinCubic CenteredMomentChildAssembly
local notation "fixedBadMask" => (goodLambda*(2:HeckeO))

lemma fixed_mask_ne_zero : fixedBadMask≠0 :=
  mul_ne_zero PrimaryIdealUnitReindex.lambda_prime_actual.ne_zero <| by norm_num

section
variable (u : HeckeO) (β : HeckeIdeal → ℂ) (I : HeckeIdeal)

def idealMask : ℂ := if IsCoprime I ⟮u⟯ then 1 else 0
def maskedSource : ℂ := β I * idealMask u I

end

lemma idealMask_span (u n : HeckeO) : idealMask u ⟮n⟯ =
    if IsCoprime n u then 1 else 0 := by
  simp only [idealMask, Ideal.isCoprime_span_singleton_iff]

section
variable (η : Character) (u : HeckeO) (I : HeckeIdeal) (hI : Supported I)
include hI

lemma idealMask_primary :
    idealMask u I = if IsCoprime (primaryGenerator I) u then 1 else 0 := by
  conv_lhs => rw [←primary_span_supported I hI, idealMask_span]

lemma rowWeight_mask_factor (t : ℝ) :
    rowWeight η (fixedBadMask*u) 1 1 t I =
      idealMask u I * rowWeight η fixedBadMask 1 1 t I := by
  rw [rowWeight_one_primary η (fixedBadMask*u) t I hI,
    rowWeight_one_primary η fixedBadMask t I hI, idealMask_primary u I hI]
  change elementCoeff η (primaryGenerator I) *
      (if IsCoprime (fixedBadMask*u) <| primaryGenerator I then (1:ℂ) else 0) *
      (Ideal.absNorm I:ℂ)^(Complex.I*t) =
    (if IsCoprime (primaryGenerator I) u then (1:ℂ) else 0) *
      (elementCoeff η (primaryGenerator I) *
        (if IsCoprime fixedBadMask <| primaryGenerator I then (1:ℂ) else 0) *
        (Ideal.absNorm I:ℂ)^(Complex.I*t))
  rw [IsCoprime.mul_left_iff]
  by_cases hm : IsCoprime fixedBadMask (primaryGenerator I)
  <;> by_cases hu : IsCoprime (primaryGenerator I) u
  <;> simp [hm, hu, show IsCoprime u (primaryGenerator I) ↔
      IsCoprime (primaryGenerator I) u from isCoprime_comm]

end

theorem exists_canonical_masked_pair (η : Character) (C D : HeckeIdeal)
    (hC : Supported C) (E : Finset <| CommonIndex C D) (ξ₁ ξ₂ : RayCharacter) :
    let e := primeSubsetGenerator (fun P : CommonIndex C D => P.val) E
    let r := activeConductor C D
    let ρ := finiteSexticRow (activePrime C D) (activeGood C D hC) <| activeExponent C D
    let M := η.modulus*⟮fixedBadMask⟯*⟮(72:HeckeO)⟯*⟮e*r⟯
    ∃ τ₁ τ₂ : Character, τ₁.modulus=M ∧ τ₂.modulus=M ∧
      (∀ I : HeckeIdeal, Supported I → ∀ t : ℝ,
        heightCoeff τ₁ t I=rowWeight η fixedBadMask 1 1 t I*
          (leftCoefficient e r ρ (primaryGenerator I)*rayCharacter ξ₁ (primaryGenerator I))) ∧
      (∀ I : HeckeIdeal, Supported I → ∀ t : ℝ,
        heightCoeff τ₂ t I=rowWeight η fixedBadMask 1 1 t I*
          (rightCoefficient e r ρ (primaryGenerator I)*rayCharacter ξ₂ (primaryGenerator I))) ∧
      (∀ u : HeckeO, ∀ I : HeckeIdeal, Supported I → ∀ t : ℝ,
        rowWeight η (fixedBadMask*u) 1 1 t I*
          (leftCoefficient e r ρ (primaryGenerator I)*rayCharacter ξ₁ (primaryGenerator I)) =
          idealMask u I*heightCoeff τ₁ t I) ∧
      (∀ u : HeckeO, ∀ I : HeckeIdeal, Supported I → ∀ t : ℝ,
        rowWeight η (fixedBadMask*u) 1 1 t I*
          (rightCoefficient e r ρ (primaryGenerator I)*rayCharacter ξ₂ (primaryGenerator I)) =
          idealMask u I*heightCoeff τ₂ t I) := by
  obtain ⟨τ₁,τ₂,hM₁,hM₂,h₁,h₂⟩ := exists_first_ideal_pair η fixedBadMask fixed_mask_ne_zero
    (dvd_mul_right goodLambda (2:HeckeO)) (dvd_mul_left (2:HeckeO) goodLambda) C D hC E ξ₁ ξ₂
  refine ⟨τ₁,τ₂,hM₁,hM₂,h₁,h₂,?_,?_⟩
  · intro u I hI t
    rw [rowWeight_mask_factor η u I hI t,heightCoeff,h₁ I hI t]
    ring
  · intro u I hI t
    rw [rowWeight_mask_factor η u I hI t,heightCoeff,h₂ I hI t]
    ring

lemma divisor_column_masked (η τ : Character) (F : HeckeO → ℂ) (ξ : RayCharacter)
    (hτ : ∀ I : HeckeIdeal, Supported I → ∀ t : ℝ,
      heightCoeff τ t I=rowWeight η fixedBadMask 1 1 t I*
        (F (primaryGenerator I)*rayCharacter ξ (primaryGenerator I)))
    (u : HeckeO) (L I : HeckeIdeal) (hI : Supported I) (β : HeckeIdeal → ℂ) (t : ℝ) :
    divisorCoefficient L primaryGenerator
      (fun J => β J*rowWeight η (fixedBadMask*u) 1 1 t J*F (primaryGenerator J)) ξ I =
      (if L∣I then maskedSource u β I else 0)*heightCoeff τ t I := by
  rw [divisorCoefficient,primary_span_supported I hI,rowWeight_mask_factor η u I hI t,hτ I hI t]
  split_ifs
  · simp only [maskedSource]; ring
  · ring

lemma maskedSource_eq_of_live (u : HeckeO) (β : HeckeIdeal → ℂ)
    (h : ∀ I, β I≠0 → IsCoprime I ⟮u⟯) : maskedSource u β=β := by
  funext I
  by_cases hi : β I=0
  · simp [maskedSource,hi]
  · simp [maskedSource,idealMask,h I hi]

end OAI.SevenEighths.CenteredMomentFirstMaskedFamily

namespace OAI.SevenEighths.CenteredMomentFirstPhysicalSource

section
open scoped Classical
open CenteredMomentFirstAllocationGaussEnergy CenteredMomentCommonAllocationSum
open CenteredMomentCommonRadialData CenteredMomentAmplificationChildInput
open CenteredMomentCommonProfile CenteredMomentAddedZeroUniform
variable {ι : Type*} [Fintype ι]

lemma frozen_live_control (B : Tuple ι) (M : ι→ℝ) :
    frozenControl B M * (∏i : liveIndices B,M i.val) = ∏i,M i := by
  rw [Finset.prod_coe_sort (liveIndices B) M]
  unfold frozenControl liveIndices
  rw [mul_comm]
  apply Finset.prod_filter_mul_prod_filter_not

section
variable (s : Input ι) (C R : EisIdeal)

lemma frozen_child_control
    (B : actualAllocations s.pools C) (τ : HeckeFamily.Character) (t : ℝ) :
    frozenControl B.val s.M^2 * (∏i,(child s C R B τ t).M i)^2 = (∏i,s.M i)^2 := by
  rw [←mul_pow]
  exact congrArg (·^2) <| frozen_live_control B.val s.M

lemma allocated_control_sum (τ : HeckeFamily.Character) (t : ℝ) :
    (∑B : actualAllocations s.pools C,
      frozenControl B.val s.M^2 * (∏i,(child s C R B τ t).M i)^2) =
      (actualAllocations s.pools C |>.card:ℝ) * (∏i,s.M i)^2 := by
  simp only [frozen_child_control,Finset.sum_const,Finset.card_univ,Fintype.card_coe,
    nsmul_eq_mul]

end

theorem allocated_control_mass (N : ℕ) (ε : ℝ) (hε : 0<ε) :
    ∃D : ℝ,0<D ∧ ∀{κ : Type*}[Fintype κ],Fintype.card κ≤N →
      ∀(s : Input κ)(C R : EisIdeal),C≠0 →
      ∀(τ : HeckeFamily.Character)(t : ℝ),
        (actualAllocations s.pools C |>.card:ℝ)/𝒩 C *
          (∑B : actualAllocations s.pools C,
            frozenControl B.val s.M^2 * (∏i,(child s C R B τ t).M i)^2) ≤
          D*𝒩 C^(ε-1)*(∏i,s.M i)^2 := by
  obtain ⟨D,hD,hcard⟩ := CenteredMomentAllocationCost.actualAllocations_uniform_small_power
    (N+2) (ε/2) <| half_pos hε
  refine ⟨D^2,sq_pos_of_pos hD,?_⟩
  intro κ _ hn s C R hC τ t
  have hN := CenteredMomentFirstScale.norm_pos C hC
  have hs := pow_le_pow_left₀ (Nat.cast_nonneg (actualAllocations s.pools C).card) (hcard (ι:=κ⊕Fin 2) (by simp only [Fintype.card_sum,Fintype.card_fin];omega)
    s.pools C hC) 2
  rw [mul_pow,←Real.rpow_mul_natCast hN.le,show ε/2*(2:ℕ)=ε by norm_num] at hs
  rw [allocated_control_sum]
  calc
    _ ≤ D^2*𝒩 C^ε/𝒩 C * (∏i,s.M i)^2 :=
      le_of_eq_of_le (by ring) <| mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hs hN.le) <| sq_nonneg _
    _ = _ := by rw [Real.rpow_sub hN,Real.rpow_one];ring

end
open scoped Classical
open ActualEisensteinCubic ConcreteTraceCRT HeckeFamily CenteredMomentSecondHeightFamily
open CenteredMomentCanonicalFirst

def fixedPresentationCost : ℝ:=
  𝒩 ⟮fixedBadMask⟯*Ideal.absNorm ⟮(72:Eis)⟯

theorem fixedPresentationCost_pos : 0<fixedPresentationCost:=by
  apply mul_pos
  · exact_mod_cast Nat.pos_of_ne_zero
      <| Ideal.absNorm_eq_zero_iff.not.mpr <| by simpa using fixedBadMask_ne_zero
  simp

theorem fixed_presentation_norm (η τ:Character)(C D:EisIdeal)(E:Finset <| CommonIndex C D)
    (hM:τ.modulus=η.modulus*⟮fixedBadMask⟯*⟮(72:Eis)⟯*
      ⟮primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E*activeConductor C D⟯):
    (τ.modulus.absNorm:ℝ)=fixedPresentationCost*(η.modulus.absNorm:ℝ)*
      ‖eisEmbedding <| primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E‖^2*
      ‖eisEmbedding <| activeConductor C D‖^2:=by
  rw [hM,←Ideal.span_singleton_mul_span_singleton]
  simp only [map_mul,Nat.cast_mul,eisEmbedding_norm_sq_eq_absNorm_span,fixedPresentationCost]
  ring

theorem fixed_pair_presentation_caps (η τ₁ τ₂:Character)(C D:EisIdeal)
    (E:Finset <| CommonIndex C D)
    (hM₁:τ₁.modulus=η.modulus*⟮fixedBadMask⟯*⟮(72:Eis)⟯*
      ⟮primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E*activeConductor C D⟯)
    (hM₂:τ₂.modulus=η.modulus*⟮fixedBadMask⟯*⟮(72:Eis)⟯*
      ⟮primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E*activeConductor C D⟯):
    (τ₁.modulus.absNorm:ℝ)≤fixedPresentationCost*(η.modulus.absNorm:ℝ)*
      ‖eisEmbedding <| primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E‖^2*
      ‖eisEmbedding <| activeConductor C D‖^2 ∧
    (τ₂.modulus.absNorm:ℝ)≤fixedPresentationCost*(η.modulus.absNorm:ℝ)*
      ‖eisEmbedding <| primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E‖^2*
      ‖eisEmbedding <| activeConductor C D‖^2:=
  ⟨fixed_presentation_norm η τ₁ C D E hM₁ |>.le,fixed_presentation_norm η τ₂ C D E hM₂ |>.le⟩

open ConcretePrimeRowBridge CanonicalQuadraticSieve CenteredMomentFirstColumns
open CenteredMomentHeckeColumnWindow CenteredMomentHeckeExpansion CenteredMomentFirstMaskedFamily
open CenteredMomentFirstAmplificationChoice CenteredMomentSourceProfileMass
open CenteredMomentSupportedZeroEnergy CenteredMomentChildAssembly RayFourExpansion CompletedGauss

structure FixedPair (η:Character)(C D:EisIdeal)(hC:Supported C)
    (E:Finset <| CommonIndex C D)(ξ₁ ξ₂:RayCharacter) where
  left : Character
  right : Character
  left_modulus : left.modulus=η.modulus*⟮fixedBadMask⟯*⟮(72:Eis)⟯*
    ⟮primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E*activeConductor C D⟯
  right_modulus : right.modulus=η.modulus*⟮fixedBadMask⟯*⟮(72:Eis)⟯*
    ⟮primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E*activeConductor C D⟯
  left_height : ∀I:EisIdeal,Supported I→∀t:ℝ,
    heightCoeff left t I=rowWeight η fixedBadMask 1 1 t I*
      (leftCoefficient (primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E)
        (activeConductor C D) (finiteSexticRow (activePrime C D) (activeGood C D hC)
          <| activeExponent C D) (primaryGenerator I)*rayCharacter ξ₁ (primaryGenerator I))
  right_height : ∀I:EisIdeal,Supported I→∀t:ℝ,
    heightCoeff right t I=rowWeight η fixedBadMask 1 1 t I*
      (rightCoefficient (primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E)
        (activeConductor C D) (finiteSexticRow (activePrime C D) (activeGood C D hC)
          <| activeExponent C D) (primaryGenerator I)*rayCharacter ξ₂ (primaryGenerator I))

def fixedPair (η:Character)(C D:EisIdeal)(hC:Supported C)
    (E:Finset <| CommonIndex C D)(ξ₁ ξ₂:RayCharacter):FixedPair η C D hC E ξ₁ ξ₂:=
  Classical.choice <| by
    obtain ⟨τ₁,τ₂,hM₁,hM₂,h₁,h₂,_,_⟩:=exists_canonical_masked_pair η C D hC E ξ₁ ξ₂
    exact ⟨⟨τ₁,τ₂,hM₁,hM₂,h₁,h₂⟩⟩

theorem FixedPair.conductor_caps {η:Character}{C D:EisIdeal}{hC:Supported C}
    {E:Finset <| CommonIndex C D}{ξ₁ ξ₂:RayCharacter}(F:FixedPair η C D hC E ξ₁ ξ₂):
    (F.left.modulus.absNorm:ℝ)≤fixedPresentationCost*(η.modulus.absNorm:ℝ)*
      ‖eisEmbedding <| primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E‖^2*
      ‖eisEmbedding <| activeConductor C D‖^2 ∧
    (F.right.modulus.absNorm:ℝ)≤fixedPresentationCost*(η.modulus.absNorm:ℝ)*
      ‖eisEmbedding <| primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E‖^2*
      ‖eisEmbedding <| activeConductor C D‖^2:=
  fixed_pair_presentation_caps η F.left F.right C D E F.left_modulus F.right_modulus

variable {ι:Type*}[Fintype ι]

local instance firstFixedFamilyDecidableEq : DecidableEq (ι⊕Fin 2):=Classical.decEq _

variable (s:OriginalData ι)

theorem beta_coprime (I:EisIdeal)(h:s.beta I≠0):IsCoprime I s.R:=by
  obtain ⟨v,hv,hv0,he⟩:=finiteColumnCoefficient_witness (Fintype.piFinset s.S) s.profile I h
  rw [←he]
  by_contra hn
  apply hv0
  simp only [OriginalData.profile,profileCoefficient,hn,ite_false,mul_zero,zero_mul]

lemma extracted_mask_redundant (C:EisIdeal):
    maskedSource (idealGenerator s.R) (fun I=>s.beta <| C*I)=(fun I=>s.beta <| C*I):=by
  apply maskedSource_eq_of_live
  intro I hI
  rw [span_idealGenerator]
  exact beta_coprime s (C*I) hI |>.of_mul_left_right

theorem fixed_divisor_column (η τ:Character)(C:EisIdeal)
    (F:Eis→ℂ)(ξ:RayCharacter)
    (hτ:∀I:EisIdeal,Supported I→∀t:ℝ,heightCoeff τ t I=
      rowWeight η fixedBadMask 1 1 t I*(F (primaryGenerator I)*rayCharacter ξ (primaryGenerator I)))
    (L I:EisIdeal)(hI:Supported I)(t:ℝ):
    divisorCoefficient L primaryGenerator
      (fun J=>s.beta (C*J)*rowWeight η (fixedBadMask*idealGenerator s.R) 1 1 t J*
        F (primaryGenerator J)) ξ I=
      (if L∣I then s.beta <| C*I else 0)*heightCoeff τ t I:=by
  have hh:=divisor_column_masked η τ F ξ hτ (idealGenerator s.R) L I hI (fun J=>s.beta <| C*J) t
  rw [extracted_mask_redundant] at hh
  exact hh

end OAI.SevenEighths.CenteredMomentFirstPhysicalSource

namespace OAI.SevenEighths.CenteredMomentFirstSourceConductorCaps
open scoped Classical
open Filter ActualEisensteinCubic ConcreteTraceCRT HeckeFamily CanonicalQuadraticSieve
open RayFourExpansion CenteredMomentFirstPhysicalSource CenteredMomentFirstCanonicalFamily
open CenteredMomentCanonicalFirst CenteredMomentCompleteCommon
open CenteredMomentAmplificationRadicalFamily CenteredMomentChildRows
open CenteredMomentSecondHeightFamily

lemma divisor_norm_le (I C : EisIdeal) (hC : C≠0) (h : I∣C) :
    𝒩 I≤C.absNorm := by
  exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr hC)
    <| map_dvd Ideal.absNorm h

section
variable (η : Character) (C D : EisIdeal) (hC : Supported C) (E : Finset <| CommonIndex C D)
include hC

lemma original_factor_caps :
    ‖eisEmbedding <| primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E‖^2≤C.absNorm ∧
    ‖eisEmbedding <| activeConductor C D‖^2≤C.absNorm := by
  rw [eisEmbedding_norm_sq_eq_absNorm_span,eisEmbedding_norm_sq_eq_absNorm_span]
  exact ⟨divisor_norm_le _ C hC.1 <| subsetGenerator_span_dvd C D E |>.trans <| commonPart_dvd C D hC.1,
    divisor_norm_le _ C hC.1 <| activeConductor_span_dvd C D |>.trans <| commonPart_dvd C D hC.1⟩

theorem fixed_pair_caps (ξ₁ ξ₂ : RayCharacter)
    (F : FixedPair η C D hC E ξ₁ ξ₂) :
    (F.left.modulus.absNorm:ℝ)≤fixedPresentationCost*(η.modulus.absNorm:ℝ)*𝒩 C^2 ∧
    (F.right.modulus.absNorm:ℝ)≤fixedPresentationCost*(η.modulus.absNorm:ℝ)*𝒩 C^2 := by
  have h:=original_factor_caps C D hC E
  have hb : fixedPresentationCost*(η.modulus.absNorm:ℝ)*
      ‖eisEmbedding <| primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E‖^2*
      ‖eisEmbedding <| activeConductor C D‖^2≤
      fixedPresentationCost*(η.modulus.absNorm:ℝ)*𝒩 C^2 := by
    nlinarith [mul_le_mul h.1 h.2 (sq_nonneg _) (Nat.cast_nonneg C.absNorm),
      mul_nonneg fixedPresentationCost_pos.le (Nat.cast_nonneg η.modulus.absNorm)]
  exact ⟨F.conductor_caps.1.trans hb,F.conductor_caps.2.trans hb⟩

end

def rayCost : ℝ := ⟮(12:Eis)⟯.absNorm*fixedPresentationCost

lemma rayCost_nonneg : 0≤rayCost :=
  mul_nonneg (Nat.cast_nonneg _) fixedPresentationCost_pos.le

section
variable (η : Character) (C D : EisIdeal) (hC : Supported C) (E : Finset <| CommonIndex C D)
  (ξ₁ ξ₂ : RayCharacter) (F : FixedPair η C D hC E ξ₁ ξ₂) (ρ υ : Character)
  (hρ : ρ=F.left ∨ ρ=F.right) (χ : RayCharacter) (p : Eis) (hp : p≠0) (k : ℕ)
  (hυ : υ.modulus.absNorm≤radicalBound (childCharacter ρ χ) fixedBadMask p k)
include hp hυ

theorem radical_once_cap :
    (υ.modulus.absNorm:ℝ)≤rayCost*(ρ.modulus.absNorm:ℝ)*⟮p⟯.absNorm := by
  have hP := Nat.one_le_iff_ne_zero.mpr
    <| Ideal.absNorm_eq_zero_iff.not.mpr <| Ideal.span_singleton_eq_bot.not.mpr hp
  have ht : (if k=0 then 1 else ⟮p⟯.absNorm)≤⟮p⟯.absNorm := by
    split_ifs <;> omega
  have hr:=CenteredMomentSecondRadicalBudget.child_modulus_bound ρ χ
  have hn : υ.modulus.absNorm≤
      ρ.modulus.absNorm*⟮(12:Eis)⟯.absNorm*
      ⟮fixedBadMask⟯.absNorm*⟮(72:Eis)⟯.absNorm*⟮p⟯.absNorm := by
    apply hυ.trans
    unfold radicalBound
    gcongr
  have hh : (υ.modulus.absNorm:ℝ)≤
      (ρ.modulus.absNorm:ℝ)*⟮(12:Eis)⟯.absNorm*
      ⟮fixedBadMask⟯.absNorm*⟮(72:Eis)⟯.absNorm*⟮p⟯.absNorm := by
    exact_mod_cast hn
  convert hh using 1 ; unfold rayCost fixedPresentationCost ; ring

include hρ in
theorem fixed_error_cap :
    (υ.modulus.absNorm:ℝ)≤rayCost*fixedPresentationCost*
      (η.modulus.absNorm:ℝ)*𝒩 C^2*⟮p⟯.absNorm := by
  have hf:=fixed_pair_caps η C D hC E ξ₁ ξ₂ F
  have hr : (ρ.modulus.absNorm:ℝ)≤fixedPresentationCost*(η.modulus.absNorm:ℝ)*𝒩 C^2 := by
    rcases hρ with rfl|rfl
    · exact hf.1
    · exact hf.2
  apply radical_once_cap ρ υ χ p hp k hυ |>.trans
  convert (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr rayCost_nonneg)
    <| Nat.cast_nonneg ⟮p⟯.absNorm) using 1 ; ring

end

theorem eventually_caps (ε : ℝ) (hε : 0<ε) :
    ∀ᶠZ:ℝ in atTop,1<Z ∧ ∀η:Character,∀(C D:EisIdeal)(hC:Supported C),
    ∀(E:Finset <| CommonIndex C D)(ξ₁ ξ₂:RayCharacter)(F:FixedPair η C D hC E ξ₁ ξ₂),
    ∀q B:ℝ,(η.modulus.absNorm:ℝ)≤Z^q→𝒩 C≤Z^B→
    (F.left.modulus.absNorm:ℝ)≤Z^(q+2*B+ε) ∧
    (F.right.modulus.absNorm:ℝ)≤Z^(q+2*B+ε) ∧
    ∀(ρ υ:Character), (ρ=F.left∨ρ=F.right)→∀(χ:RayCharacter)(p:Eis),p≠0→
    ∀(k:ℕ)(r:ℝ),υ.modulus.absNorm≤radicalBound (childCharacter ρ χ) fixedBadMask p k→
    𝒩 ⟮p⟯≤Z^r→(υ.modulus.absNorm:ℝ)≤Z^(q+2*B+r+ε) := by
  filter_upwards [((Filter.tendsto_atTop.1 <| tendsto_rpow_atTop hε)
    <| max fixedPresentationCost <| rayCost*fixedPresentationCost),eventually_gt_atTop (1:ℝ)] with Z hconst hZ
  refine ⟨hZ,?_⟩
  intro η C D hC E ξ₁ ξ₂ F q B hη hCcap
  have hz :=zero_lt_one.trans hZ
  have hm:=fixed_pair_caps η C D hC E ξ₁ ξ₂ F
  have hb : fixedPresentationCost*(η.modulus.absNorm:ℝ)*𝒩 C^2≤Z^(q+2*B+ε) := by
    calc
      _≤Z^ε*Z^q*(Z^B)^2 := by
        gcongr
        exact (le_max_left _ _).trans hconst
      _=_ := by rw [←Real.rpow_natCast,←Real.rpow_mul hz.le,←Real.rpow_add hz,←Real.rpow_add hz];congr 1;ring
  refine ⟨hm.1.trans hb,hm.2.trans hb,?_⟩
  intro ρ υ hρ χ p hp k r hυ hP
  apply (fixed_error_cap η C D hC E ξ₁ ξ₂ F ρ υ hρ χ p hp k hυ).trans
  calc
    _≤Z^ε*Z^q*(Z^B)^2*Z^r := by
      gcongr
      exact (le_max_right _ _).trans hconst
    _=_ := by rw [←Real.rpow_natCast,←Real.rpow_mul hz.le,←Real.rpow_add hz,←Real.rpow_add hz,←Real.rpow_add hz];congr 1;ring

end OAI.SevenEighths.CenteredMomentFirstSourceConductorCaps
