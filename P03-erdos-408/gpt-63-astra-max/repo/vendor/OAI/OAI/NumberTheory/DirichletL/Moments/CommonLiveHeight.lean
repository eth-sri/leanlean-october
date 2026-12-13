module

public import OAI.NumberTheory.DirichletL.Moments.CommonRadialData

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentRadialPointwiseEnergy
open scoped Classical
open CenteredMomentEligibleEnergy CenteredMomentRadialEligibleEnergy
open CenteredMomentDivisorAllocation CenteredMomentDivisorRaw
variable {ι:Type*} [Fintype ι] [DecidableEq ι]

lemma inverse_reduction (s:Data ι) (D:EisIdeal) (hD:Squarefree D)
    (a:Allocation D (Finset.univ:Finset (ι⊕Fin 2))) (ha:a∈s.toSource.active D)
    (Z:ℝ) (hZ:1<Z) :
    1/formalReductionFactor D a s.P≤Z^s.toSource.allowance Z/𝒩 D := by
  have hh:=s.toSource.active_pair_weight s.toSource D hD a a ha ha Z hZ
  rw [show formalReductionFactor D a s.P*formalReductionFactor D a s.P=
    formalReductionFactor D a s.P^2 by ring,Real.sqrt_sq (s.reduction_pos D a).le] at hh
  convert hh using 1
  congr 2
  ring

theorem actual_pointwise_divisor (N:ℕ) (hι:Fintype.card ι≤N) (ε:ℝ) (hε:0<ε) :
    ∃C:ℝ,0<C ∧ ∀(s:Data ι) (r:Radial) (D:EisIdeal),Squarefree D →
      ∀E Z:ℝ,0≤E → 1<Z → (∀a∈s.toSource.active D,childEnergy s r D a≤E) →
      energy s r D≤C*𝒩 D^(2*ε)*Z^s.toSource.allowance Z*
        (s.profileFactor*E)/𝒩 D := by
  obtain ⟨C₁,hC₁,henergy⟩:=CenteredMomentRadialEligibleEnergy.actual_source_from_children N hι ε hε
  obtain ⟨C₂,hC₂,hcard⟩:=CenteredMomentDivisorEnergy.allocation_card_small_power (ι:=ι⊕Fin 2) (N+2) (by omega) ε hε
  refine ⟨C₁*C₂,by positivity,?_⟩
  intro s r D hD E Z hE hZ hc
  have hn:0<𝒩 D:=by
    exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr hD.ne_zero
  have hp:0≤𝒩 D^ε:=Real.rpow_nonneg hn.le _
  have hsz:(s.toSource.active D |>.card:ℝ)≤C₂*𝒩 D^ε:=by
    apply (show (s.toSource.active D |>.card:ℝ)≤Fintype.card (Allocation D (Finset.univ:Finset (ι⊕Fin 2))) by
      exact_mod_cast Finset.card_le_univ _).trans
    apply hcard D hD.ne_zero Finset.univ
    simp only [Finset.card_univ,Fintype.card_sum,Fintype.card_fin]
    omega
  have hs:(∑a∈s.toSource.active D,1/formalReductionFactor D a s.P)≤
      C₂*𝒩 D^ε*(Z^s.toSource.allowance Z/𝒩 D):=le_trans
      (Finset.sum_le_sum fun a ha=>inverse_reduction s D hD a ha Z hZ)
      <| le_of_eq_of_le (by simp) <| mul_le_mul_of_nonneg_right hsz <| div_nonneg (Real.rpow_nonneg (by linarith) _) hn.le
  apply henergy s r D hD E hE hc |>.trans
  exact le_of_le_of_eq (mul_le_mul_of_nonneg_left hs <| mul_nonneg (mul_nonneg (mul_nonneg hC₁.le hp) s.profile_nonneg) hE) <| by
      have he:𝒩 D^ε*𝒩 D^ε=𝒩 D^(2*ε):=by
        rw [←Real.rpow_add hn];congr 1;ring
      grind

end OAI.SevenEighths.CenteredMomentRadialPointwiseEnergy

namespace OAI.SevenEighths.CenteredMomentRadialPointwiseUniform
open scoped Classical
open CenteredMomentEligibleEnergy CenteredMomentRadialEligibleEnergy
open CenteredMomentRadialPointwiseEnergy CenteredMomentUniformDivisorShell CenteredMomentSlotRatios
variable {ι:Type*} [Fintype ι] [DecidableEq ι]

def Bound (ι:Type*) [Fintype ι] [DecidableEq ι] (C ε:ℝ) : Prop :=
  ∀(s:Data ι) (r:Radial) (D:EisIdeal),Squarefree D →
    ∀E Z:ℝ,0≤E → 1<Z → (∀a∈s.toSource.active D,childEnergy s r D a≤E) →
    energy s r D≤C*𝒩 D^(2*ε)*Z^s.toSource.allowance Z*
      (s.profileFactor*E)/𝒩 D

theorem uniform_subset (ε:ℝ) (hε:0<ε) : ∃C:ℝ,0<C ∧ ∀J:Finset ι,Bound J C ε := by
  have he (J:Finset ι):∃C:ℝ,0<C ∧ Bound J C ε:=
    actual_pointwise_divisor (Fintype.card ι) (by simpa using Finset.card_le_univ J) ε hε
  choose C hC hb using he
  let D :=1+∑J:Finset ι,C J
  have hs:0≤∑J:Finset ι,C J:=Finset.sum_nonneg fun J _=>hC J |>.le
  refine ⟨D,by linarith,?_⟩
  intro J s r I hI E Z hE hZ hc
  have hd:C J≤D:=by
    have hh:=Finset.single_le_sum (fun J _=>hC J |>.le) <| Finset.mem_univ J
    dsimp [D];linarith
  apply hb J s r I hI E Z hE hZ hc |>.trans
  apply div_le_div_of_nonneg_right _ <| Nat.cast_nonneg _
  apply mul_le_mul_of_nonneg_right _ <| mul_nonneg s.profile_nonneg hE
  gcongr

theorem actual_uniform_divisor (lo hi:ι→ℝ) (B δ:ℝ) (hB:0≤B) (hδ:0<δ) :
    ∃C:ℝ,0<C ∧ ∀(J:Finset ι) (s:Data J),(∀i:J,s.lo i=lo i) → (∀i:J,s.hi i=hi i) →
      ∀(r:Radial) (D:EisIdeal),Squarefree D → ∀E Z:ℝ,0≤E → 1<Z →
      𝒩 D≤Z^B → (∀a∈s.toSource.active D,childEnergy s r D a≤E) →
      energy s r D≤C*Z^δ*(s.profileFactor*E)/𝒩 D := by
  let ε :=δ/(2*(B+1))
  obtain ⟨C,hC,hbound⟩:=uniform_subset (ι:=ι) ε <| div_pos hδ <| by positivity
  let A :=Real.exp <| ∑i,logWindow (lo i) (hi i)
  refine ⟨C*A,by positivity,?_⟩
  intro J s hlo hhi r D hD E Z hE hZ hN hc
  have hz :=zero_lt_one.trans hZ
  have ha:Z^s.toSource.allowance Z≤A:=by
    dsimp [A]
    rw [←numerical_allowance Z _ hZ]
    exact Real.rpow_le_rpow_of_exponent_le hZ.le <| subset_allowance J s.toSource lo hi hlo hhi Z hZ
  have hp:𝒩 D^(2*ε)≤Z^δ:=by
    apply Real.rpow_le_rpow (Nat.cast_nonneg _) hN (by positivity) |>.trans
    rw [←Real.rpow_mul hz.le]
    apply Real.rpow_le_rpow_of_exponent_le hZ.le
    have he:ε*(2*(B+1))=δ:=div_mul_cancel₀ δ <| by positivity
    nlinarith
  apply hbound J s r D hD E Z hE hZ hc |>.trans
  apply div_le_div_of_nonneg_right _ <| Nat.cast_nonneg _
  apply mul_le_mul_of_nonneg_right _ <| mul_nonneg s.profile_nonneg hE
  exact le_of_le_of_eq (mul_le_mul (mul_le_mul_of_nonneg_left hp hC.le) ha
      (Real.rpow_nonneg hz.le _) <| by positivity) <| by ring

end OAI.SevenEighths.CenteredMomentRadialPointwiseUniform

namespace OAI.SevenEighths.CenteredMomentCommonRadialCost
open scoped Classical
open CenteredMomentCommonRadialData CenteredMomentCommonAllocationSum CenteredMomentAllocationCost
variable {ι:Type*} [Fintype ι] [DecidableEq ι]

lemma sqrt_nat_le_add_one (n:ℕ) : Real.sqrt (n:ℝ)≤(n:ℝ)+1 := by
  apply Real.sqrt_le_iff.mpr
  constructor
  · positivity
  · nlinarith [sq_nonneg (n:ℝ),Nat.cast_nonneg (α:=ℝ) n]

variable (B δ:ℝ) (hB:0≤B) (hδ:0<δ)
include hB hδ

omit [DecidableEq ι] in
 theorem paired_card_subpower :
    ∃C0:ℝ,0<C0 ∧ ∀(s:Input ι) (C D:EisIdeal),C≠0 → D≠0 →
      ∀Z:ℝ,1<Z → 𝒩 C≤Z^B → 𝒩 D≤Z^B →
      Real.sqrt (actualAllocations s.pools C |>.card:ℝ)*Real.sqrt (actualAllocations s.pools D |>.card:ℝ)*
        ((actualAllocations s.pools C |>.card:ℝ)*(actualAllocations s.pools D |>.card:ℝ))≤C0*Z^δ := by
  let ε :=δ/(4*(B+1))
  have hε:0<ε:=div_pos hδ <| by positivity
  obtain ⟨D0,hD0,hcard⟩:=actualAllocations_uniform_small_power (Fintype.card (ι⊕Fin 2)) ε hε
  refine ⟨(D0+1)^4,by positivity,?_⟩
  intro s C D hC hD Z hZ hNC hND
  have hz :=zero_lt_one.trans hZ
  have bound (I:EisIdeal) (hI:I≠0) (hn:𝒩 I≤Z^B):
      (actualAllocations s.pools I |>.card:ℝ)+1≤(D0+1)*Z^(B*ε):=by
    have hi:(1:ℝ)≤Ideal.absNorm I:=by exact_mod_cast Nat.one_le_iff_ne_zero.mpr <| Ideal.absNorm_eq_zero_iff.not.mpr hI
    have hh:=hcard (le_refl <| Fintype.card (ι⊕Fin 2)) s.pools I hI
    have hp:𝒩 I^ε≤Z^(B*ε):=by
      apply Real.rpow_le_rpow (by positivity) hn hε.le |>.trans_eq
      rw [←Real.rpow_mul hz.le]
    have hone:1≤Z^(B*ε):=Real.one_le_rpow hZ.le <| mul_nonneg hB hε.le
    nlinarith [mul_le_mul_of_nonneg_left hp hD0.le]
  have hc:=bound C hC hNC
  have hd:=bound D hD hND
  have hSc :=
    sqrt_nat_le_add_one _ |>.trans hc
  have hSd :=
    sqrt_nat_le_add_one _ |>.trans hd
  have hcc:(actualAllocations s.pools C |>.card:ℝ)≤(D0+1)*Z^(B*ε):=by linarith
  have hdd:(actualAllocations s.pools D |>.card:ℝ)≤(D0+1)*Z^(B*ε):=by linarith
  calc
    _≤(D0+1)*Z^(B*ε)*((D0+1)*Z^(B*ε))*
        ((D0+1)*Z^(B*ε)*((D0+1)*Z^(B*ε))):=by gcongr
    _=(D0+1)^4*Z^(4*B*ε):=by
      rw [show (D0+1)*Z^(B*ε)*((D0+1)*Z^(B*ε))*
        ((D0+1)*Z^(B*ε)*((D0+1)*Z^(B*ε)))=(D0+1)^4*(Z^(B*ε))^4 by ring,
        ←Real.rpow_mul_natCast hz.le]
      congr 2
      ring
    _≤_:=by
      apply mul_le_mul_of_nonneg_left _ <| by positivity
      apply Real.rpow_le_rpow_of_exponent_le hZ.le
      have he:ε*(4*(B+1))=δ:=div_mul_cancel₀ δ <| by positivity
      nlinarith

omit [DecidableEq ι] in
 theorem card_squared_subpower :
    ∃C0:ℝ,0<C0 ∧ ∀(s:Input ι) (C:EisIdeal),C≠0 →
      ∀Z:ℝ,1<Z → 𝒩 C≤Z^B →
      (actualAllocations s.pools C |>.card:ℝ)^2≤C0*Z^δ := by
  obtain ⟨C0,hC0,hbound⟩:=paired_card_subpower (ι:=ι) B δ hB hδ
  refine ⟨C0,hC0,?_⟩
  intro s C hC Z hZ hn
  have hh:=hbound s C C hC hC Z hZ hn hn
  rw [show Real.sqrt (actualAllocations s.pools C |>.card:ℝ)*
      Real.sqrt (actualAllocations s.pools C |>.card:ℝ)=(actualAllocations s.pools C |>.card:ℝ) by
    rw [←pow_two,Real.sq_sqrt <| Nat.cast_nonneg _]] at hh
  by_cases hz:(actualAllocations s.pools C).card=0
  · rw [hz,Nat.cast_zero,zero_pow <| by decide]
    positivity
  · have hc:(1:ℝ)≤(actualAllocations s.pools C).card:=by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
    apply le_trans ?_ hh
    nlinarith [sq_nonneg (actualAllocations s.pools C |>.card:ℝ)]

end OAI.SevenEighths.CenteredMomentCommonRadialCost

namespace OAI.SevenEighths.CenteredMomentCommonRadialSource
open scoped Classical
open CenteredMomentCommonRadialData CenteredMomentRadialEligibleEnergy
open CenteredMomentSourceRectangle CenteredMomentSourceMass CenteredMomentSourceProfileMass
open CenteredMomentSourceLiveColumn CenteredMomentCommonAllocationSum
open CenteredMomentAmplificationLiveMask CenteredMomentCommonRawScale
open CenteredMomentRestrictedSource CenteredMomentHeckeColumnWindow CenteredMomentFirstSectors
open CanonicalQuadraticSieve
variable {ι:Type*} [Fintype ι] [DecidableEq ι]

local instance : DecidableEq (ι⊕Fin 2) := Classical.decEq _

variable (s:Input ι)

def sourceEnergy (r:Radial) (C:EisIdeal) (hC:Supported C) (R seed L:EisIdeal) : ℝ :=
  let Q:=finiteColumns <| Fintype.piFinset s.pools
  let β:=finiteColumnCoefficient (Fintype.piFinset s.pools)
    <| profileCoefficient R s.ν s.W s.P s.W₁ s.W₂ s.X₁ s.X₂ s.Y₁ s.Y₂ 1 1 seed
  sourceRestrictedEnergy r.keep (residualPool C hC.1 Q)
    (fun I=>if IsCoprime C I ∧ L∣I then β <| C*I else 0)
    (heightCoeff s.η s.t) r.profile r.scale/(s.X₁*s.X₂*∏i,s.P i)

def commonCost (C:EisIdeal) : ℝ :=
  (actualAllocations s.pools C |>.card:ℝ)*
    ((∏i,s.M i)^2*max 1 s.upper^Fintype.card ι/𝒩 C)

theorem live_source_eq (r:Radial) (C R L:EisIdeal) (B:actualAllocations s.pools C) :
    sourceRestrictedEnergy r.keep
      (finiteColumns <| liveBox s.pools B.val <| alloc_ne s C B)
      (finiteColumnCoefficient (liveBox s.pools B.val <| alloc_ne s C B)
        <| maskedLiveProfile B.val C R L s.ν s.W s.P s.W₁ s.W₂ s.X₁ s.X₂ s.Y₁ s.Y₂ 1 1)
      (heightCoeff s.η s.t) r.profile r.scale/remainingRaw B.val (s.X₁*s.X₂) s.P=
      energy (commonData s C R B) r L := by
  rw [CenteredMomentCanonicalRetainedSource.liveBox_original_pools]
  have hcov₁:=plainCoverage_residualPool (s.pools <| Sum.inr 0) s.W₁ 1 _
    (alloc_ne s C B <| Sum.inr 0) s.X₁ s.Y₁ s.coverage₁
  have hcov₂:=plainCoverage_residualPool (s.pools <| Sum.inr 1) s.W₂ 1 _
    (alloc_ne s C B <| Sum.inr 1) s.X₂ s.Y₂ s.coverage₂
  simp only [one_mul] at hcov₁ hcov₂
  have hh:=CenteredMomentRadialSourceDictionary.actual_source_energy (commonData s C R B) r
    (residualPool (B.val <| Sum.inr 0) (alloc_ne s C B _) <| s.pools <| Sum.inr 0)
    (residualPool (B.val <| Sum.inr 1) (alloc_ne s C B _) <| s.pools <| Sum.inr 1)
    (R*C) L (B.val <| Sum.inr 0) (B.val <| Sum.inr 1) s.X₁ s.X₂ s.Y₁ s.Y₂
    rfl rfl rfl rfl rfl rfl hcov₁ hcov₂
  refine Eq.trans ?_ hh
  apply congrArg₂ fun x y : ℝ => x / y
  · simp only [maskedLiveProfile,commonData,one_mul,Input.pools,Sum.elim_inl]
  · dsimp only [remainingRaw,plainNorm,commonData]
    ring

end OAI.SevenEighths.CenteredMomentCommonRadialSource

namespace OAI.SevenEighths.CenteredMomentCommonRadialPointwise
open scoped Classical
open CenteredMomentCommonRadialData
variable {ι:Type*} [Fintype ι] [DecidableEq ι]

def profileCost (s:Input ι) : ℝ :=
  (∏i,s.M i)^2*max 1 s.upper^Fintype.card ι*s.toData.profileFactor

omit [DecidableEq ι] in
lemma profileCost_nonneg (s:Input ι) : 0≤profileCost s :=
  mul_nonneg (mul_nonneg (sq_nonneg _) <| by positivity) s.toData.profile_nonneg

end OAI.SevenEighths.CenteredMomentCommonRadialPointwise

namespace OAI.SevenEighths.CenteredMomentCommonHeightEnvelope
open scoped Classical
open HeckeFamily CenteredMomentCommonRadialData CenteredMomentCommonRadialPointwise
variable {ι:Type*} [Fintype ι] [DecidableEq ι]

def withHeight (s:Input ι) (η:Character) (t:ℝ) : Input ι := {s with η:=η,t:=t}

def envelope (s:Input ι) (C L:EisIdeal) (C0 Z δ E:ℝ) : ℝ :=
  C0*Z^δ*(profileCost s*E)*(s.X₁*s.X₂*∏i,s.P i)/(𝒩 C*Ideal.absNorm L)

end OAI.SevenEighths.CenteredMomentCommonHeightEnvelope

namespace OAI.SevenEighths.CenteredMomentCommonLiveFrozen
open scoped Classical SchwartzMap
open CenteredMomentCommonRadialSource CenteredMomentCommonRadialData CenteredMomentCommonRadialCost
open CenteredMomentRadialEligibleEnergy CenteredMomentCommonAllocationSum
open CenteredMomentCommonProfile CanonicalQuadraticSieve CenteredMomentCommonRadialPointwise
open CenteredMomentCommonRawScale CenteredMomentCommonRawCost CenteredMomentSourceLiveColumn
open CenteredMomentHeckeColumnWindow CenteredMomentRestrictedSourceNormalization
open CenteredMomentSecondLiveEnergy
variable {ι:Type*} [Fintype ι] [DecidableEq ι]

lemma source_mask_energy (keep:Eis→Prop) (Q:EisIdeals) (C L:EisIdeal)
    (c f:EisIdeal→ℂ) (W:𝒮ℂ) (K:ℝ):
    CenteredMomentRestrictedSource.sourceRestrictedEnergy keep Q
      (fun I=>if IsCoprime C I ∧ L∣I then c I else 0) f W K =
    CenteredMomentRestrictedSource.sourceRestrictedEnergy keep Q
      (fun I=>if IsCoprime C I then c I else 0)
      (fun I=>(if L∣I then 1 else 0)*f I) W K := by
  unfold CenteredMomentRestrictedSource.sourceRestrictedEnergy
  congr 1
  funext I
  grind

theorem original_source_weighted (s:Input ι) (r:Radial) (C:EisIdeal) (hC:Supported C)
    (R seed L:EisIdeal) (hseed:seed∣C) :
    sourceEnergy s r C hC R seed L≤(actualAllocations s.pools C |>.card:ℝ)*
      ∑B:actualAllocations s.pools C,
        ‖frozenCoefficient B.val C R s.ν s.W s.P‖^2/rawReduction B.val s.P*
          energy (commonData s C R B) r L := by
  have hh:=normalized_restricted_child_energy s.pools s.pools_ne
    s.prime C R seed hC hseed s.ν s.W s.P s.W₁ s.W₂
    s.X₁ s.X₂ s.Y₁ s.Y₂ 1 1 (s.X₁*s.X₂) (mul_pos s.X₁_pos s.X₂_pos)
    s.P_pos (fun I=>(if L∣I then 1 else 0)*heightCoeff s.η s.t I)
    r.keep r.profile r.scale r.scale_pos r.nonneg
  simp_rw [live_divisor_energy] at hh
  dsimp only [sourceEnergy]
  rw [source_mask_energy]
  apply hh.trans_eq
  apply congrArg ((actualAllocations s.pools C |>.card:ℝ)*·)
  apply Finset.sum_congr rfl
  intro B hB
  exact congrArg (‖frozenCoefficient B.val C R s.ν s.W s.P‖^2/rawReduction B.val s.P*·)
    <| live_source_eq s r C R L B

theorem actual_common_source_pointwise (lo hi:ι→ℝ) (B δ:ℝ) (hB:0≤B) (hδ:0<δ) :
    ∃C0:ℝ,0<C0 ∧ ∀(s:Input ι),(∀i,s.lo i=lo i) → (∀i,s.hi i=hi i) →
      ∀(r:Radial) (C:EisIdeal) (hC:Supported C) (R seed L:EisIdeal),seed∣C → Squarefree L →
      ∀E Z:ℝ,0≤E → 1<Z → 𝒩 C≤Z^B → 𝒩 L≤Z^B →
      (∀b:actualAllocations s.pools C,frozenCoefficient b.val C R s.ν s.W s.P≠0 → ∀a∈commonData s C R b |>.toSource.active L,
        childEnergy (commonData s C R b) r L a≤E) →
      sourceEnergy s r C hC R seed L≤C0*Z^δ*(profileCost s*E)/
        (𝒩 C*Ideal.absNorm L) := by
  obtain ⟨C₁,hC₁,hchild⟩:=CenteredMomentRadialPointwiseUniform.actual_uniform_divisor lo hi B (δ/2) hB <| by linarith
  obtain ⟨C₂,hC₂,hcount⟩:=card_squared_subpower (ι:=ι) B (δ/2) hB <| by linarith
  refine ⟨C₁*C₂,by positivity,?_⟩
  intro s hlo hhi r C hC R seed L hseed hL E Z hE hZ hNC hNL hc
  have hnC:0<𝒩 C:=by exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr hC.1
  have hnL:0<𝒩 L:=by exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr hL.ne_zero
  have hz :=zero_lt_one.trans hZ
  have hprof:=s.toData.profile_nonneg
  have heach (b:actualAllocations s.pools C) (hlive:frozenCoefficient b.val C R s.ν s.W s.P≠0):
      energy (commonData s C R b) r L≤C₁*Z^(δ/2)*(s.toData.profileFactor*E)/𝒩 L:=by
    apply hchild (liveIndices b.val) (commonData s C R b)
      (fun i=>hlo i.val) (fun i=>hhi i.val) r L hL E Z hE hZ hNL (hc b hlive) |>.trans
    apply div_le_div_of_nonneg_right _ hnL.le
    apply mul_le_mul_of_nonneg_left _ <| by positivity
    exact mul_le_mul_of_nonneg_right (common_profile_le s C R b) hE
  have hh:sourceEnergy s r C hC R seed L≤commonCost s C*
      ((actualAllocations s.pools C |>.card:ℝ)*(C₁*Z^(δ/2)*(s.toData.profileFactor*E)/𝒩 L)):=by
    apply original_source_weighted s r C hC R seed L hseed |>.trans
    unfold commonCost
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ <| Nat.cast_nonneg _
    calc
      _≤∑b:actualAllocations s.pools C,
          (∏i,s.M i)^2*max 1 s.upper^Fintype.card ι/𝒩 C*
            (C₁*Z^(δ/2)*(s.toData.profileFactor*E)/𝒩 L):=by
        apply Finset.sum_le_sum
        intro b hb
        by_cases hzero:frozenCoefficient b.val C R s.ν s.W s.P=0
        · simp only [hzero,norm_zero,zero_pow (by decide:2≠0),zero_div,zero_mul]
          positivity
        · exact mul_le_mul (frozen_normalized_cost (ι:=ι) b.val (alloc_ne s C b) C R hC.1
              (Finset.mem_filter.mp b.property).2 s.ν s.W s.P s.M s.P_pos s.ν_bound
              s.W_bound s.M_ge_one s.lower s.upper s.lower_pos s.slot_support) (heach b hzero)
            (CenteredMomentRadialEligibleEnergy.energy_nonneg _ _ _) <| by positivity
      _=_:=by simp <;> ring
  apply hh.trans
  calc
    _=(actualAllocations s.pools C |>.card:ℝ)^2*
        (C₁*Z^(δ/2)*(profileCost s*E)/(𝒩 C*Ideal.absNorm L)):=by
      unfold commonCost profileCost
      ring
    _ ≤ _ :=
      le_of_le_of_eq (mul_le_mul_of_nonneg_right (hcount s C hC.1 Z hZ hNC) <| div_nonneg (mul_nonneg (by positivity)
        <| mul_nonneg (profileCost_nonneg s) hE) <| mul_nonneg hnC.le hnL.le) <| by
      have hp:Z^(δ/2)*Z^(δ/2)=Z^δ:=by rw [←Real.rpow_add hz];congr 1;ring
      grind

end OAI.SevenEighths.CenteredMomentCommonLiveFrozen

namespace OAI.SevenEighths.CenteredMomentCommonLiveHeight
open scoped Classical
open HeckeFamily CenteredMomentCommonRadialSource CenteredMomentCommonRadialData
open CenteredMomentCommonRadialPointwise CenteredMomentRadialEligibleEnergy
open CenteredMomentSourceMass CenteredMomentSourceProfileMass CenteredMomentRestrictedSource
open CenteredMomentHeckeColumnWindow CenteredMomentFirstSectors CenteredMomentCommonAllocationSum
open CanonicalQuadraticSieve
variable {ι:Type*} [Fintype ι] [DecidableEq ι]

local instance : DecidableEq (ι⊕Fin 2) := Classical.decEq _

open CenteredMomentCommonHeightEnvelope CenteredMomentSourceLiveColumn

theorem actual_height_envelope (lo hi:ι→ℝ) (B δ:ℝ) (hB:0≤B) (hδ:0<δ) :
    ∃C0:ℝ,0<C0 ∧ ∀(s:Input ι),(∀i,s.lo i=lo i) → (∀i,s.hi i=hi i) →
      ∀(r:Radial) (C:EisIdeal) (hC:Supported C) (R seed L:EisIdeal),seed∣C → Squarefree L →
      ∀E Z:ℝ,0≤E → 1<Z → 𝒩 C≤Z^B → 𝒩 L≤Z^B →
      ∀J:ℕ,∀(τ:Character) (v:ℝ),
      (∀b:actualAllocations s.pools C,frozenCoefficient b.val C R s.ν s.W s.P≠0 → ∀a∈commonData (withHeight s τ v) C R b |>.toSource.active L,
        childEnergy (commonData (withHeight s τ v) C R b) r L a≤E*(1+‖v‖)^(2*J)) →
      let Q:=finiteColumns <| Fintype.piFinset s.pools
      let β:=finiteColumnCoefficient (Fintype.piFinset s.pools)
        <| profileCoefficient R s.ν s.W s.P s.W₁ s.W₂ s.X₁ s.X₂ s.Y₁ s.Y₂ 1 1 seed
      sourceRestrictedEnergy r.keep (residualPool C hC.1 Q)
        (fun I=>if IsCoprime C I ∧ L∣I then β <| C*I else 0)
        (heightCoeff τ v) r.profile r.scale≤envelope s C L C0 Z δ E*(1+‖v‖)^(2*J) := by
  obtain ⟨C0,hC0,hbound⟩:=CenteredMomentCommonLiveFrozen.actual_common_source_pointwise lo hi B δ hB hδ
  refine ⟨C0,hC0,?_⟩
  intro s hlo hhi r C hC R seed L hs hL E Z hE hZ hNC hNL J τ v hc
  have hh:=hbound (withHeight s τ v) hlo hhi r C hC R seed L hs hL
    (E*(1+‖v‖)^(2*J)) Z (mul_nonneg hE <| by positivity) hZ hNC hNL hc
  have hraw:0<s.X₁*s.X₂*∏i,s.P i:=mul_pos (mul_pos s.X₁_pos s.X₂_pos)
    <| Finset.prod_pos fun i _=>s.P_pos i
  unfold sourceEnergy at hh
  apply div_le_iff₀ hraw |>.mp hh |>.trans_eq
  change C0*Z^δ*(profileCost s*(E*(1+‖v‖)^(2*J)))/
      (𝒩 C*Ideal.absNorm L)*(s.X₁*s.X₂*∏i,s.P i)=_
  unfold envelope
  ring

end OAI.SevenEighths.CenteredMomentCommonLiveHeight
