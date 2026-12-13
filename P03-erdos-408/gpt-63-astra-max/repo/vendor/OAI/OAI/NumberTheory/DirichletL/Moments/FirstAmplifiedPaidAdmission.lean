module

public import OAI.NumberTheory.DirichletL.Moments.FirstAmplifiedCapacityCommon
public import OAI.NumberTheory.DirichletL.Moments.FirstSecondActiveErrorGates

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentFirstAmplifiedActiveCapacitySource
open scoped Classical
open HeckeFamily CenteredMomentCommonRadialData CenteredMomentCommonAllocationSum
open CenteredMomentCommonRawScale CenteredMomentAmplificationChildInput
open CenteredMomentAmplificationChildSourceCaps CenteredMomentFirstSecondActiveErrorGates
open CenteredMomentFirstAnnularInput
variable {ι:Type*}[Fintype ι]

theorem active_error_volume (s : Input ι) (C R : HeckeIdeal)
    (B : actualAllocations s.pools C) (τ : Character) (t : ℝ)
    (Q : HeckeIdeal) (hQ : Q≠0) (k : ℕ)
    (hslot : ∀i,∀I∈activeInput (child s C R B τ t) |>.slots i,IsCoprime Q I)
    (Bp : actualAllocations (activeInput <| child s C R B τ t).pools <| Q^k)
    (υ : Character) (v : ℝ) :
    volume (errorInput s C R B τ t Q k Bp υ v)=
      volume s/(rawReduction B.val s.P*𝒩 Q^k) := by
  rw [errorInput,child_volume _ Q hQ k hslot,active_volume,common_volume]
  ring

end OAI.SevenEighths.CenteredMomentFirstAmplifiedActiveCapacitySource

namespace OAI.SevenEighths.CenteredMomentFirstAmplifiedActiveAffine
open scoped Classical
open HeckeFamily CenteredMomentCommonRadialData CenteredMomentCommonAllocationSum
open CenteredMomentAmplificationChildInput CenteredMomentFirstAnnularInput
open CenteredMomentFirstSecondActiveErrorGates CenteredMomentAllocatedChildCapacity
open CenteredMomentEnergyInputParentCapacity CenteredMomentEnergyBands
variable {ι : Type*} [Fintype ι]

variable (s : Input ι) (C R : HeckeIdeal) (B : actualAllocations s.pools C) (τ : Character) (t : ℝ)
  (Q : HeckeIdeal) (k : ℕ) (Bp : actualAllocations (activeInput <| child s C R B τ t).pools <| Q^k)
  (υ : Character)

theorem active_error_slot_logs_le (v Z : ℝ) (hZ : 1<Z) (hP : ∀i,1≤s.P i) :
    (∑i,Real.logb Z (errorInput s C R B τ t Q k Bp υ v |>.P i))≤
      ∑i,Real.logb Z (s.P i) := by
  have hs := common_slot_logs_le (activeInput <| child s C R B τ t) (Q^k) Bp Z hZ fun i=>hP i.val
  exact hs.trans <| common_slot_logs_le s C B Z hZ hP

theorem active_error_parent_affine (v Z κ M : ℝ) (hZ : 1<Z) (hκ : 1/6≤κ) (hP : ∀i,1≤s.P i)
    (hcap : length Z s.X₁+length Z s.X₂+6*κ*(∑i,Real.logb Z (s.P i))≤M) :
    Real.logb Z (volume s)+(6*κ-1)*
      (∑i,Real.logb Z (errorInput s C R B τ t Q k Bp υ v |>.P i))≤M := by
  have hh := input_affine_capacity s Z κ M hZ hcap
  have hs := active_error_slot_logs_le s C R B τ t Q k Bp υ v Z hZ hP
  nlinarith

end OAI.SevenEighths.CenteredMomentFirstAmplifiedActiveAffine

namespace OAI.SevenEighths.CenteredMomentFirstAmplifiedPaidAdmission
open scoped Classical SchwartzMap
open HeckeFamily CanonicalQuadraticSieve CompletedGauss ActualEisensteinCubic
open CenteredMomentSourceLiveColumn CenteredMomentFirstAmplifiedCapacityRadius
open CenteredMomentCommonRadialData CenteredMomentCommonAllocationSum CenteredMomentCommonProfile
open CenteredMomentCommonRawScale CenteredMomentAmplificationChildInput
open CenteredMomentAmplificationChildSourceCaps CenteredMomentFirstAmplificationChoice
open CenteredMomentSectorLocalization CenteredMomentFirstPhysicalSource
open CenteredMomentSecondHeightFamily CenteredMomentFirstScale CenteredMomentCanonicalFirst
open CenteredMomentSecondPhysicalBlock CenteredMomentSecondRadicalBudget
open CenteredMomentAmplifiedRetainedRadius CenteredMomentFirstAmplifiedCapacityCommon
open CenteredMomentFirstAmplifiedCapacitySource CenteredMomentFirstAmplifiedActiveAffine
open CenteredMomentFirstAmplifiedActiveCapacitySource CenteredMomentFirstSecondActiveErrorGates
open CenteredMomentFirstAnnularInput CenteredMomentCommonHeightEnvelope
open CenteredMomentAllocatedChildCapacity
variable {ι:Type*}[Fintype ι]

section
variable {α:Type*} [Fintype α] (s:Input ι) (childInput:Input α) (C D:HeckeIdeal)
  (Z delta reserve cost a:ℝ)

def sourceReserve :ℝ :=
  max (delta+reserve-(Fintype.card ι:ℝ)*Real.logb Z (min 1 s.lower)-
    min (Real.logb Z 𝒩 C) (Real.logb Z 𝒩 D)-
    Real.logb Z fixedPresentationCost-Real.logb Z cost+
    Real.logb Z (4/((fixedFactor:ℝ)*a^2))+
    (Fintype.card α:ℝ)*Real.logb Z (max 1 childInput.upper)) 0

lemma sourceReserve_nonneg :0≤sourceReserve s childInput C D Z delta reserve cost a :=
  le_max_right _ _

end

variable (s:Input ι)

lemma common_affine (C:HeckeIdeal)(B:actualAllocations s.pools C)
    (Z κ A M:ℝ)(hZ:1<Z)(hκ:1/6≤κ)(hP:∀i,1≤s.P i)
    (hp:A+(6*κ-1)*(∑i,Real.logb Z (s.P i))≤M):
    A+(6*κ-1)*(∑i:liveIndices B.val,Real.logb Z (s.P i.val))≤M := by
  have hs:=common_slot_logs_le s C B Z hZ hP
  nlinarith

section
variable (τ υ:Character) (C D R0:HeckeIdeal) (hC:Supported C) (hD:Supported D)
  (hCD:primeSupport C=primeSupport D) (E:Finset <| CommonIndex C D)
  (B:actualAllocations s.pools C) (t:ℝ) (hB:frozenCoefficient B.val C R0 s.ν s.W s.P≠0)
  (K Z sigma delta reserve cost a:ℝ) (hK:0<K) (hZ:1<Z) (hcost:0<cost) (ha:0<a) (p:HeckeO) (hp:p≠0)
  (k:ℕ) (hk:k=1 ∨ k=6 ∨ k=7) (hs:0≤sigma) (hl:sigma/6≤Real.logb Z (normValue p))
  (hslot:∀i,∀I∈activeInput (child s C R0 B τ t) |>.slots i,IsCoprime ⟮p⟯ I)
  (Bp:actualAllocations (activeInput <| child s C R0 B τ t).pools <| ⟮p⟯^k) (v:ℝ)
  (hmod:τ.modulus=s.η.modulus*⟮fixedBadMask⟯*⟮(72:HeckeO)⟯*
    ⟮primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E*activeConductor C D⟯)
  (S:HeckeIdeals) (β:HeckeIdeal→ℂ) (C₂ D₂:HeckeIdeal) (hC₂:Supported C₂) (hD₂:Supported D₂)
  (hCD₂:primeSupport C₂=primeSupport D₂) (U:Finset <| CommonIndex C₂ D₂) (R:ℝ) (rows:Finset HeckeO)
  (W:𝒮ℂ) (n:Fin 4→ℤ)
include hC hD hCD hB hK hZ hcost ha hmod hCD₂

theorem actual_main_admission
    (hlower:∀I:HeckeIdeal,β I≠0→a*volume (child s C R0 B τ t)≤𝒩 I)
    (hne:physicalBlock υ t S β C₂ D₂ hC₂ hD₂ U R rows W
      (mainCommonRadius Z (Real.logb Z 𝒩 D)
        (Real.logb Z <| firstNominalScale C D
          ⟮primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E⟯ K <| volume s)
        (Real.logb Z 𝒩 C) sigma delta reserve) n≠0)
    (Cpick Rpick:HeckeIdeal)(hside:Cpick=C₂ ∨ Cpick=D₂)
    (B₂:actualAllocations (child s C R0 B τ t).pools Cpick)
    (hB₂:frozenCoefficient B₂.val Cpick Rpick (child s C R0 B τ t).ν (child s C R0 B τ t).W (child s C R0 B τ t).P≠0)
    (κ Mdecl:ℝ)(hκ:1/6≤κ)(hP:∀i,1≤s.P i)
    (hcap:CenteredMomentEnergyBands.length Z s.X₁+
      CenteredMomentEnergyBands.length Z s.X₂+6*κ*(∑i,Real.logb Z (s.P i))≤Mdecl)
    (hM:Real.logb Z K+Real.logb Z (s.η.modulus.absNorm:ℝ)≤Mdecl):
    let input:=child s C R0 B τ t;
    let delta1:=Mdecl-(Real.logb Z K+Real.logb Z (s.η.modulus.absNorm:ℝ))+
      sourceReserve s input C D Z delta reserve cost a;
    0≤delta1 ∧
    Real.logb Z (volume s)+(6*κ-1)*(∑i:liveIndices B₂.val,Real.logb Z (input.P i.val))≤Mdecl ∧
    Real.logb Z (preVolume <| commonData (withHeight input υ t) Cpick Rpick B₂)-
      Real.logb Z (envelopeRef (cost*(τ.modulus.absNorm:ℝ)) C₂ D₂ U n)≤
      Real.logb Z (volume s)-Mdecl+6*(sigma/3)+delta1+Real.logb Z (ratioPenalty n) := by
  dsimp only
  have hq:=norm_pos τ.modulus τ.modulus_ne_bot
  have hqref :=mul_pos hcost hq
  have hf:=inherited_affine_parent s C R0 B Z κ Mdecl hZ hκ hP hcap
  have hparent:=common_affine (child s C R0 B τ t) Cpick B₂ Z κ (Real.logb Z <| volume s) Mdecl hZ hκ (fun i=>hP i.val) hf
  have hr:=actual_main_reference_shift s.η τ C D hC hD hCD E K (volume s) Z
    (rawReduction B.val s.P) sigma delta reserve hK (volume_pos s) hZ
    (rawReduction_pos B.val (alloc_ne s C B) s.P s.P_pos) hmod
  have he:=frozen_reduction_log s C R0 B Z hZ hB
  have hrad:0<mainCommonRadius Z (Real.logb Z 𝒩 D)
      (Real.logb Z <| firstNominalScale C D
        ⟮primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E⟯ K <| volume s)
      (Real.logb Z 𝒩 C) sigma delta reserve:=by
    unfold mainCommonRadius;positivity
  have hg:
    Real.logb Z (preVolume <| commonData (withHeight (child s C R0 B τ t) υ t) Cpick Rpick B₂)-
      Real.logb Z (envelopeRef (cost*(τ.modulus.absNorm:ℝ)) C₂ D₂ U n)≤
      Real.logb Z (mainCommonRadius Z (Real.logb Z 𝒩 D)
        (Real.logb Z <| firstNominalScale C D
          ⟮primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E⟯ K <| volume s)
        (Real.logb Z 𝒩 C) sigma delta reserve)-Real.logb Z (cost*(τ.modulus.absNorm:ℝ))-
      Real.logb Z (volume <| child s C R0 B τ t)+Real.logb Z (4/((fixedFactor:ℝ)*a^2))+
      (Fintype.card <| liveIndices B.val:ℝ)*Real.logb Z (max 1 (child s C R0 B τ t).upper)+
      Real.logb Z (ratioPenalty n) := by
    rcases hside with hside|hside
    · subst Cpick
      apply common_raw_reference_shift <;> assumption
    · subst Cpick
      apply common_raw_reference_shift_right <;> assumption
  rw [common_volume,Real.logb_mul hcost.ne' hq.ne'] at hg
  dsimp only at hr
  have hres:=le_max_left
    (delta+reserve-(Fintype.card ι:ℝ)*Real.logb Z (min 1 s.lower)-
      min (Real.logb Z 𝒩 C) (Real.logb Z 𝒩 D)-
      Real.logb Z fixedPresentationCost-Real.logb Z cost+
      Real.logb Z (4/((fixedFactor:ℝ)*a^2))+
      (Fintype.card <| liveIndices B.val:ℝ)*Real.logb Z (max 1 (child s C R0 B τ t).upper)) 0
  refine ⟨add_nonneg (sub_nonneg.mpr hM) <| sourceReserve_nonneg _ _ _ _ _ _ _ _ _,hparent,?_⟩
  unfold sourceReserve
  linarith

include hp hk hs hl hslot in
theorem actual_active_error_admission
    (hlower:∀I:HeckeIdeal,β I≠0→a*volume (errorInput s C R0 B τ t ⟮p⟯ k Bp υ v)≤𝒩 I)
    (hne:physicalBlock υ v S β C₂ D₂ hC₂ hD₂ U R rows W
      (errorCommonRadius Z (Real.logb Z 𝒩 D)
        (Real.logb Z <| firstNominalScale C D
          ⟮primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E⟯ K <| volume s)
        (Real.logb Z 𝒩 C) sigma delta reserve p k) n≠0)
    (Cpick Rpick:HeckeIdeal)(hside:Cpick=C₂ ∨ Cpick=D₂)
    (B₂:actualAllocations (errorInput s C R0 B τ t ⟮p⟯ k Bp υ v).pools Cpick)
    (hB₂:frozenCoefficient B₂.val Cpick Rpick (errorInput s C R0 B τ t ⟮p⟯ k Bp υ v).ν (errorInput s C R0 B τ t ⟮p⟯ k Bp υ v).W (errorInput s C R0 B τ t ⟮p⟯ k Bp υ v).P≠0)
    (κ Mdecl:ℝ)(hκ:1/6≤κ)(hP:∀i,1≤s.P i)
    (hcap:CenteredMomentEnergyBands.length Z s.X₁+
      CenteredMomentEnergyBands.length Z s.X₂+6*κ*(∑i,Real.logb Z (s.P i))≤Mdecl)
    (hM:Real.logb Z K+Real.logb Z (s.η.modulus.absNorm:ℝ)≤Mdecl):
    let input:=errorInput s C R0 B τ t ⟮p⟯ k Bp υ v;
    let delta1:=Mdecl-(Real.logb Z K+Real.logb Z (s.η.modulus.absNorm:ℝ))+
      sourceReserve s input C D Z delta reserve cost a;
    0≤delta1 ∧
    Real.logb Z (volume s)+(6*κ-1)*(∑i:liveIndices B₂.val,Real.logb Z (input.P i.val))≤Mdecl ∧
    Real.logb Z (preVolume <| commonData (withHeight input υ v) Cpick Rpick B₂)-
      Real.logb Z (envelopeRef (cost*(τ.modulus.absNorm:ℝ)*Z^errorMoving p Z k) C₂ D₂ U n)≤
      Real.logb Z (volume s)-Mdecl+6*errorRemoval p Z k+delta1+Real.logb Z (ratioPenalty n) := by
  dsimp only
  have hq:=norm_pos τ.modulus τ.modulus_ne_bot
  have hqref:0<cost*(τ.modulus.absNorm:ℝ)*Z^errorMoving p Z k:=by positivity
  have hf:=active_error_parent_affine s C R0 B τ t ⟮p⟯ k Bp υ v Z κ Mdecl hZ hκ hP hcap
  have hparent:=common_affine (errorInput s C R0 B τ t ⟮p⟯ k Bp υ v) Cpick B₂ Z κ (Real.logb Z <| volume s) Mdecl hZ hκ (fun i=>hP i.val.val) hf
  have hr:=actual_error_reference_shift s.η τ C D hC hD hCD E K (volume s) Z
    (rawReduction B.val s.P) sigma delta reserve cost hK (volume_pos s) hZ
    (rawReduction_pos B.val (alloc_ne s C B) s.P s.P_pos) hcost hmod p k hk hs hl
  have he:=frozen_reduction_log s C R0 B Z hZ hB
  have hrad:0<errorCommonRadius Z (Real.logb Z 𝒩 D)
      (Real.logb Z <| firstNominalScale C D
        ⟮primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E⟯ K <| volume s)
      (Real.logb Z 𝒩 C) sigma delta reserve p k:=by
    unfold errorCommonRadius;positivity
  have hg:
    Real.logb Z (preVolume <| commonData (withHeight (errorInput s C R0 B τ t ⟮p⟯ k Bp υ v) υ v) Cpick Rpick B₂)-
      Real.logb Z (envelopeRef (cost*(τ.modulus.absNorm:ℝ)*Z^errorMoving p Z k) C₂ D₂ U n)≤
      Real.logb Z (errorCommonRadius Z (Real.logb Z 𝒩 D)
        (Real.logb Z <| firstNominalScale C D
          ⟮primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E⟯ K <| volume s)
        (Real.logb Z 𝒩 C) sigma delta reserve p k)-Real.logb Z (cost*(τ.modulus.absNorm:ℝ)*Z^errorMoving p Z k)-
      Real.logb Z (volume <| errorInput s C R0 B τ t ⟮p⟯ k Bp υ v)+Real.logb Z (4/((fixedFactor:ℝ)*a^2))+
      (Fintype.card <| liveIndices Bp.val:ℝ)*Real.logb Z (max 1 (errorInput s C R0 B τ t ⟮p⟯ k Bp υ v).upper)+
      Real.logb Z (ratioPenalty n) := by
    rcases hside with hside|hside
    · subst Cpick
      apply common_raw_reference_shift <;> assumption
    · subst Cpick
      apply common_raw_reference_shift_right <;> assumption
  have hv:=active_error_volume s C R0 B τ t ⟮p⟯ (Ideal.span_singleton_eq_bot.not.mpr hp) k hslot Bp υ v
  rw [show 𝒩 ⟮p⟯=normValue p by simp only [normValue]] at hv
  rw [hv] at hg
  dsimp only at hr
  rw [errorRemoval_power p hp Z hZ k] at hr
  have hres:=le_max_left
    (delta+reserve-(Fintype.card ι:ℝ)*Real.logb Z (min 1 s.lower)-
      min (Real.logb Z 𝒩 C) (Real.logb Z 𝒩 D)-
      Real.logb Z fixedPresentationCost-Real.logb Z cost+
      Real.logb Z (4/((fixedFactor:ℝ)*a^2))+
      (Fintype.card <| liveIndices Bp.val:ℝ)*Real.logb Z (max 1 (errorInput s C R0 B τ t ⟮p⟯ k Bp υ v).upper)) 0
  refine ⟨add_nonneg (sub_nonneg.mpr hM) <| sourceReserve_nonneg _ _ _ _ _ _ _ _ _,hparent,?_⟩
  unfold sourceReserve
  linarith

end

lemma common_preVolume_height (C R:HeckeIdeal)(B:actualAllocations s.pools C)
    (τ υ:Character)(v t:ℝ):
    preVolume (commonData (withHeight s τ v) C R B)=
      preVolume (commonData (withHeight s υ t) C R B) := rfl

end OAI.SevenEighths.CenteredMomentFirstAmplifiedPaidAdmission
