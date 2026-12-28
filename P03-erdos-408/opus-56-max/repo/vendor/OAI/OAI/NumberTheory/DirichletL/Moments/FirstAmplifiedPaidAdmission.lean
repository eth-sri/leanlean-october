module

public import OAI.NumberTheory.DirichletL.Moments.FirstAmplifiedCapacityCommon
public import OAI.NumberTheory.DirichletL.Moments.FirstAmplifiedActiveAffine
public import OAI.NumberTheory.DirichletL.Moments.SecondCapacitySourceShift
public import OAI.NumberTheory.DirichletL.Moments.AmplificationChildSourceCaps
public import OAI.NumberTheory.DirichletL.Energy.InputParentCapacity

@[expose] public noncomputable section

namespace OAI

open scoped SchwartzMap

namespace SevenEighths.CenteredMomentFirstAmplifiedPaidAdmission

open HeckeFamily CanonicalQuadraticSieve CompletedGauss ConcretePrimeRowBridge ActualEisensteinCubic CenteredMomentSourceLiveColumn CenteredMomentFirstAmplifiedCapacityRadius CenteredMomentCommonRadialData CenteredMomentCommonAllocationSum CenteredMomentCommonProfile CenteredMomentCommonRawScale CenteredMomentAmplificationChildInput CenteredMomentAmplificationChildSourceCaps CenteredMomentFirstAmplificationChoice CenteredMomentSectorLocalization CenteredMomentFirstPhysicalSource CenteredMomentSecondHeightFamily CenteredMomentFirstScale CenteredMomentCanonicalFirst CenteredMomentSecondPhysicalBlock CenteredMomentSecondRadicalBudget CenteredMomentAmplifiedRetainedRadius

local notation "O"=>HeckeFamily.O

variable {ι:Type*}[Fintype ι]

open CenteredMomentFirstAmplifiedCapacityCommon CenteredMomentFirstAmplifiedCapacitySource CenteredMomentFirstAmplifiedActiveCapacitySource CenteredMomentFirstSecondActiveErrorGates CenteredMomentFirstAnnularInput CenteredMomentCommonHeightEnvelope CenteredMomentAllocatedChildCapacity

section
variable {α : Type*} [Fintype α] (s : Input ι) (childInput : Input α) (C D : Ideal O) (Z delta reserve cost a : ℝ)

def sourceReserve :=
  max (delta+reserve- Fintype.card ι *Real.logb Z (min 1 s.lower)-
    min (Real.logb Z C.absNorm) (Real.logb Z D.absNorm)-
    Real.logb Z fixedPresentationCost-Real.logb Z cost+
    Real.logb Z (4/(fixedFactor *a^2))+
    Fintype.card α *Real.logb Z (max 1 childInput.upper)) 0

lemma sourceReserve_nonneg:0≤sourceReserve s childInput C D Z delta reserve cost a :=
  le_max_right _ _

end

variable (s : Input ι)

lemma common_affine(C:Ideal O)(B:actualAllocations s.pools C)
    (Z κ A M)(hZ:1<Z)(hκ:1/6≤κ)(hP:∀i,1≤s.P i)
    (hp:A+(6*κ-1)* ∑i,Real.logb Z (s.P i) ≤M):
    A+(6*κ-1)* ∑i:liveIndices B.val,Real.logb Z (s.P i.val) ≤M := by
  nlinarith [common_slot_logs_le s C B Z hZ hP]

variable (τ υ : Character) (C D R0 : Ideal O) (hC : Supported C) (hD : Supported D) (hCD : primeSupport C=primeSupport D) (E : Finset (CommonIndex C D)) (B : actualAllocations s.pools C) (t : ℝ) (hB : frozenCoefficient B.val C R0 s.ν s.W s.P≠0) (K Z sigma delta reserve cost a : ℝ) (hK : 0<K) (hZ : 1<Z) (hcost : 0<cost) (ha : 0<a)
include hC hD hCD hB hK hZ hcost ha

theorem actual_main_admission
    (hmod:τ.modulus=s.η.modulus*Ideal.span {fixedBadMask}*Ideal.span { 72 }*
      Ideal.span {primeSubsetGenerator (fun P =>P.val) E*activeConductor C D})
    (S:Finset (Ideal O))(β:Ideal O→ℂ)(C₂ D₂:Ideal O)
    (hC₂:Supported C₂)(hD₂:Supported D₂)(hCD₂:primeSupport C₂=primeSupport D₂)
    (U)(R)(rows:Finset O)(W)(n)
    (hlower:∀I,β I≠0→a*volume (child s C R0 B τ t)≤ I.absNorm)
    (hne:physicalBlock υ t S β C₂ D₂ hC₂ hD₂ U R rows W
      (mainCommonRadius Z (Real.logb Z D.absNorm)
        (Real.logb Z (firstNominalScale C D
          (Ideal.span {primeSubsetGenerator (fun P =>P.val) E}) K (volume s)))
        (Real.logb Z C.absNorm) sigma delta reserve) n≠0)
    (Cpick Rpick:Ideal O)(hside:Cpick=C₂ ∨ Cpick=D₂)
    (B₂:actualAllocations (child s C R0 B τ t).pools Cpick)
    (hB₂:frozenCoefficient B₂.val Cpick Rpick (child s C R0 B τ t).ν (child s C R0 B τ t).W (child s C R0 B τ t).P≠0)
    (κ Mdecl)(hκ:1/6≤κ)(hP:∀i,1≤s.P i)
    (hcap:CenteredMomentEnergyBands.length Z s.X₁+
      CenteredMomentEnergyBands.length Z s.X₂+6*κ* ∑i,Real.logb Z (s.P i) ≤Mdecl)
    (hM:Real.logb Z K+Real.logb Z s.η.modulus.absNorm ≤Mdecl):
    let input:=child s C R0 B τ t;
    let delta1:=Mdecl-(Real.logb Z K+Real.logb Z s.η.modulus.absNorm)+
      sourceReserve s input C D Z delta reserve cost a;
    0≤delta1 ∧
    Real.logb Z (volume s)+(6*κ-1)* ∑i:liveIndices B₂.val,Real.logb Z (input.P i.val) ≤Mdecl ∧
    Real.logb Z (preVolume (commonData (withHeight input υ t) Cpick Rpick B₂))-
      Real.logb Z (envelopeRef (cost* τ.modulus.absNorm) C₂ D₂ U n)≤
      Real.logb Z (volume s)-Mdecl+6*(sigma/3)+delta1+Real.logb Z (ratioPenalty n) := by
  dsimp only
  have hq:=norm_pos τ.modulus τ.modulus_ne_bot
  have hqref := mul_pos hcost hq
  have hr:=show let c:=Real.logb Z (C.absNorm:ℝ); let d:=Real.logb Z (D.absNorm:ℝ); let K0:=Real.logb Z (firstNominalScale C D (Ideal.span {primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E}) K (volume s)); Real.logb Z (mainCommonRadius Z d K0 c sigma delta reserve)- Real.logb Z (τ.modulus.absNorm:ℝ)-Real.logb Z (volume s / rawReduction B.val s.P)≤ Real.logb Z (volume s)-(Real.logb Z K+Real.logb Z (s.η.modulus.absNorm:ℝ))+ (Real.logb Z (rawReduction B.val s.P)-c)-min c d+2*sigma+delta+reserve- Real.logb Z fixedPresentationCost by
      have hh:=actual_reference_shift s.η τ C D hC hD hCD E K (volume s) Z (rawReduction B.val s.P) 0 0 1
        (max (Real.logb Z (D.absNorm:ℝ)-Real.logb Z (C.absNorm:ℝ)) 0+2*sigma+delta+reserve)
        hK (volume_pos s) hZ (rawReduction_pos B.val (alloc_ne s C B) s.P s.P_pos) (by norm_num) hmod
      have hg:=enlarged_gain_extraction (Real.logb Z (C.absNorm:ℝ))
        (Real.logb Z (D.absNorm:ℝ)) 0 0 sigma 2 delta reserve (by norm_num) (by norm_num)
      simp only [Real.rpow_zero,mul_one,one_mul,Real.logb_one,add_zero,sub_zero] at hh hg
      change _≤_
      rw [mainCommonRadius]
      grind
  have hrad:0<mainCommonRadius Z (Real.logb Z D.absNorm)
      (Real.logb Z (firstNominalScale C D
        (Ideal.span {primeSubsetGenerator (fun P=>P.val) E}) K (volume s)))
      (Real.logb Z C.absNorm) sigma delta reserve:=by
    unfold mainCommonRadius;positivity
  have hg:
    Real.logb Z (preVolume (commonData (withHeight (child s C R0 B τ t) υ t) Cpick Rpick B₂))-
      Real.logb Z (envelopeRef (cost*τ.modulus.absNorm) C₂ D₂ U n)≤
      Real.logb Z (mainCommonRadius Z (Real.logb Z D.absNorm)
        (Real.logb Z (firstNominalScale C D
          (Ideal.span {primeSubsetGenerator (fun P=>P.val) E}) K (volume s)))
        (Real.logb Z C.absNorm) sigma delta reserve)-Real.logb Z (cost*τ.modulus.absNorm)-
      Real.logb Z (volume (child s C R0 B τ t))+Real.logb Z (4/(fixedFactor*a^2))+
      Fintype.card (liveIndices B.val) *Real.logb Z (max 1 (child s C R0 B τ t).upper)+
      Real.logb Z (ratioPenalty n) := by
    rcases hside with hside|hside
    · subst Cpick
      exact common_raw_reference_shift (child s C R0 B τ t) υ t S β C₂ D₂ Rpick hC₂ hD₂ hCD₂
        B₂ hB₂ U R rows W _ a Z (cost*τ.modulus.absNorm) n hqref hrad ha hZ hlower hne
    · subst Cpick
      exact common_raw_reference_shift_right (child s C R0 B τ t) υ t S β C₂ D₂ Rpick hC₂ hD₂ hCD₂
        B₂ hB₂ U R rows W _ a Z (cost*τ.modulus.absNorm) n hqref hrad ha hZ hlower hne
  rw [common_volume,Real.logb_mul hcost.ne' hq.ne'] at hg
  refine ⟨add_nonneg (sub_nonneg.mpr hM) (sourceReserve_nonneg _ _ _ _ _ _ _ _ _),common_affine _ Cpick B₂ Z κ _ Mdecl hZ hκ (fun i=>hP i.val) (show Real.logb Z (volume s)+(6*κ-1)* ∑i:CenteredMomentCommonProfile.liveIndices B.val,Real.logb Z (s.P i) ≤Mdecl by nlinarith [CenteredMomentEnergyInputParentCapacity.input_affine_capacity s Z κ Mdecl hZ hcap, CenteredMomentAllocatedChildCapacity.common_slot_logs_le s C B Z hZ hP]),?_⟩
  unfold sourceReserve
  linarith [frozen_reduction_log s C R0 B Z hZ hB, le_max_left (delta+reserve- Fintype.card ι *Real.logb Z (min 1 s.lower)- min (Real.logb Z C.absNorm) (Real.logb Z D.absNorm)- Real.logb Z fixedPresentationCost-Real.logb Z cost+ Real.logb Z (4/(fixedFactor*a^2))+ Fintype.card (liveIndices B.val) *Real.logb Z (max 1 (child s C R0 B τ t).upper)) 0]

theorem actual_active_error_admission
    (p:O)(hp:p≠0)(k:ℕ)(hk:k=1 ∨ k=6 ∨ k=7)(hs:0≤sigma)
    (hl:sigma/6≤Real.logb Z (normValue p))
    (hslot:∀i,∀I∈(activeInput (child s C R0 B τ t)).slots i,IsCoprime (Ideal.span {p}) I)
    (Bp:actualAllocations (activeInput (child s C R0 B τ t)).pools (Ideal.span {p} ^k))(v:ℝ)
    (hmod:τ.modulus=s.η.modulus*Ideal.span {fixedBadMask}*Ideal.span {(72:O)}*
      Ideal.span {primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E*activeConductor C D})
    (S:Finset (Ideal O))(β:Ideal O→ℂ)(C₂ D₂:Ideal O)
    (hC₂:Supported C₂)(hD₂:Supported D₂)(hCD₂:primeSupport C₂=primeSupport D₂)
    (U:Finset (CommonIndex C₂ D₂))(R:ℝ)(rows:Finset O)(W:𝓢(ℝ,ℂ))(n:Fin 4→ℤ)
    (hlower:∀I:Ideal O,β I≠0→a*volume (errorInput s C R0 B τ t (Ideal.span {p}) k Bp υ v)≤(I.absNorm:ℝ))
    (hne:physicalBlock υ v S β C₂ D₂ hC₂ hD₂ U R rows W
      (errorCommonRadius Z (Real.logb Z (D.absNorm:ℝ))
        (Real.logb Z (firstNominalScale C D
          (Ideal.span {primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E}) K (volume s)))
        (Real.logb Z (C.absNorm:ℝ)) sigma delta reserve p k) n≠0)
    (Cpick Rpick:Ideal O)(hside:Cpick=C₂ ∨ Cpick=D₂)
    (B₂:actualAllocations (errorInput s C R0 B τ t (Ideal.span {p}) k Bp υ v).pools Cpick)
    (hB₂:frozenCoefficient B₂.val Cpick Rpick (errorInput s C R0 B τ t (Ideal.span {p}) k Bp υ v).ν (errorInput s C R0 B τ t (Ideal.span {p}) k Bp υ v).W (errorInput s C R0 B τ t (Ideal.span {p}) k Bp υ v).P≠0)
    (κ Mdecl:ℝ)(hκ:1/6≤κ)(hP:∀i,1≤s.P i)
    (hcap:CenteredMomentEnergyBands.length Z s.X₁+
      CenteredMomentEnergyBands.length Z s.X₂+6*κ* ∑i,Real.logb Z (s.P i) ≤Mdecl)
    (hM:Real.logb Z K+Real.logb Z (s.η.modulus.absNorm:ℝ)≤Mdecl):
    let input:=errorInput s C R0 B τ t (Ideal.span {p}) k Bp υ v;
    let delta1:=Mdecl-(Real.logb Z K+Real.logb Z (s.η.modulus.absNorm:ℝ))+
      sourceReserve s input C D Z delta reserve cost a;
    0≤delta1 ∧
    Real.logb Z (volume s)+(6*κ-1)* ∑i:liveIndices B₂.val,Real.logb Z (input.P i.val) ≤Mdecl ∧
    Real.logb Z (preVolume (commonData (withHeight input υ v) Cpick Rpick B₂))-
      Real.logb Z (envelopeRef (cost*(τ.modulus.absNorm:ℝ)*Z^ errorMoving p Z k) C₂ D₂ U n)≤
      Real.logb Z (volume s)-Mdecl+6*errorRemoval p Z k+delta1+Real.logb Z (ratioPenalty n) := by
  dsimp only
  have hq:=norm_pos τ.modulus τ.modulus_ne_bot
  have hqref:0<cost*(τ.modulus.absNorm:ℝ)*Z^ errorMoving p Z k :=by positivity
  have hr:=show let c:=Real.logb Z (C.absNorm:ℝ); let d:=Real.logb Z (D.absNorm:ℝ); let K0:=Real.logb Z (firstNominalScale C D (Ideal.span {primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E}) K (volume s)); Real.logb Z (errorCommonRadius Z d K0 c sigma delta reserve p k)- Real.logb Z (cost*(τ.modulus.absNorm:ℝ)*Z^ errorMoving p Z k)- Real.logb Z (volume s /(rawReduction B.val s.P *Z^ errorRemoval p Z k))≤ Real.logb Z (volume s)-(Real.logb Z K+Real.logb Z (s.η.modulus.absNorm:ℝ))+ (Real.logb Z (rawReduction B.val s.P)-c)-min c d+6*errorRemoval p Z k+delta+reserve- Real.logb Z fixedPresentationCost-Real.logb Z cost by
      have hp:0≤Real.logb Z (normValue p):=by linarith
      have he:sigma+errorRemoval p Z k-errorMoving p Z k≤6*errorRemoval p Z k:=by
        rcases hk with rfl|rfl|rfl <;> simp only [errorMoving,errorRemoval] <;> norm_num <;> linarith
      have hh:=actual_reference_shift s.η τ C D hC hD hCD E K (volume s) Z (rawReduction B.val s.P)
        (errorRemoval p Z k) (errorMoving p Z k) cost
        (max (Real.logb Z D.absNorm-Real.logb Z C.absNorm-
          2*errorRemoval p Z k+errorMoving p Z k) 0+sigma+delta+reserve)
        hK (volume_pos s) hZ (rawReduction_pos B.val (alloc_ne s C B) s.P s.P_pos) hcost hmod
      have hg:=enlarged_gain_extraction (Real.logb Z C.absNorm)
        (Real.logb Z D.absNorm) _ _
        sigma 1 delta reserve (show 0≤errorRemoval p Z k by
            unfold errorRemoval
            positivity) (show errorMoving p Z k≤2*errorRemoval p Z k by rcases hk with rfl|rfl|rfl <;> simp only [errorMoving,errorRemoval] <;> norm_num <;> linarith)
      dsimp only at hh ⊢
      simp only [one_mul] at hg
      rw [errorCommonRadius]
      grind
  have he:=frozen_reduction_log s C R0 B Z hZ hB
  have hrad:0<errorCommonRadius Z (Real.logb Z D.absNorm)
      (Real.logb Z (firstNominalScale C D
        (Ideal.span {primeSubsetGenerator (fun P=>P.val) E}) K (volume s)))
      (Real.logb Z C.absNorm) sigma delta reserve p k:=by
    unfold errorCommonRadius;positivity
  have hg:
    Real.logb Z (preVolume (commonData (withHeight (errorInput s C R0 B τ t (Ideal.span {p}) k Bp υ v) υ v) Cpick Rpick B₂))-
      Real.logb Z (envelopeRef (cost*τ.modulus.absNorm*Z^ errorMoving p Z k) C₂ D₂ U n)≤
      Real.logb Z (errorCommonRadius Z (Real.logb Z D.absNorm)
        (Real.logb Z (firstNominalScale C D
          (Ideal.span {primeSubsetGenerator (fun P=>P.val) E}) K (volume s)))
        (Real.logb Z C.absNorm) sigma delta reserve p k)-Real.logb Z (cost*τ.modulus.absNorm*Z^ errorMoving p Z k)-
      Real.logb Z (volume (errorInput s C R0 B τ t (Ideal.span {p}) k Bp υ v))+Real.logb Z (4/(fixedFactor*a^2))+
      Fintype.card (liveIndices Bp.val) *Real.logb Z (max 1 (errorInput s C R0 B τ t (Ideal.span {p}) k Bp υ v).upper)+
      Real.logb Z (ratioPenalty n) := by
    rcases hside with hside|hside
    · subst Cpick
      exact common_raw_reference_shift (errorInput s C R0 B τ t (Ideal.span {p}) k Bp υ v) υ v S β C₂ D₂ Rpick hC₂ hD₂ hCD₂
        B₂ hB₂ U R rows W _ a Z (cost*τ.modulus.absNorm*Z^ errorMoving p Z k) n hqref hrad ha hZ hlower hne
    · subst Cpick
      exact common_raw_reference_shift_right (errorInput s C R0 B τ t (Ideal.span {p}) k Bp υ v) υ v S β C₂ D₂ Rpick hC₂ hD₂ hCD₂
        B₂ hB₂ U R rows W _ a Z (cost*τ.modulus.absNorm*Z^ errorMoving p Z k) n hqref hrad ha hZ hlower hne
  have hv:=active_error_volume s C R0 B τ t (Ideal.span {p}) (Ideal.span_singleton_eq_bot.not.mpr hp) k hslot Bp υ v
  rw [show Ideal.absNorm (Ideal.span {p}) =normValue p by simp only [normValue]] at hv
  rw [hv] at hg
  rw [errorRemoval_power p hp Z hZ k] at hr
  have hres:=le_max_left
    (delta+reserve- Fintype.card ι *Real.logb Z (min 1 s.lower)-
      min (Real.logb Z C.absNorm) (Real.logb Z D.absNorm)-
      Real.logb Z fixedPresentationCost-Real.logb Z cost+
      Real.logb Z (4/(fixedFactor*a^2))+
      Fintype.card (liveIndices Bp.val) *Real.logb Z (max 1 (errorInput s C R0 B τ t (Ideal.span {p}) k Bp υ v).upper)) 0
  refine ⟨add_nonneg (sub_nonneg.mpr hM) (sourceReserve_nonneg _ _ _ _ _ _ _ _ _),common_affine _ Cpick B₂ Z κ _ Mdecl hZ hκ (fun i=>hP i.val.val) (by nlinarith [OAI.SevenEighths.CenteredMomentEnergyInputParentCapacity.input_affine_capacity s Z κ Mdecl hZ hcap, show ∑i,Real.logb Z ((errorInput s C R0 B τ t (Ideal.span {p}) k Bp υ v).P i) ≤ ∑i,Real.logb Z (s.P i) from (common_slot_logs_le (activeInput (child s C R0 B τ t)) (Ideal.span {p} ^k) Bp Z hZ (fun i=>hP i.val)).trans (common_slot_logs_le s C B Z hZ hP)]),?_⟩
  unfold sourceReserve
  linarith
