module

public import OAI.NumberTheory.DirichletL.Energy.CanonicalMainPaid
public import OAI.NumberTheory.DirichletL.Energy.CanonicalNestedReference
public import OAI.NumberTheory.DirichletL.Energy.ActiveChildRestoration
public import OAI.NumberTheory.DirichletL.Energy.ChildEnvelopeFitting
public import OAI.NumberTheory.DirichletL.Moments.FirstAmplifiedPaidReserve

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentEnergyCanonicalErrorPaid
open scoped Classical SchwartzMap ContDiff
open HeckeFamily CenteredMomentDivisorAllocation CenteredMomentRadialEligibleEnergy
open CenteredMomentFirstAmplifiedCapacityCommon (ratioPenalty)
open CenteredMomentEnergyChildState CenteredMomentSecondNonexceptionalChosenBlock
open CenteredMomentEnergyBands CenteredMomentFiniteProfileExceptional
open CenteredMomentNaturalFixedRaySource CenteredMomentCommonRadialData
open CenteredMomentCommonHeightEnvelope CenteredMomentCommonAllocationSum
open CenteredMomentAllocatedRayDictionary QuadraticInitialBound CenteredMomentSectorLocalization
variable {α:Type*}[Fintype α][instα:DecidableEq α]
variable (M:HeckeIdeal)[NeZero M]

local instance : Finite <| HeckeO⧸M := Ring.HasFiniteQuotients.finiteQuotient <| NeZero.ne M

variable (H:Subgroup (HeckeO⧸M)ˣ)(hH:RayOrthogonality.globalUnits M≤H)
open CenteredMomentEnergyAmplifiedRayDictionary CenteredMomentFirstAmplifiedPaidAdmission
open CenteredMomentFirstAmplifiedCapacityCommon CenteredMomentAmplificationChildInput
open CenteredMomentCanonicalFirst CenteredMomentSecondExceptionalFamily
open CenteredMomentSourceLiveColumn CenteredMomentSecondPhysicalBlock CanonicalQuadraticSieve
open CompletedGauss ActualEisensteinCubic CenteredMomentSecondHeightFamily CenteredMomentFirstScale
open CenteredMomentAmplifiedRetainedRadius CenteredMomentEnergyCanonicalMainPaid
open CenteredMomentEnergyCanonicalNestedReference CenteredMomentFirstSecondActiveErrorGates
open CenteredMomentFirstAnnularInput
open CenteredMomentFirstAmplificationChoice (errorMoving errorRemoval)
open CenteredMomentEnergyActiveChildRestoration

section
variable (s t:Input α) (h:s=t) (C:HeckeIdeal) (B:actualAllocations s.pools C)

def castAllocation :actualAllocations t.pools C:=
  ⟨B.val,by rw [←h];exact B.property⟩

def castDivisorAllocation (D:HeckeIdeal)
    (alloc:Allocation D (Finset.univ:Finset (CenteredMomentCommonProfile.liveIndices B.val⊕Fin 2))):
    Allocation D (Finset.univ:Finset (CenteredMomentCommonProfile.liveIndices (castAllocation s t h C B).val⊕Fin 2)):=alloc

end

def restoreDivisorAllocation (s:Input α)(C:HeckeIdeal)
    (B:actualAllocations (activeInput s).pools C)(D:HeckeIdeal)
    (alloc:Allocation D (Finset.univ:Finset (CenteredMomentCommonProfile.liveIndices B.val⊕Fin 2))):
    Allocation D (Finset.univ:Finset (CenteredMomentCommonProfile.liveIndices (restoreAllocation s C B).val⊕Fin 2)):=alloc

lemma cast_child_energy (s t:Input α)(h:s=t)(C R:HeckeIdeal)
    (B:actualAllocations s.pools C)(τ:Character)(v:ℝ)(D:HeckeIdeal)
    (alloc:Allocation D (Finset.univ:Finset (CenteredMomentCommonProfile.liveIndices B.val⊕Fin 2)))
    (rad:Radial):
    childEnergy (commonData (withHeight s τ v) C R B) rad D alloc=
      childEnergy (commonData (withHeight t τ v) C R <| castAllocation s t h C B) rad D
        (castDivisorAllocation s t h C B D alloc):=by
  subst t
  rfl

lemma restored_child_energy (s:Input α)(C R:HeckeIdeal)
    (B:actualAllocations (activeInput s).pools C)(τ:Character)(v:ℝ)(D:HeckeIdeal)
    (alloc:Allocation D (Finset.univ:Finset (CenteredMomentCommonProfile.liveIndices B.val⊕Fin 2)))
    (rad:Radial):
    childEnergy (commonData (withHeight (activeInput s) τ v) C R B) rad D alloc=
      childEnergy (commonData (withHeight s τ v) C R <| restoreAllocation s C B) rad D
        (restoreDivisorAllocation s C B D alloc):=by
  cases Subsingleton.elim instα <| Classical.decEq α
  apply child_energy_active

section
variable (s t:Input α) (h:s=t)

omit instα in
lemma cast_preVolume (C R:HeckeIdeal)
    (B:actualAllocations s.pools C)(τ:Character)(v:ℝ):
    CenteredMomentAllocatedChildCapacity.preVolume (commonData (withHeight t τ v) C R <| castAllocation s t h C B)=
      CenteredMomentAllocatedChildCapacity.preVolume (commonData (withHeight s τ v) C R B):=by
  subst t
  rfl

omit instα in
lemma cast_slot_sum (C:HeckeIdeal)
    (B:actualAllocations s.pools C)(f:α→ℝ):
    (∑i:CenteredMomentCommonProfile.liveIndices (castAllocation s t h C B).val,f i.val)=
      ∑i:CenteredMomentCommonProfile.liveIndices B.val,f i.val:=rfl

end

omit instα in
lemma restored_preVolume (s:Input α)(C R:HeckeIdeal)
    (B:actualAllocations (activeInput s).pools C)(τ:Character)(v:ℝ):
    CenteredMomentAllocatedChildCapacity.preVolume (commonData (withHeight s τ v) C R <| restoreAllocation s C B)=
      CenteredMomentAllocatedChildCapacity.preVolume (commonData (withHeight (activeInput s) τ v) C R B):=rfl

omit instα in
lemma restored_slot_sum (s:Input α)(C:HeckeIdeal)
    (B:actualAllocations (activeInput s).pools C)(f:α→ℝ):
    (∑i:CenteredMomentCommonProfile.liveIndices (restoreAllocation s C B).val,f i.val)=
      ∑i:CenteredMomentCommonProfile.liveIndices B.val,f i.val:=rfl

theorem actual_error_child_from_bands (W:ℝ→ℂ)(aslot bslot Mcap Lslot εremove lo hi κ a b Mslot εmask:ℝ)(hMslot:0≤Mslot)(hεmask:0<εmask)(haPlain:0<a)(L:ℝ)(hL:0≤L)
    (degree:ℕ)(S:Finset (ℕ×ℕ))(ha:0<aslot)(hWs:Function.support W⊆Set.Icc aslot bslot)
    (hW:ContDiff ℝ ∞ W)(hMcap:0≤Mcap)(hLs:0≤Lslot)(hε:0<εremove)
    (hκsmall:(1/6:ℝ)≤κ)(hbeta:(51/100:ℝ)≤HeckeZeroSupremum.beta)
    (hκ:2*HeckeZeroSupremum.beta-1≤κ):
    ∃n:ℕ,∃T:Finset (ℕ×ℕ),∃dc:ℕ,∃Cc:ℝ,0<Cc ∧ ∀η₀:Character,∃Z₀:ℝ,1<Z₀ ∧
    ∀θ:α→RayQuotient.Characters M H,∀Z:ℝ,Z₀≤Z →
    ∀εchild:ℝ,∀Q:HeckeIdeal,Q≤M → ∀C₀ C₁:ℝ,0≤C₀ → 0≤C₁ →
    ZeroAt (internalQ Q η₀) (a/max 1 b) b 2 0 L Mcap εchild Z degree S C₀ →
    PositiveAt (α:=α) M H hH W bslot (a/max 1 b) b 2 0 L Lslot lo hi
      Mcap εchild κ Z η₀ Q degree S C₁ →
    ∀(w σ freq:α→ℝ)(v height mesh:ℝ),0≤mesh → (∀i,0≤w i) → (∀i,w i≤mesh) →
    (∀i,w i≤Lslot) → (∀i,lo≤σ i) → (∀i,σ i≤hi) → 0≤height → (∀i,|freq i|≤height) →
    ∀src:Input α,Matches M H hH src η₀ θ w σ freq W bslot Z →
    (∀i,src.hi i≤bslot) → (∀i,src.M i≤Mslot) →
    ∀(C D R0:HeckeIdeal),∀_hC:Supported C,∀_hD:Supported D,primeSupport C=primeSupport D →
    ∀(E:Finset <| CommonIndex C D)(B:actualAllocations src.pools C)(τ:Character)(t:ℝ),
    frozenCoefficient B.val C R0 src.ν src.W src.P≠0 →
    τ.modulus=src.η.modulus*⟮fixedBadMask⟯*⟮(72:HeckeO)⟯*
      ⟮primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E*activeConductor C D⟯ →
    ∀K sigma delta reserve cost asource:ℝ,0<K → 0≤sigma → 1≤cost → 0<asource →
    ∀(prime:HeckeO),prime≠0 → ∀k:ℕ,k=1 ∨ k=6 ∨ k=7 →
    sigma/6≤Real.logb Z (normValue prime) →
    (∀i,∀I∈activeInput (child src C R0 B τ t) |>.slots i,IsCoprime ⟮prime⟯ I) →
    ∀Bp:actualAllocations (activeInput <| child src C R0 B τ t).pools <| ⟮prime⟯^k,
    ∀(υ:Character)(v0:ℝ),
    (υ.modulus.absNorm:ℝ)≤cost*(τ.modulus.absNorm:ℝ)*Z^errorMoving prime Z k →
    ∀input:Input <| CenteredMomentCommonProfile.liveIndices Bp.val,
    input=errorInput src C R0 B τ t ⟮prime⟯ k Bp υ v0 →
    let Kerror:=errorCommonRadius Z (Real.logb Z 𝒩 D)
      (Real.logb Z <| firstNominalScale C D
        ⟮primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E⟯ K <| volume src)
      (Real.logb Z 𝒩 C) sigma delta reserve prime k
    ∀(Scols:HeckeIdeals)(βsource:HeckeIdeal→ℂ)(C₂ D₂:HeckeIdeal),
    ∀hC₂:Supported C₂,∀hD₂:Supported D₂,primeSupport C₂=primeSupport D₂ →
    ∀(U:Finset <| CommonIndex C₂ D₂)(Rwindow:ℝ)(rows:Finset HeckeO)(Wkernel:𝒮ℂ)(dyad:Fin 4→ℤ),
    (∀I:HeckeIdeal,βsource I≠0 → asource*volume input≤𝒩 I) →
    physicalBlock υ v0 Scols βsource C₂ D₂ hC₂ hD₂ U Rwindow rows Wkernel Kerror dyad≠0 →
    ∀family:RayFourExpansion.RayCharacter→Character,Family υ C₂ D₂ hC₂ hD₂ U family →
    ∀χ:RayFourExpansion.RayCharacter,
    Real.logb Z (dyadicScale <| dyad 1)+Real.logb Z (family χ |>.modulus.absNorm:ℝ)≤Mcap →
    ∀Cpick Rpick:HeckeIdeal,Cpick=C₂ ∨ Cpick=D₂ → Rpick≠0 →
    ∀B₂:actualAllocations input.pools Cpick,
    frozenCoefficient B₂.val Cpick Rpick input.ν input.W input.P≠0 →
    ∀Dalloc:HeckeIdeal,∀alloc:Allocation Dalloc
      (Finset.univ:Finset (CenteredMomentCommonProfile.liveIndices B₂.val⊕Fin 2)),
    ∀p:Profiles a b,p.profile 0=src.W₁ → p.profile 1=src.W₂ →
    src.X₁≤Z^L → src.X₂≤Z^L → src.Y₁≤Z^L → src.Y₂≤Z^L →
    ∀Mdecl θclip:ℝ,0≤θclip →
    length Z src.X₁+length Z src.X₂+6*κ*(∑i,w i)≤Mdecl →
    Real.logb Z K+Real.logb Z (src.η.modulus.absNorm:ℝ)≤Mdecl →
    Real.logb Z (max 1 b*max 1 b)≤2*θclip →
    let δpaid:=Mdecl-(Real.logb Z K+Real.logb Z (src.η.modulus.absNorm:ℝ))+
      sourceReserve src input C D Z delta reserve cost asource
    childEnergy (commonData (withHeight input (family χ) v) Cpick Rpick B₂)
      (canonicalRadial (family χ) (internalQ Q η₀) dyad) Dalloc alloc≤
      Cc*𝒩 (Rpick*Cpick).radical^εmask*(C₀+C₁)*
        diagonalControl (canonicalRadial (family χ) (internalQ Q η₀) dyad).profile*
        p.control T^2*(1+(|v|+height))^(dc+degree+4*n)*
        envelopeRef (cost*(τ.modulus.absNorm:ℝ)*Z^errorMoving prime Z k) C₂ D₂ U dyad*ratioPenalty dyad^((1:ℝ)/6)*
        Z^(εchild+εremove+(errorRemoval prime Z k+δpaid/6+θclip/3)+κ*mesh):=by
  cases Subsingleton.elim instα <| Classical.decEq α
  obtain ⟨n,T,dc,Cc,hCc,hbound⟩:=nested_original_subsets_reference_paid (α:=α) M H hH W aslot bslot
    Mcap Lslot εremove lo hi κ a b Mslot εmask hMslot hεmask haPlain L hL degree S
    ha hWs hW hMcap hLs hε hbeta hκ
  refine ⟨n,T,dc,Cc,hCc,?_⟩
  intro η₀
  obtain ⟨Z₀,hZ₀,hbound⟩:=hbound η₀
  refine ⟨Z₀,hZ₀,?_⟩
  intro θ Z hZ εchild Q hQM C₀ C₁ hC₀ hC₁ hzero hpos
    w σ freq v height mesh hmesh hw hwm hwL hσlo hσhi hheight hfreq src hmatch hhi hMs
    C D R0 hC hD hCD E B τ t hB hmod K sigma delta reserve cost asource hK hsigma hcost hasource
    prime hprime k hk hprimeScale hslot Bp υ v0 hυ input hinput
  dsimp only
  intro Scols βsource C₂ D₂ hC₂ hD₂ hCD₂ U Rwindow rows Wkernel dyad hlower hphysical
    family hfamily χ hwidth Cpick Rpick hside hRpick B₂ hB₂ Dalloc alloc p hp₁ hp₂
    hX₁ hX₂ hY₁ hY₂ Mdecl θclip hθclip hcap hMdecl hclip
  subst input
  have hz :=hZ₀.trans_le hZ
  have hcost0 :=zero_lt_one.trans_le hcost
  let input:=errorInput src C R0 B τ t ⟮prime⟯ k Bp υ v0
  let restored:=restoredError src C R0 B τ t ⟮prime⟯ k Bp υ v0
  have heInput :=error_source_active src C R0 B τ t ⟮prime⟯ k Bp υ v0
  let B₂a:=castAllocation input (activeInput restored) heInput Cpick B₂
  let B₂r:=restoreAllocation restored Cpick B₂a
  let Kerror:=errorCommonRadius Z (Real.logb Z 𝒩 D)
    (Real.logb Z <| firstNominalScale C D
      ⟮primeSubsetGenerator (fun P =>P.val) E⟯ K <| volume src)
    (Real.logb Z 𝒩 C) sigma delta reserve prime k
  have hKerror:0<Kerror:=by dsimp [Kerror];unfold errorCommonRadius;positivity
  have hP:∀i,1≤src.P i:=by
    intro i;rw [hmatch.scale];exact Real.one_le_rpow hz.le <| hw i
  obtain ⟨hδ,hpar,hshift⟩:=actual_active_error_admission src τ υ C D R0 hC hD hCD E B t hB
    K Z sigma delta reserve cost asource hK hz hcost0 hasource prime hprime k hk hsigma hprimeScale
    hslot Bp v0 hmod Scols βsource C₂ D₂ hC₂ hD₂ hCD₂ U Rwindow rows Wkernel dyad hlower hphysical
    Cpick Rpick hside B₂ hB₂ κ Mdecl hκsmall hP (by
      simpa only [hmatch.scale,Real.logb_rpow (zero_lt_one.trans hz) hz.ne'] using hcap) hMdecl
  have hm:=restoredError_matches M H hH hmatch C R0 B τ t ⟮prime⟯ k Bp υ v0
  have caps₁:=common_raw_caps src C R0 B τ t (Z^L) hX₁ hX₂ hY₁ hY₂
  have caps₂:=common_raw_caps (child src C R0 B τ t) (⟮prime⟯^k) (R0*C)
    (restoreAllocation (child src C R0 B τ t) (⟮prime⟯^k) Bp) υ v0 (Z^L)
    caps₁.1 caps₁.2.1 caps₁.2.2.1 caps₁.2.2.2
  have caps₃:=common_raw_caps restored Cpick Rpick B₂r (family χ) v (Z^L)
    caps₂.1 caps₂.2.1 caps₂.2.2.1 caps₂.2.2.2
  have hτnorm:0<(τ.modulus.absNorm:ℝ):=by
    exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr τ.modulus_ne_bot
  have hqpos:0<cost*(τ.modulus.absNorm:ℝ)*Z^errorMoving prime Z k:=by positivity
  have hdef:=actual_width_le_reference hfamily v0 Scols βsource Rwindow rows Wkernel Kerror hKerror dyad
    hphysical (cost*(τ.modulus.absNorm:ℝ)*Z^errorMoving prime Z k) Z hυ hz χ
  have hn:=actual_dyad_ge_one v0 Scols βsource Rwindow rows Wkernel Kerror dyad hphysical
  have hrem:0≤errorRemoval prime Z k:=by
    have hn:0≤Real.logb Z (normValue prime):=by linarith
    unfold errorRemoval
    positivity
  have hparw:Real.logb Z (volume src)+(6*κ-1)*
      (∑i:CenteredMomentCommonProfile.liveIndices B₂r.val,w i.val.val.val)≤Mdecl:=by
    rw [show (∑i:CenteredMomentCommonProfile.liveIndices B₂.val,Real.logb Z (input.P i.val))=
      ∑i:CenteredMomentCommonProfile.liveIndices B₂.val,w i.val.val.val by
      apply Finset.sum_congr rfl
      intro i hi
      change Real.logb Z (src.P i.val.val.val)=w i.val.val.val
      rw [hmatch.scale,Real.logb_rpow (zero_lt_one.trans hz) hz.ne']] at hpar
    exact (congrArg (Real.logb Z (volume src)+(6*κ-1)*·) <| restored_slot_sum restored Cpick B₂a (fun i=>w i.val.val) |>.trans
      <| cast_slot_sum input (activeInput restored) heInput Cpick B₂ fun i=>w i.val.val).trans_le hpar
  have hshiftw:
      Real.logb Z ((commonData (withHeight restored (family χ) v) Cpick Rpick B₂r).X₁*
        (commonData (withHeight restored (family χ) v) Cpick Rpick B₂r).X₂*
        ∏i:CenteredMomentCommonProfile.liveIndices B₂r.val,restored.P i.val)-
      Real.logb Z (envelopeRef (cost*(τ.modulus.absNorm:ℝ)*Z^errorMoving prime Z k) C₂ D₂ U dyad)≤
      Real.logb Z (volume src)-Mdecl+6*(errorRemoval prime Z k+0)+
        (Mdecl-(Real.logb Z K+Real.logb Z (src.η.modulus.absNorm:ℝ))+
          sourceReserve src input C D Z delta reserve cost asource)+Real.logb Z (ratioPenalty dyad):=by
    change Real.logb Z (CenteredMomentAllocatedChildCapacity.preVolume
      <| commonData (withHeight restored (family χ) v) Cpick Rpick B₂r)-_≤_
    have hpv:= restored_preVolume restored Cpick Rpick B₂a (family χ) v |>.trans
      <| cast_preVolume input (activeInput restored) heInput Cpick Rpick B₂ (family χ) v |>.trans
        <| common_preVolume_height input Cpick Rpick B₂ (family χ) υ v v0
    exact le_of_eq_of_le (congrArg (fun x=>Real.logb Z x - Real.logb Z
          (envelopeRef (cost*(τ.modulus.absNorm:ℝ)*Z^errorMoving prime Z k) C₂ D₂ U dyad)) hpv) <| by
        simpa only [add_zero] using hshift
  have hh:=hbound (CenteredMomentCommonProfile.liveIndices B.val)
    (CenteredMomentCommonProfile.liveIndices Bp.val) (fun i=>θ i.val.val)
    Z hZ εchild Q hQM C₀ C₁ hC₀ hC₁ hzero hpos
    (fun i=>w i.val.val) (fun i=>σ i.val.val) (fun i=>freq i.val.val) v height mesh hmesh
    (fun i=>hw i.val.val) (fun i=>hwm i.val.val) (fun i=>hwL i.val.val) (fun i=>hσlo i.val.val)
    (fun i=>hσhi i.val.val) hheight fun i=>hfreq i.val.val
  have hh := hh restored hm (fun i=>hhi i.val.val) fun i=>hMs i.val.val
  have hh := hh Cpick Rpick B₂r
  let allocA:=castDivisorAllocation input (activeInput restored) heInput Cpick B₂ Dalloc alloc
  let allocR:=restoreDivisorAllocation restored Cpick B₂a Dalloc allocA
  have hh := hh Dalloc allocR hRpick
  have hh := hh (family χ) dyad hn hwidth
  have hh := hh p hp₁ hp₂
  have hh := hh caps₃.1 caps₃.2.1 caps₃.2.2.1 caps₃.2.2.2
  have hh := hh (Real.logb Z <| volume src) Mdecl
    (envelopeRef (cost*(τ.modulus.absNorm:ℝ)*Z^errorMoving prime Z k) C₂ D₂ U dyad)
    (errorRemoval prime Z k) 0
    (Mdecl-(Real.logb Z K+Real.logb Z (src.η.modulus.absNorm:ℝ))+
      sourceReserve src input C D Z delta reserve cost asource)
    0 θclip (envelope_pos _ hqpos _ _ hC₂ _ _)
    hrem le_rfl hδ le_rfl hθclip
  have hh := hh hparw
  have hh := hh hshiftw
  have hh := hh (by linarith only [hdef]) hclip
  have he := cast_child_energy input (activeInput restored) heInput Cpick Rpick B₂ (family χ) v Dalloc alloc
    (canonicalRadial (family χ) (internalQ Q η₀) dyad) |>.trans
      <| restored_child_energy restored Cpick Rpick B₂a (family χ) v Dalloc allocA
        <| canonicalRadial (family χ) (internalQ Q η₀) dyad
  apply he.trans_le
  simpa only [zero_add,add_zero] using hh

end OAI.SevenEighths.CenteredMomentEnergyCanonicalErrorPaid

namespace OAI.SevenEighths.CenteredMomentEnergyCanonicalErrorUniform
open scoped Classical SchwartzMap ContDiff
open HeckeFamily CenteredMomentDivisorAllocation CenteredMomentRadialEligibleEnergy
open CenteredMomentFirstAmplifiedCapacityCommon (ratioPenalty)
open CenteredMomentSecondNonexceptionalChosenBlock CenteredMomentEnergyBands
open CenteredMomentFiniteProfileExceptional CenteredMomentNaturalFixedRaySource
open CenteredMomentCommonRadialData CenteredMomentCommonHeightEnvelope
open CenteredMomentCommonAllocationSum CenteredMomentAllocatedRayDictionary
open CenteredMomentSectorLocalization
variable {α:Type*}[Fintype α][DecidableEq α]
variable (M:HeckeIdeal)[NeZero M]

local instance : Finite <| HeckeO⧸M := Ring.HasFiniteQuotients.finiteQuotient <| NeZero.ne M

variable (H:Subgroup (HeckeO⧸M)ˣ)(hH:RayOrthogonality.globalUnits M≤H)
open CenteredMomentFirstAmplifiedPaidAdmission CenteredMomentFirstAmplifiedCapacityCommon
open CenteredMomentAmplificationChildInput CenteredMomentCanonicalFirst
open CenteredMomentSecondExceptionalFamily CenteredMomentSourceLiveColumn
open CenteredMomentSecondPhysicalBlock CanonicalQuadraticSieve CompletedGauss ActualEisensteinCubic
open CenteredMomentSecondHeightFamily CenteredMomentFirstScale
open CenteredMomentAmplifiedRetainedRadius CenteredMomentFirstSecondActiveErrorGates
open CenteredMomentFirstAnnularInput
open CenteredMomentFirstAmplificationChoice (errorMoving errorRemoval)

theorem actual_error_uniform_child (W:ℝ→ℂ)(aslot bslot Mcap Lslot εremove lo hi κ a b Mslot εmask:ℝ)(hMslot:0≤Mslot)(hεmask:0<εmask)(haPlain:0<a)(L:ℝ)(hL:0≤L)
    (degree:ℕ)(S:Finset (ℕ×ℕ))(ha:0<aslot)(hWs:Function.support W⊆Set.Icc aslot bslot)
    (hW:ContDiff ℝ ∞ W)(hMcap:0≤Mcap)(hLs:0≤Lslot)(hε:0<εremove)
    (hκsmall:(1/6:ℝ)≤κ)(hbeta:(51/100:ℝ)≤HeckeZeroSupremum.beta)
    (hκ:2*HeckeZeroSupremum.beta-1≤κ)
    (N:ℕ)(lower upper a0 BR BC θsource:ℝ)
    (hlower:0<lower)(ha0:0<a0)(hθsource:0<θsource):
    ∃n:ℕ,∃T:Finset (ℕ×ℕ),∃dc:ℕ,∃Cc:ℝ,0<Cc ∧ ∀η₀:Character,∃Z₀:ℝ,1<Z₀ ∧
    ∀θ:α→RayQuotient.Characters M H,∀Z:ℝ,Z₀≤Z →
    ∀εchild:ℝ,∀Q:HeckeIdeal,Q≤M → ∀C₀ C₁:ℝ,0≤C₀ → 0≤C₁ →
    ZeroAt (internalQ Q η₀) (a/max 1 b) b 2 0 L Mcap εchild Z degree S C₀ →
    PositiveAt (α:=α) M H hH W bslot (a/max 1 b) b 2 0 L Lslot lo hi
      Mcap εchild κ Z η₀ Q degree S C₁ →
    ∀(w σ freq:α→ℝ)(v height mesh:ℝ),0≤mesh → (∀i,0≤w i) → (∀i,w i≤mesh) →
    (∀i,w i≤Lslot) → (∀i,lo≤σ i) → (∀i,σ i≤hi) → 0≤height → (∀i,|freq i|≤height) →
    ∀src:Input α,Matches M H hH src η₀ θ w σ freq W bslot Z →
    (∀i,src.hi i≤bslot) → (∀i,src.M i≤Mslot) →
    Fintype.card α≤N → lower≤src.lower → src.upper≤upper →
    ∀(C D R0:HeckeIdeal),∀_hC:Supported C,∀_hD:Supported D,primeSupport C=primeSupport D →
    ∀(E:Finset <| CommonIndex C D)(B:actualAllocations src.pools C)(τ:Character)(t:ℝ),
    frozenCoefficient B.val C R0 src.ν src.W src.P≠0 →
    τ.modulus=src.η.modulus*⟮fixedBadMask⟯*⟮(72:HeckeO)⟯*
      ⟮primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E*activeConductor C D⟯ →
    ∀K sigma delta reserve cost asource:ℝ,0<K → 0≤sigma → 1≤cost → 0<asource →
    0≤delta → 0≤reserve → a0≤asource →
    ∀(prime:HeckeO),prime≠0 → ∀k:ℕ,k=1 ∨ k=6 ∨ k=7 →
    sigma/6≤Real.logb Z (normValue prime) →
    (∀i,∀I∈activeInput (child src C R0 B τ t) |>.slots i,IsCoprime ⟮prime⟯ I) →
    ∀Bp:actualAllocations (activeInput <| child src C R0 B τ t).pools <| ⟮prime⟯^k,
    ∀(υ:Character)(v0:ℝ),
    (υ.modulus.absNorm:ℝ)≤cost*(τ.modulus.absNorm:ℝ)*Z^errorMoving prime Z k →
    ∀input:Input <| CenteredMomentCommonProfile.liveIndices Bp.val,
    input=errorInput src C R0 B τ t ⟮prime⟯ k Bp υ v0 →
    let Kerror:=errorCommonRadius Z (Real.logb Z 𝒩 D)
      (Real.logb Z <| firstNominalScale C D
        ⟮primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E⟯ K <| volume src)
      (Real.logb Z 𝒩 C) sigma delta reserve prime k
    ∀(Scols:HeckeIdeals)(βsource:HeckeIdeal→ℂ)(C₂ D₂:HeckeIdeal),
    ∀hC₂:Supported C₂,∀hD₂:Supported D₂,primeSupport C₂=primeSupport D₂ →
    ∀(U:Finset <| CommonIndex C₂ D₂)(Rwindow:ℝ)(rows:Finset HeckeO)(Wkernel:𝒮ℂ)(dyad:Fin 4→ℤ),
    (∀I:HeckeIdeal,βsource I≠0 → asource*volume input≤𝒩 I) →
    physicalBlock υ v0 Scols βsource C₂ D₂ hC₂ hD₂ U Rwindow rows Wkernel Kerror dyad≠0 →
    ∀family:RayFourExpansion.RayCharacter→Character,Family υ C₂ D₂ hC₂ hD₂ U family →
    ∀χ:RayFourExpansion.RayCharacter,
    Real.logb Z (dyadicScale <| dyad 1)+Real.logb Z (family χ |>.modulus.absNorm:ℝ)≤Mcap →
    ∀Cpick Rpick:HeckeIdeal,Cpick=C₂ ∨ Cpick=D₂ → Rpick≠0 →
    𝒩 Rpick≤Z^BR → 𝒩 Cpick≤Z^BC →
    ∀B₂:actualAllocations input.pools Cpick,
    frozenCoefficient B₂.val Cpick Rpick input.ν input.W input.P≠0 →
    ∀Dalloc:HeckeIdeal,∀alloc:Allocation Dalloc
      (Finset.univ:Finset (CenteredMomentCommonProfile.liveIndices B₂.val⊕Fin 2)),
    ∀p:Profiles a b,p.profile 0=src.W₁ → p.profile 1=src.W₂ →
    src.X₁≤Z^L → src.X₂≤Z^L → src.Y₁≤Z^L → src.Y₂≤Z^L →
    ∀Mdecl θclip:ℝ,0≤θclip →
    length Z src.X₁+length Z src.X₂+6*κ*(∑i,w i)≤Mdecl →
    Real.logb Z K+Real.logb Z (src.η.modulus.absNorm:ℝ)≤Mdecl →
    Real.logb Z (max 1 b*max 1 b)≤2*θclip →
    childEnergy (commonData (withHeight input (family χ) v) Cpick Rpick B₂)
      (canonicalRadial (family χ) (internalQ Q η₀) dyad) Dalloc alloc≤
      CenteredMomentEnergyChildEnvelopeFitting.coefficient Cc C₀ C₁ p T height (dc+degree+4*n) Z
        ((BR+BC)*εmask+(εchild+εremove+errorRemoval prime Z k+
          (Mdecl-(Real.logb Z K+Real.logb Z (src.η.modulus.absNorm:ℝ))+
            delta+reserve+θsource)/6+θclip/3+κ*mesh))*
        envelopeRef (cost*(τ.modulus.absNorm:ℝ)*Z^errorMoving prime Z k) C₂ D₂ U dyad*
        ratioPenalty dyad^((1:ℝ)/6)*(1+‖v‖)^(2*(dc+degree+4*n))  :=by
  obtain ⟨n,T,dc,Cc,hCc,hbound⟩:=
    CenteredMomentEnergyCanonicalErrorPaid.actual_error_child_from_bands (α:=α) M H hH
      W aslot bslot Mcap Lslot εremove lo hi κ a b Mslot εmask hMslot hεmask haPlain L hL
      degree S ha hWs hW hMcap hLs hε hκsmall hbeta hκ
  obtain ⟨Zr,hZr,hr⟩:=CenteredMomentFirstAmplifiedPaidReserve.eventually_source_reserve
    N lower upper 1 a0 θsource hlower (by norm_num) ha0 hθsource
  refine ⟨n,T,dc,Cc,hCc,?_⟩
  intro η₀
  obtain ⟨Zi,hZi,hi⟩:=hbound η₀
  refine ⟨max Zi Zr,lt_of_lt_of_le hZi <| le_max_left _ _,?_⟩
  intro θ Z hZ εchild Q hQM C₀ C₁ hC₀ hC₁ hzero hpos
    w σ freq v height mesh hmesh hw hwm hwL hσlo hσhi hheight hfreq src hmatch hhi hMs
    hcard hlowerSrc hupperSrc C D R0 hC hD hCD E B τ t hB hmod
    K sigma delta reserve cost asource hK hsigma hcost hasource hdelta hreserve haSource
    prime hprime k hk hprimeScale hslot Bp υ v0 hυ input hinput
  dsimp only
  intro Scols βsource C₂ D₂ hC₂ hD₂ hCD₂ U Rwindow rows Wkernel dyad hlowerBeta hphysical
    family hfamily χ hwidth Cpick Rpick hside hRpick hRN hCN B₂ hB₂ Dalloc alloc p hp₁ hp₂
    hX₁ hX₂ hY₁ hY₂ Mdecl θclip hθclip hcap hMdecl hclip
  have hZiZ :=le_max_left _ _ |>.trans hZ
  have hZrZ :=le_max_right _ _ |>.trans hZ
  have hz :=hZi.trans_le hZiZ
  have hh:=hi θ Z hZiZ εchild Q hQM C₀ C₁ hC₀ hC₁ hzero hpos
    w σ freq v height mesh hmesh hw hwm hwL hσlo hσhi hheight hfreq src hmatch hhi hMs
    C D R0 hC hD hCD E B τ t hB hmod K sigma delta reserve cost asource
    hK hsigma hcost hasource prime hprime k hk hprimeScale hslot Bp υ v0 hυ
    input hinput
    Scols βsource C₂ D₂ hC₂ hD₂ hCD₂ U Rwindow rows Wkernel dyad
    hlowerBeta hphysical family hfamily χ hwidth Cpick Rpick hside hRpick B₂ hB₂ Dalloc alloc
    p hp₁ hp₂ hX₁ hX₂ hY₁ hY₂ Mdecl θclip hθclip hcap hMdecl hclip
  have hupperInput:input.upper≤upper:=by rw [hinput];exact hupperSrc
  have herr :=
    CenteredMomentAmplificationChildSourceCaps.live_card_le Bp.val |>.trans <| CenteredMomentAmplificationChildSourceCaps.live_card_le B.val |>.trans hcard
  have hsmall :=
    hr Z hZrZ src input hcard herr hlowerSrc hupperInput C D hC.1 hD.1
      delta reserve cost asource hdelta hreserve hcost haSource
  have hCp:Cpick≠0:=by rcases hside with rfl|rfl;exact hC₂.1;exact hD₂.1
  have hqpos:0<cost*(τ.modulus.absNorm:ℝ)*Z^errorMoving prime Z k:=
    mul_pos (mul_pos (zero_lt_one.trans_le hcost) <| norm_pos τ.modulus τ.modulus_ne_bot)
      <| Real.rpow_pos_of_pos (zero_lt_one.trans hz) _
  have href :=
    envelope_pos _ hqpos C₂ D₂ hC₂ U dyad
  apply hh.trans
  apply CenteredMomentEnergyChildEnvelopeFitting.paid_rhs_fit Cc C₀ C₁ p T Rpick Cpick hRpick hCp
    (family χ) (internalQ Q η₀) dyad v height (dc+degree+4*n) Z BR BC εmask
    _ _ _ _ hCc.le hC₀ hC₁ hheight hz.le hεmask.le hRN hCN
  · linarith
  · exact href.le
  · exact zero_le_one.trans <| le_max_left _ _

end OAI.SevenEighths.CenteredMomentEnergyCanonicalErrorUniform
