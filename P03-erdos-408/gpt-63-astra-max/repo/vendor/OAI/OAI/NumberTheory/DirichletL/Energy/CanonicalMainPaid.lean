module

public import OAI.NumberTheory.DirichletL.Energy.CanonicalReferencePaid
public import OAI.NumberTheory.DirichletL.Energy.BandSubtypeTransport
public import OAI.NumberTheory.DirichletL.Moments.FirstAmplifiedPaidAdmission
public import OAI.NumberTheory.DirichletL.Energy.AmplifiedRayDictionary

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentEnergyCanonicalUniformReference
open scoped Classical ContDiff
open HeckeFamily CenteredMomentDivisorAllocation CenteredMomentRadialEligibleEnergy
open CenteredMomentEnergyCanonicalReferencePaid CenteredMomentEnergyBandSubtypeTransport
open CenteredMomentFirstAmplifiedCapacityCommon (ratioPenalty)
open CenteredMomentSecondNonexceptionalChosenBlock CenteredMomentEnergyBands
open CenteredMomentFiniteProfileExceptional CenteredMomentNaturalFixedRaySource
open CenteredMomentCommonRadialData CenteredMomentCommonHeightEnvelope
open CenteredMomentCommonAllocationSum CenteredMomentAllocatedRayDictionary QuadraticInitialBound
open CenteredMomentSectorLocalization
variable {α:Type*}[Fintype α][DecidableEq α]
variable (M:HeckeIdeal)[NeZero M]

local instance : Finite <| HeckeO⧸M := Ring.HasFiniteQuotients.finiteQuotient <| NeZero.ne M

variable (H:Subgroup (HeckeO⧸M)ˣ)(hH:RayOrthogonality.globalUnits M≤H)

theorem original_subsets_reference_paid (W:ℝ→ℂ)(aslot bslot Mcap Lslot εremove lo hi κ a b Mslot εmask:ℝ)(hMslot:0≤Mslot)(hεmask:0<εmask)(haPlain:0<a)(L:ℝ)(hL:0≤L)(degree:ℕ)(S:Finset (ℕ×ℕ))
    (ha:0<aslot)(hWs:Function.support W⊆Set.Icc aslot bslot)(hW:ContDiff ℝ ∞ W)
    (hMcap:0≤Mcap)(hLs:0≤Lslot)(hε:0<εremove)
    (hbeta:(51/100:ℝ)≤HeckeZeroSupremum.beta)(hκ:2*HeckeZeroSupremum.beta-1≤κ):
    ∃n:ℕ,∃T:Finset (ℕ×ℕ),∃dc:ℕ,∃Cc:ℝ,0<Cc ∧ ∀η₀:Character,∃Z₀:ℝ,1<Z₀ ∧
    ∀Jorig:Finset α,∀θ:Jorig→RayQuotient.Characters M H,∀Z:ℝ,Z₀≤Z →
    ∀εchild:ℝ,∀(Q:HeckeIdeal),Q≤M →
    ∀C₀ C₁:ℝ,0≤C₀ → 0≤C₁ →
    ZeroAt (internalQ Q η₀) (a/max 1 b) b 2 0 L Mcap εchild Z degree S C₀ →
    PositiveAt (α:=α) M H hH W bslot (a/max 1 b) b 2 0 L Lslot lo hi
      Mcap εchild κ Z η₀ Q degree S C₁ →
    ∀(w σ freq:Jorig→ℝ)(v height mesh:ℝ),
    0≤mesh → (∀i,0≤w i) → (∀i,w i≤mesh) → (∀i,w i≤Lslot) →
    (∀i,lo≤σ i) → (∀i,σ i≤hi) → 0≤height → (∀i,|freq i|≤height) →
    ∀src:Input Jorig,Matches M H hH src η₀ θ w σ freq W bslot Z →
    (∀i,src.hi i≤bslot) → (∀i,src.M i≤Mslot) →
    ∀(C R:HeckeIdeal)(B:actualAllocations src.pools C)(D:HeckeIdeal)
      (alloc:Allocation D (Finset.univ:Finset (CenteredMomentCommonProfile.liveIndices B.val⊕Fin 2))),R≠0 →
    ∀(τ:Character)(dyad:Fin 4→ℤ),∀_hn:1≤CenteredMomentSectorLocalization.dyadicScale (dyad 1),
    Real.logb Z (CenteredMomentSectorLocalization.dyadicScale <| dyad 1)+
      Real.logb Z (τ.modulus.absNorm:ℝ)≤Mcap →
    ∀p:Profiles a b,p.profile 0=src.W₁ → p.profile 1=src.W₂ →
    let d:=commonData (withHeight src τ v) C R B
    d.X₁≤Z^L → d.X₂≤Z^L → d.Y₁≤Z^L → d.Y₂≤Z^L →
    ∀A Mparent reference u ell δ₁ δ₂ θclip:ℝ,0<reference →
    0≤u → 0≤ell → 0≤δ₁ → 0≤δ₂ → 0≤θclip →
    A+(6*κ-1)*(∑i:CenteredMomentCommonProfile.liveIndices B.val,w i.val)≤Mparent →
    Real.logb Z (d.X₁*d.X₂*∏i:CenteredMomentCommonProfile.liveIndices B.val,src.P i.val)-Real.logb Z reference≤
      A-Mparent+6*(u+ell)+δ₁+Real.logb Z (ratioPenalty dyad) →
    Real.logb Z (dyadicScale <| dyad 1)+Real.logb Z (τ.modulus.absNorm:ℝ)-Real.logb Z reference≤δ₂ →
    Real.logb Z (max 1 b*max 1 b)≤2*θclip →
    childEnergy d (canonicalRadial τ (internalQ Q η₀) dyad) D alloc ≤
      Cc*𝒩 (R*C).radical^εmask*(C₀+C₁)*diagonalControl (CenteredMomentSecondNonexceptionalChosenBlock.canonicalRadial τ (internalQ Q η₀) dyad).profile*
        p.control T^2*
        (1+(|v|+height))^(dc+degree+4*n)*
        reference*ratioPenalty dyad^((1:ℝ)/6)*
        Z^(εchild+εremove+(δ₂+u+ell+δ₁/6+θclip/3)+κ*mesh) := by
  have hex (J:Finset α):=actual_reference_paid_source (α:=J) M H hH W aslot bslot
    Mcap Lslot εremove lo hi κ a b Mslot εmask hMslot hεmask haPlain L hL degree S
    ha hWs hW hMcap hLs hε hbeta hκ
  choose n T dc Cc hCc hbound using hex
  let n₀:=∑J:Finset α,n J
  let dc₀:=∑J:Finset α,dc J
  let T₀ :=Finset.univ.biUnion T
  let Ctot :=1+∑J:Finset α,Cc J
  have hCt:0<Ctot:=by
    have hh:=Finset.sum_nonneg fun J (_:J∈(Finset.univ:Finset (Finset α)))=>hCc J |>.le
    dsimp [Ctot];linarith
  refine ⟨n₀,T₀,dc₀,Ctot,hCt,?_⟩
  intro η₀
  let Choices:=ΣJ:Finset α,J→RayQuotient.Characters M H
  let:Fintype <| RayQuotient.Characters M H:=Fintype.ofFinite _
  let:Fintype Choices:=inferInstance
  have hchoices (c:Choices) :=hbound c.1 η₀ c.2
  choose Zchoice hZchoice hb using hchoices
  let Z₀ :=1+∑c:Choices,Zchoice c
  have hZ₀:1<Z₀:=by
    let:Nonempty Choices:=⟨⟨∅,fun i=>False.elim <| Finset.notMem_empty _ i.property⟩⟩
    have hh:=Finset.sum_pos (s:=Finset.univ) (fun c _=>(zero_lt_one.trans <| hZchoice c))
      Finset.univ_nonempty
    dsimp [Z₀];linarith
  refine ⟨Z₀,hZ₀,?_⟩
  intro Jorig θ Z hZ εchild Q hQM C₀ C₁ hC₀ hC₁ hzero hpos
    w σ freq v height mesh hmesh hw hwm hwL hσlo hσhi hheight hfreq
    src hmatch hhi hMs C R B D alloc hR τ dyad hn hwidth p hp₁ hp₂
  dsimp only
  intro hX₁ hX₂ hY₁ hY₂ A Mparent reference u ell δ₁ δ₂ θclip href
    hu hell hδ₁ hδ₂ hθclip hparent hshift hdefect hclip
  have hZi:Zchoice ⟨Jorig,θ⟩≤Z:=by
    have hh:=Finset.single_le_sum (s:=Finset.univ)
      (fun c _=>zero_lt_one.trans (hZchoice c) |>.le) <| Finset.mem_univ (⟨Jorig,θ⟩:Choices)
    dsimp [Z₀] at hZ
    linarith
  have hh:=hb ⟨Jorig,θ⟩ Z hZi εchild Q hQM C₀ C₁ hC₀ hC₁ hzero (positiveAt_subtype M H hH Jorig W bslot (a/max 1 b) b 2 0 L Lslot lo hi
    Mcap εchild κ Z η₀ Q degree S C₁ hpos)
    w σ freq v height mesh hmesh hw hwm hwL hσlo hσhi hheight hfreq
    src hmatch hhi hMs C R B D alloc hR τ dyad hn hwidth p hp₁ hp₂
    hX₁ hX₂ hY₁ hY₂ A Mparent reference u ell δ₁ δ₂ θclip href
    hu hell hδ₁ hδ₂ hθclip hparent hshift hdefect hclip
  have hc:Cc Jorig≤Ctot:=by
    have hh:=Finset.single_le_sum (s:=Finset.univ) (fun J _=>hCc J |>.le) <| Finset.mem_univ Jorig
    dsimp [Ctot];linarith
  have ht:T Jorig⊆T₀:=fun x hx => Finset.mem_biUnion.mpr ⟨Jorig,Finset.mem_univ _,hx⟩
  have hctrl:p.control (T Jorig)≤p.control T₀:=by
    unfold Profiles.control
    exact mul_le_mul (Seminorm.le_def.mp (Finset.sup_mono ht) <| p.profile 0)
      (Seminorm.le_def.mp (Finset.sup_mono ht) <| p.profile 1)
      (sourceControl_nonneg _ _) <| sourceControl_nonneg _ _
  have hn₀:n Jorig≤n₀:=Finset.single_le_sum (fun _ _=>Nat.zero_le _) <| Finset.mem_univ Jorig
  have hdc₀:dc Jorig≤dc₀:=Finset.single_le_sum (fun _ _=>Nat.zero_le _) <| Finset.mem_univ Jorig
  have hpow:(1+(|v|+height))^(dc Jorig+degree+4*n Jorig)≤
      (1+(|v|+height))^(dc₀+degree+4*n₀):=
    pow_le_pow_right₀ (by linarith [abs_nonneg v]) <| by omega
  have hcontrol:=p.control_nonneg <| T Jorig
  have hd:0≤diagonalControl (canonicalRadial τ (internalQ Q η₀) dyad).profile:=by
    unfold diagonalControl;positivity
  have hz0 :=zero_lt_one.trans <| hZ₀.trans_le hZ
  have hr:0<ratioPenalty dyad:=zero_lt_one.trans_le <| le_max_left _ _
  apply hh.trans
  gcongr

end OAI.SevenEighths.CenteredMomentEnergyCanonicalUniformReference

namespace OAI.SevenEighths.CenteredMomentEnergyCanonicalMainPaid
open scoped Classical SchwartzMap ContDiff
open HeckeFamily CenteredMomentDivisorAllocation CenteredMomentRadialEligibleEnergy
open CenteredMomentFirstAmplifiedCapacityCommon (ratioPenalty)
open CenteredMomentEnergyChildState CenteredMomentSecondNonexceptionalChosenBlock
open CenteredMomentEnergyBands CenteredMomentFiniteProfileExceptional
open CenteredMomentNaturalFixedRaySource CenteredMomentCommonRadialData
open CenteredMomentCommonHeightEnvelope CenteredMomentCommonAllocationSum
open CenteredMomentAllocatedRayDictionary QuadraticInitialBound CenteredMomentSectorLocalization
variable {α:Type*}[Fintype α][DecidableEq α]
variable (M:HeckeIdeal)[NeZero M]

local instance : Finite <| HeckeO⧸M := Ring.HasFiniteQuotients.finiteQuotient <| NeZero.ne M

variable (H:Subgroup (HeckeO⧸M)ˣ)(hH:RayOrthogonality.globalUnits M≤H)
open CenteredMomentEnergyCanonicalUniformReference CenteredMomentEnergyAmplifiedRayDictionary
open CenteredMomentFirstAmplifiedPaidAdmission CenteredMomentFirstAmplifiedCapacityCommon
open CenteredMomentAmplificationChildInput CenteredMomentAmplificationChildSourceCaps
open CenteredMomentCanonicalFirst CenteredMomentSecondExceptionalFamily
open CenteredMomentSourceLiveColumn CenteredMomentSecondPhysicalBlock CanonicalQuadraticSieve
open CompletedGauss ActualEisensteinCubic CenteredMomentSecondHeightFamily CenteredMomentFirstScale
open CenteredMomentAmplifiedRetainedRadius

omit [DecidableEq α] in
lemma common_raw_caps (src:Input α)(C R:HeckeIdeal)(B:actualAllocations src.pools C)
    (τ:Character)(t F:ℝ)(h₁:src.X₁≤F)(h₂:src.X₂≤F)(h₃:src.Y₁≤F)(h₄:src.Y₂≤F):
    let d:=commonData (withHeight src τ t) C R B
    d.X₁≤F ∧ d.X₂≤F ∧ d.Y₁≤F ∧ d.Y₂≤F:=by
  have hN (j:α⊕Fin 2):(1:ℝ)≤Ideal.absNorm (B.val j):=
    norm_ge_one _ <| alloc_ne src C B j
  exact ⟨div_le_self src.X₁_pos.le (hN _) |>.trans h₁,
    div_le_self src.X₂_pos.le (hN _) |>.trans h₂,
    div_le_self src.Y₁_pos.le (hN _) |>.trans h₃,
    div_le_self src.Y₂_pos.le (hN _) |>.trans h₄⟩

theorem actual_main_child_from_bands (W:ℝ→ℂ)(aslot bslot Mcap Lslot εremove lo hi κ a b Mslot εmask:ℝ)(hMslot:0≤Mslot)(hεmask:0<εmask)(haPlain:0<a)(L:ℝ)(hL:0≤L)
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
    let input:=child src C R0 B τ t
    let Kmain:=mainCommonRadius Z (Real.logb Z 𝒩 D)
      (Real.logb Z <| firstNominalScale C D
        ⟮primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E⟯ K <| volume src)
      (Real.logb Z 𝒩 C) sigma delta reserve
    ∀(Scols:HeckeIdeals)(βsource:HeckeIdeal→ℂ)(C₂ D₂:HeckeIdeal),
    ∀hC₂:Supported C₂,∀hD₂:Supported D₂,primeSupport C₂=primeSupport D₂ →
    ∀(U:Finset <| CommonIndex C₂ D₂)(Rwindow:ℝ)(rows:Finset HeckeO)(Wkernel:𝒮ℂ)(dyad:Fin 4→ℤ),
    (∀I:HeckeIdeal,βsource I≠0 → asource*volume input≤𝒩 I) →
    physicalBlock τ t Scols βsource C₂ D₂ hC₂ hD₂ U Rwindow rows Wkernel Kmain dyad≠0 →
    ∀family:RayFourExpansion.RayCharacter→Character,Family τ C₂ D₂ hC₂ hD₂ U family →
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
        envelopeRef (cost*(τ.modulus.absNorm:ℝ)) C₂ D₂ U dyad*ratioPenalty dyad^((1:ℝ)/6)*
        Z^(εchild+εremove+(sigma/3+δpaid/6+θclip/3)+κ*mesh):=by
  obtain ⟨n,T,dc,Cc,hCc,hbound⟩:=original_subsets_reference_paid (α:=α) M H hH W aslot bslot
    Mcap Lslot εremove lo hi κ a b Mslot εmask hMslot hεmask haPlain L hL degree S
    ha hWs hW hMcap hLs hε hbeta hκ
  refine ⟨n,T,dc,Cc,hCc,?_⟩
  intro η₀
  obtain ⟨Z₀,hZ₀,hbound⟩:=hbound η₀
  refine ⟨Z₀,hZ₀,?_⟩
  intro θ Z hZ εchild Q hQM C₀ C₁ hC₀ hC₁ hzero hpos
    w σ freq v height mesh hmesh hw hwm hwL hσlo hσhi hheight hfreq src hmatch hhi hMs
    C D R0 hC hD hCD E B τ t hB hmod K sigma delta reserve cost asource hK hsigma hcost hasource
  dsimp only
  intro Scols βsource C₂ D₂ hC₂ hD₂ hCD₂ U Rwindow rows Wkernel dyad hlower hphysical
    family hfamily χ hwidth Cpick Rpick hside hRpick B₂ hB₂ Dalloc alloc p hp₁ hp₂
    hX₁ hX₂ hY₁ hY₂ Mdecl θclip hθclip hcap hMdecl hclip
  have hz :=hZ₀.trans_le hZ
  have hcost0 :=zero_lt_one.trans_le hcost
  let input:=child src C R0 B τ t
  let Kmain:=mainCommonRadius Z (Real.logb Z 𝒩 D)
    (Real.logb Z <| firstNominalScale C D
      ⟮primeSubsetGenerator (fun P =>P.val) E⟯ K <| volume src)
    (Real.logb Z 𝒩 C) sigma delta reserve
  have hKmain:0<Kmain:=by dsimp [Kmain];unfold mainCommonRadius;positivity
  have hP:∀i,1≤src.P i:=by
    intro i;rw [hmatch.scale];exact Real.one_le_rpow hz.le <| hw i
  obtain ⟨hδ,hpar,hshift⟩:=actual_main_admission src τ τ C D R0 hC hD hCD E B t hB
    K Z sigma delta reserve cost asource hK hz hcost0 hasource hmod Scols βsource C₂ D₂
    hC₂ hD₂ hCD₂ U Rwindow rows Wkernel dyad hlower hphysical Cpick Rpick hside B₂ hB₂
    κ Mdecl hκsmall hP (by
      simpa only [hmatch.scale,Real.logb_rpow (zero_lt_one.trans hz) hz.ne'] using hcap) hMdecl
  have hm:=matches_child M H hH hmatch C R0 B τ t
  have caps₁:=common_raw_caps src C R0 B τ t (Z^L) hX₁ hX₂ hY₁ hY₂
  have caps₂:=common_raw_caps input Cpick Rpick B₂ (family χ) v (Z^L)
    caps₁.1 caps₁.2.1 caps₁.2.2.1 caps₁.2.2.2
  have hτnorm:0<(τ.modulus.absNorm:ℝ):=by
    exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr τ.modulus_ne_bot
  have hdef:=actual_width_le_reference hfamily t Scols βsource Rwindow rows Wkernel Kmain hKmain dyad
    hphysical (cost*(τ.modulus.absNorm:ℝ)) Z (by nlinarith) hz χ
  have hh:=hbound (CenteredMomentCommonProfile.liveIndices B.val) (fun i=>θ i.val)
    Z hZ εchild Q hQM C₀ C₁ hC₀ hC₁ hzero hpos
    (fun i=>w i.val) (fun i=>σ i.val) (fun i=>freq i.val) v height mesh hmesh
    (fun i=>hw i.val) (fun i=>hwm i.val) (fun i=>hwL i.val) (fun i=>hσlo i.val)
    (fun i=>hσhi i.val) hheight (fun i=>hfreq i.val) input hm
    (fun i=>hhi i.val) (fun i=>hMs i.val) Cpick Rpick B₂ Dalloc alloc hRpick
    (family χ) dyad (actual_dyad_ge_one t Scols βsource Rwindow rows Wkernel Kmain dyad hphysical) hwidth p hp₁ hp₂ caps₂.1 caps₂.2.1 caps₂.2.2.1 caps₂.2.2.2
    (Real.logb Z <| volume src) Mdecl (envelopeRef (cost*(τ.modulus.absNorm:ℝ)) C₂ D₂ U dyad)
    0 (sigma/3) _ 0 θclip (envelope_pos _ (mul_pos hcost0 hτnorm) _ _ hC₂ _ _) le_rfl
    (by positivity) hδ le_rfl hθclip
    (by simpa only [input,CenteredMomentAmplificationChildInput.child,commonData,withHeight,hmatch.scale,
      Real.logb_rpow (zero_lt_one.trans hz) hz.ne'] using hpar)
    (by simpa only [CenteredMomentAllocatedChildCapacity.preVolume,commonData,withHeight,
      zero_add] using hshift)
    (by linarith) hclip
  simpa using hh

end OAI.SevenEighths.CenteredMomentEnergyCanonicalMainPaid
