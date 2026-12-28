module

public import OAI.NumberTheory.DirichletL.Descent.TwoPassScalar
public import OAI.NumberTheory.DirichletL.Descent.FirstDyadicFullEnergy
public import OAI.NumberTheory.DirichletL.Descent.FirstDyadicOriginalBranches
public import OAI.NumberTheory.DirichletL.Descent.FirstOriginalProfileLiveParents
public import OAI.NumberTheory.DirichletL.Descent.FirstLiveCountBudget
public import OAI.NumberTheory.DirichletL.Descent.FirstOriginalProfileLiveAggregate
public import OAI.NumberTheory.DirichletL.Descent.FirstOriginalProfileLiveEnergy

public section

namespace OAI

open scoped SchwartzMap

namespace SevenEighths.InverseMoment

open ActualEisensteinCubic FirstPassCubeLabels SecondPassArithmetic InverseSecondSourceBlocks InverseMomentFirstOriginalProfile InverseMomentFirstLabelCell InverseMomentFirstSecondHeightCost CompletedHeight

open ConcreteTraceCRT (eisEmbedding)

local notation "O"=>ActualEisensteinCubic.O

theorem original_two_pass_parent_energy
    (om:𝓢(ℝ,ℂ))(a b)(ha:0<a)(hs:Function.support om⊆Set.Icc a b)
    (Lcap eta tau saving em ed)(hcap:0≤Lcap)(hb:0≤b)
    (heta:0≤eta)(heta1:eta≤1)(htau:0<tau)(htau1:tau≤1)
    (hem:0<em)(hed:0<ed)(K):
    ∃(ω₁₁ ω₁₂ ω₂₁ ω₂₂:𝓢(ℝ,ℂ))(af₁ bf₁ af₂ bf₂ window bw:ℝ),
      0<af₁ ∧ af₁≤bf₁ ∧ 0<af₂ ∧ af₂≤bf₂ ∧
      HasCompactSupport ω₁₁ ∧ HasCompactSupport ω₁₂ ∧
      HasCompactSupport ω₂₁ ∧ HasCompactSupport ω₂₂ ∧
      tsupport ω₁₁ ⊆Set.Icc af₁ bf₁ ∧ tsupport ω₁₂ ⊆Set.Icc af₁ bf₁ ∧
      tsupport ω₂₁ ⊆Set.Icc af₂ bf₂ ∧ tsupport ω₂₂ ⊆Set.Icc af₂ bf₂ ∧
      1≤bw ∧ b≤bw ∧ bw=Real.exp window ∧
    ∀epsFirst epsSecond:ℝ,0<epsFirst→0<epsSecond→∀degree:ℕ,
      ∃C:ℝ,0≤C ∧
    ∀{ι σ:Type}[DecidableEq ι][DecidableEq σ](p:ι→O)(hp:∀i,p i≠0)[∀i,(Ideal.span {p i}).IsMaximal]
      (hg:∀i,ConcretePrimeRowBridge.goodLambda∉Ideal.span {p i})
      (_hinj:Function.Injective (fun i=>Ideal.span {p i}))
      (hcop:Pairwise (Function.onFun IsCoprime (fun i=>Ideal.span {p i})))
      (_hc:∀i,ringChar (O⧸Ideal.span {p i})≠2)
      (_hpr:∀i,ConcretePrimeRowBridge.goodLambda^2∣p i-1)
      (pool:Finset ι)(Q:Finset (ι→₀ℕ))(labels:Finset (Ideal O))
      (β:Ideal O→(ι→₀ℕ)→ℂ)(Ψ:O→*ℂ)(m:O)
      (slots:Finset σ)(lists:σ→Finset ι)(weights:σ→ι→ℂ)
      (Z M r ell V Γ theta pi epschild A loss lossFinal:ℝ)
      (_hZ:2≤Z)(_hbin:2≤Z^eta)(_hM:0≤M)(_hF:r+3*ell+V≤Lcap)(_hMcap:M≤Lcap)(_hell:0≤ell)(_hV:0≤V)(_hr: -eta≤r)
      (_hbZ:b≤Z^eta)(_hQpool:∀v∈Q,v.support⊆pool)
      (_hQ:∀v∈Q,‖eisEmbedding (primeProduct p v.support v)‖^2≤Z^(ell+eta))
      (_hrcap:r≤Lcap)(_hellcap:ell≤Lcap)

      (_hVcap:V≤Lcap)(_hwin:Real.exp window≤Z^eta)(_hpi:0≤pi)(_hpieta:6*eta≤pi)
      (_hemcost:em*(20*(3*Lcap+16)+30)≤pi/4)(_hedcost:ed*(20*(3*Lcap+16)+30)≤pi/4)
      (_hechild:0≤epschild)(_hsave: -saving≤r+3*ell+V+48*eta+tau+pi+epschild+epsSecond)
      (_hloss:48*eta+tau+pi+epschild+epsSecond≤loss)(_hcard:slots.card≤K)
      (_hparent:M-ell≤r+3*ell+V)
      (_hprincipal:3*eta+epsFirst*(5*ell+2*r+7*eta)≤lossFinal)
      (_hretained:loss+(2*Lcap+15*eta+tau)*epsFirst+epsFirst≤lossFinal)
      (_htail: -saving≤r+3*ell+V+lossFinal)
      (_hΨ:∀u,‖Ψ u‖≤1)(_hΓ:0≤Γ)(_hA:0≤A)
      (_hsf:∀I∈labels,Squarefree I)(_hn:∀I∈labels,I≠0)(_hβ:∀I∈labels,∀v∈Q,‖β I v‖≤Γ)
      (_hlabels:∀I∈labels, Ideal.absNorm I ≤Z^(V+eta))
      (_hslots:(slots:Set σ).PairwiseDisjoint lists)(_hweights:∀i∈slots,∀q∈lists i,‖weights i q‖≤1),
      let mark:=fun v U=>primeMark slots lists weights (v.support∪U);
      let Y:=Z^(2*Lcap+15*eta+tau);
      let cutoff:=fun q C _I D =>firstDyadicRadius p q C D Z M r ell V eta tau;
      let W:=fun y=>normTwistedSource om theta (y/Z^r);
      let source:=firstGlobalRetainedSource p (firstOriginalOuter pool Q) (fun _=>labels) (fun x=>x.1) Y;
      let keys:=liveJointKeys p source pool (sourceSummand p hp hcop hg β cutoff Ψ m mark W rowMajorant (Z^M));
      (∀k∈keys,ChildBounds p hp hcop hg pool Q k.1 k.2.1 k.2.2 true Ψ m slots lists weights ω₁₁ ω₁₂
        Z M r ell V eta tau window bw epschild A K degree)→
      (∀k∈keys,ChildBounds p hp hcop hg pool Q k.1 k.2.1 k.2.2 false Ψ m slots lists weights ω₂₁ ω₂₂
        Z M r ell V eta tau window bw epschild A K degree)→
      Z^(-r-2*ell-V)*CanonicalRowCompletion.rowFamilyEnergy labels (fun I z=>
        varyingReopenedRow p hp hcop hg pool Q (β I) Ψ m (ConcretePrimeRowBridge.idealGenerator I)
          (fun v U=>mark v U*W (primeProductNorm p U)) z) (Z^M)≤
        C*Γ^2*(1+A)*(1+‖theta‖)^(2*InverseClippingProfiles.momentOrder (firstDegree degree))*
          Z^(r+3*ell+V+lossFinal) :=by
  obtain ⟨w₁₁,w₁₂,w₂₁,w₂₂,af₁,bf₁,af₂,bf₂,window,bw,haf₁,hab₁,haf₂,hab₂,hw₁₁,hw₁₂,hw₂₁,hw₂₂,hs₁₁,hs₁₂,hs₂₁,hs₂₂,hbw,hbwb,hew,he⟩:=
    show ∃(ω₁₁ ω₁₂ ω₂₁ ω₂₂:𝓢(ℝ,ℂ))(af₁ bf₁ af₂ bf₂ window bw:ℝ), 0<af₁ ∧ af₁≤bf₁ ∧ 0<af₂ ∧ af₂≤bf₂ ∧ HasCompactSupport (ω₁₁:ℝ→ℂ) ∧ HasCompactSupport (ω₁₂:ℝ→ℂ) ∧ HasCompactSupport (ω₂₁:ℝ→ℂ) ∧ HasCompactSupport (ω₂₂:ℝ→ℂ) ∧ tsupport (ω₁₁:ℝ→ℂ)⊆Set.Icc af₁ bf₁ ∧ tsupport (ω₁₂:ℝ→ℂ)⊆Set.Icc af₁ bf₁ ∧ tsupport (ω₂₁:ℝ→ℂ)⊆Set.Icc af₂ bf₂ ∧ tsupport (ω₂₂:ℝ→ℂ)⊆Set.Icc af₂ bf₂ ∧ 1≤bw ∧ b≤bw ∧ bw=Real.exp window ∧ ∀epsFirst epsSecond:ℝ,0<epsFirst→0<epsSecond→∀degree:ℕ, ∃C Czero Ctail:ℝ,0≤C ∧ 0≤Czero ∧ 0≤Ctail ∧ ∀{ι σ:Type}[DecidableEq ι][DecidableEq σ](p:ι→O)(hp:∀i,p i≠0)[∀i,(Ideal.span {p i}).IsMaximal] (hg:∀i,ConcretePrimeRowBridge.goodLambda∉Ideal.span {p i}) (_hinj:Function.Injective (fun i=>Ideal.span {p i})) (hcop:Pairwise (Function.onFun IsCoprime (fun i=>Ideal.span {p i}))) (_hc:∀i,ringChar (O⧸Ideal.span {p i})≠2) (_hpr:∀i,ConcretePrimeRowBridge.goodLambda^2∣p i-1) (pool:Finset ι)(Q:Finset (ι→₀ℕ))(labels:Finset (Ideal O)) (β:Ideal O→(ι→₀ℕ)→ℂ)(Ψ:O→*ℂ)(m:O) (slots:Finset σ)(lists:σ→Finset ι)(weights:σ→ι→ℂ) (Z M r ell V Γ theta pi epschild A loss:ℝ) (_hZ:2≤Z)(_hbin:2≤Z^eta)(_hM:0≤M)(_hF:r+3*ell+V≤Lcap)(_hMcap:M≤Lcap)(_hell:0≤ell)(_hV:0≤V)(_hr: -eta≤r) (_hbZ:b≤Z^eta)(_hQpool:∀v∈Q,v.support⊆pool) (_hQ:∀v∈Q,‖eisEmbedding (primeProduct p v.support v)‖^2≤Z^(ell+eta)) (_hrcap:r≤Lcap)(_hellcap:ell≤Lcap)  (_hVcap:V≤Lcap)(_hwin:Real.exp window≤Z^eta)(_hpi:0≤pi)(_hpieta:6*eta≤pi) (_hemcost:em*(20*(3*Lcap+16)+30)≤pi/4)(_hedcost:ed*(20*(3*Lcap+16)+30)≤pi/4) (_hechild:0≤epschild)(_hsave: -saving≤r+3*ell+V+48*eta+tau+pi+epschild+epsSecond) (_hloss:48*eta+tau+pi+epschild+epsSecond≤loss)(_hcard:slots.card≤K) (_hΨ:∀u,‖Ψ u‖≤1)(_hΓ:0≤Γ)(_hA:0≤A) (_hsf:∀I∈labels,Squarefree I)(_hn:∀I∈labels,I≠0)(_hβ:∀I∈labels,∀v∈Q,‖β I v‖≤Γ) (_hlabels:∀I∈labels,(Ideal.absNorm I:ℝ)≤Z^(V+eta)) (_hslots:(slots:Set σ).PairwiseDisjoint lists)(_hweights:∀i∈slots,∀q∈lists i,‖weights i q‖≤1), let mark:=fun v U=>primeMark slots lists weights (v.support∪U); let Y:=Z^(2*Lcap+15*eta+tau); let cutoff:=fun (q:CubeCoordinates ι) (C:Finset ι) (_I:Ideal O) (D:Finset ι)=>firstDyadicRadius p q C D Z M r ell V eta tau; let W:=fun y=>normTwistedSource om theta (y/Z^r); let source:=firstGlobalRetainedSource p (firstOriginalOuter pool Q) (fun _=>labels) (fun x=>x.1) Y; let keys:=liveJointKeys p source pool (sourceSummand p hp hcop hg β cutoff Ψ m mark W rowMajorant (Z^M)); (∀k∈keys,ChildBounds p hp hcop hg pool Q k.1 k.2.1 k.2.2 true Ψ m slots lists weights ω₁₁ ω₁₂ Z M r ell V eta tau window bw epschild A K degree)→ (∀k∈keys,ChildBounds p hp hcop hg pool Q k.1 k.2.1 k.2.2 false Ψ m slots lists weights ω₂₁ ω₂₂ Z M r ell V eta tau window bw epschild A K degree)→ Z^(-r-2*ell-V)*CanonicalRowCompletion.rowFamilyEnergy labels (fun I z=> varyingReopenedRow p hp hcop hg pool Q (β I) Ψ m (ConcretePrimeRowBridge.idealGenerator I) (fun v U=>mark v U*W (primeProductNorm p U)) z) (Z^M)≤ Czero*Γ^2*Z^(M-ell+3*eta+epsFirst*(5*ell+2*r+7*eta))+ C*Γ^2*(1+A)*Z^(r+3*ell+V+loss)*(1+‖theta‖)^(2*InverseClippingProfiles.momentOrder (firstDegree degree))* Z^((2*Lcap+15*eta+tau)*epsFirst+epsFirst)+Ctail*Γ^2*Z^(-saving) by
        obtain ⟨om₁,om₂,lo,hi,hlo,hlh,hom₁,hom₂,hs₁,hs₂,hfull⟩:=show ∃(omega₁ omega₂:𝓢(ℝ,ℂ))(lo hi:ℝ),0<lo ∧ lo≤hi ∧ HasCompactSupport (omega₁:ℝ→ℂ) ∧ HasCompactSupport (omega₂:ℝ→ℂ) ∧ tsupport (omega₁:ℝ→ℂ)⊆Set.Icc lo hi ∧ tsupport (omega₂:ℝ→ℂ)⊆Set.Icc lo hi ∧ ∀eps:ℝ,0<eps→∀J:ℕ,∃C Czero Ctail:ℝ,0≤C ∧ 0≤Czero ∧ 0≤Ctail ∧ ∀{ι σ:Type}[DecidableEq ι][DecidableEq σ](p:ι→O)(hp:∀i,p i≠0)[∀i,(Ideal.span {p i}).IsMaximal] (hg:∀i,ConcretePrimeRowBridge.goodLambda∉Ideal.span {p i}) (hinj:Function.Injective (fun i=>Ideal.span {p i})) (hcop:Pairwise (Function.onFun IsCoprime (fun i=>Ideal.span {p i}))) (_hc:∀i,ringChar (O⧸Ideal.span {p i})≠2) (_hpr:∀i,ConcretePrimeRowBridge.goodLambda^2∣p i-1) (pool:Finset ι)(Q:Finset (ι→₀ℕ))(labels:Finset (Ideal O)) (β:Ideal O→(ι→₀ℕ)→ℂ)(Ψ:O→*ℂ)(m:O) (slots:Finset σ)(lists:σ→Finset ι)(weights:σ→ι→ℂ) (Z M r ell V Γ theta Benergy:ℝ) (_hZ:2≤Z)(_hbin:2≤Z^eta)(_hM:0≤M)(_hF:r+3*ell+V≤Lcap)(_hMcap:M≤Lcap)(_hell:0≤ell)(_hV:0≤V)(_hr: -eta≤r) (_hbZ:b≤Z^eta)(_hQpool:∀v∈Q,v.support⊆pool) (_hQ:∀v∈Q,‖eisEmbedding (primeProduct p v.support v)‖^2≤Z^(ell+eta)) (_hrcap:r≤Lcap)(_hellcap:ell≤Lcap)  (_hΨ:∀u,‖Ψ u‖≤1)(_hΓ:0≤Γ)(_hB:0≤Benergy) (_hsf:∀I∈labels,Squarefree I)(_hn:∀I∈labels,I≠0)(_hβ:∀I∈labels,∀v∈Q,‖β I v‖≤Γ) (_hlabels:∀I∈labels,(Ideal.absNorm I:ℝ)≤Z^(V+eta)) (_hslots:(slots:Set σ).PairwiseDisjoint lists)(_hweights:∀i∈slots,∀q∈lists i,‖weights i q‖≤1), let mark:=fun v U=>primeMark slots lists weights (v.support∪U); let Y:=Z^(2*Lcap+15*eta+tau); let cutoff:=fun (q:CubeCoordinates ι) (C:Finset ι) (_I:Ideal O) (D:Finset ι)=>firstDyadicRadius p q C D Z M r ell V eta tau; let W:=fun y=>normTwistedSource om theta (y/Z^r); let source:=firstGlobalRetainedSource p (firstOriginalOuter pool Q) (fun _=>labels) (fun x=>x.1) Y; let keys:=liveJointKeys p source pool (sourceSummand p hp hcop hg β cutoff Ψ m mark W rowMajorant (Z^M)); (∀k∈keys,∀z:OAI.JointLogSeparation.Frequency×(Fin 9→ℝ), Z^ firstKappa M r ell V (OAI.SevenEighths.InverseFirstGlobalCaps.dyadicExponent Z (k.1 3)) (OAI.SevenEighths.InverseFirstGlobalCaps.dyadicExponent Z (k.1 0)) (OAI.SevenEighths.InverseFirstGlobalCaps.dyadicExponent Z (k.1 2)) (OAI.SevenEighths.InverseFirstGlobalCaps.dyadicExponent Z (k.1 4)) *Real.exp ((9/2:ℝ)*(eta*Real.log Z)) * globalPriorityOriginalEnergy p hg hp hinj (fun q=>q.rightExponent.support) pool (InverseFirstGlobalCaps.labelParentCell p pool Q (fun _ _=>1) k.1 k.2.1 k.2.2) (fun x=>(‖OAI.SevenEighths.InverseMomentFirstChildWindows.commonSelector p (fun _=>1) k.2.1 x.quotientSupport‖:ℂ)) true Ψ m slots lists weights omega₁ ((physicalScales (Z^r) k.1 k.2.1) 7) (profileHeight firstLeftSlope firstRightSlope firstKernelSlope z.1 z.2 7) (firstCellRadius Z M r ell V eta tau k.1 k.2.2)≤Benergy*(tripleHeight J z.1*coordinateHeight J z.2))→ (∀k∈keys,∀z:OAI.JointLogSeparation.Frequency×(Fin 9→ℝ), Z^ firstKappa M r ell V (OAI.SevenEighths.InverseFirstGlobalCaps.dyadicExponent Z (k.1 3)) (OAI.SevenEighths.InverseFirstGlobalCaps.dyadicExponent Z (k.1 1)) (OAI.SevenEighths.InverseFirstGlobalCaps.dyadicExponent Z (k.1 2)) (OAI.SevenEighths.InverseFirstGlobalCaps.dyadicExponent Z (k.1 4)) *Real.exp ((9/2:ℝ)*(eta*Real.log Z)) * globalPriorityOriginalEnergy p hg hp hinj (fun q=>q.leftExponent.support) pool (InverseFirstGlobalCaps.labelParentCell p pool Q (fun _ _=>1) k.1 k.2.1 k.2.2) (fun x=>(‖OAI.SevenEighths.InverseMomentFirstChildWindows.commonSelector p (fun _=>1) k.2.1 x.quotientSupport‖:ℂ)) false Ψ m slots lists weights omega₂ ((physicalScales (Z^r) k.1 k.2.1) 8) (profileHeight firstLeftSlope firstRightSlope firstKernelSlope z.1 z.2 8) (firstCellRadius Z M r ell V eta tau k.1 k.2.2)≤Benergy*(tripleHeight J z.1*coordinateHeight J z.2))→ Z^(-r-2*ell-V)*CanonicalRowCompletion.rowFamilyEnergy labels (fun I z=> varyingReopenedRow p hp hcop hg pool Q (β I) Ψ m (ConcretePrimeRowBridge.idealGenerator I) (fun v U=>mark v U*W (primeProductNorm p U)) z) (Z^M)≤ Czero*Γ^2*Z^(M-ell+3*eta+eps*(5*ell+2*r+7*eta))+ C*Γ^2*Benergy*(1+‖theta‖)^(2*InverseClippingProfiles.momentOrder J)* Z^((2*Lcap+15*eta+tau)*eps+eps)+Ctail*Γ^2*Z^(-saving) by
            obtain ⟨w₁,w₂,lo,hi,hlo,hlh,hw₁,hw₂,hs₁,hs₂,he⟩:=show ∃(omega₁ omega₂:𝓢(ℝ,ℂ))(lo hi:ℝ),0<lo ∧ lo≤hi ∧ HasCompactSupport (omega₁:ℝ→ℂ) ∧ HasCompactSupport (omega₂:ℝ→ℂ) ∧ tsupport (omega₁:ℝ→ℂ)⊆Set.Icc lo hi ∧ tsupport (omega₂:ℝ→ℂ)⊆Set.Icc lo hi ∧ ∀eps:ℝ,0<eps→∀J:ℕ,∃C:ℝ,0≤C ∧ ∀{ι σ:Type}[DecidableEq ι][DecidableEq σ](p:ι→O)(hp:∀i,p i≠0)[∀i,(Ideal.span {p i}).IsMaximal] (hg:∀i,ConcretePrimeRowBridge.goodLambda∉Ideal.span {p i}) (hinj:Function.Injective (fun i=>Ideal.span {p i})) (hcop:Pairwise (Function.onFun IsCoprime (fun i=>Ideal.span {p i}))) (_hc:∀i,ringChar (O⧸Ideal.span {p i})≠2) (_hpr:∀i,ConcretePrimeRowBridge.goodLambda^2∣p i-1) (pool:Finset ι)(Q:Finset (ι→₀ℕ))(labels:Finset (Ideal O)) (β:Ideal O→(ι→₀ℕ)→ℂ)(Ψ:O→*ℂ)(m:O) (slots:Finset σ)(lists:σ→Finset ι)(weights:σ→ι→ℂ) (Z M r ell V eta tau Fmax Γ K theta Benergy:ℝ) (_hZ:2≤Z)(_hbin:2≤Z^eta)(_hM:0≤M)(_hF:r+3*ell+V≤Fmax) (_hQ:∀v∈Q,‖eisEmbedding (primeProduct p v.support v)‖^2≤Z^(ell+eta)) (_hrcap:r≤Lcap)(_hellcap:ell≤Lcap)(_hF0:0≤Fmax)(_hFcap:Fmax≤Lcap) (_heta:0≤eta)(_heta1:eta≤1)(_htau:0≤tau)(_htau1:tau≤1) (_hΨ:∀u,‖Ψ u‖≤1)(_hΓ:0≤Γ)(_hK:0<K)(_hB:0≤Benergy) (_hsf:∀I∈labels,Squarefree I)(_hn:∀I∈labels,I≠0)(_hβ:∀I∈labels,∀v∈Q,‖β I v‖≤Γ), let mark:=fun v U=>primeMark slots lists weights (v.support∪U); let Y:=Z^(2*Fmax+15*eta+tau); let cutoff:=fun (q:CubeCoordinates ι) (C:Finset ι) (_I:Ideal O) (D:Finset ι)=>firstDyadicRadius p q C D Z M r ell V eta tau; let W:=fun y=>normTwistedSource om theta (y/Z^r); let source:=firstGlobalRetainedSource p (firstOriginalOuter pool Q) (fun _=>labels) (fun x=>x.1) Y; let keys:=liveJointKeys p source pool (sourceSummand p hp hcop hg β cutoff Ψ m mark W rowMajorant K); (∀k∈keys,∀z:OAI.JointLogSeparation.Frequency×(Fin 9→ℝ), Z^ firstKappa M r ell V (OAI.SevenEighths.InverseFirstGlobalCaps.dyadicExponent Z (k.1 3)) (OAI.SevenEighths.InverseFirstGlobalCaps.dyadicExponent Z (k.1 0)) (OAI.SevenEighths.InverseFirstGlobalCaps.dyadicExponent Z (k.1 2)) (OAI.SevenEighths.InverseFirstGlobalCaps.dyadicExponent Z (k.1 4)) *Real.exp ((9/2:ℝ)*(eta*Real.log Z)) * globalPriorityOriginalEnergy p hg hp hinj (fun q=>q.rightExponent.support) pool (InverseFirstGlobalCaps.labelParentCell p pool Q (fun _ _=>1) k.1 k.2.1 k.2.2) (fun x=>(‖OAI.SevenEighths.InverseMomentFirstChildWindows.commonSelector p (fun _=>1) k.2.1 x.quotientSupport‖:ℂ)) true Ψ m slots lists weights omega₁ ((physicalScales (Z^r) k.1 k.2.1) 7) (profileHeight firstLeftSlope firstRightSlope firstKernelSlope z.1 z.2 7) (firstCellRadius Z M r ell V eta tau k.1 k.2.2)≤Benergy*(tripleHeight J z.1*coordinateHeight J z.2))→ (∀k∈keys,∀z:OAI.JointLogSeparation.Frequency×(Fin 9→ℝ), Z^ firstKappa M r ell V (OAI.SevenEighths.InverseFirstGlobalCaps.dyadicExponent Z (k.1 3)) (OAI.SevenEighths.InverseFirstGlobalCaps.dyadicExponent Z (k.1 1)) (OAI.SevenEighths.InverseFirstGlobalCaps.dyadicExponent Z (k.1 2)) (OAI.SevenEighths.InverseFirstGlobalCaps.dyadicExponent Z (k.1 4)) *Real.exp ((9/2:ℝ)*(eta*Real.log Z)) * globalPriorityOriginalEnergy p hg hp hinj (fun q=>q.leftExponent.support) pool (InverseFirstGlobalCaps.labelParentCell p pool Q (fun _ _=>1) k.1 k.2.1 k.2.2) (fun x=>(‖OAI.SevenEighths.InverseMomentFirstChildWindows.commonSelector p (fun _=>1) k.2.1 x.quotientSupport‖:ℂ)) false Ψ m slots lists weights omega₂ ((physicalScales (Z^r) k.1 k.2.1) 8) (profileHeight firstLeftSlope firstRightSlope firstKernelSlope z.1 z.2 8) (firstCellRadius Z M r ell V eta tau k.1 k.2.2)≤Benergy*(tripleHeight J z.1*coordinateHeight J z.2))→ Z^(-r-2*ell-V)*Z^M *‖originalRetainedFamily p hp hcop hg pool Q labels β Ψ m mark W rowMajorant K Y cutoff (fun _=>1)‖≤ C*Γ^2*Benergy*(1+‖theta‖)^(2*InverseClippingProfiles.momentOrder J)* Z^((2*Fmax+15*eta+tau)*eps+eps) by
                obtain ⟨w₁,w₂,lo,hi,hlo,hlh,hw₁,hw₂,hs₁,hs₂,he⟩:=show ∃(omega₁ omega₂:𝓢(ℝ,ℂ))(lo hi:ℝ),0<lo ∧ lo≤hi ∧ HasCompactSupport (omega₁:ℝ→ℂ) ∧ HasCompactSupport (omega₂:ℝ→ℂ) ∧ tsupport (omega₁:ℝ→ℂ)⊆Set.Icc lo hi ∧ tsupport (omega₂:ℝ→ℂ)⊆Set.Icc lo hi ∧ ∀eps:ℝ,0<eps→∀J:ℕ,∃C:ℝ,0≤C ∧ ∀{ι:Type}[DecidableEq ι](p:ι→O)(hp:∀i,p i≠0)[∀i,(Ideal.span {p i}).IsMaximal] (hg:∀i,ConcretePrimeRowBridge.goodLambda∉Ideal.span {p i}) (hinj:Function.Injective (fun i=>Ideal.span {p i})) (hcop:Pairwise (Function.onFun IsCoprime (fun i=>Ideal.span {p i}))) (_hc:∀i,ringChar (O⧸Ideal.span {p i})≠2) (_hpr:∀i,ConcretePrimeRowBridge.goodLambda^2∣p i-1) (pool:Finset ι)(Q:Finset (ι→₀ℕ))(labels:Finset (Ideal O)) (β:Ideal O→(ι→₀ℕ)→ℂ)(Ψ:O→*ℂ)(m:O)(mark:(ι→₀ℕ)→Finset ι→ℂ) (Z M r ell V eta tau Fmax Γ K theta Benergy:ℝ) (_hZ:2≤Z)(_hbin:2≤Z^eta)(_hM:0≤M)(_hF:r+3*ell+V≤Fmax) (_hQ:∀v∈Q,‖eisEmbedding (primeProduct p v.support v)‖^2≤Z^(ell+eta)) (_hrcap:r≤Lcap)(_hellcap:ell≤Lcap)(_hF0:0≤Fmax)(_hFcap:Fmax≤Lcap) (_heta:0≤eta)(_heta1:eta≤1)(_htau:0≤tau)(_htau1:tau≤1) (_hΨ:∀u,‖Ψ u‖≤1)(_hΓ:0≤Γ)(_hK:0<K)(_hB:0≤Benergy) (_hsf:∀I∈labels,Squarefree I)(_hn:∀I∈labels,I≠0)(_hβ:∀I∈labels,∀v∈Q,‖β I v‖≤Γ), let Y:=Z^(2*Fmax+15*eta+tau); let cutoff:=fun (q:CubeCoordinates ι) (C:Finset ι) (_I:Ideal O) (D:Finset ι)=>firstDyadicRadius p q C D Z M r ell V eta tau; let W:=fun y=>normTwistedSource om theta (y/Z^r); let source:=firstGlobalRetainedSource p (firstOriginalOuter pool Q) (fun _=>labels) (fun x=>x.1) Y; let keys:=liveJointKeys p source pool (sourceSummand p hp hcop hg β cutoff Ψ m mark W rowMajorant K); (∀k∈keys,∀z:OAI.JointLogSeparation.Frequency×(Fin 9→ℝ), Z^ firstKappa M r ell V (OAI.SevenEighths.InverseFirstGlobalCaps.dyadicExponent Z (k.1 3)) (OAI.SevenEighths.InverseFirstGlobalCaps.dyadicExponent Z (k.1 0)) (OAI.SevenEighths.InverseFirstGlobalCaps.dyadicExponent Z (k.1 2)) (OAI.SevenEighths.InverseFirstGlobalCaps.dyadicExponent Z (k.1 4)) *Real.exp ((9/2:ℝ)*(eta*Real.log Z)) * refinedChildEnergy p hp hg hinj pool Q k.1 k.2.1 (labelGate p k.2.2) true Ψ m mark omega₁ ((physicalScales (Z^r) k.1 k.2.1) 7) (profileHeight firstLeftSlope firstRightSlope firstKernelSlope z.1 z.2 7) (firstCellRadius Z M r ell V eta tau k.1 k.2.2)≤Benergy*(tripleHeight J z.1*coordinateHeight J z.2))→ (∀k∈keys,∀z:OAI.JointLogSeparation.Frequency×(Fin 9→ℝ), Z^ firstKappa M r ell V (OAI.SevenEighths.InverseFirstGlobalCaps.dyadicExponent Z (k.1 3)) (OAI.SevenEighths.InverseFirstGlobalCaps.dyadicExponent Z (k.1 1)) (OAI.SevenEighths.InverseFirstGlobalCaps.dyadicExponent Z (k.1 2)) (OAI.SevenEighths.InverseFirstGlobalCaps.dyadicExponent Z (k.1 4)) *Real.exp ((9/2:ℝ)*(eta*Real.log Z)) * refinedChildEnergy p hp hg hinj pool Q k.1 k.2.1 (labelGate p k.2.2) false Ψ m mark omega₂ ((physicalScales (Z^r) k.1 k.2.1) 8) (profileHeight firstLeftSlope firstRightSlope firstKernelSlope z.1 z.2 8) (firstCellRadius Z M r ell V eta tau k.1 k.2.2)≤Benergy*(tripleHeight J z.1*coordinateHeight J z.2))→ Z^(-r-2*ell-V)*Z^M *‖originalRetainedFamily p hp hcop hg pool Q labels β Ψ m mark W rowMajorant K Y cutoff (fun _=>1)‖≤ C*Γ^2*Benergy*(1+‖theta‖)^(2*InverseClippingProfiles.momentOrder J)* Z^((2*Fmax+15*eta+tau)*eps+eps) by
                    obtain ⟨w₁,w₂,lo,hi,hlo,hlh,hw₁,hw₂,hs₁,hs₂,he⟩:=original_dyadic_retained_energy om rowMajorant a b ha hs
                    refine ⟨w₁,w₂,lo,hi,hlo,hlh,hw₁,hw₂,hs₁,hs₂,?_⟩
                    intro eps heps J
                    obtain ⟨C,hC,henergy⟩:=he eps heps J
                    obtain ⟨Cc,hCc,hcount⟩:=original_live_joint_small_power b Lcap eps hb hcap heps
                    refine ⟨C*Cc,mul_nonneg hC hCc.le,?_⟩
                    intro ι _ p hp _ hg hinj hcop hc hpr pool Q labels β Ψ m mark Z M r ell V eta tau Fmax Γ K theta Benergy
                      hZ hbin hM hF hQ hrcap hellcap hF0 hFcap heta heta1 htau htau1 hΨ hΓ hK hB hsf hn hβ
                      Y cutoff W source keys hleft hright
                    apply (henergy p hp hg hinj hcop hc hpr pool Q labels β Ψ m mark Z M r ell V eta tau Fmax Γ K theta Benergy
                          (by linarith) hbin hM hF hQ hΨ hΓ hK hB hsf hn hβ hleft hright).trans
                    calc
                      _≤_:=
                        mul_le_mul_of_nonneg_left (hcount p hp hcop hg pool Q labels β cutoff Ψ m mark om rowMajorant K Z r ell Fmax eta tau theta
                              hZ hrcap hellcap hF0 hFcap heta heta1 htau htau1 hQ hn (fun y hy=>(hs hy).2)) (by positivity)
                      _=_:=by rw [Real.rpow_add (by linarith)];ring
                refine ⟨w₁,w₂,lo,hi,hlo,hlh,hw₁,hw₂,hs₁,hs₂,?_⟩
                intro eps heps J
                obtain ⟨C,hC,henergy⟩:=he eps heps J
                refine ⟨C,hC,?_⟩
                intro ι σ _ _ p hp _ hg hinj hcop hc hpr pool Q labels β Ψ m slots lists weights Z M r ell V eta tau Fmax Γ K theta Benergy
                  hZ hbin hM hF hQ hrcap hellcap hF0 hFcap heta heta1 htau htau1 hΨ hΓ hK hB hsf hn hβ
                  mark Y cutoff W source keys hleft hright
                have hz:0<Z:=by linarith
                apply henergy p hp hg hinj hcop hc hpr pool Q labels β Ψ m mark Z M r ell V eta tau Fmax Γ K theta Benergy
                  hZ hbin hM hF hQ hrcap hellcap hF0 hFcap heta heta1 htau htau1 hΨ hΓ hK hB hsf hn hβ
                · intro k hk z
                  exact (mul_le_mul_of_nonneg_left (refined_child_priority p hp hg hinj hc pool Q k.1 k.2.1 k.2.2 true Ψ m slots lists weights w₁
                        ((physicalScales (Z^r) k.1 k.2.1) 7)
                        (profileHeight firstLeftSlope firstRightSlope firstKernelSlope z.1 z.2 7)
                        (firstCellRadius Z M r ell V eta tau k.1 k.2.2) (Real.rpow_pos_of_pos hz _)) (mul_nonneg (Real.rpow_nonneg hz.le _) (Real.exp_pos _).le)).trans (hleft k hk z)
                · intro k hk z
                  exact (mul_le_mul_of_nonneg_left (refined_child_priority p hp hg hinj hc pool Q k.1 k.2.1 k.2.2 false Ψ m slots lists weights w₂
                        ((physicalScales (Z^r) k.1 k.2.1) 8)
                        (profileHeight firstLeftSlope firstRightSlope firstKernelSlope z.1 z.2 8)
                        (firstCellRadius Z M r ell V eta tau k.1 k.2.2) (Real.rpow_pos_of_pos hz _)) (mul_nonneg (Real.rpow_nonneg hz.le _) (Real.exp_pos _).le)).trans (hright k hk z)
            refine ⟨w₁,w₂,lo,hi,hlo,hlh,hw₁,hw₂,hs₁,hs₂,?_⟩
            intro eps heps J
            obtain ⟨C,hC,hret⟩:=he eps heps J
            obtain ⟨Cz,Ct,hCz,hCt,hbranches⟩:=show ∃Czero Ctail:ℝ,0≤Czero ∧ 0≤Ctail ∧ ∀{ι σ:Type}[DecidableEq ι][DecidableEq σ] (p:ι→O)(hp:∀i,p i≠0)[∀i,(Ideal.span {p i}).IsMaximal] (hcop:Pairwise (Function.onFun IsCoprime (fun i=>Ideal.span {p i}))) (hg:∀i,ConcretePrimeRowBridge.goodLambda∉Ideal.span {p i}) (_hinj:Function.Injective (fun i=>Ideal.span {p i})) (_hc:∀i,ringChar (O⧸Ideal.span {p i})≠2) (pool:Finset ι)(Q:Finset (ι→₀ℕ))(labels:Finset (Ideal O)) (β:Ideal O→(ι→₀ℕ)→ℂ)(Ψ:O→*ℂ)(m:O) (slots:Finset σ)(lists:σ→Finset ι)(weights:σ→ι→ℂ) (Z M r ell V Γ theta:ℝ), 1<Z→2≤Z^eta→0≤M→M≤Lcap→0≤ell→0≤V→ -eta≤r → r+3*ell+V≤Lcap →0≤Γ→b≤Z^eta→ (∀u,‖Ψ u‖≤1)→(∀v∈Q,‖eisEmbedding (primeProduct p v.support v)‖^2≤Z^(ell+eta))→ (∀I∈labels,I≠0)→(∀I∈labels,(Ideal.absNorm I:ℝ)≤Z^(V+eta))→ (∀I∈labels,∀v∈Q,‖β I v‖≤Γ)→ (slots:Set σ).PairwiseDisjoint lists→(∀i∈slots,∀q∈lists i,‖weights i q‖≤1)→ let W:=fun y=>normTwistedSource om theta (y/Z^r); let mark:=fun (v:ι→₀ℕ) U=>primeMark slots lists weights (v.support∪U); Z^(-r-2*ell-V)*‖reopenedPhysicalSourceSum pool Q labels β (fun q C I=> canonicalCubeDualZero p hp hcop hg pool q C Ψ Ψ m m (ConcretePrimeRowBridge.idealGenerator I) (fun U=>mark q.rightExponent U*W (primeProductNorm p U)) (fun U=>mark q.leftExponent U*W (primeProductNorm p U)) rowMajorant (Z^M))‖≤ Czero*Γ^2*Z^(M-ell+3*eta+eps*(5*ell+2*r+7*eta)) ∧ ‖reopenedPhysicalSourceSum pool Q labels β (fun q C I=> canonicalCubeDualTail p hp hcop hg pool q C Ψ Ψ m m (ConcretePrimeRowBridge.idealGenerator I) (fun U=>mark q.rightExponent U*W (primeProductNorm p U)) (fun U=>mark q.leftExponent U*W (primeProductNorm p U)) rowMajorant (Z^M) (firstDyadicPhysicalCutoff p q C I Z M r ell V eta tau))‖≤Ctail*Γ^2*Z^(-(saving+eta)) by
                obtain ⟨Cz,hCz,hzero⟩:=original_first_zero_physical eps heps
                obtain ⟨s,Ct,hCt,htail⟩:=full_first_dyadic_marked_rapid_tail Lcap Lcap eta tau (saving+eta) hcap hcap heta htau
                let G:=SchwartzMap.seminorm ℝ 0 0 om
                let Cz':=Cz*G^2*‖OAI.EisensteinSchwartzPoisson.paperRadialFourier rowMajorant 0‖
                let Ct':=Ct*G^2* s.sup (schwartzSeminormFamily ℝ ℝ ℂ) rowMajorant
                refine ⟨Cz',Ct',by positivity,by positivity,?_⟩
                intro ι σ _ _ p hp _ hcop hg hinj hc pool Q labels β Ψ m slots lists weights Z M r ell V Γ theta
                  hZ hbin hM hcap hell hV hr hF hΓ hb hΨ hQ hn hlabels hβ hslots hw W mark
                have hz:0<Z:=zero_lt_one.trans hZ
                have hG:0≤G:=apply_nonneg _ _
                have hW:∀U,‖W (primeProductNorm p U)‖≤G:=by
                  intro U
                  simp only [W,normTwistedSource,norm_mul,OAI.FourierBridge.logPhase_norm,one_mul]
                  exact om.norm_le_seminorm ℝ _
                have hsupport:∀U,W (primeProductNorm p U)≠0→primeProductNorm p U≤Z^(r+eta):=by
                  intro U hU
                  have hnon:om (primeProductNorm p U/Z^r)≠0:=by
                    intro hh
                    exact hU (by simp [W,normTwistedSource,hh])
                  apply ((div_le_iff₀ (Real.rpow_pos_of_pos hz _)).mp ((fun y hy=>(hs hy).2) _ hnon)).trans
                  calc
                    b*Z^r≤Z^eta*Z^r:=mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg hz.le _)
                    _=Z^(r+eta):=by rw [←Real.rpow_add hz];ring
                have hcb:=reopenedCubeFamily_cube_norms p Q _ hQ
                constructor
                · simpa only [mark,Finset.union_comm,Cz',G,mul_assoc,mul_left_comm,mul_comm] using hzero p hp hcop hg hinj hc pool Q labels β Ψ m slots lists weights W rowMajorant
                      Z M r ell V eta Γ G hZ (by linarith) (by linarith) hΓ hG hΨ hQ hn hlabels hβ hslots hw hW hsupport
                · simpa only [mark,reopenedPhysicalSourceSum,Ct',pow_two,mul_assoc,mul_left_comm,mul_comm] using htail p hp hinj hcop hg hc pool (reopenedCubeFamily Q) labels (reopenedPairCoefficient β)
                      Ψ Ψ m m slots lists weights (fun q=>q.rightExponent.support) (fun q=>q.leftExponent.support)
                      (fun _ U=>W (primeProductNorm p U)) (fun _ U=>W (primeProductNorm p U)) rowMajorant Z M r ell V
                      (Γ^2) G G hZ hbin hM hcap hell hV hr hF (sq_nonneg _) hG hG hΨ hΨ
                      (reopenedCubeFamily_admissible Q) (fun q hq=>(hcb q hq).1) (fun q hq=>(hcb q hq).2)
                      hn hlabels (fun q hq C _ I hI=>reopenedPairCoefficient_bound Q labels β Γ hΓ hβ q hq C I hI)
                      hslots hw (fun _ _=>Finset.subset_union_right) (fun _ _=>Finset.subset_union_left)
                      (fun _ _=>hW) (fun _ _=>hW) (fun _ _=>hsupport) (fun _ _=>hsupport)
            refine ⟨C,Cz,Ct,hC,hCz,hCt,?_⟩
            intro ι σ _ _ p hp _ hg hinj hcop hc hpr pool Q labels β Ψ m slots lists weights Z M r ell V Γ theta Benergy
              hZ hbin hM hF hMcap hell hV hr hbZ hQpool hQ hrcap hellcap hΨ hΓ hB hsf hn hβ hlabels hslots hweights
              mark Y cutoff W source keys hleft hright
            have hz:0<Z:=by linarith
            have hZ1:1<Z:=by linarith
            have hK:0<Z^M:=Real.rpow_pos_of_pos hz _
            have hret':=hret p hp hg hinj hcop hc hpr pool Q labels β Ψ m slots lists weights Z M r ell V eta tau Lcap Γ
              _ theta Benergy hZ hbin hM hF hQ hrcap hellcap hcap le_rfl heta heta1 htau.le htau1 hΨ hΓ hK hB hsf hn hβ hleft hright
            obtain ⟨hz',ht'⟩:=hbranches p hp hcop hg hinj hc pool Q labels β Ψ m slots lists weights Z M r ell V Γ theta
              hZ1 hbin hM hMcap hell hV hr hF hΓ hbZ hΨ hQ hn hlabels hβ hslots hweights
            have hfactor:Z^(-r-2*ell-V)≤Z^eta:=Real.rpow_le_rpow_of_exponent_le hZ1.le (by linarith)
            have hall:=mul_le_mul_of_nonneg_left (original_global_physical_energy p hp hcop hg hinj hc hpr pool Q hQpool labels hn β Ψ m mark W
                  (Z^M) Y hK cutoff (fun _ _ _ _ _ _ _=>Real.rpow_nonneg hz.le _)
                  (fun x hx _ _=>first_dyadic_original_cap p hp pool Q Z M r ell V eta tau Lcap hZ1 hbin hM hF hQ x hx)
                  (fun _=>1) (by intro i;norm_num)) (Real.rpow_nonneg hz.le (-r-2*ell-V))
            simp only [mul_add] at hall
            apply hall.trans
            exact add_le_add (add_le_add hz' (by simpa only [mul_assoc] using hret')) (by
                apply (mul_le_mul hfactor ht' (norm_nonneg _) (Real.rpow_nonneg hz.le _)).trans
                apply le_of_eq
                rw [show Z^eta*(Ct*Γ^2*Z^(-(saving+eta)))= Ct*Γ^2 *(Z^eta*Z^(-(saving+eta))) by ring,
                  ←Real.rpow_add hz]
                congr 2
                ring)
        let bw:=max 1 (max hi b)
        have hbw:1≤bw:=le_max_left _ _
        have hbwb: b≤bw:=(le_max_right hi b).trans (le_max_right 1 _)
        have hbwh := (le_max_left hi b).trans (le_max_right 1 _)
        let window:=Real.log bw
        have hew := Real.exp_log (show 0<bw by linarith)
        have hsold:∀y,om y≠0→y≤b:=fun y hy=>(hs hy).2
        obtain ⟨w₁₁,w₁₂,af₁,bf₁,haf₁,hab₁,hw₁₁,hw₁₂,hs₁₁,hs₁₂,hleft⟩:=actual_live_first_height
          om b hsold om₁ lo hi hlo (subset_closure.trans hs₁) true
          Lcap tau saving window bw em ed hcap htau hbw hbwh hew.ge (hbwb.trans hew.ge) hem hed K
        obtain ⟨w₂₁,w₂₂,af₂,bf₂,haf₂,hab₂,hw₂₁,hw₂₂,hs₂₁,hs₂₂,hright⟩:=actual_live_first_height
          om b hsold om₂ lo hi hlo (subset_closure.trans hs₂) false
          Lcap tau saving window bw em ed hcap htau hbw hbwh hew.ge (hbwb.trans hew.ge) hem hed K
        refine ⟨w₁₁,w₁₂,w₂₁,w₂₂,af₁,bf₁,af₂,bf₂,window,bw,haf₁,hab₁,haf₂,hab₂,hw₁₁,hw₁₂,hw₂₁,hw₂₂,hs₁₁,hs₁₂,hs₂₁,hs₂₂,hbw,hbwb,hew.symm,?_⟩
        intro epsFirst epsSecond hepsF hepsS degree
        obtain ⟨Cf,Cz,Ct,hCf,hCz,hCt,hfull⟩:=hfull epsFirst hepsF _
        obtain ⟨Cl,hCl,hleft⟩:=hleft degree epsSecond hepsS
        obtain ⟨Cr,hCr,hright⟩:=hright degree epsSecond hepsS
        refine ⟨Cf*(Cl+Cr),Cz,Ct,mul_nonneg hCf (by positivity),hCz,hCt,?_⟩
        intro ι σ _ _ p hp _ hg hinj hcop hc hpr pool Q labels β Ψ m slots lists weights
          Z M r ell V Γ theta pi epschild A loss hZ hbin hM hF hMcap hell hV hr hbZ hQpool hQ hrcap hellcap
          hVcap hwin hpi hpieta hemcost hedcost hechild hsave hloss hcard hΨ hΓ hA hsf hn hβ hlabels hslots hweights
          mark Y cutoff W source keys hl hr'
        let Be:ℝ:=(Cl+Cr)*(1+A)*Z^(r+3*ell+V+loss)
        convert hfull p hp hg hinj hcop hc hpr pool Q labels β Ψ m slots lists weights Z M r ell V Γ theta Be
              hZ hbin hM hF hMcap hell hV hr hbZ hQpool hQ hrcap hellcap hΨ hΓ (by positivity) hsf hn hβ hlabels hslots hweights (by
                  intro k hk z
                  have he:=hleft p hp hcop hg hpr hinj hc pool Q labels β Ψ m slots lists weights rowMajorant
                    Z M r ell V eta pi epschild A theta (Z^M) loss hZ hbin hM hMcap hr hrcap hell hellcap hV hVcap
                    heta heta1 htau1 hwin hpi hpieta hemcost hedcost hQ hn hΨ hslots hcard hweights hA hechild hsave hloss k hk (hl k hk) z
                  rw [columnScale_physical Z r (by linarith)] at he
                  apply he.trans
                  have hwgt:0≤tripleHeight (firstDegree degree) z.1*coordinateHeight (firstDegree degree) z.2 := le_trans zero_le_one (first_weight_one_le _ z)
                  dsimp[Be]
                  gcongr
                  linarith) (by
                  intro k hk z
                  have he:=hright p hp hcop hg hpr hinj hc pool Q labels β Ψ m slots lists weights rowMajorant
                    Z M r ell V eta pi epschild A theta (Z^M) loss hZ hbin hM hMcap hr hrcap hell hellcap hV hVcap
                    heta heta1 htau1 hwin hpi hpieta hemcost hedcost hQ hn hΨ hslots hcard hweights hA hechild hsave hloss k hk (hr' k hk) z
                  rw [columnScale_physical Z r (by linarith)] at he
                  apply he.trans
                  have hwgt:0≤tripleHeight (firstDegree degree) z.1*coordinateHeight (firstDegree degree) z.2 := le_trans zero_le_one (first_weight_one_le _ z)
                  dsimp[Be]
                  gcongr
                  linarith) using 1
        ring
  refine ⟨w₁₁,w₁₂,w₂₁,w₂₂,af₁,bf₁,af₂,bf₂,window,bw,haf₁,hab₁,haf₂,hab₂,hw₁₁,hw₁₂,hw₂₁,hw₂₂,hs₁₁,hs₁₂,hs₂₁,hs₂₂,hbw,hbwb,hew,?_⟩
  intro epsFirst epsSecond hepsF hepsS degree
  obtain ⟨C,Cz,Ct,hC,hCz,hCt,he⟩:=he epsFirst epsSecond hepsF hepsS degree
  refine ⟨C+Cz+Ct,by positivity,?_⟩
  intro ι σ _ _ p hp _ hg hinj hcop hc hpr pool Q labels β Ψ m slots lists weights
    Z M r ell V Γ theta pi epschild A loss lossFinal hZ hbin hM hF hMcap hell hV hr hbZ hQpool hQ hrcap hellcap
    hVcap hwin hpi hpieta hemcost hedcost hechild hsave hloss hcard hparent hprincipal hretained htail
    hΨ hΓ hA hsf hn hβ hlabels hslots hweights mark Y cutoff W source keys hl hr'
  exact (he p hp hg hinj hcop hc hpr pool Q labels β Ψ m slots lists weights
        Z M r ell V Γ theta pi epschild A loss hZ hbin hM hF hMcap hell hV hr hbZ hQpool hQ hrcap hellcap
        hVcap hwin hpi hpieta hemcost hedcost hechild hsave hloss hcard hΨ hΓ hA hsf hn hβ hlabels hslots hweights hl hr').trans (by
            have hZ : 1≤Z := (by linarith)
            have hH : 1≤ (1+‖theta‖)^(2*InverseClippingProfiles.momentOrder (firstDegree degree)) := (one_le_pow₀ (by simp))
            have hT:=Real.rpow_le_rpow_of_exponent_le hZ htail
            have hlarge:1≤(1+A)* (1+‖theta‖)^(2*InverseClippingProfiles.momentOrder (firstDegree degree)) :=by nlinarith
            have hp:Cz*Γ^2*Z^(M-ell+3*eta+epsFirst*(5*ell+2*r+7*eta))≤Cz*Γ^2*((1+A)* (1+‖theta‖)^(2*InverseClippingProfiles.momentOrder (firstDegree degree)))*Z^(r+3*ell+V +lossFinal):=by
              apply (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hZ (show M-ell+3*eta+epsFirst*(5*ell+2*r+7*eta)≤ r+3*ell+V +lossFinal by linarith)) (by positivity)).trans
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              simpa using mul_le_mul_of_nonneg_left hlarge (by positivity)
            have ht:Ct*Γ^2*Z^(-saving)≤Ct*Γ^2*((1+A)* (1+‖theta‖)^(2*InverseClippingProfiles.momentOrder (firstDegree degree)))*Z^(r+3*ell+V +lossFinal):=by
              apply (mul_le_mul_of_nonneg_left hT (by positivity)).trans
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              simpa using mul_le_mul_of_nonneg_left hlarge (show 0≤Ct*Γ^2 by positivity)
            have hr:C*Γ^2*(1+A)*Z^(r+3*ell+V +loss)* (1+‖theta‖)^(2*InverseClippingProfiles.momentOrder (firstDegree degree)) *Z^((2*Lcap+15*eta+tau)*epsFirst+epsFirst)≤
                C*Γ^2*((1+A)* (1+‖theta‖)^(2*InverseClippingProfiles.momentOrder (firstDegree degree)))*Z^(r+3*ell+V +lossFinal):=by
              calc
                _=C*Γ^2*((1+A)* (1+‖theta‖)^(2*InverseClippingProfiles.momentOrder (firstDegree degree)))*Z^(r+3*ell+V +loss+((2*Lcap+15*eta+tau)*epsFirst+epsFirst)):=by simp only [Real.rpow_add (lt_of_lt_of_le zero_lt_one hZ)];ring
                _≤_:=mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hZ (show r+3*ell+V +loss+((2*Lcap+15*eta+tau)*epsFirst+epsFirst)≤ r+3*ell+V +lossFinal by linarith)) (by positivity)
            linarith)
