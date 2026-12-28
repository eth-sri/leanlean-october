module

public import OAI.NumberTheory.DirichletL.Descent.GlobalPriorityFilteredEnergy
public import OAI.NumberTheory.DirichletL.Descent.PriorityRetainedMovingRadiusWindowOrderUniform
public import OAI.NumberTheory.DirichletL.Descent.PriorityRetainedMovingRadiusWindowOrder
public import OAI.NumberTheory.DirichletL.Descent.GlobalRetainedGatesGeometry
public import OAI.NumberTheory.DirichletL.Descent.GlobalPrioritySource
public import OAI.NumberTheory.DirichletL.Inversion.WholePriorityRetainedSource

public section

namespace OAI

open scoped Classical SchwartzMap

namespace SevenEighths.InverseMoment

open ActualEisensteinCubic FirstPassCubeLabels SecondPassArithmetic InverseSecondSourceBlocks InverseSecondPrincipalCaller JointLogSeparation InverseInitialClippedColumns InverseWholePriorityRetainedSource RayFourExpansion

theorem global_priority_filtered_moving_radius_uniform_types
    (om:𝓢(ℝ,ℂ)) (lo hi) (hlo:0<lo)
    (hsupport:Function.support om⊆Set.Icc lo hi) (negative)
    (caps:Fin 4→ℝ) (hcaps:∀i,0≤caps i) (B₀:Fin 6→ℝ) (hB₀:∀i,0≤B₀ i) (K) (εmass) (hεmass:0<εmass) :
    ∃ (ω₁ ω₂ : 𝓢(ℝ,ℂ)) (loFresh hiFresh : ℝ),
      0<loFresh ∧ loFresh≤hiFresh ∧ HasCompactSupport (ω₁:ℝ→ℂ) ∧ HasCompactSupport (ω₂:ℝ→ℂ) ∧
      tsupport (ω₁:ℝ→ℂ)⊆Set.Icc loFresh hiFresh ∧ tsupport (ω₂:ℝ→ℂ)⊆Set.Icc loFresh hiFresh ∧
      ∀ J:ℕ, ∃ C Cbin : ℝ,0 ≤ C ∧ 0≤Cbin ∧ ∀ {ι σ : Type} [DecidableEq ι] [DecidableEq σ] (p : ι → Eis) (hp : ∀ i,p i ≠ 0)
    [∀ i,(Ideal.span {p i}).IsMaximal]
    (hcop : Pairwise (Function.onFun IsCoprime (fun i => Ideal.span {p i})))
    (hg : ∀ i,ConcretePrimeRowBridge.goodLambda ∉ Ideal.span {p i})
    (_hpr : ∀ i, ConcretePrimeRowBridge.goodLambda^2 ∣ p i-1)
    (_hinj : Function.Injective (fun i => Ideal.span {p i}))
    (_hc : ∀ i, ringChar (Eis ⧸ Ideal.span {p i}) ≠ 2)
    {Jo : ℕ} (extra:CubeCoordinates ι→Finset ι) (pool:Finset ι)
    (original:Finset (InverseFirstPriorityParents.Source ι Jo))
    (_hvalid:∀x∈original,InverseFirstPriorityParents.SourceValid p x)
    (_hextra:∀x∈original,extra x.cube⊆x.cube.support)
    (w:InverseFirstPriorityParents.Source ι Jo→ℂ) (_hw:∀x∈original,‖w x‖≤1)
    (Ψ:Eis→*ℂ) (m:Eis) (ray:RayCharacter×RayCharacter) (core:FirstCoreIndex)
    (slots assigned:Finset σ) (lists:σ→Finset ι) (a:σ→ι→ℂ)
    (cutoff:SecondParentSource ι (Jo+(assigned.card+assigned.card))→Finset ι→Finset ι→ℝ)
,
    let originalSource:=unifiedSource p pool
      (InverseMomentWholePriorityParents.wholeAssignedParents p (fun x=>extra x.cube) original negative assigned lists) cutoff
    let Ψ₀:=firstCoreTwist negative (if negative then ray.1 else ray.2) Ψ core
    ∀(z:SecondRayIndex)
        (Y:ℝ) (R:BlockIndex→ℝ) (L Z X εchild : ℝ) (Vlabel:BlockIndex→ℝ)
        (ell Ractive j tcount eta : ℝ) (M r V delta Acol Bfirst tau pi b : ℝ) (ρ : Fin 6 → ℝ) (t : ℝ)
        (labels : BlockIndex→Finset (Ideal Eis)) (A : ℝ),
    let source:=InverseMomentGlobalRetainedGates.geometrySource p originalSource b X;
      hi≤b →
      (∀i∈assigned,∀k∈lists i,‖a i k‖≤1) →
      (∀ i,|ρ i| ≤ B₀ i) → 0 ≤ L →
      1 < Z → 0 < X → 0 < Y → 0≤eta → 2≤Z^eta →
      (∀ x ∈ source,x.second.frequency ∈ nonzeroChildFrequencyBall (actualSecondMultiplier p x) (R (index p x))) →
      (∀ x∈source,‖ConcreteTraceCRT.eisEmbedding (primeProduct p x.cube.support x.cube.leftExponent)‖^2 ≤ Z^(ell+eta)) →
      (∀ x∈source,‖ConcreteTraceCRT.eisEmbedding (primeProduct p x.cube.support x.cube.rightExponent)‖^2 ≤ Z^(ell+eta)) →
      (∀ x∈source,primeProductNorm p (cubeActiveSupport x.cube.support
        (fun i => x.cube.leftExponent i+x.cube.rightExponent i) x.cube.leftBit x.cube.rightBit) ≤ Z^(Ractive+eta)) →
      (∀ x∈source,Z^(j-eta) ≤ ‖ConcreteTraceCRT.eisEmbedding (jLabel p x.cube.support
        (fun i => x.cube.leftExponent i+x.cube.rightExponent i) x.cube.leftBit x.cube.rightBit)‖^2) →
      (∀ x∈source,(Ideal.absNorm x.quotient : ℝ) ≤ Z^(tcount+eta)) →
      (∀ a,‖Ψ a‖ ≤ 1) →
      (∀ i∈ slots\assigned,∀ q∈lists i,‖a i q‖ ≤ 1) →
      (∀ i∈ slots\assigned,∀ q∈lists i,‖a i q‖ ≤ 1) →
      (∀ d∈keys p source,∀ x∈cell p source d,(actualSecondChild p 1 1 x).2.1 ∈ labels d) →
      Jo+(assigned.card+assigned.card) ≤ 2*K → (slots\assigned).card ≤ K → (slots\assigned).card ≤ K → 0 ≤ A →
      Y=Z^(firstPhysicalHeight M r ell V delta Bfirst j+12*eta+tau) →
      X=Z^(r-Acol-Bfirst-tcount) → L=eta*Real.log Z →
      (∀d,Vlabel d=secondFormalLabel Bfirst (secondCellExponent Z d 1) (secondCellExponent Z d 2) j+4*eta) →
      2≤Z → 1≤b → b≤Z^(6*eta) →
      (∀x∈source,∀i,outerNorms p x i≤Z^ caps i) →
      (∀x∈source,primeProductNorm p x.second.sourceCommon*primeProductNorm p x.second.overlap≤b*X) →
      (∀d∈keys p source,εmass*(secondCount ell Ractive j tcount (secondCellExponent Z d 0)
        (secondCellExponent Z d 1)+11*eta/2)≤pi) →
      (∀ d∈keys p source,∀ t : Frequency × (Fin 6 → ℝ),∀ J₁∈(slots\assigned).powerset,∀ γ∈actualSecondTriples p 1 1 (cell p source d),
        normalizedColumnEnergy p hp hcop hg pool (secondRayMinus Ψ₀ z)
          (actualSecondInheritedRadicalPuncture m γ) ((slots\assigned)\J₁) lists a
          ((labels d).filter Squarefree) (nonzeroChildFrequencyBall 1 (R d)) (secondLabelWeight K)
          (clippedTest ω₁ (Z^(max 0 (secondCellColumnExponent Z X d)- secondCellColumnExponent Z X d)) (-(profileHeight secondLeftSlope secondRightSlope secondKernelSlope t.1 t.2) 4))
          (Z^ max 0 (secondCellColumnExponent Z X d)) Z (max 0 (secondCellColumnExponent Z X d)+ Vlabel d) ≤
          A*Z^(max 0 (secondCellColumnExponent Z X d)+ Vlabel d +εchild)*(tripleHeight J t.1*coordinateHeight J t.2)) →
      (∀ d∈keys p source,∀ t : Frequency × (Fin 6 → ℝ),∀ J₂∈(slots\assigned).powerset,∀ γ∈actualSecondTriples p 1 1 (cell p source d),
        normalizedColumnEnergy p hp hcop hg pool (secondRayPlus Ψ₀ z)
          (actualSecondInheritedRadicalPuncture m γ) ((slots\assigned)\J₂) lists a
          ((labels d).filter Squarefree) (nonzeroChildFrequencyBall 1 (R d)) (secondLabelWeight K)
          (clippedTest ω₂ (Z^(max 0 (secondCellColumnExponent Z X d)- secondCellColumnExponent Z X d)) ((profileHeight secondLeftSlope secondRightSlope secondKernelSlope t.1 t.2) 5))
          (Z^ max 0 (secondCellColumnExponent Z X d)) Z (max 0 (secondCellColumnExponent Z X d)+ Vlabel d) ≤
          A*Z^(max 0 (secondCellColumnExponent Z X d)+ Vlabel d +εchild)*(tripleHeight J t.1*coordinateHeight J t.2)) →
      Z^ firstKappa M r ell V delta Acol Bfirst Ractive *Real.exp ((9/2:ℝ)*(eta*Real.log Z)) *
      ‖(Y:ℂ)*secondRayCoefficient z *
        ∑x∈originalSource,globalPriorityWeight p hg negative Ψ m ray core w assigned a x *
          wholeRow p hp hcop hg extra pool negative Ψ₀ m slots assigned lists a
            (principalWindow om lo hi hlo hsupport negative t) X Y z x‖ ≤
      C*A*‖secondRayCoefficient z‖*(1+‖t‖)^(2*InverseClippingProfiles.momentOrder J)*
        (1+Cbin*Real.log Z)^4*Z^(r+3*ell+V+48*eta+tau+pi+εchild) := by
  obtain ⟨ω₁,ω₂,af,bf,haf,hab,hc₁,hc₂,hs₁,hs₂,hordered⟩:=
    show ∃ (ω₁ ω₂ : 𝓢(ℝ,ℂ)) (loFresh hiFresh : ℝ), 0<loFresh ∧ loFresh≤hiFresh ∧ HasCompactSupport (ω₁:ℝ→ℂ) ∧ HasCompactSupport (ω₂:ℝ→ℂ) ∧ tsupport (ω₁:ℝ→ℂ)⊆Set.Icc loFresh hiFresh ∧ tsupport (ω₂:ℝ→ℂ)⊆Set.Icc loFresh hiFresh ∧ ∀ J:ℕ, ∃ C Cbin : ℝ,0 ≤ C ∧ 0≤Cbin ∧ ∀ {ι σ : Type} [DecidableEq ι] [DecidableEq σ] (p : ι → Eis) (hp : ∀ i,p i ≠ 0) [∀ i,(Ideal.span {p i}).IsMaximal] (hcop : Pairwise (Function.onFun IsCoprime (fun i => Ideal.span {p i}))) (hg : ∀ i,ConcretePrimeRowBridge.goodLambda ∉ Ideal.span {p i}) (_hpr : ∀ i, ConcretePrimeRowBridge.goodLambda^2 ∣ p i-1) (_hinj : Function.Injective (fun i => Ideal.span {p i})) (_hc : ∀ i, ringChar (Eis ⧸ Ideal.span {p i}) ≠ 2) {Jo : ℕ} (source : Finset (MarkedSecondSource ι Jo 0)) (_hs : ActualSecondSourceConditions p source), ∀ (pool : Finset ι) (Ψ : Eis →* ℂ) (m : Eis) (z : SecondRayIndex) (slots₁ slots₂ : Finset σ) (lists₁ lists₂ : σ → Finset ι) (a₁ a₂ : σ → ι → ℂ) (deleted₁ deleted₂ : MarkedSecondSource ι Jo 0→Finset ι) (Y:ℝ) (R:BlockIndex→ℝ) (L Z X εchild : ℝ) (Vlabel:BlockIndex→ℝ) (ell Ractive j tcount eta : ℝ) (M r V delta Acol Bfirst tau pi b : ℝ) (ρ : Fin 6 → ℝ) (t : ℝ) (w : MarkedSecondSource ι Jo 0 → ℂ) (labels : BlockIndex→Finset (Ideal Eis)) (A : ℝ), (∀ x∈source,∀ i∈deleted₁ x,i∈x.cube.support∪x.firstCommon ∨ (Ideal.span {p i}:Ideal Eis)∣x.quotient) → (∀ x∈source,∀ i∈deleted₂ x,i∈x.cube.support∪x.firstCommon ∨ (Ideal.span {p i}:Ideal Eis)∣x.quotient) → (∀ i,|ρ i| ≤ B₀ i) → 0 ≤ L → 1 < Z → 0 < X → 0 < Y → 0≤eta → 2≤Z^eta → (∀ x ∈ source,x.second.frequency ∈ nonzeroChildFrequencyBall (actualSecondMultiplier p x) (R (index p x))) → (∀ x∈source,‖ConcreteTraceCRT.eisEmbedding (primeProduct p x.cube.support x.cube.leftExponent)‖^2 ≤ Z^(ell+eta)) → (∀ x∈source,‖ConcreteTraceCRT.eisEmbedding (primeProduct p x.cube.support x.cube.rightExponent)‖^2 ≤ Z^(ell+eta)) → (∀ x∈source,primeProductNorm p (cubeActiveSupport x.cube.support (fun i => x.cube.leftExponent i+x.cube.rightExponent i) x.cube.leftBit x.cube.rightBit) ≤ Z^(Ractive+eta)) → (∀ x∈source,Z^(j-eta) ≤ ‖ConcreteTraceCRT.eisEmbedding (jLabel p x.cube.support (fun i => x.cube.leftExponent i+x.cube.rightExponent i) x.cube.leftBit x.cube.rightBit)‖^2) → (∀ x∈source,(Ideal.absNorm x.quotient : ℝ) ≤ Z^(tcount+eta)) → (∀ a,‖Ψ a‖ ≤ 1) → (∀ x∈source,‖w x‖ ≤ 1) → (∀ i∈slots₁,∀ q∈lists₁ i,‖a₁ i q‖ ≤ 1) → (∀ i∈slots₂,∀ q∈lists₂ i,‖a₂ i q‖ ≤ 1) → (∀ d∈keys p source,∀ x∈cell p source d,(actualSecondChild p 1 1 x).2.1 ∈ labels d) → Jo ≤ 2*K → slots₁.card ≤ K → slots₂.card ≤ K → 0 ≤ A → Y=Z^(firstPhysicalHeight M r ell V delta Bfirst j+12*eta+tau) → X=Z^(r-Acol-Bfirst-tcount) → L=eta*Real.log Z → (∀d,Vlabel d=secondFormalLabel Bfirst (secondCellExponent Z d 1) (secondCellExponent Z d 2) j+4*eta) → 2≤Z → 1≤b → b≤Z^(6*eta) → (∀x∈source,∀i,outerNorms p x i≤Z^(caps i)) → (∀x∈source,primeProductNorm p x.second.sourceCommon*primeProductNorm p x.second.overlap≤b*X) → (∀d∈keys p source,εmass*(secondCount ell Ractive j tcount (secondCellExponent Z d 0) (secondCellExponent Z d 1)+11*eta/2)≤pi) → (∀ d∈keys p source,∀ t : Frequency × (Fin 6 → ℝ),∀ J₁∈slots₁.powerset,∀ γ∈actualSecondTriples p 1 1 (cell p source d), normalizedColumnEnergy p hp hcop hg pool (secondRayMinus Ψ z) (actualSecondInheritedRadicalPuncture m γ) (slots₁\J₁) lists₁ a₁ ((labels d).filter Squarefree) (nonzeroChildFrequencyBall 1 (R d)) (secondLabelWeight K) (clippedTest ω₁ (Z^(max 0 (secondCellColumnExponent Z X d)-(secondCellColumnExponent Z X d))) (-(profileHeight secondLeftSlope secondRightSlope secondKernelSlope t.1 t.2) 4)) (Z^(max 0 (secondCellColumnExponent Z X d))) Z (max 0 (secondCellColumnExponent Z X d)+(Vlabel d)) ≤ A*Z^(max 0 (secondCellColumnExponent Z X d)+(Vlabel d)+εchild)*(tripleHeight J t.1*coordinateHeight J t.2)) → (∀ d∈keys p source,∀ t : Frequency × (Fin 6 → ℝ),∀ J₂∈slots₂.powerset,∀ γ∈actualSecondTriples p 1 1 (cell p source d), normalizedColumnEnergy p hp hcop hg pool (secondRayPlus Ψ z) (actualSecondInheritedRadicalPuncture m γ) (slots₂\J₂) lists₂ a₂ ((labels d).filter Squarefree) (nonzeroChildFrequencyBall 1 (R d)) (secondLabelWeight K) (clippedTest ω₂ (Z^(max 0 (secondCellColumnExponent Z X d)-(secondCellColumnExponent Z X d))) ((profileHeight secondLeftSlope secondRightSlope secondKernelSlope t.1 t.2) 5)) (Z^(max 0 (secondCellColumnExponent Z X d))) Z (max 0 (secondCellColumnExponent Z X d)+(Vlabel d)) ≤ A*Z^(max 0 (secondCellColumnExponent Z X d)+(Vlabel d)+εchild)*(tripleHeight J t.1*coordinateHeight J t.2)) → (Z^(firstKappa M r ell V delta Acol Bfirst Ractive)*Real.exp ((9/2:ℝ)*(eta*Real.log Z)))* ‖(Y : ℂ)*secondRayCoefficient z * (∑ x ∈ source,(w x*actualSecondSignedWeight p hp hcop hg Ψ (m*ConcretePrimeRowBridge.idealGenerator x.quotient) z x) * actualSecondProfileRow p hp hcop hg pool (secondInheritedProfile p x Ψ m z) slots₁ slots₂ (fun i=>lists₁ i\deleted₁ x) (fun i=>lists₂ i\deleted₂ x) a₁ a₂ (principalWindow om lo hi hlo hsupport negative t) (principalWindow om lo hi hlo hsupport negative t) rowMajorant Y X)‖ ≤ C*A*‖secondRayCoefficient z‖*(1+‖t‖)^(2*InverseClippingProfiles.momentOrder J)* (1+Cbin*Real.log Z)^4*Z^(r+3*ell+V+48*eta+tau+pi+εchild) by
        obtain ⟨ω₁,ω₂,af,bf,haf,hab,hc₁,hc₂,hs₁,hs₂,hordered⟩:=
          show ∃ (ω₁ ω₂ : 𝓢(ℝ,ℂ)) (loFresh hiFresh : ℝ), 0<loFresh ∧ loFresh≤hiFresh ∧ HasCompactSupport (ω₁:ℝ→ℂ) ∧ HasCompactSupport (ω₂:ℝ→ℂ) ∧ tsupport (ω₁:ℝ→ℂ)⊆Set.Icc loFresh hiFresh ∧ tsupport (ω₂:ℝ→ℂ)⊆Set.Icc loFresh hiFresh ∧ ∀ J:ℕ, ∃ C : ℝ,0 ≤ C ∧ ∀ {ι σ : Type} [DecidableEq ι] [DecidableEq σ] (p : ι → Eis) (hp : ∀ i,p i ≠ 0) [∀ i,(Ideal.span {p i}).IsMaximal] (hcop : Pairwise (Function.onFun IsCoprime (fun i => Ideal.span {p i}))) (hg : ∀ i,ConcretePrimeRowBridge.goodLambda ∉ Ideal.span {p i}) (_hpr : ∀ i, ConcretePrimeRowBridge.goodLambda^2 ∣ p i-1) (_hinj : Function.Injective (fun i => Ideal.span {p i})) (_hc : ∀ i, ringChar (Eis ⧸ Ideal.span {p i}) ≠ 2) {Jo : ℕ} (source : Finset (MarkedSecondSource ι Jo 0)) (_hs : ActualSecondSourceConditions p source), ∀ (pool : Finset ι) (Ψ : Eis →* ℂ) (m : Eis) (z : SecondRayIndex) (slots₁ slots₂ : Finset σ) (lists₁ lists₂ : σ → Finset ι) (a₁ a₂ : σ → ι → ℂ) (deleted₁ deleted₂ : MarkedSecondSource ι Jo 0→Finset ι) (Y:ℝ) (R:BlockIndex→ℝ) (L Z X εchild : ℝ) (Vlabel:BlockIndex→ℝ) (ell Ractive j tcount eta : ℝ) (ρ : Fin 6 → ℝ) (t : ℝ) (w : MarkedSecondSource ι Jo 0 → ℂ) (labels : BlockIndex→Finset (Ideal Eis)) (A : ℝ), (∀ x∈source,∀ i∈deleted₁ x,i∈x.cube.support∪x.firstCommon ∨ (Ideal.span {p i}:Ideal Eis)∣x.quotient) → (∀ x∈source,∀ i∈deleted₂ x,i∈x.cube.support∪x.firstCommon ∨ (Ideal.span {p i}:Ideal Eis)∣x.quotient) → (∀ i,|ρ i| ≤ B₀ i) → 0 ≤ L → 1 < Z → 0 < X → 0 < Y → 0≤eta → 2≤Z^eta → (∀ x ∈ source,x.second.frequency ∈ nonzeroChildFrequencyBall (actualSecondMultiplier p x) (R (index p x))) → (∀ x∈source,‖ConcreteTraceCRT.eisEmbedding (primeProduct p x.cube.support x.cube.leftExponent)‖^2 ≤ Z^(ell+eta)) → (∀ x∈source,‖ConcreteTraceCRT.eisEmbedding (primeProduct p x.cube.support x.cube.rightExponent)‖^2 ≤ Z^(ell+eta)) → (∀ x∈source,primeProductNorm p (cubeActiveSupport x.cube.support (fun i => x.cube.leftExponent i+x.cube.rightExponent i) x.cube.leftBit x.cube.rightBit) ≤ Z^(Ractive+eta)) → (∀ x∈source,Z^(j-eta) ≤ ‖ConcreteTraceCRT.eisEmbedding (jLabel p x.cube.support (fun i => x.cube.leftExponent i+x.cube.rightExponent i) x.cube.leftBit x.cube.rightBit)‖^2) → (∀ x∈source,(Ideal.absNorm x.quotient : ℝ) ≤ Z^(tcount+eta)) → (∀ a,‖Ψ a‖ ≤ 1) → (∀ x∈source,‖w x‖ ≤ 1) → (∀ i∈slots₁,∀ q∈lists₁ i,‖a₁ i q‖ ≤ 1) → (∀ i∈slots₂,∀ q∈lists₂ i,‖a₂ i q‖ ≤ 1) → (∀ d∈keys p source,∀ x∈cell p source d,(actualSecondChild p 1 1 x).2.1 ∈ labels d) → Jo ≤ 2*K → slots₁.card ≤ K → slots₂.card ≤ K → 0 ≤ A → (∀ d∈keys p source,∀ t : Frequency × (Fin 6 → ℝ),∀ J₁∈slots₁.powerset,∀ γ∈actualSecondTriples p 1 1 (cell p source d), normalizedColumnEnergy p hp hcop hg pool (secondRayMinus Ψ z) (actualSecondInheritedRadicalPuncture m γ) (slots₁\J₁) lists₁ a₁ ((labels d).filter Squarefree) (nonzeroChildFrequencyBall 1 (R d)) (secondLabelWeight K) (clippedTest ω₁ (Z^(max 0 (secondCellColumnExponent Z X d)-(secondCellColumnExponent Z X d))) (-(profileHeight secondLeftSlope secondRightSlope secondKernelSlope t.1 t.2) 4)) (Z^(max 0 (secondCellColumnExponent Z X d))) Z (max 0 (secondCellColumnExponent Z X d)+(Vlabel d)) ≤ A*Z^(max 0 (secondCellColumnExponent Z X d)+(Vlabel d)+εchild)*(tripleHeight J t.1*coordinateHeight J t.2)) → (∀ d∈keys p source,∀ t : Frequency × (Fin 6 → ℝ),∀ J₂∈slots₂.powerset,∀ γ∈actualSecondTriples p 1 1 (cell p source d), normalizedColumnEnergy p hp hcop hg pool (secondRayPlus Ψ z) (actualSecondInheritedRadicalPuncture m γ) (slots₂\J₂) lists₂ a₂ ((labels d).filter Squarefree) (nonzeroChildFrequencyBall 1 (R d)) (secondLabelWeight K) (clippedTest ω₂ (Z^(max 0 (secondCellColumnExponent Z X d)-(secondCellColumnExponent Z X d))) ((profileHeight secondLeftSlope secondRightSlope secondKernelSlope t.1 t.2) 5)) (Z^(max 0 (secondCellColumnExponent Z X d))) Z (max 0 (secondCellColumnExponent Z X d)+(Vlabel d)) ≤ A*Z^(max 0 (secondCellColumnExponent Z X d)+(Vlabel d)+εchild)*(tripleHeight J t.1*coordinateHeight J t.2)) → ‖(Y : ℂ)*secondRayCoefficient z * (∑ x ∈ source,(w x*actualSecondSignedWeight p hp hcop hg Ψ (m*ConcretePrimeRowBridge.idealGenerator x.quotient) z x) * actualSecondProfileRow p hp hcop hg pool (secondInheritedProfile p x Ψ m z) slots₁ slots₂ (fun i=>lists₁ i\deleted₁ x) (fun i=>lists₂ i\deleted₂ x) a₁ a₂ (principalWindow om lo hi hlo hsupport negative t) (principalWindow om lo hi hlo hsupport negative t) rowMajorant Y X)‖ ≤ ∑d∈keys p source,(Real.exp (6*L)*‖(Y : ℂ)*secondRayCoefficient z*(((scales d 1)*(scales d 2)*(Z^(secondCellColumnExponent Z X d)) : ℝ):ℂ)⁻¹‖)* ((36*(2:ℝ)^slots₁.card*(2:ℝ)^slots₂.card*(A*Z^(2*(max 0 (secondCellColumnExponent Z X d)+(Vlabel d))+εchild))* Z^((ell+Ractive/2-j+tcount+(secondCellExponent Z d 0)-(secondCellExponent Z d 1)+11*eta/2)*(1+εmass)))* (C*((1+‖(-priorityHeight negative t)‖)^InverseClippingProfiles.momentOrder J * (1+‖(priorityHeight negative t)‖)^InverseClippingProfiles.momentOrder J) / (1+Y*(scales d 3)/((scales d 1)*(scales d 2)^2*(Z^(secondCellColumnExponent Z X d))^2))^0)) by
              obtain ⟨ω₁,ω₂,af,bf,haf,hab,hc₁,hc₂,hs₁,hs₂,hordered⟩:=
                show ∃ (ω₁ ω₂ : 𝓢(ℝ,ℂ)) (loFresh hiFresh : ℝ), 0<loFresh ∧ loFresh≤hiFresh ∧ HasCompactSupport (ω₁:ℝ→ℂ) ∧ HasCompactSupport (ω₂:ℝ→ℂ) ∧ tsupport (ω₁:ℝ→ℂ)⊆Set.Icc loFresh hiFresh ∧ tsupport (ω₂:ℝ→ℂ)⊆Set.Icc loFresh hiFresh ∧ ∀ J:ℕ, ∃ C : ℝ,0 ≤ C ∧ ∀ {ι σ : Type} [DecidableEq ι] [DecidableEq σ] (p : ι → Eis) (hp : ∀ i,p i ≠ 0) [∀ i,(Ideal.span {p i}).IsMaximal] (hcop : Pairwise (Function.onFun IsCoprime (fun i => Ideal.span {p i}))) (hg : ∀ i,ConcretePrimeRowBridge.goodLambda ∉ Ideal.span {p i}) (_hpr : ∀ i, ConcretePrimeRowBridge.goodLambda^2 ∣ p i-1) (_hinj : Function.Injective (fun i => Ideal.span {p i})) (_hc : ∀ i, ringChar (Eis ⧸ Ideal.span {p i}) ≠ 2) {Jo : ℕ} (source : Finset (MarkedSecondSource ι Jo 0)) (_hs : ActualSecondSourceConditions p source) (d:InverseSecondSourceBlocks.BlockIndex) (_hcell:∀x∈source,InverseSecondSourceBlocks.index p x=d), ∀ (pool : Finset ι) (Ψ : Eis →* ℂ) (m : Eis) (z : SecondRayIndex) (slots₁ slots₂ : Finset σ) (lists₁ lists₂ : σ → Finset ι) (a₁ a₂ : σ → ι → ℂ) (deleted₁ deleted₂ : MarkedSecondSource ι Jo 0→Finset ι) (Y R L Z X Vlabel εchild : ℝ) (ell Ractive j tcount gcount theta eta : ℝ) (ρ : Fin 6 → ℝ) (t : ℝ) (w : MarkedSecondSource ι Jo 0 → ℂ) (labels : Finset (Ideal Eis)) (A : ℝ), (∀ x∈source,∀ i∈deleted₁ x,i∈x.cube.support∪x.firstCommon ∨ (Ideal.span {p i}:Ideal Eis)∣x.quotient) → (∀ x∈source,∀ i∈deleted₂ x,i∈x.cube.support∪x.firstCommon ∨ (Ideal.span {p i}:Ideal Eis)∣x.quotient) → (∀ i,|ρ i| ≤ B₀ i) → 0 ≤ L → 1 < Z → 0 < X → 0 < Y → (∀ x ∈ source,x.second.frequency ∈ nonzeroChildFrequencyBall (actualSecondMultiplier p x) R) → (∀ x∈source,‖ConcreteTraceCRT.eisEmbedding (primeProduct p x.cube.support x.cube.leftExponent)‖^2 ≤ Z^(ell+eta)) → (∀ x∈source,‖ConcreteTraceCRT.eisEmbedding (primeProduct p x.cube.support x.cube.rightExponent)‖^2 ≤ Z^(ell+eta)) → (∀ x∈source,primeProductNorm p (cubeActiveSupport x.cube.support (fun i => x.cube.leftExponent i+x.cube.rightExponent i) x.cube.leftBit x.cube.rightBit) ≤ Z^(Ractive+eta)) → (∀ x∈source,Z^(j-eta) ≤ ‖ConcreteTraceCRT.eisEmbedding (jLabel p x.cube.support (fun i => x.cube.leftExponent i+x.cube.rightExponent i) x.cube.leftBit x.cube.rightBit)‖^2) → (∀ x∈source,(Ideal.absNorm x.quotient : ℝ) ≤ Z^(tcount+eta)) → (∀ x∈source,primeProductNorm p x.second.sourceCommon ≤ Z^(gcount+eta)) → (∀ x∈source,Z^(theta-eta) ≤ primeProductNorm p x.second.divisor) → (∀ a,‖Ψ a‖ ≤ 1) → (∀ x∈source,‖w x‖ ≤ 1) → (∀ i∈slots₁,∀ q∈lists₁ i,‖a₁ i q‖ ≤ 1) → (∀ i∈slots₂,∀ q∈lists₂ i,‖a₂ i q‖ ≤ 1) → (∀ x∈source,(actualSecondChild p 1 1 x).2.1 ∈ labels) → Jo ≤ 2*K → slots₁.card ≤ K → slots₂.card ≤ K → 0 ≤ A → (∀ t : Frequency × (Fin 6 → ℝ),∀ J₁∈slots₁.powerset,∀ γ∈actualSecondTriples p 1 1 source, normalizedColumnEnergy p hp hcop hg pool (secondRayMinus Ψ z) (actualSecondInheritedRadicalPuncture m γ) (slots₁\J₁) lists₁ a₁ (labels.filter Squarefree) (nonzeroChildFrequencyBall 1 R) (secondLabelWeight K) (clippedTest ω₁ (Z^(max 0 (secondCellColumnExponent Z X d)-(secondCellColumnExponent Z X d))) (-(profileHeight secondLeftSlope secondRightSlope secondKernelSlope t.1 t.2) 4)) (Z^(max 0 (secondCellColumnExponent Z X d))) Z (max 0 (secondCellColumnExponent Z X d)+Vlabel) ≤ A*Z^(max 0 (secondCellColumnExponent Z X d)+Vlabel+εchild)*(tripleHeight J t.1*coordinateHeight J t.2)) → (∀ t : Frequency × (Fin 6 → ℝ),∀ J₂∈slots₂.powerset,∀ γ∈actualSecondTriples p 1 1 source, normalizedColumnEnergy p hp hcop hg pool (secondRayPlus Ψ z) (actualSecondInheritedRadicalPuncture m γ) (slots₂\J₂) lists₂ a₂ (labels.filter Squarefree) (nonzeroChildFrequencyBall 1 R) (secondLabelWeight K) (clippedTest ω₂ (Z^(max 0 (secondCellColumnExponent Z X d)-(secondCellColumnExponent Z X d))) ((profileHeight secondLeftSlope secondRightSlope secondKernelSlope t.1 t.2) 5)) (Z^(max 0 (secondCellColumnExponent Z X d))) Z (max 0 (secondCellColumnExponent Z X d)+Vlabel) ≤ A*Z^(max 0 (secondCellColumnExponent Z X d)+Vlabel+εchild)*(tripleHeight J t.1*coordinateHeight J t.2)) → ‖(Y : ℂ)*secondRayCoefficient z * (∑ x ∈ source,(w x*actualSecondSignedWeight p hp hcop hg Ψ (m*ConcretePrimeRowBridge.idealGenerator x.quotient) z x) * actualSecondProfileRow p hp hcop hg pool (secondInheritedProfile p x Ψ m z) slots₁ slots₂ (fun i=>lists₁ i\deleted₁ x) (fun i=>lists₂ i\deleted₂ x) a₁ a₂ (principalWindow om lo hi hlo hsupport negative t) (principalWindow om lo hi hlo hsupport negative t) rowMajorant Y X)‖ ≤ (Real.exp (6*L)*‖(Y : ℂ)*secondRayCoefficient z*(((scales d 1)*(scales d 2)*(Z^(secondCellColumnExponent Z X d)) : ℝ):ℂ)⁻¹‖)* ((36*(2:ℝ)^slots₁.card*(2:ℝ)^slots₂.card*(A*Z^(2*(max 0 (secondCellColumnExponent Z X d)+Vlabel)+εchild))* Z^((ell+Ractive/2-j+tcount+gcount-theta+11*eta/2)*(1+εmass)))* (C*((1+‖(-priorityHeight negative t)‖)^InverseClippingProfiles.momentOrder J * (1+‖(priorityHeight negative t)‖)^InverseClippingProfiles.momentOrder J) / (1+Y*(scales d 3)/((scales d 1)*(scales d 2)^2*(Z^(secondCellColumnExponent Z X d))^2))^0)) by
                    let g:=priorityLogWindow om lo hi hlo hsupport negative
                    let mg:=|Real.log lo|+|Real.log hi|
                    have hm:0≤mg:=by positivity
                    have hg := priorityLogWindow_support om lo hi hlo hsupport negative
                    obtain ⟨ω₁,ω₂,af,bf,haf,hab,hc₁,hc₂,hs₁,hs₂,hordered⟩:=
                      actual_second_fixed_block_recursive_window_order_uniform_types  (OAI.SecondPassIntegration.conjugateProfile g) g rowMajorant mg mg 1
                        (fun _=>1) (fun _=>2) B₀ hm hm (le_refl 1) (fun _=>zero_lt_one)
                        (fun _=>by norm_num) hB₀ (by
                            intro x hx
                            apply hg
                            simpa  using hx) hg 0 K εmass hεmass
                    refine ⟨ω₁,ω₂,af,bf,haf,hab,hc₁,hc₂,hs₁,hs₂,?_⟩
                    intro J
                    obtain ⟨C,hC,henergy⟩:=hordered J
                    refine ⟨C,hC,?_⟩
                    intro ι σ _ _ p hp _ hcop hg₀ hpr hinj hc Jo source hs d hcell pool Ψ m z slots₁ slots₂ lists₁ lists₂ a₁ a₂
                      deleted₁ deleted₂ Y R L Z X Vlabel εchild ell Ractive j tcount gcount theta eta ρ t w labels A
                      hd₁ hd₂ hρ hL hZ hX hY hrows hcube₁ hcube₂ hactive hj hquot hcommon hdiv
                      hΨ hw ha₁ ha₂ hlabels ho hslots₁ hslots₂ hA hleft hright
                    have hblock:=show ∀x∈source,∀i,InverseSecondChildWindows.actualOuterRatios p x (scales d 0) (scales d 1) (scales d 2) (scales d 3) i∈Set.Icc 1 2 by
                        intro x hx i
                        have hr:=cell_ratios p hp source (fun x hx=>frequency_ne_zero_of_gate _ _ (hrows x hx)) d x ((mem_cell p source d x).mpr ⟨hx,hcell x hx⟩) i
                        rw [show InverseSecondChildWindows.actualOuterRatios p x (scales d 0) (scales d 1) (scales d 2) (scales d 3) i=outerNorms p x i/scales d i by
                            fin_cases i <;> simp [InverseSecondChildWindows.actualOuterRatios,outerNorms,
                              primeSubsetGenerator_norm_eq_productNorm]]
                        exact ⟨hr.1,hr.2.le⟩
                    have he:=henergy p hp hcop hg₀ hpr hinj hc source hs pool Ψ m z
                      slots₁ slots₂ lists₁ lists₂ a₁ a₂ deleted₁ deleted₂
                      (scales d 0) (scales d 1) (scales d 2) (scales d 3) Y R L Z
                      (secondCellColumnExponent Z X d) Vlabel εchild ell Ractive j tcount gcount theta eta ρ
                      1 1 (-priorityHeight negative t) (priorityHeight negative t) w labels A
                      hd₁ hd₂ hρ (le_refl 1) (le_refl 1) (le_refl 1) (le_refl 1) hL (lt_trans zero_lt_one hZ)
                      (dyadScale_pos _) (dyadScale_pos _) (dyadScale_pos _) (dyadScale_pos _)
                      (Real.rpow_pos_of_pos (lt_trans zero_lt_one hZ) _) hY hrows hblock
                      hcube₁ hcube₂ hactive hj hquot hcommon hdiv hΨ hw ha₁ ha₂ hlabels ho hslots₁ hslots₂ hA hleft hright
                    rw [(show scales d 0*scales d 2*Z^(secondCellColumnExponent Z X d)=X by
                        rw [second_cell_column_scale Z X d hZ hX]
                        field_simp [scales,ne_of_gt (dyadScale_pos (d 0)),ne_of_gt (dyadScale_pos (d 2))])] at he
                    refine le_trans (le_of_eq (congrArg (fun v => ‖Y * secondRayCoefficient z * v‖) ?_)) he
                    apply Finset.sum_congr rfl
                    intro x _hx
                    exact congrArg (fun v => (w x * actualSecondSignedWeight p hp hcop hg₀ Ψ
                      (m * ConcretePrimeRowBridge.idealGenerator x.quotient) z x) * v)
                      (actual_priority_profile_common p hp hcop hg₀ pool (secondInheritedProfile p x Ψ m z)
                        slots₁ slots₂ _ _ a₁ a₂ om lo hi hlo hsupport negative t rowMajorant Y X hX)
              refine ⟨ω₁,ω₂,af,bf,haf,hab,hc₁,hc₂,hs₁,hs₂,?_⟩
              intro J
              obtain ⟨C,hC,henergy⟩:=hordered J
              refine ⟨C,hC,?_⟩
              intro ι σ _ _ p hp _ hcop hg hpr hinj hc Jo source hs pool Ψ m z slots₁ slots₂ lists₁ lists₂ a₁ a₂
                deleted₁ deleted₂ Y R L Z X εchild Vlabel ell Ractive j tcount eta ρ t w labels A
                hd₁ hd₂ hρ hL hZ hX hY heta hbin hrows hcube₁ hcube₂ hactive hj hquot
                hΨ hw ha₁ ha₂ hlabels ho hslots₁ hslots₂ hA hleft hright
              have hz:0<Z:=zero_lt_one.trans hZ
              have hk:∀x∈source,x.second.frequency≠0:=fun x hx=>frequency_ne_zero_of_gate _ _ (hrows x hx)
              rw [physical_source_partition p hp hcop hg source pool Ψ m z slots₁ slots₂ lists₁ lists₂ a₁ a₂
                deleted₁ deleted₂ w]
              apply (norm_sum_le _ _).trans
              apply Finset.sum_le_sum
              intro d hd
              have hin := cell_subset p source d
              exact henergy p hp hcop hg hpr hinj hc _ (ActualSecondSourceConditions.mono p hs (cell_subset p source d)) d
                (fun x hx=>(mem_cell p source d x).mp hx |>.2) pool Ψ m z slots₁ slots₂ lists₁ lists₂ a₁ a₂
                deleted₁ deleted₂ Y (R d) L Z X _ εchild ell Ractive j tcount
                _ _ eta ρ t w (labels d) A
                (fun x hx=>hd₁ x (hin hx)) (fun x hx=>hd₂ x (hin hx)) hρ hL hZ hX hY
                (fun x hx=>by simpa only [(mem_cell p source d x).mp hx |>.2] using hrows x (hin hx)) (fun x hx=>hcube₁ x (hin hx)) (fun x hx=>hcube₂ x (hin hx))
                (fun x hx=>hactive x (hin hx)) (fun x hx=>hj x (hin hx)) (fun x hx=>hquot x (hin hx))
                (by
                    intro x hx
                    have hr:primeProductNorm p x.second.sourceCommon≤2*scales d 0:=
                      (div_le_iff₀ (dyadScale_pos _)).mp (cell_ratios p hp source hk d x hx 0).2.le
                    apply hr.trans
                    rw [Real.rpow_add hz,second_cell_scale_rpow Z d 0 hZ]
                    simpa only [mul_comm] using mul_le_mul_of_nonneg_left hbin (show 0≤scales d 0 from (dyadScale_pos _).le)) (by
                    intro x hx
                    have hh:Z^(secondCellExponent Z d 1-eta)≤Z^(secondCellExponent Z d 1):=
                      Real.rpow_le_rpow_of_exponent_le hZ.le (by linarith)
                    rw [second_cell_scale_rpow Z d 1 hZ] at hh
                    exact hh.trans (by simpa [outerNorms,scales] using (le_div_iff₀ (dyadScale_pos _)).mp (cell_ratios p hp source hk d x hx 1).1)) hΨ (fun x hx=>hw x (hin hx)) ha₁ ha₂ (hlabels d hd) ho hslots₁ hslots₂ hA
                (hleft d hd) (hright d hd)
        refine ⟨ω₁,ω₂,af,bf,haf,hab,hc₁,hc₂,hs₁,hs₂,?_⟩
        intro J
        obtain ⟨C,hC,henergy⟩:=hordered J
        obtain ⟨Cbin,hCbin,hbudget⟩:=priority_source_scalar_budget caps hcaps
        refine ⟨36*(2:ℝ)^(2*K)*C,Cbin,by positivity,hCbin,?_⟩
        intro ι σ _ _ p hp _ hcop hg hpr hinj hc Jo source hs pool Ψ m z slots₁ slots₂ lists₁ lists₂ a₁ a₂
          deleted₁ deleted₂ Y R L Z X εchild Vlabel ell Ractive j tcount eta M r V delta Acol Bfirst tau pi b
          ρ t w labels A hd₁ hd₂ hρ hL hZ hX hY heta hbin hrows hcube₁ hcube₂ hactive hj hquot
          hΨ hw ha₁ ha₂ hlabels ho hslots₁ hslots₂ hA hYe hXe hLe hVe hZ2 hb hthreshold hnorm hgeom hmass hleft hright
        have he:=henergy p hp hcop hg hpr hinj hc source hs pool Ψ m z slots₁ slots₂ lists₁ lists₂ a₁ a₂
          deleted₁ deleted₂ Y R L Z X εchild Vlabel ell Ractive j tcount eta ρ t w labels A
          hd₁ hd₂ hρ hL hZ hX hY heta hbin hrows hcube₁ hcube₂ hactive hj hquot
          hΨ hw ha₁ ha₂ hlabels ho hslots₁ hslots₂ hA hleft hright
        let H:ℝ:=(1+‖t‖)^(2*InverseClippingProfiles.momentOrder J)
        have hheight:(1+‖-priorityHeight negative t‖)^InverseClippingProfiles.momentOrder J*
            (1+‖priorityHeight negative t‖)^InverseClippingProfiles.momentOrder J=H:=by
          cases negative <;> simp [priorityHeight,H,two_mul,pow_add]
        let D:ℝ:=36*2^slots₁.card*2^slots₂.card*A*C*H
        let S:ℝ:=∑d∈keys p source,priorityCellScalar Z Y L X ell Ractive j tcount eta εchild εmass Bfirst (secondRayCoefficient z) d
        simp only [pow_zero,div_one] at he
        rw [show (∑d∈keys p source,(Real.exp (6*L)*‖Y*secondRayCoefficient z* ((scales d 1*scales d 2*Z^(secondCellColumnExponent Z X d):ℝ):ℂ)⁻¹‖)* ((36*(2:ℝ)^slots₁.card*(2:ℝ)^slots₂.card*(A*Z^(2*(max 0 (secondCellColumnExponent Z X d)+Vlabel d)+εchild))* Z^((ell+Ractive/2-j+tcount+secondCellExponent Z d 0-secondCellExponent Z d 1+11*eta/2)*(1+εmass)))* (C*((1+‖-priorityHeight negative t‖)^InverseClippingProfiles.momentOrder J* (1+‖priorityHeight negative t‖)^InverseClippingProfiles.momentOrder J))))=D*S by
            dsimp only [S]
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro d hd
            rw [hheight,hVe d]
            dsimp only [D,priorityCellScalar,secondCount]
            ring] at he
        let P:=Z^(firstKappa M r ell V delta Acol Bfirst Ractive)*Real.exp ((9/2)*(eta*Real.log Z))
        have hconst:D≤(36*2^(2*K)*C)*A*H:=by
          have h1:(2:ℝ)^slots₁.card≤2^K:=pow_le_pow_right₀ (by norm_num) hslots₁
          have h2:(2:ℝ)^slots₂.card≤2^K:=pow_le_pow_right₀ (by norm_num) hslots₂
          calc
            _≤36*(2:ℝ)^K*(2:ℝ)^K*A*C*H:=by dsimp only [D];gcongr
            _= _:=by rw [show 2*K=K+K by omega,pow_add];ring
        calc
          _≤_:=mul_le_mul_of_nonneg_left he (by positivity)
          _≤_:=by
            convert (hbudget p hp source Z M r ell V delta Acol Bfirst Ractive j tcount eta tau pi εchild εmass b D
                  (secondRayCoefficient z) hZ2 (by positivity) hb hthreshold
                  (fun x hx=>frequency_ne_zero_of_gate _ _ (hrows x hx)) hnorm
                  (by simpa only [hXe] using hgeom) hmass) using 1 ; dsimp only [P,S] ; rw [hYe,hXe,hLe] ; ring
          _≤((36*(2:ℝ)^(2*K)*C)*A*H)*‖secondRayCoefficient z‖*(1+Cbin*Real.log Z)^4*
              Z^(r+3*ell+V+48*eta+tau+pi+εchild):=by gcongr
          _= _:=by ring
  refine ⟨ω₁,ω₂,af,bf,haf,hab,hc₁,hc₂,hs₁,hs₂,?_⟩
  intro J
  obtain ⟨C,Cbin,hC,hCbin,he⟩:=hordered J
  refine ⟨coefficientBound*C,Cbin,mul_nonneg coefficientBound_pos.le hC,hCbin,?_⟩
  intro ι σ _ _ p hp _ hcop hg hpr hinj hc Jo extra pool original hvalid hextra w hwOriginal
    Ψ m ray core slots assigned lists a cutoff originalSource Ψ₀ z
    Y R L Z X εchild Vlabel ell Ractive j tcount eta M r V delta Acol Bfirst tau pi b ρ t labels A source hhib
    haassigned hρ hL hZ hX hY heta hbin hrows hcube₁ hcube₂ hactive hj hquot hΨ
    ha₁ ha₂ hlabels ho hslots₁ hslots₂ hA hYe hXe hLe hVe hZ2 hb hthreshold hnorm hgeom hmass hleft hright
  have hsub := InverseMomentGlobalRetainedGates.geometrySource_subset p originalSource b X
  have hd := fun x hx=>unified_deleted_support p hinj extra original hvalid hextra negative assigned lists pool cutoff x (hsub hx)
  have he₀:=he p hp hcop hg hpr hinj hc source (ActualSecondSourceConditions.mono p (unified_conditions p hp extra original hvalid hextra negative assigned lists pool cutoff) hsub) pool Ψ₀ m z _ _
    lists lists a a _
    _
    Y R L Z X εchild Vlabel ell Ractive j tcount eta M r V delta Acol Bfirst tau pi b ρ t
    _ labels A
    hd hd hρ hL hZ hX hY heta hbin hrows hcube₁ hcube₂ hactive hj hquot (fun n=>(firstCoreTwist_norm_le negative (if negative then ray.1 else ray.2)
          Ψ core n).trans (hΨ n)) (fun x hx=>show ‖normalizedGlobalPriorityWeight p hg negative Ψ m ray core w assigned a x‖≤1 by
              rw [normalizedGlobalPriorityWeight,norm_div,Complex.norm_real,Real.norm_of_nonneg coefficientBound_pos.le]
              exact (div_le_one coefficientBound_pos).mpr
                (by
                    apply InverseMomentWholeRetainedSource.whole_coefficient_norm p hinj (fun x=>extra x.cube)
                      original negative assigned lists a _ coefficientBound haassigned
                    · intro y hy
                      rw [globalPriorityOuter,norm_mul]
                      exact (mul_le_mul (hwOriginal y hy) (priorityOuter_norm p hg y.cube negative Ψ m (fun _=>1) ray core y.quotientSupport
                            (by simp) (hΨ _)) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
                    · exact ((mem_unifiedSource p pool _ cutoff x).mp (hsub hx)).1))
    ha₁ ha₂ hlabels ho hslots₁ hslots₂ hA hYe hXe hLe hVe hZ2 hb hthreshold hnorm hgeom hmass hleft hright
  rw [InverseMomentGlobalRetainedGates.original_retained_geometry_sum p hp hcop hg extra pool originalSource
    (globalPriorityWeight p hg negative Ψ m ray core w assigned a) negative Ψ₀ m slots assigned lists a
    (principalWindow om lo hi hlo hsupport negative t) X Y b hX (by
        intro y hy
        exact (hsupport (by
            rw [←principalWindow_support om lo hi hlo hsupport negative t]
            exact hy)).2.trans hhib) z, globalPriority_sum_normalized p hg negative Ψ m ray core w assigned a source, show Y*secondRayCoefficient z*(coefficientBound*
      ∑x∈source,normalizedGlobalPriorityWeight p hg negative Ψ m ray core w assigned a x*
        wholeRow p hp hcop hg extra pool negative Ψ₀ m slots assigned lists a
          (principalWindow om lo hi hlo hsupport negative t) X Y z x)=
      coefficientBound*(Y*secondRayCoefficient z*
        ∑x∈source,normalizedGlobalPriorityWeight p hg negative Ψ m ray core w assigned a x*
          wholeRow p hp hcop hg extra pool negative Ψ₀ m slots assigned lists a
            (principalWindow om lo hi hlo hsupport negative t) X Y z x) by ring, norm_mul,Complex.norm_real,Real.norm_of_nonneg coefficientBound_pos.le]
  simp_rw [show ∀x:MarkedSecondSource ι (Jo+(assigned.card+assigned.card)) 0,wholeRow p hp hcop hg extra pool negative Ψ₀ m slots assigned lists a (principalWindow om lo hi hlo hsupport negative t) X Y z x= actualSecondSignedWeight p hp hcop hg Ψ₀ (m*ConcretePrimeRowBridge.idealGenerator x.quotient) z x* actualSecondProfileRow p hp hcop hg pool (secondInheritedProfile p x Ψ₀ m z) (slots\assigned) (slots\assigned) (fun i=>lists i\InverseMomentWholeRetainedSource.deleted p extra negative x) (fun i=>lists i\InverseMomentWholeRetainedSource.deleted p extra negative x) a a (principalWindow om lo hi hlo hsupport negative t) (principalWindow om lo hi hlo hsupport negative t) rowMajorant Y X from wholeRow_eq p hp hcop hg extra pool negative Ψ₀ m slots assigned lists a _ X Y z,←mul_assoc]
  convert mul_le_mul_of_nonneg_left he₀ coefficientBound_pos.le using 1 <;> ring_nf
