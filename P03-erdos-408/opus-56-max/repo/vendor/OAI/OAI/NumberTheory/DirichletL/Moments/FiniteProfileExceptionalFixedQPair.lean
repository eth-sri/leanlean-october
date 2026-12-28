module

public import OAI.NumberTheory.DirichletL.Moments.CommonExceptionalSymmetry
public import OAI.NumberTheory.DirichletL.Moments.SecondExceptionalPairBound
public import OAI.NumberTheory.DirichletL.Moments.FiniteProfileExceptionalFixedQWindow
public import OAI.NumberTheory.DirichletL.Moments.FiniteProfileExceptionalPhysicalHeight
public import OAI.NumberTheory.DirichletL.Moments.CommonExceptionalWindow
public import OAI.NumberTheory.DirichletL.Moments.ExceptionalWindowHeight

public section

namespace OAI

open Filter MeasureTheory

namespace SevenEighths.CenteredMomentFiniteProfileExceptionalFixedQ

open HeckeFamily CanonicalQuadraticSieve CanonicalRowCompletion CompletedGauss UniqueFactorizationMonoid CenteredMomentCommonRadialData CenteredMomentReflectedSource CenteredMomentHeckeColumnWindow CenteredMomentExceptionalAmplitudePair CenteredMomentLogDyadic RayFourExpansion CenteredMomentFiniteProfileExceptional CenteredMomentFiniteProfileExceptionalCommon CenteredMomentFiniteProfileExceptionalPhysical CenteredMomentCommonHeightEnvelope CenteredMomentCommonExceptionalCost CenteredMomentSecondHeightFamily CenteredMomentSecondExceptionalPairDictionary CenteredMomentSecondExceptionalPairBound CenteredMomentSecondCanonical CenteredMomentCanonicalFirst CenteredMomentSecondCanonicalNonunit CenteredMomentForcing CenteredMomentChildRows ConcretePrimeRowBridge

local notation "O" => HeckeFamily.O

universe u

variable {ι:Type u}[Fintype ι][DecidableEq ι]

theorem actual_canonical_original_pair (wlo whi)(hwlo:0<wlo)(hwhi:0≤whi)(lo hi:ι→ℝ)(ε δ θ B Lbound:ℝ)
    (hε:0<ε)(hδ:0<δ)(hθ:0<θ)(hB:0≤B)(hL:0≤Lbound):
    ∃J:ℕ,∃Sprofile:Finset (ℕ×ℕ),(0,0)∈Sprofile ∧ ∀Q:Ideal O,Q≠0 → Q≠⊤ → Q≤Ideal.span {(72:O)} → ∃K:ℝ,0<K ∧ ∀ᶠZ:ℝ in atTop,1<Z ∧
      ∀(s:Input ι)(p:Profiles wlo whi),(∀i,s.lo i=lo i) → (∀i,s.hi i=hi i) →
      (∀i,1≤s.P i) → s.W₁=p.profile 0 → s.W₂=p.profile 1 →
      ∀(C D:Ideal O)(hC:Supported C)(hD:Supported D)(R seed:Ideal O),R≠0 → seed∣C → seed∣D →
      ∀r:ℝ,Z^r≤s.X₁ → Z^r≤s.X₂ → Z^r≤s.Y₁ → Z^r≤s.Y₂ →
      ∀(τ₁ τ₂:Character)(χ ξ:RayCharacter)(A:O),
      (∀I:Ideal O,Supported I → IsCoprime C I → ∀v:ℝ,
        heightCoeff τ₁ v I=heightCoeff s.η v I*idealRowHom A I*rayCharacter χ (primaryGenerator I)) →
      (∀I:Ideal O,Supported I → IsCoprime D I → ∀v:ℝ,
        heightCoeff τ₂ v I=heightCoeff s.η v I*idealRowHom A I*rayCharacter ξ (primaryGenerator I)) →
      ∀rows:Finset O,(∀z∈rows,z≠0) →
      (∀z∈rows,CenteredExceptionalProfile.FixedInducingRow τ₁ Q fixedBadMask 1 z) →
      (∀z∈rows,CenteredExceptionalProfile.FixedInducingRow τ₂ Q fixedBadMask 1 (-z)) →
      (∀z∈rows,(τ₁.modulus.absNorm*(Ideal.span {(fixedBadMask:O)}).absNorm*
        (Ideal.span {(72:O)}).absNorm*(R.absNorm*C.absNorm)*(Ideal.span {z}).absNorm:ℝ)≤Z^B) →
      (∀z∈rows,((reflected τ₂).modulus.absNorm*(Ideal.span {(fixedBadMask:O)}).absNorm*
        (Ideal.span {(72:O)}).absNorm*(R.absNorm*D.absNorm)*(Ideal.span {z}).absNorm:ℝ)≤Z^B) →
      ∀(η₀:Character)(χ₀:RayCharacter)(U:Finset (CommonIndex C D)),
      idealCoeff η₀ C≠0 →
      ∀m:O,m≠0 → goodLambda∣m → (2:O)∣m →
      (∀z∈rows,CenteredExceptionalProfile.FixedInducingRow (childCharacter η₀ χ₀) Q m
        (commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U) z) →
      ∀Cr M:ℝ,0≤Cr → (∀z∈rows,(Ideal.absNorm (Ideal.span {z}):ℝ)≤Cr*Z^M) →
      ∀(X Y:ℝ),0<X → 0<Y → ∀Ds:Finset (Ideal O),
      (∀L∈Ds,(moebius L:ℂ)≠0 → (L.absNorm:ℝ)≤Z^Lbound) → ∀w:ℝ,
      originalPair s s.η χ ξ A C D hC hD R seed s.t w X Y Ds rows≤
        K*(768*(6:ℝ)^(normalizedFactors Q).toFinset.card*Cr^(1/6:ℝ))*
          Z^((M-4*Real.logb Z (Ideal.absNorm (forcingIdeal (fun P:CommonIndex C D=>P.val)
            (leftExponent C D) (rightExponent C D) (nonunitPartitionSet C D U)):ℝ))/6+
            2*ε+δ-max (r-min (Real.logb Z (C.absNorm:ℝ)) (Real.logb Z (D.absNorm:ℝ))) 0)*
          ((C.absNorm:ℝ)*D.absNorm)^θ*
          ((1+2*Real.pi)^(4*J)*profileMass Sprofile s.toData s.toData p p J*
            frozenProfile s*frozenProfile s/((C.absNorm:ℝ)*D.absNorm))*volume s.toData*
          (∫u:ℝ,(1+‖u‖)^J*‖columnDensity logAnnulus logAnnulus_compact logAnnulus_smooth u‖)^2 *
          (1+‖w‖)^(2*J) :=by
  obtain ⟨J,Sprofile,hSprofile,hJ⟩:=show ∃J:ℕ,∃Sprofile:Finset (ℕ×ℕ),(0,0)∈Sprofile ∧ ∀Q:Ideal O,Q≠0 → Q≠⊤ → Q≤Ideal.span {(72:O)} → ∃K:ℝ,0<K ∧ ∀ᶠZ:ℝ in atTop,1<Z ∧ ∀(s v:Input ι)(p q:Profiles wlo whi),(∀i,s.lo i=lo i) → (∀i,s.hi i=hi i) → (∀i,v.lo i=lo i) → (∀i,v.hi i=hi i) → (∀i,1≤s.P i) → (∀i,1≤v.P i) → s.W₁=p.profile 0 → s.W₂=p.profile 1 → v.W₁=q.profile 0 → v.W₂=q.profile 1 → ∀(C D:Ideal O)(hC:Supported C)(hD:Supported D)(R seed:Ideal O),R≠0 → seed∣C → seed∣D → ∀rLeft rRight:ℝ, Z^rLeft≤s.X₁ → Z^rLeft≤s.X₂ → Z^rLeft≤s.Y₁ → Z^rLeft≤s.Y₂ → Z^rRight≤v.X₁ → Z^rRight≤v.X₂ → Z^rRight≤v.Y₁ → Z^rRight≤v.Y₂ → ∀rows:Finset O,(∀z∈rows,z≠0) → (∀z∈rows,CenteredExceptionalProfile.FixedInducingRow s.η Q fixedBadMask 1 z) → (∀z∈rows,CenteredExceptionalProfile.FixedInducingRow v.η Q fixedBadMask 1 z) → (∀z∈rows,(s.η.modulus.absNorm*(Ideal.span {(fixedBadMask:O)}).absNorm* (Ideal.span {(72:O)}).absNorm*(R.absNorm*C.absNorm)*(Ideal.span {z}).absNorm:ℝ)≤Z^B) → (∀z∈rows,(v.η.modulus.absNorm*(Ideal.span {(fixedBadMask:O)}).absNorm* (Ideal.span {(72:O)}).absNorm*(R.absNorm*D.absNorm)*(Ideal.span {z}).absNorm:ℝ)≤Z^B) → ∀(η₀:Character)(χ:RayFourExpansion.RayCharacter)(U:Finset (CommonIndex C D)), idealCoeff η₀ C≠0 → ∀m:O,m≠0 → goodLambda∣m → (2:O)∣m → (∀z∈rows,CenteredExceptionalProfile.FixedInducingRow (childCharacter η₀ χ) Q m (commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U) z) → ∀Cr M:ℝ,0≤Cr → (∀z∈rows,(Ideal.absNorm (Ideal.span {z}):ℝ)≤Cr*Z^M) → ∀θ₁ θ₂ X Y:ℝ,0<X → 0<Y → ∀Ds:Finset (Ideal O),(∀L∈Ds,(moebius L:ℂ)≠0 → (L.absNorm:ℝ)≤Z^Lbound) → ∑L∈Ds,‖(moebius L:ℂ)‖*∑z∈rows, ‖OAI.SevenEighths.CenteredMomentCommonWindowColumn.windowColumn s C hC R seed L s.η s.t θ₁ X logAnnulus z‖* ‖OAI.SevenEighths.CenteredMomentCommonWindowColumn.windowColumn v D hD R seed L v.η v.t θ₂ Y logAnnulus z‖ ≤ K*(768*(6:ℝ)^(normalizedFactors Q).toFinset.card*Cr^(1/6:ℝ))* Z^((M-4*Real.logb Z (Ideal.absNorm (forcingIdeal (fun P:CommonIndex C D=>P.val) (leftExponent C D) (rightExponent C D) (nonunitPartitionSet C D U)):ℝ))/6+ 2*ε+δ-max (max (rLeft-Real.logb Z (C.absNorm:ℝ)) 0) (max (rRight-Real.logb Z (D.absNorm:ℝ)) 0))* ((C.absNorm:ℝ)*D.absNorm)^θ* (frozenProfile s*frozenProfile v/((C.absNorm:ℝ)*D.absNorm))* mass Sprofile s v p q s.t v.t θ₁ θ₂ J* (∫u:ℝ,(1+‖u‖)^J*‖columnDensity logAnnulus logAnnulus_compact logAnnulus_smooth u‖)^2 by
      obtain ⟨J,Sprofile,hSprofile,hJ⟩:=show ∃J:ℕ,∃Sprofile:Finset (ℕ×ℕ),(0,0)∈Sprofile ∧ ∀Q:Ideal O,Q≠0 → Q≠⊤ → Q≤Ideal.span {(72:O)} → ∃K:ℝ,0<K ∧ ∀ᶠZ:ℝ in atTop,1<Z ∧ ∀(s v:Input ι)(p q:Profiles wlo whi),(∀i,s.lo i=lo i) → (∀i,s.hi i=hi i) → (∀i,v.lo i=lo i) → (∀i,v.hi i=hi i) → (∀i,1≤s.P i) → (∀i,1≤v.P i) → s.W₁=p.profile 0 → s.W₂=p.profile 1 → v.W₁=q.profile 0 → v.W₂=q.profile 1 → ∀(C D:Ideal O)(hC:Supported C)(hD:Supported D)(R seed:Ideal O),R≠0 → seed∣C → seed∣D → ∀rLeft rRight:ℝ, Z^rLeft≤s.X₁ → Z^rLeft≤s.X₂ → Z^rLeft≤s.Y₁ → Z^rLeft≤s.Y₂ → Z^rRight≤v.X₁ → Z^rRight≤v.X₂ → Z^rRight≤v.Y₁ → Z^rRight≤v.Y₂ → ∀rows:Finset O,(∀z∈rows,z≠0) → (∀z∈rows,CenteredExceptionalProfile.FixedInducingRow s.η Q fixedBadMask 1 z) → (∀z∈rows,CenteredExceptionalProfile.FixedInducingRow v.η Q fixedBadMask 1 z) → (∀z∈rows,(s.η.modulus.absNorm*(Ideal.span {(fixedBadMask:O)}).absNorm* (Ideal.span {(72:O)}).absNorm*(R.absNorm*C.absNorm)*(Ideal.span {z}).absNorm:ℝ)≤Z^B) → (∀z∈rows,(v.η.modulus.absNorm*(Ideal.span {(fixedBadMask:O)}).absNorm* (Ideal.span {(72:O)}).absNorm*(R.absNorm*D.absNorm)*(Ideal.span {z}).absNorm:ℝ)≤Z^B) → ∀(η₀:Character)(χ:RayFourExpansion.RayCharacter)(U:Finset (CommonIndex C D)), idealCoeff η₀ C≠0 → ∀m:O,m≠0 → goodLambda∣m → (2:O)∣m → (∀z∈rows,CenteredExceptionalProfile.FixedInducingRow (childCharacter η₀ χ) Q m (commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U) z) → ∀Cr M:ℝ,0≤Cr → (∀z∈rows,(Ideal.absNorm (Ideal.span {z}):ℝ)≤Cr*Z^M) → ∀Ds:Finset (Ideal O),(∀L∈Ds,(moebius L:ℂ)≠0 → (L.absNorm:ℝ)≤Z^Lbound) → (∑L∈Ds,‖(moebius L:ℂ)‖*∑z∈rows, ‖OAI.SevenEighths.CenteredMomentCommonPairedSource.normalizedColumn s C hC R seed L z‖*‖OAI.SevenEighths.CenteredMomentCommonPairedSource.normalizedColumn v D hD R seed L z‖)≤ K*(768*(6:ℝ)^(normalizedFactors Q).toFinset.card*Cr^(1/6:ℝ))* Z^((M-4*Real.logb Z (Ideal.absNorm (forcingIdeal (fun P:CommonIndex C D=>P.val) (leftExponent C D) (rightExponent C D) (nonunitPartitionSet C D U)):ℝ))/6+2*ε+δ-max (max (rLeft-Real.logb Z (C.absNorm:ℝ)) 0) (max (rRight-Real.logb Z (D.absNorm:ℝ)) 0))* ((C.absNorm:ℝ)*D.absNorm)^θ* (profileMass Sprofile s.toData v.toData p q J*frozenProfile s*frozenProfile v/ ((C.absNorm:ℝ)*D.absNorm)) by
          obtain ⟨J,Sprofile,hSprofile,hJ⟩:=show ∃J:ℕ,∃Sprofile:Finset (ℕ×ℕ),(0,0)∈Sprofile ∧ ∀Q:Ideal O,Q≠0 → ∃K:ℝ,0<K ∧ ∀ᶠZ:ℝ in atTop,1<Z ∧ ∀(s v:Input ι)(p q:Profiles wlo whi),(∀i,s.lo i=lo i) → (∀i,s.hi i=hi i) → (∀i,v.lo i=lo i) → (∀i,v.hi i=hi i) → (∀i,1≤s.P i) → (∀i,1≤v.P i) → s.W₁=p.profile 0 → s.W₂=p.profile 1 → v.W₁=q.profile 0 → v.W₂=q.profile 1 → ∀(C D:Ideal O)(hC:Supported C)(hD:Supported D)(R seed:Ideal O),R≠0 → seed∣C → seed∣D → ∀rLeft rRight:ℝ, Z^rLeft≤s.X₁ → Z^rLeft≤s.X₂ → Z^rLeft≤s.Y₁ → Z^rLeft≤s.Y₂ → Z^rRight≤v.X₁ → Z^rRight≤v.X₂ → Z^rRight≤v.Y₁ → Z^rRight≤v.Y₂ → ∀rows:Finset O,(∀z∈rows,z≠0) → (∀z∈rows,CenteredExceptionalProfile.FixedInducingRow s.η Q fixedBadMask 1 z) → (∀z∈rows,CenteredExceptionalProfile.FixedInducingRow v.η Q fixedBadMask 1 z) → (∀z∈rows,(s.η.modulus.absNorm*(Ideal.span {(fixedBadMask:O)}).absNorm* (Ideal.span {(72:O)}).absNorm*(R.absNorm*C.absNorm)*(Ideal.span {z}).absNorm:ℝ)≤Z^B) → (∀z∈rows,(v.η.modulus.absNorm*(Ideal.span {(fixedBadMask:O)}).absNorm* (Ideal.span {(72:O)}).absNorm*(R.absNorm*D.absNorm)*(Ideal.span {z}).absNorm:ℝ)≤Z^B) → ∀Ds:Finset (Ideal O),(∀L∈Ds,(moebius L:ℂ)≠0 → (L.absNorm:ℝ)≤Z^Lbound) → (∑L∈Ds,‖(moebius L:ℂ)‖*∑z∈rows, ‖OAI.SevenEighths.CenteredMomentCommonPairedSource.normalizedColumn s C hC R seed L z‖*‖OAI.SevenEighths.CenteredMomentCommonPairedSource.normalizedColumn v D hD R seed L z‖)≤ K*(rows.card:ℝ)*Z^(2*ε+δ-max (max (rLeft-Real.logb Z (C.absNorm:ℝ)) 0) (max (rRight-Real.logb Z (D.absNorm:ℝ)) 0))* ((C.absNorm:ℝ)*D.absNorm)^θ* (profileMass Sprofile s.toData v.toData p q J*frozenProfile s*frozenProfile v/ ((C.absNorm:ℝ)*D.absNorm)) by
              obtain ⟨J,Sprofile,hSprofile,hJ⟩:=show ∃J:ℕ,∃Sprofile:Finset (ℕ×ℕ),(0,0)∈Sprofile ∧ ∀Q:Ideal O,Q≠0 → ∃K:ℝ,0<K ∧ ∀ᶠZ:ℝ in atTop,1<Z ∧ ∀(s v:Input ι)(p q:Profiles wlo whi),(∀i,v.lo i=lo i) → (∀i,v.hi i=hi i) → (∀i,1≤s.P i) → (∀i,1≤v.P i) → s.W₁=p.profile 0 → s.W₂=p.profile 1 → v.W₁=q.profile 0 → v.W₂=q.profile 1 → ∀(C D:Ideal O)(hC:Supported C)(hD:Supported D)(R seed:Ideal O),R≠0 → seed∣C → seed∣D → ∀rLeft rRight:ℝ, Z^rLeft≤s.X₁ → Z^rLeft≤s.X₂ → Z^rLeft≤s.Y₁ → Z^rLeft≤s.Y₂ → Z^rRight≤v.X₁ → Z^rRight≤v.X₂ → Z^rRight≤v.Y₁ → Z^rRight≤v.Y₂ → ∀rows:Finset O,(∀z∈rows,z≠0) → (∀z∈rows,CenteredExceptionalProfile.FixedInducingRow s.η Q fixedBadMask 1 z) → (∀z∈rows,CenteredExceptionalProfile.FixedInducingRow v.η Q fixedBadMask 1 z) → (∀z∈rows,(s.η.modulus.absNorm*(Ideal.span {(fixedBadMask:O)}).absNorm* (Ideal.span {(72:O)}).absNorm*(R.absNorm*C.absNorm)*(Ideal.span {z}).absNorm:ℝ)≤Z^B) → (∀z∈rows,(v.η.modulus.absNorm*(Ideal.span {(fixedBadMask:O)}).absNorm* (Ideal.span {(72:O)}).absNorm*(R.absNorm*D.absNorm)*(Ideal.span {z}).absNorm:ℝ)≤Z^B) → ∀Ds:Finset (Ideal O),(∀L∈Ds,(moebius L:ℂ)≠0 → (L.absNorm:ℝ)≤Z^Lbound) → (∑L∈Ds,‖(moebius L:ℂ)‖*∑z∈rows, ‖OAI.SevenEighths.CenteredMomentCommonPairedSource.normalizedColumn s C hC R seed L z‖*‖OAI.SevenEighths.CenteredMomentCommonPairedSource.normalizedColumn v D hD R seed L z‖)≤ K*(rows.card:ℝ)*Z^(2*ε+δ-max (rLeft-Real.logb Z (C.absNorm:ℝ)) 0)* ((C.absNorm:ℝ)*D.absNorm)^θ* (profileMass Sprofile s.toData v.toData p q J*frozenProfile s*frozenProfile v/ ((C.absNorm:ℝ)*D.absNorm)) by
                  obtain ⟨J,Sprofile,hSprofile,hJ⟩:=show ∃J:ℕ,∃Sprofile:Finset (ℕ×ℕ),(0,0)∈Sprofile ∧ ∀Q:Ideal O,Q≠0 → ∃C:ℝ,0<C ∧ ∀ᶠZ:ℝ in atTop,1<Z ∧ ∀(I L:Finset ι)(s:OAI.SevenEighths.CenteredMomentEligibleEnergy.Data I)(v:OAI.SevenEighths.CenteredMomentEligibleEnergy.Data L)(p q:Profiles wlo whi), (∀i:L,v.lo i=lo i) → (∀i:L,v.hi i=hi i) → ∀r rRight:ℝ,∀rows:Finset O,(∀z∈rows,ProfileAdmissible s p Q Z B r z) → (∀z∈rows,ProfileAdmissible v q Q Z B rRight z) → ∀Ds:Finset (Ideal O),(∀D∈Ds,(moebius D:ℂ)≠0 → (D.absNorm:ℝ)≤Z^Lbound) → (∑D∈Ds,‖(moebius D:ℂ)‖*∑z∈rows, ‖OAI.SevenEighths.CenteredMomentExceptionalMaskedSource.maskedAmplitude s D z‖*‖OAI.SevenEighths.CenteredMomentExceptionalMaskedSource.maskedAmplitude v D z‖)≤ C*(rows.card:ℝ)*Z^(2*ε+δ-max r 0)*profileMass Sprofile s v p q J by
                      obtain ⟨J,Sprofile,hSprofile,hJ⟩:=show ∃J:ℕ,∃Sprofile:Finset (ℕ×ℕ),(0,0)∈Sprofile ∧ ∀Q:Ideal O,Q≠0 → ∃C:ℝ,0<C ∧ ∀ᶠZ:ℝ in atTop,1<Z ∧ ∀(I L:Finset ι)(s:OAI.SevenEighths.CenteredMomentEligibleEnergy.Data I)(v:OAI.SevenEighths.CenteredMomentEligibleEnergy.Data L)(p q:Profiles wlo whi), (∀i:L,v.lo i=lo i) → (∀i:L,v.hi i=hi i) → ∀r rRight:ℝ,∀rows:Finset O,(∀z∈rows,ProfileAdmissible s p Q Z B r z) → (∀z∈rows,ProfileAdmissible v q Q Z B rRight z) → ∀Ds:Finset (Ideal O),(∀D∈Ds,(moebius D:ℂ)≠0 → (D.absNorm:ℝ)≤Z^Lbound) → (∑D∈Ds,‖(moebius D:ℂ)‖* ∑a∈s.toSource.active D,∑b∈v.toSource.active D, ∑z∈rows,‖OAI.SevenEighths.CenteredMomentAllocatedDetectorAmplitude.amplitude s D a z‖*‖OAI.SevenEighths.CenteredMomentAllocatedDetectorAmplitude.amplitude v D b z‖)≤ C*(rows.card:ℝ)*Z^(2*ε+δ-max r 0)*profileMass Sprofile s v p q J by
                          obtain ⟨J,Sprofile,hSprofile,hJ⟩:=show ∃J:ℕ,∃Sprofile:Finset (ℕ×ℕ),(0,0)∈Sprofile ∧ ∀Q:Ideal O,Q≠0 → ∃C:ℝ,0<C ∧ ∀(α κ:Type u) [Fintype α] [Fintype κ] [DecidableEq α] [DecidableEq κ], ∀(s:OAI.SevenEighths.CenteredMomentEligibleEnergy.Data α)(v:OAI.SevenEighths.CenteredMomentEligibleEnergy.Data κ)(p q:Profiles wlo whi)(Z r rRight:ℝ),1<Z → ∀z:O, ProfileAdmissible s p Q Z B r z → ProfileAdmissible v q Q Z B rRight z → ∀(D:Ideal O)(a:OAI.SevenEighths.CenteredMomentDivisorAllocation.Allocation D (Finset.univ:Finset (α⊕Fin 2))) (b:OAI.SevenEighths.CenteredMomentDivisorAllocation.Allocation D (Finset.univ:Finset (κ⊕Fin 2))), ‖OAI.SevenEighths.CenteredMomentAllocatedDetectorAmplitude.amplitude s D a z‖*‖OAI.SevenEighths.CenteredMomentAllocatedDetectorAmplitude.amplitude v D b z‖≤ C*p.control Sprofile*q.control Sprofile*Z^(2*ε)*(1+‖s.t‖)^J*(1+‖v.t‖)^J* OAI.SevenEighths.CenteredMomentAllocatedDetectorAmplitude.slotControl s*OAI.SevenEighths.CenteredMomentAllocatedDetectorAmplitude.slotControl v*Real.sqrt (OAI.SevenEighths.CenteredMomentExceptionalAmplitudePair.volume s)*Real.sqrt (OAI.SevenEighths.CenteredMomentExceptionalAmplitudePair.volume v)* OAI.SevenEighths.CenteredMomentExceptionalAllocationShell.exceptionalWeight s.toSource v.toSource D a b Z (max r 0) by
                              obtain ⟨J,Sprofile,hSprofile,hJ⟩:=show ∃J:ℕ,∃R:Finset (ℕ×ℕ),(0,0)∈R ∧ ∀Q:Ideal O,Q≠0 → ∃C:ℝ,0<C ∧ ∀(ι κ:Type u) [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ], ∀(s:OAI.SevenEighths.CenteredMomentEligibleEnergy.Data ι)(v:OAI.SevenEighths.CenteredMomentEligibleEnergy.Data κ)(p q:Profiles wlo whi)(Z r rRight:ℝ),1<Z → ∀z:O, ProfileAdmissible s p Q Z B r z → ProfileAdmissible v q Q Z B rRight z → ∀(D:Ideal O)(a:OAI.SevenEighths.CenteredMomentDivisorAllocation.Allocation D (Finset.univ:Finset (ι⊕Fin 2))) (b:OAI.SevenEighths.CenteredMomentDivisorAllocation.Allocation D (Finset.univ:Finset (κ⊕Fin 2))), ‖OAI.SevenEighths.CenteredMomentAllocatedDetectorAmplitude.amplitude s D a z‖*‖OAI.SevenEighths.CenteredMomentAllocatedDetectorAmplitude.amplitude v D b z‖≤ C*p.control R*q.control R*Z^(2*ε)*(1+‖s.t‖)^J*(1+‖v.t‖)^J* OAI.SevenEighths.CenteredMomentAllocatedDetectorAmplitude.slotControl s*OAI.SevenEighths.CenteredMomentAllocatedDetectorAmplitude.slotControl v*Real.sqrt (OAI.SevenEighths.CenteredMomentExceptionalAmplitudePair.volume s)*Real.sqrt (OAI.SevenEighths.CenteredMomentExceptionalAmplitudePair.volume v)* OAI.SevenEighths.CenteredMomentExceptionalAllocationShell.exceptionalWeight s.toSource v.toSource D a b Z r by
                                  obtain ⟨J,R,hR,hJ⟩:=allocated_amplitude_source_control wlo whi ε B hwlo hwhi hε hB
                                  refine ⟨J,R,hR,?_⟩
                                  intro Q hQ
                                  obtain ⟨C,hC,hbound⟩:=hJ Q hQ
                                  refine ⟨C^2,sq_pos_of_pos hC,?_⟩
                                  intro ι κ _ _ _ _ s v p q Z r rRight hZ z hs hv D a b
                                  have hpoint (α:Type u) [Fintype α] [DecidableEq α] (s:OAI.SevenEighths.CenteredMomentEligibleEnergy.Data α)(p:Profiles wlo whi)(r0:ℝ)
                                      (hs:ProfileAdmissible s p Q Z B r0 z)(a:OAI.SevenEighths.CenteredMomentDivisorAllocation.Allocation D Finset.univ):
                                      ‖OAI.SevenEighths.CenteredMomentAllocatedDetectorAmplitude.amplitude s D a z‖≤C*p.control R*Z^ε*(1+‖s.t‖)^J*OAI.SevenEighths.CenteredMomentAllocatedDetectorAmplitude.slotControl s*Real.sqrt (OAI.SevenEighths.CenteredMomentExceptionalAmplitudePair.volume s)/
                                        (OAI.SevenEighths.CenteredMomentDivisorRaw.formalReductionFactor D a s.P*Z^(max (r0-Real.logb Z (OAI.SevenEighths.CenteredMomentDivisorRaw.formalReductionFactor D a s.P)) 0)):=by
                                    have hpc := Profiles.control_nonneg p R
                                    obtain ⟨hP,hm,hA,hz,hml,hm2,hcond,hex,hW₁,hW₂,hX₁,hX₂,hY₁,hY₂⟩:=hs
                                    apply OAI.SevenEighths.CenteredMomentExceptionalAmplitudePair.norm_le_of_squared _ _ _ _ _
                                    · exact mul_nonneg (by positivity) (OAI.SevenEighths.CenteredMomentAllocatedDetectorAmplitude.slotControl_nonneg s)
                                    · exact (OAI.SevenEighths.CenteredMomentExceptionalAmplitudePair.volume_pos s).le
                                    · exact s.reduction_pos D a
                                    · positivity
                                    · exact hbound _ _ (p.support 0) (p.support 1)
                                        α s Z hZ hP z hm hA hz hml hm2 hcond hex D a r0 hW₁ hW₂ hX₁ hX₂ hY₁ hY₂
                                  have hpc := Profiles.control_nonneg p R
                                  have hqc := Profiles.control_nonneg q R
                                  apply (mul_le_mul (hpoint ι s p r hs a) (by
                                      apply (hpoint κ v q rRight hv b).trans
                                      apply div_le_div_of_nonneg_left
                                        (mul_nonneg (mul_nonneg (by positivity) (OAI.SevenEighths.CenteredMomentAllocatedDetectorAmplitude.slotControl_nonneg v)) (Real.sqrt_nonneg _))
                                        (v.reduction_pos D b)
                                      exact le_mul_of_one_le_right (v.reduction_pos D b).le (Real.one_le_rpow hZ.le (le_max_right _ _))) (norm_nonneg _) (by
                                    exact div_nonneg (mul_nonneg (mul_nonneg (by positivity)
                                      (OAI.SevenEighths.CenteredMomentAllocatedDetectorAmplitude.slotControl_nonneg s)) (Real.sqrt_nonneg _)) (mul_nonneg (s.reduction_pos D a).le (Real.rpow_nonneg (zero_lt_one.trans hZ).le _)))).trans_eq
                                  rw [←(show 1/(OAI.SevenEighths.CenteredMomentDivisorRaw.formalReductionFactor D a s.P*OAI.SevenEighths.CenteredMomentDivisorRaw.formalReductionFactor D b v.P* Z^(max (r-Real.logb Z (OAI.SevenEighths.CenteredMomentDivisorRaw.formalReductionFactor D a s.P)) 0))= OAI.SevenEighths.CenteredMomentExceptionalAllocationShell.exceptionalWeight s.toSource v.toSource D a b Z r by
                                      have hz:=zero_lt_one.trans hZ
                                      unfold OAI.SevenEighths.CenteredMomentExceptionalAllocationShell.exceptionalWeight
                                      rw [show -Real.logb Z (OAI.SevenEighths.CenteredMomentDivisorRaw.formalReductionFactor D a s.P)-Real.logb Z (OAI.SevenEighths.CenteredMomentDivisorRaw.formalReductionFactor D b v.P)-
                                          max (r-Real.logb Z (OAI.SevenEighths.CenteredMomentDivisorRaw.formalReductionFactor D a s.P)) 0=
                                          -(Real.logb Z (OAI.SevenEighths.CenteredMomentDivisorRaw.formalReductionFactor D a s.P)+Real.logb Z (OAI.SevenEighths.CenteredMomentDivisorRaw.formalReductionFactor D b v.P)+
                                            max (r-Real.logb Z (OAI.SevenEighths.CenteredMomentDivisorRaw.formalReductionFactor D a s.P)) 0) by ring,
                                        Real.rpow_neg hz.le,Real.rpow_add hz,Real.rpow_add hz,
                                        Real.rpow_logb hz hZ.ne' (s.reduction_pos D a),Real.rpow_logb hz hZ.ne' (v.reduction_pos D b)]
                                      exact one_div _), show Z^(2*ε)=(Z^ε)^2 by rw [mul_comm 2 ε,Real.rpow_mul (zero_lt_one.trans hZ).le,Real.rpow_two]]
                                  ring
                              refine ⟨J,Sprofile,hSprofile,?_⟩
                              intro Q hQ
                              obtain ⟨C,hC,hbound⟩:=hJ Q hQ
                              refine ⟨C,hC,?_⟩
                              intro α κ _ _ _ _ s v p q Z r rRight hZ z hs hv D a b
                              rw [←(show OAI.SevenEighths.CenteredMomentExceptionalAllocationShell.exceptionalWeight s.toSource v.toSource D a b Z r= OAI.SevenEighths.CenteredMomentExceptionalAllocationShell.exceptionalWeight s.toSource v.toSource D a b Z (max r 0) by
                                  have hd:0≤Real.logb Z (OAI.SevenEighths.CenteredMomentDivisorRaw.formalReductionFactor D a s.P):=
                                    Real.logb_nonneg hZ (by
                                        have hn (j:Fin 2):(1:ℝ)≤Ideal.absNorm (OAI.SevenEighths.CenteredMomentDivisorRectangle.selectedPlain D a j):=by
                                          exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr
                                            (OAI.SevenEighths.CenteredMomentDivisorExtraction.selectedDivisor_ne_zero D Finset.univ a (Sum.inr j)))
                                        exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (hn 0) (hn 1))
                                          (Finset.one_le_prod₀ (fun i _=>hs.1 i)))
                                  unfold OAI.SevenEighths.CenteredMomentExceptionalAllocationShell.exceptionalWeight
                                  grind)]
                              exact hbound α κ s v p q Z r rRight hZ z hs hv D a b
                          obtain ⟨Cs,hCs,hmass⟩:=show ∃C:ℝ,0<C ∧ ∀ᶠZ:ℝ in atTop,1<Z ∧ ∀(I L:Finset ι)(s:OAI.SevenEighths.CenteredMomentActiveDivisorShell.Source I)(v:OAI.SevenEighths.CenteredMomentActiveDivisorShell.Source L), (∀i:L,v.lo i=lo i) → (∀i:L,v.hi i=hi i) → ∀Ds:Finset (Ideal O),(∀D∈Ds,(moebius D:ℂ)≠0 → (D.absNorm:ℝ)≤Z^Lbound) → ∀r:ℝ,(∑D∈Ds,‖(moebius D:ℂ)‖* ∑a∈s.active D,∑b∈v.active D,OAI.SevenEighths.CenteredMomentExceptionalAllocationShell.exceptionalWeight s v D a b Z r)≤C*Z^(δ-r) by
                              obtain ⟨Cs,hCs,hshell⟩:=show ∃C : ℝ,0<C ∧ ∀(J L : Finset ι) (s : OAI.SevenEighths.CenteredMomentActiveDivisorShell.Source J) (v : OAI.SevenEighths.CenteredMomentActiveDivisorShell.Source L), (∀i:L,v.lo i=lo i) → (∀i:L,v.hi i=hi i) → ∀Ds : Finset (Ideal O),(∀D∈Ds,Squarefree D) → ∀T Z r : ℝ, 1≤T → 1<Z → T≤Z^Lbound → (∀D∈Ds,T≤(Ideal.absNorm D:ℝ)) → (∀D∈Ds,(Ideal.absNorm D:ℝ)<2*T) → (∑D∈Ds,∑a∈s.active D,∑b∈v.active D,OAI.SevenEighths.CenteredMomentExceptionalAllocationShell.exceptionalWeight s v D a b Z r)≤C*Z^((δ/2)-r) by
                                  let ε : ℝ := (δ/2)/(2*(Lbound+1))
                                  have hε : 0<ε := by positivity
                                  have he : 2*Lbound*ε≤(δ/2) := by
                                    have hh : ε*(2*(Lbound+1))=(δ/2) := by grind
                                    nlinarith
                                  obtain ⟨C,hC,hbound⟩ := OAI.SevenEighths.CenteredMomentExceptionalAllocationShell.uniform_subset_shell (ι:=ι) ε hε
                                  let E : ℝ := Real.exp (∑i,OAI.SevenEighths.CenteredMomentSlotRatios.logWindow (lo i) (hi i))
                                  refine ⟨C*2^(2*ε)*E,by positivity,?_⟩
                                  intro J L s v hvlo hvhi Ds hD T Z r hT hZ hTZ hlo hhi
                                  have ht := zero_lt_one.trans_le hT
                                  have hz := zero_lt_one.trans hZ
                                  apply (hbound J L s v Ds hD T Z r hT hZ hlo hhi).trans
                                  calc
                                    _≤_ := mul_le_mul_of_nonneg_left (by
                                        calc
                                          _≤_ :=
                                            Real.rpow_le_rpow_of_exponent_le hZ.le
                                              (sub_le_sub_right (OAI.SevenEighths.CenteredMomentUniformDivisorShell.subset_allowance L v lo hi hvlo hvhi Z hZ) r)
                                          _=_ := by rw [sub_eq_add_neg,Real.rpow_add hz,OAI.SevenEighths.CenteredMomentUniformDivisorShell.numerical_allowance Z _ hZ]) (by positivity)
                                    _=(C*2^(2*ε)*E)*T^(2*ε)*Z^(-r) := by
                                      rw [Real.mul_rpow (by norm_num : 0≤(2:ℝ)) ht.le]; ring
                                    _≤_ :=
                                      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (show T^(2*ε)≤Z^(δ/2) by
                                          apply (Real.rpow_le_rpow ht.le hTZ (by positivity)).trans
                                          rw [←Real.rpow_mul hz.le]
                                          exact Real.rpow_le_rpow_of_exponent_le hZ.le (by nlinarith)) (by positivity)) (by positivity)
                                    _=(C*2^(2*ε)*E)*Z^((δ/2)-r) := by rw [mul_assoc,←Real.rpow_add hz]; rfl
                              obtain ⟨Cn,hCn,hcard⟩:=OAI.SevenEighths.CenteredMomentWholeDivisorShell.selected_card_subpower Lbound (δ/2) hL (by linarith)
                              refine ⟨Cn*Cs,mul_pos hCn hCs,?_⟩
                              filter_upwards [hcard] with Z hZ
                              refine ⟨hZ.1,?_⟩
                              intro I L s v hlo hhi Ds hDs r
                              rw [OAI.SevenEighths.CenteredMomentWholeDivisorShell.sum_norm_moebius_shells]
                              have hz:=zero_lt_one.trans hZ.1
                              have hs (n:ℤ)(hn:n∈OAI.SevenEighths.CenteredMomentWholeDivisorShell.selectedShells Ds):
                                  (∑D∈OAI.SevenEighths.CenteredMomentWholeDivisorShell.shell Ds n,‖(moebius D:ℂ)‖*
                                    ∑a∈s.active D,∑b∈v.active D,OAI.SevenEighths.CenteredMomentExceptionalAllocationShell.exceptionalWeight s v D a b Z r)≤Cs*Z^(δ/2-r):=by
                                have ht:=OAI.SevenEighths.CenteredMomentWholeDivisorShell.selected_scale_bounds Ds (Z^Lbound) hDs n hn
                                apply (Finset.sum_le_sum (fun D hD=>mul_le_of_le_one_left
                                  (Finset.sum_nonneg (fun a _=>Finset.sum_nonneg (fun b _=>Real.rpow_nonneg hz.le _)))
                                  (OAI.SevenEighths.CenteredMomentWholeDivisorShell.moebius_norm_le_one D))).trans
                                exact hshell I L s v hlo hhi _
                                  (fun D hD=>(OAI.SevenEighths.CenteredMomentWholeDivisorShell.shell_member_data Ds n D hD).2.2.1) _ Z r ht.1 hZ.1 ht.2
                                  (fun D hD=>(OAI.SevenEighths.CenteredMomentWholeDivisorShell.shell_member_data Ds n D hD).2.2.2.2.1)
                                  (fun D hD=>(OAI.SevenEighths.CenteredMomentWholeDivisorShell.shell_member_data Ds n D hD).2.2.2.2.2)
                              calc
                                _≤_:=Finset.sum_le_sum hs
                                _=((OAI.SevenEighths.CenteredMomentWholeDivisorShell.selectedShells Ds).card)*(Cs*Z^(δ/2-r)):=by simp
                                _≤_:=
                                  mul_le_mul_of_nonneg_right (hZ.2 Ds hDs) (mul_nonneg hCs.le (Real.rpow_nonneg hz.le _))
                                _=(Cn*Cs)*Z^(δ-r):=by
                                  rw [show δ-r=δ/2+(δ/2-r) by ring,Real.rpow_add hz]
                                  ring
                          refine ⟨J,Sprofile,hSprofile,?_⟩
                          intro Q hQ
                          obtain ⟨Ca,hCa,hpoint⟩:=hJ Q hQ
                          refine ⟨Ca*Cs,mul_pos hCa hCs,?_⟩
                          filter_upwards [hmass] with Z hZ
                          refine ⟨hZ.1,?_⟩
                          intro I L s v p q hlo hhi r rRight rows hs hv Ds hDs
                          have hz:=zero_lt_one.trans hZ.1
                          let A:ℝ:=Ca*(rows.card:ℝ)*Z^(2*ε)*profileMass Sprofile s v p q J
                          have hA:0≤A:=mul_nonneg (by positivity) (profileMass_nonneg Sprofile s v p q J)
                          have hterm (D:Ideal O)(a:CenteredMomentDivisorAllocation.Allocation D Finset.univ)
                              (b:CenteredMomentDivisorAllocation.Allocation D Finset.univ):
                              (∑z∈rows,‖OAI.SevenEighths.CenteredMomentAllocatedDetectorAmplitude.amplitude s D a z‖*‖OAI.SevenEighths.CenteredMomentAllocatedDetectorAmplitude.amplitude v D b z‖)≤
                                A*OAI.SevenEighths.CenteredMomentExceptionalAllocationShell.exceptionalWeight s.toSource v.toSource D a b Z (max r 0):=by
                            calc
                              _≤∑z∈rows,Ca*Z^(2*ε)*profileMass Sprofile s v p q J*
                                  OAI.SevenEighths.CenteredMomentExceptionalAllocationShell.exceptionalWeight s.toSource v.toSource D a b Z (max r 0):=by
                                apply Finset.sum_le_sum
                                intro z hzrow
                                exact (hpoint I L s v p q Z r rRight hZ.1 z (hs z hzrow) (hv z hzrow) D a b).trans_eq
                                  (by dsimp [profileMass];ring)
                              _=_:=by simp only [Finset.sum_const, nsmul_eq_mul];ring
                          calc
                            _≤∑D∈Ds,‖(moebius D:ℂ)‖*
                                ∑a∈s.toSource.active D,∑b∈v.toSource.active D,
                                  A*OAI.SevenEighths.CenteredMomentExceptionalAllocationShell.exceptionalWeight s.toSource v.toSource D a b Z (max r 0):=by
                              apply Finset.sum_le_sum
                              intro D hD
                              apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
                              exact Finset.sum_le_sum (fun a _=>Finset.sum_le_sum (fun b _=>hterm D a b))
                            _=A*(∑D∈Ds,‖(moebius D:ℂ)‖*
                                ∑a∈s.toSource.active D,∑b∈v.toSource.active D,
                                  OAI.SevenEighths.CenteredMomentExceptionalAllocationShell.exceptionalWeight s.toSource v.toSource D a b Z (max r 0)):=by
                              simp only [Finset.mul_sum]
                              apply Finset.sum_congr rfl
                              intro D hD
                              ring
                            _≤_:=mul_le_mul_of_nonneg_left (hZ.2 I L s.toSource v.toSource hlo hhi Ds hDs (max r 0)) hA
                            _=_:=by
                              rw [show 2*ε+δ-max r 0=2*ε+(δ-max r 0) by ring,Real.rpow_add hz]
                              ring
                      refine ⟨J,Sprofile,hSprofile,?_⟩
                      intro Q hQ
                      obtain ⟨C,hC,hCZ⟩:=hJ Q hQ
                      refine ⟨C,hC,?_⟩
                      filter_upwards [hCZ] with Z hZ
                      refine ⟨hZ.1,?_⟩
                      intro I L s v p q hlo hhi r rRight rows hs hv Ds hDs
                      exact (show (∑D∈Ds,‖(moebius D:ℂ)‖*∑z∈rows,‖OAI.SevenEighths.CenteredMomentExceptionalMaskedSource.maskedAmplitude s D z‖*‖OAI.SevenEighths.CenteredMomentExceptionalMaskedSource.maskedAmplitude v D z‖)≤ ∑D∈Ds,‖(moebius D:ℂ)‖*∑a∈s.toSource.active D,∑b∈v.toSource.active D, ∑z∈rows,‖OAI.SevenEighths.CenteredMomentAllocatedDetectorAmplitude.amplitude s D a z‖*‖OAI.SevenEighths.CenteredMomentAllocatedDetectorAmplitude.amplitude v D b z‖ by
                          apply Finset.sum_le_sum
                          intro D hD
                          by_cases hμ:(moebius D:ℂ)=0
                          · simp [hμ]
                          · apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
                            apply OAI.SevenEighths.CenteredMomentExceptionalMaskedSource.paired_masked_le s v D
                            exact CenteredMomentWholeDivisorShell.squarefree_of_moebius_ne_zero D hμ).trans (hZ.2 I L s v p q hlo hhi r rRight rows hs hv Ds hDs)
                  obtain ⟨Km,hKm,hmass⟩:=common_profile_mass (ι:=ι) θ hθ
                  refine ⟨J,Sprofile,hSprofile,?_⟩
                  intro Q hQ
                  obtain ⟨Ka,hKa,hbound⟩:=hJ Q hQ
                  refine ⟨Ka*Km,mul_pos hKa hKm,?_⟩
                  filter_upwards [hbound] with Z hZ
                  refine ⟨hZ.1,?_⟩
                  intro s v p q hlo hhi hsP hvP hsW₁ hsW₂ hvW₁ hvW₂ C D hC hD R seed hR hsC hsD
                    rLeft rRight hsX₁ hsX₂ hsY₁ hsY₂ hvX₁ hvX₂ hvY₁ hvY₂ rows hn hsEx hvEx hsCond hvCond Ds hDs
                  let H:=Ka*rows.card*Z^(2*ε+δ-max (rLeft-Real.logb Z C.absNorm) 0)
                  have hz := zero_lt_one.trans hZ.1
                  have hb (c:OAI.SevenEighths.CenteredMomentCommonAllocationSum.actualAllocations s.pools C)(d:OAI.SevenEighths.CenteredMomentCommonAllocationSum.actualAllocations v.pools D):
                      (∑L∈Ds,‖(moebius L:ℂ)‖*∑z∈rows,
                        ‖OAI.SevenEighths.CenteredMomentExceptionalMaskedSource.maskedAmplitude (commonData s C R c) L z‖*
                          ‖OAI.SevenEighths.CenteredMomentExceptionalMaskedSource.maskedAmplitude (commonData v D R d) L z‖)≤
                        H*profileMass Sprofile (commonData s C R c) (commonData v D R d) p q J:=by
                    apply hZ.2 _ _ (commonData s C R c) (commonData v D R d) p q
                      (fun i=>hlo i.val) (fun i=>hhi i.val)
                      (rLeft-Real.logb Z C.absNorm) (rRight-Real.logb Z D.absNorm) rows
                    · intro z hz
                      exact common_admissible s p C R Q hC.1 hR c Z B rLeft hZ.1 z (hn z hz) hsP
                        (hsEx z hz) (hsCond z hz) hsW₁ hsW₂ hsX₁ hsX₂ hsY₁ hsY₂
                    · intro z hz
                      exact common_admissible v q D R Q hD.1 hR d Z B rRight hZ.1 z (hn z hz) hvP
                        (hvEx z hz) (hvCond z hz) hvW₁ hvW₂ hvX₁ hvX₂ hvY₁ hvY₂
                    · exact hDs
                  apply (show (∑L∈Ds,‖(moebius L:ℂ)‖*∑z∈rows, ‖OAI.SevenEighths.CenteredMomentCommonPairedSource.normalizedColumn s C hC R seed L z‖*‖OAI.SevenEighths.CenteredMomentCommonPairedSource.normalizedColumn v D hD R seed L z‖)≤ ∑B:OAI.SevenEighths.CenteredMomentCommonAllocationSum.actualAllocations s.pools C,∑E:OAI.SevenEighths.CenteredMomentCommonAllocationSum.actualAllocations v.pools D, (‖OAI.SevenEighths.CenteredMomentCommonLinearNormalization.commonScalar s C R B‖*‖OAI.SevenEighths.CenteredMomentCommonLinearNormalization.commonScalar v D R E‖)* ∑L∈Ds,‖(moebius L:ℂ)‖*∑z∈rows, ‖OAI.SevenEighths.CenteredMomentExceptionalMaskedSource.maskedAmplitude (commonData s C R B) L z‖* ‖OAI.SevenEighths.CenteredMomentExceptionalMaskedSource.maskedAmplitude (commonData v D R E) L z‖ by
                      calc
                        _≤_:=
                          Finset.sum_le_sum (fun L hL=>mul_le_mul_of_nonneg_left
                            (show (∑z∈rows,‖OAI.SevenEighths.CenteredMomentCommonPairedSource.normalizedColumn s C hC R seed L z‖*‖OAI.SevenEighths.CenteredMomentCommonPairedSource.normalizedColumn v D hD R seed L z‖)≤ ∑B:OAI.SevenEighths.CenteredMomentCommonAllocationSum.actualAllocations s.pools C,∑E:OAI.SevenEighths.CenteredMomentCommonAllocationSum.actualAllocations v.pools D, (‖OAI.SevenEighths.CenteredMomentCommonLinearNormalization.commonScalar s C R B‖*‖OAI.SevenEighths.CenteredMomentCommonLinearNormalization.commonScalar v D R E‖)* ∑z∈rows,‖OAI.SevenEighths.CenteredMomentExceptionalMaskedSource.maskedAmplitude (commonData s C R B) L z‖* ‖OAI.SevenEighths.CenteredMomentExceptionalMaskedSource.maskedAmplitude (commonData v D R E) L z‖ by
                                calc
                                  _≤_:=by
                                    apply Finset.sum_le_sum
                                    intro z hz
                                    exact mul_le_mul (OAI.SevenEighths.CenteredMomentCommonPairedSource.norm_column s C hC R seed L hsC z)
                                      (OAI.SevenEighths.CenteredMomentCommonPairedSource.norm_column v D hD R seed L hsD z) (norm_nonneg _)
                                      (Finset.sum_nonneg (fun B _=>mul_nonneg (norm_nonneg _) (norm_nonneg _)))
                                  _=_:=by
                                    simp only [Finset.sum_mul,Finset.mul_sum]
                                    rw [Finset.sum_comm]
                                    simp_rw [Finset.sum_comm (s:=rows) (t:=Finset.univ)]
                                    rw [Finset.sum_comm]
                                    grind) (norm_nonneg _))
                        _=_:=by
                          simp only [Finset.mul_sum]
                          rw [Finset.sum_comm]
                          apply Finset.sum_congr rfl
                          intro B hB
                          rw [Finset.sum_comm]
                          grind).trans
                  calc
                    _≤∑c:OAI.SevenEighths.CenteredMomentCommonAllocationSum.actualAllocations s.pools C,∑d:OAI.SevenEighths.CenteredMomentCommonAllocationSum.actualAllocations v.pools D,
                      (‖OAI.SevenEighths.CenteredMomentCommonLinearNormalization.commonScalar s C R c‖*‖OAI.SevenEighths.CenteredMomentCommonLinearNormalization.commonScalar v D R d‖)*
                        (H*profileMass Sprofile (commonData s C R c) (commonData v D R d) p q J):=by
                      apply Finset.sum_le_sum
                      intro c hc
                      exact Finset.sum_le_sum (fun d hd=>mul_le_mul_of_nonneg_left (hb c d)
                        (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
                    _=H*(∑c:OAI.SevenEighths.CenteredMomentCommonAllocationSum.actualAllocations s.pools C,∑d:OAI.SevenEighths.CenteredMomentCommonAllocationSum.actualAllocations v.pools D,
                      (‖OAI.SevenEighths.CenteredMomentCommonLinearNormalization.commonScalar s C R c‖*‖OAI.SevenEighths.CenteredMomentCommonLinearNormalization.commonScalar v D R d‖)*
                        profileMass Sprofile (commonData s C R c) (commonData v D R d) p q J):=by
                      simp only [Finset.mul_sum]
                      apply Finset.sum_congr rfl
                      intro c hc
                      apply Finset.sum_congr rfl
                      intro d hd
                      ring
                    _≤_:=
                      mul_le_mul_of_nonneg_left (hmass Sprofile s v C D R hC.1 hD.1 p q J) (by
                          positivity)
                    _=_:=by ring
              refine ⟨J,Sprofile,hSprofile,?_⟩
              intro Q hQ
              obtain ⟨K,hK,hbound⟩:=hJ Q hQ
              refine ⟨K,hK,?_⟩
              filter_upwards [hbound] with Z hZ
              refine ⟨hZ.1,?_⟩
              intro s v p q hslo hshi hvlo hvhi hsP hvP hsW₁ hsW₂ hvW₁ hvW₂ C D hC hD R seed hR hsC hsD
                rLeft rRight hsX₁ hsX₂ hsY₁ hsY₂ hvX₁ hvX₂ hvY₁ hvY₂ rows hn hsEx hvEx hsCond hvCond Ds hDs
              by_cases hc:max (rRight-Real.logb Z (D.absNorm:ℝ)) 0≤max (rLeft-Real.logb Z C.absNorm) 0
              · rw [max_eq_left hc]
                exact hZ.2 s v p q hvlo hvhi hsP hvP hsW₁ hsW₂ hvW₁ hvW₂ C D hC hD R seed hR hsC hsD
                      rLeft rRight hsX₁ hsX₂ hsY₁ hsY₂ hvX₁ hvX₂ hvY₁ hvY₂ rows hn hsEx hvEx hsCond hvCond Ds hDs
              · rw [max_eq_right (le_of_not_ge hc), show (∑L∈Ds,‖(moebius L:ℂ)‖*∑z∈rows, ‖OAI.SevenEighths.CenteredMomentCommonPairedSource.normalizedColumn s C hC R seed L z‖*‖OAI.SevenEighths.CenteredMomentCommonPairedSource.normalizedColumn v D hD R seed L z‖)= ∑L∈Ds,‖(moebius L:ℂ)‖*∑z∈rows, ‖OAI.SevenEighths.CenteredMomentCommonPairedSource.normalizedColumn v D hD R seed L z‖*‖OAI.SevenEighths.CenteredMomentCommonPairedSource.normalizedColumn s C hC R seed L z‖ by
                    apply Finset.sum_congr rfl
                    intro L hL
                    congr 1
                    exact Finset.sum_congr rfl (fun z hz=>mul_comm _ _)]
                apply (hZ.2 v s q p hslo hshi hvP hsP hvW₁ hvW₂ hsW₁ hsW₂ D C hD hC R seed hR hsD hsC
                      rRight rLeft hvX₁ hvX₂ hvY₁ hvY₂ hsX₁ hsX₂ hsY₁ hsY₂ rows hn hvEx hsEx hvCond hsCond Ds hDs).trans_eq
                rw [mul_comm (D.absNorm:ℝ) C.absNorm]
                unfold profileMass
                ring
          refine ⟨J,Sprofile,hSprofile,?_⟩
          intro Q hQ hQtop hQ72
          obtain ⟨K,hK,hbound⟩:=hJ Q hQ
          let qcost:ℝ:=(Ideal.absNorm (OAI.SevenEighths.CenteredMomentRankinRadical.commonRadical Q Q))^(2/3:ℝ)
          have hqcost:0<qcost:=by
            apply Real.rpow_pos_of_pos
            exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (OAI.SevenEighths.CenteredMomentRankinRadical.commonRadical_ne_zero Q Q))
          refine ⟨K*qcost,mul_pos hK hqcost,?_⟩
          filter_upwards [hbound] with Z hZ
          refine ⟨hZ.1,?_⟩
          intro s v p q hslo hshi hvlo hvhi hsP hvP hsW₁ hsW₂ hvW₁ hvW₂ C D hC hD R seed hR hsC hsD
            rLeft rRight hsX₁ hsX₂ hsY₁ hsY₂ hvX₁ hvX₂ hvY₁ hvY₂ rows hn hsEx hvEx hsCond hvCond
            η₀ χ U hη m hm hml hm2 hex Cr M hCr hN Ds hDs
          have hc:=by
              simpa only [commonPrime_span C D hC] using (OAI.SevenEighths.CenteredMomentFixedQForcingCount.actual_forcing_exceptional_count_fixedQ (commonPrime C D) (by
                  intro P
                  rw [commonPrime_span C D hC P]
                  exact prime_of_normalized_factor _ (Multiset.mem_toFinset.mp (Finset.mem_inter.mp P.property).1)) (by
                  simpa only [commonPrime_span C D hC] using
                    Subtype.val_injective)
                    (leftExponent C D) (rightExponent C D) (nonunitPartitionSet C D U) η₀ χ
                    Q hQ hQtop hQ72 m (OAI.CompletedGauss.primaryGenerator C) hm hml hm2 (show elementCoeff η₀ (OAI.CompletedGauss.primaryGenerator C) ≠ 0 by rwa [←idealCoeff_span η₀ (supported_primaryGenerator_ne_zero C hC),OAI.SevenEighths.CenteredMomentSourceRow.primary_span_supported C hC]) rows hn hex (by
                      intro P _
                      rw [commonPrime_span C D hC P]
                      refine ⟨common_good C D hC P,CanonicalRowCompletion.good_odd_prime_two_not_mem _
                        (common_odd C D hC P),?_⟩
                      rw [OAI.SevenEighths.CenteredMomentSourceRow.primary_span_supported C hC]
                      exact dvd_of_mem_normalizedFactors (Multiset.mem_toFinset.mp (Finset.mem_inter.mp P.property).1)) Z Cr M hZ.1 hCr hN)
          let F:ℝ:=profileMass Sprofile s.toData v.toData p q J*frozenProfile s*frozenProfile v/(C.absNorm*D.absNorm)
          have hF:0≤F:=div_nonneg (mul_nonneg (mul_nonneg (profileMass_nonneg Sprofile _ _ _ _ _) (frozenProfile_nonneg _))
            (frozenProfile_nonneg _)) (by positivity)
          let e:ℝ:=2*ε+δ-max (max (rLeft-Real.logb Z C.absNorm) 0)
            (max (rRight-Real.logb Z D.absNorm) 0)
          let f:ℝ:=(M-4*Real.logb Z (Ideal.absNorm (forcingIdeal (fun P=>P.val)
            (leftExponent C D) (rightExponent C D) (nonunitPartitionSet C D U))))/6
          have hz:=zero_lt_one.trans hZ.1
          apply (hZ.2 s v p q hslo hshi hvlo hvhi hsP hvP hsW₁ hsW₂ hvW₁ hvW₂ C D hC hD R seed hR hsC hsD
                rLeft rRight hsX₁ hsX₂ hsY₁ hsY₂ hvX₁ hvX₂ hvY₁ hvY₂ rows hn hsEx hvEx hsCond hvCond Ds hDs).trans
          calc
            _≤K*(qcost*((768*6^(normalizedFactors Q).toFinset.card*Cr^(1/6:ℝ))*Z^f))*Z^e*
                ((C.absNorm:ℝ)*D.absNorm)^θ*F:=by
              apply mul_le_mul_of_nonneg_right _ hF
              apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by positivity) _)
              apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hz.le _)
              gcongr
            _=_:=by
              rw [show f+2*ε+δ-max (max (rLeft-Real.logb Z C.absNorm) 0)
                  (max (rRight-Real.logb Z D.absNorm) 0)=f+e by ring,Real.rpow_add hz _ _]
              ring
      refine ⟨J,Sprofile,hSprofile,?_⟩
      intro Q hQ hQtop hQ72
      obtain ⟨K,hK,hbound⟩:=hJ Q hQ hQtop hQ72
      refine ⟨K,hK,?_⟩
      filter_upwards [hbound] with Z hZ
      refine ⟨hZ.1,?_⟩
      intro s v p q hslo hshi hlo hhi hsP hvP hsW₁ hsW₂ hvW₁ hvW₂ C D hC hD R seed hR hsC hsD
        rLeft rRight hsX₁ hsX₂ hsY₁ hsY₂ hvX₁ hvX₂ hvY₁ hvY₂ rows hn hsEx hvEx hsCond hvCond
        η₀ χ U hη m hm hml hm2 hex Cr M hCr hN θ₁ θ₂ X Y hX hY Ds hDs
      let F:=K*(768*6^(normalizedFactors Q).toFinset.card*Cr^(1/6:ℝ))*
              Z^((M-4*Real.logb Z (Ideal.absNorm (forcingIdeal (fun P:CommonIndex C D=>P.val)
                (leftExponent C D) (rightExponent C D) (nonunitPartitionSet C D U))))/6+
                2*ε+δ-max (max (rLeft-Real.logb Z (C.absNorm:ℝ)) 0)
                  (max (rRight-Real.logb Z (D.absNorm:ℝ)) 0))*
        ((C.absNorm:ℝ)*D.absNorm)^θ*(frozenProfile s*frozenProfile v/((C.absNorm:ℝ)*D.absNorm))
      have hz:0<Z:=zero_lt_one.trans hZ.1
      have hF:0≤F:=by
        dsimp only [F]
        exact mul_nonneg (by positivity) (div_nonneg
          (mul_nonneg (frozenProfile_nonneg s) (frozenProfile_nonneg v)) (by positivity))
      have hh:=OAI.SevenEighths.CenteredMomentCommonWindowColumn.whole_window_pair s v C D hC hD R seed Ds (fun L=>(moebius L)) rows
        s.η v.η s.t v.t θ₁ θ₂ X Y hX hY logAnnulus logAnnulus
        logAnnulus_compact logAnnulus_compact logAnnulus_smooth logAnnulus_smooth
        J J (F*mass Sprofile s v p q s.t v.t θ₁ θ₂ J)
        (mul_nonneg hF (mass_nonneg Sprofile s v p q s.t v.t θ₁ θ₂ J)) ?_
      · simpa only [F,pow_two,mul_assoc] using hh
      intro u w
      have hb:=hZ.2 (withHeight s s.η (s.t+2*Real.pi*(u-θ₁)))
        (withHeight v v.η (v.t+2*Real.pi*(w-θ₂))) p q hslo hshi hlo hhi hsP hvP hsW₁ hsW₂ hvW₁ hvW₂
        C D hC hD R seed hR hsC hsD rLeft rRight hsX₁ hsX₂ hsY₁ hsY₂ hvX₁ hvX₂ hvY₁ hvY₂
        rows hn hsEx hvEx hsCond hvCond η₀ χ U hη m hm hml hm2 hex Cr M hCr hN Ds hDs
      have hm:=shifted_mass Sprofile s v s.η v.η p q s.t v.t θ₁ θ₂ u w J
      apply hb.trans
      calc
        _=F*profileMass Sprofile (withHeight s s.η (s.t+2*Real.pi*(u-θ₁))).toData
            (withHeight v v.η (v.t+2*Real.pi*(w-θ₂))).toData p q J:=by
          dsimp only [F,frozenProfile,withHeight]
          ring
        _≤_:=
          mul_le_mul_of_nonneg_left hm hF
        _=_:=by ring
  refine ⟨J,Sprofile,hSprofile,?_⟩
  intro Q hQ hQtop hQ72
  obtain ⟨K,hK,hbound⟩:=hJ Q hQ hQtop hQ72
  refine ⟨K,hK,?_⟩
  filter_upwards [hbound] with Z hZ
  refine ⟨hZ.1,?_⟩
  intro s p hlo hhi hP hW₁ hW₂ C D hC hD R seed hR hsC hsD r hX₁ hX₂ hY₁ hY₂
    τ₁ τ₂ χ ξ A hτ₁ hτ₂ rows hn hex₁ hex₂ hcond₁ hcond₂ η₀ χ₀ U hη m hm hml hm2 hex Cr M hCr hN X Y hX hY Ds hDs w
  have hb:=hZ.2 (withHeight s τ₁ s.t) (withHeight s (reflected τ₂) s.t) p p hlo hhi hlo hhi
    hP hP hW₁ hW₂ hW₁ hW₂ C D hC hD R seed hR hsC hsD r r
    hX₁ hX₂ hY₁ hY₂ hX₁ hX₂ hY₁ hY₂ rows hn hex₁ (by
        intro z hz
        exact (show CenteredExceptionalProfile.FixedInducingRow τ₂ Q fixedBadMask 1 (-z) ↔ CenteredExceptionalProfile.FixedInducingRow (reflected τ₂) Q fixedBadMask 1 z by
            unfold CenteredExceptionalProfile.FixedInducingRow
            simp_rw [←reflected_row τ₂ fixedBadMask 1 z _ (dvd_mul_right _ _) (dvd_mul_left _ _)]).mp (hex₂ z hz)) hcond₁ hcond₂ η₀ χ₀ U hη m hm hml hm2 hex Cr M hCr hN w (-w) X Y hX hY Ds hDs
  simp only [window_withHeight] at hb
  rw [CenteredMomentCommonExceptionalSymmetry.same_raw_better_cap] at hb
  rw [originalPair,original_pair s s.η τ₁ τ₂ χ ξ A C D hC hD R seed s.t w X Y Ds rows hτ₁ hτ₂]
  apply (mul_le_mul_of_nonneg_left hb (volume_pos s.toData).le).trans
  have hm:=mass_phase Sprofile s s p p w J
  let F:=volume s.toData*(K*(768*6^(normalizedFactors Q).toFinset.card*Cr^(1/6:ℝ))*
          Z^((M-4*Real.logb Z (Ideal.absNorm (forcingIdeal (fun P:CommonIndex C D=>P.val)
            (leftExponent C D) (rightExponent C D) (nonunitPartitionSet C D U))))/6+
            2*ε+δ-max (r-min (Real.logb Z (C.absNorm:ℝ)) (Real.logb Z (D.absNorm:ℝ))) 0)*
    ((C.absNorm:ℝ)*D.absNorm)^θ*(frozenProfile s*frozenProfile s/((C.absNorm:ℝ)*D.absNorm)))*
    (∫u:ℝ,(1+‖u‖)^J*‖columnDensity logAnnulus logAnnulus_compact logAnnulus_smooth u‖)^2
  have hz:0<Z:=zero_lt_one.trans hZ.1
  have hF:0≤F:=by
    dsimp only [F]
    exact mul_nonneg (mul_nonneg (volume_pos s.toData).le
      (mul_nonneg (by positivity) (div_nonneg (mul_nonneg (frozenProfile_nonneg s) (frozenProfile_nonneg s))
        (by positivity)))) (sq_nonneg _)
  calc
    _=F*mass Sprofile s s p p s.t s.t w (-w) J:=by
      dsimp only [F,frozenProfile,withHeight,CenteredMomentFiniteProfileExceptionalCommon.mass,
        CenteredMomentAllocatedDetectorAmplitude.slotControl,CenteredMomentExceptionalAmplitudePair.volume]
      ring
    _≤F*((1+2*Real.pi)^(4*J)*profileMass Sprofile s.toData s.toData p p J*(1+‖w‖)^(2*J)):=
      mul_le_mul_of_nonneg_left hm hF
    _=_:=by ring
