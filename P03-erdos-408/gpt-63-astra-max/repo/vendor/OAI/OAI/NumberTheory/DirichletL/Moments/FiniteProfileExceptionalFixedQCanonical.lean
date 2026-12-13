module

public import OAI.NumberTheory.DirichletL.Moments.FiniteProfileExceptionalCommonSymmetry

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentFiniteProfileExceptionalFixedQ
open scoped Classical
open Filter HeckeFamily CanonicalQuadraticSieve ConcretePrimeRowBridge UniqueFactorizationMonoid
open CenteredMomentCanonicalFirst CenteredMomentSecondCanonical
open CenteredMomentSecondCanonicalNonunit CenteredMomentForcing CenteredMomentChildRows
open CenteredMomentCommonRadialData CenteredMomentCommonPairedSource
open CenteredMomentCommonExceptionalCost CenteredMomentSecondHeightFamily
open CenteredMomentFiniteProfileExceptional CenteredMomentFiniteProfileExceptionalCommon
open CenteredMomentFixedQForcingCount CenteredMomentRankinRadical
universe u
variable {ι:Type u} [Fintype ι] [DecidableEq ι]

theorem actual_common_canonical_bound (wlo whi:ℝ)(hwlo:0<wlo)(hwhi:0≤whi)(lo hi:ι→ℝ)(ε δ θ B Lbound:ℝ)
    (hε:0<ε)(hδ:0<δ)(hθ:0<θ)(hB:0≤B)(hL:0≤Lbound):
    ∃J:ℕ,∃Sprofile:Finset (ℕ×ℕ),(0,0)∈Sprofile ∧ ∀Q:HeckeIdeal,Q≠0 → Q≠⊤ → Q≤⟮(72:HeckeO)⟯ → ∃K:ℝ,0<K ∧ ∀ᶠZ:ℝ in atTop,1<Z ∧
      ∀(s v:Input ι)(p q:Profiles wlo whi),(∀i,s.lo i=lo i) → (∀i,s.hi i=hi i) →
      (∀i,v.lo i=lo i) → (∀i,v.hi i=hi i) →
      (∀i,1≤s.P i) → (∀i,1≤v.P i) →
      s.W₁=p.profile 0 → s.W₂=p.profile 1 → v.W₁=q.profile 0 → v.W₂=q.profile 1 →
      ∀(C D:HeckeIdeal)(hC:Supported C)(hD:Supported D)(R seed:HeckeIdeal),R≠0 → seed∣C → seed∣D →
      ∀rLeft rRight:ℝ,
      Z^rLeft≤s.X₁ → Z^rLeft≤s.X₂ → Z^rLeft≤s.Y₁ → Z^rLeft≤s.Y₂ →
      Z^rRight≤v.X₁ → Z^rRight≤v.X₂ → Z^rRight≤v.Y₁ → Z^rRight≤v.Y₂ →
      ∀rows:Finset HeckeO,(∀z∈rows,z≠0) →
      (∀z∈rows,CenteredExceptionalProfile.FixedInducingRow s.η Q fixedBadMask 1 z) →
      (∀z∈rows,CenteredExceptionalProfile.FixedInducingRow v.η Q fixedBadMask 1 z) →
      (∀z∈rows,(s.η.modulus.absNorm*⟮(fixedBadMask:HeckeO)⟯.absNorm*
        ⟮(72:HeckeO)⟯.absNorm*(R.absNorm*C.absNorm)*⟮z⟯.absNorm:ℝ)≤Z^B) →
      (∀z∈rows,(v.η.modulus.absNorm*⟮(fixedBadMask:HeckeO)⟯.absNorm*
        ⟮(72:HeckeO)⟯.absNorm*(R.absNorm*D.absNorm)*⟮z⟯.absNorm:ℝ)≤Z^B) →
      ∀(η₀:Character)(χ:RayFourExpansion.RayCharacter)(U:Finset <| CommonIndex C D),
      idealCoeff η₀ C≠0 →
      ∀m:HeckeO,m≠0 → goodLambda∣m → (2:HeckeO)∣m →
      (∀z∈rows,CenteredExceptionalProfile.FixedInducingRow (childCharacter η₀ χ) Q m
        (commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U) z) →
      ∀Cr M:ℝ,0≤Cr → (∀z∈rows,𝒩 ⟮z⟯≤Cr*Z^M) →
      ∀Ds:HeckeIdeals,(∀L∈Ds,(moebius L:ℂ)≠0 → 𝒩 L≤Z^Lbound) →
      (∑L∈Ds,‖(moebius L:ℂ)‖*∑z∈rows,
        ‖normalizedColumn s C hC R seed L z‖*‖normalizedColumn v D hD R seed L z‖)≤
        K*(768*(6:ℝ)^(normalizedFactors Q).toFinset.card*Cr ^ᵣ (1/6))*
          Z^((M-4*Real.logb Z 𝒩 (forcingIdeal (fun P:CommonIndex C D=>P.val)
            (leftExponent C D) (rightExponent C D) <| nonunitPartitionSet C D U))/6+2*ε+δ-max (max (rLeft-Real.logb Z 𝒩 C) 0)
            (max (rRight-Real.logb Z 𝒩 D) 0))*
          (𝒩 C*D.absNorm)^θ*
          (profileMass Sprofile s.toData v.toData p q J*frozenProfile s*frozenProfile v/
            (𝒩 C*D.absNorm)) :=by
  obtain ⟨J,Sprofile,hSprofile,hJ⟩:=actual_common_better_side wlo whi hwlo hwhi lo hi ε δ θ B Lbound hε hδ hθ hB hL
  refine ⟨J,Sprofile,hSprofile,?_⟩
  intro Q hQ hQtop hQ72
  obtain ⟨K,hK,hbound⟩:=hJ Q hQ
  let qcost :=𝒩 (commonRadical Q Q) ^ᵣ (2/3)
  refine ⟨K*qcost,mul_pos hK <| by
    apply Real.rpow_pos_of_pos
    exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr <| commonRadical_ne_zero Q Q,?_⟩
  filter_upwards [hbound] with Z hZ
  refine ⟨hZ.1,?_⟩
  intro s v p q hslo hshi hvlo hvhi hsP hvP hsW₁ hsW₂ hvW₁ hvW₂ C D hC hD R seed hR hsC hsD
    rLeft rRight hsX₁ hsX₂ hsY₁ hsY₂ hvX₁ hvX₂ hvY₁ hvY₂ rows hn hsEx hvEx hsCond hvCond
    η₀ χ U hη m hm hml hm2 hex Cr M hCr hN Ds hDs
  have hc:=actual_canonical_exceptional_count_fixedQ η₀ χ C D hC U Q hQ hQtop hQ72 hη
    m hm hml hm2 rows hn hex Z Cr M hZ.1 hCr hN
  have hb:=hZ.2 s v p q hslo hshi hvlo hvhi hsP hvP hsW₁ hsW₂ hvW₁ hvW₂ C D hC hD R seed hR hsC hsD
    rLeft rRight hsX₁ hsX₂ hsY₁ hsY₂ hvX₁ hvX₂ hvY₁ hvY₂ rows hn hsEx hvEx hsCond hvCond Ds hDs
  let F :=profileMass Sprofile s.toData v.toData p q J*frozenProfile s*frozenProfile v/(𝒩 C*D.absNorm)
  have hF:0≤F:=div_nonneg (mul_nonneg (mul_nonneg (profileMass_nonneg Sprofile _ _ _ _ _) <| frozenProfile_nonneg _)
    <| frozenProfile_nonneg _) <| by positivity
  let e :=2*ε+δ-max (max (rLeft-Real.logb Z 𝒩 C) 0)
    (max (rRight-Real.logb Z 𝒩 D) 0)
  let f :=(M-4*Real.logb Z 𝒩 (forcingIdeal (fun P =>P.val)
    (leftExponent C D) (rightExponent C D) <| nonunitPartitionSet C D U))/6
  have hz:=zero_lt_one.trans hZ.1
  apply hb.trans
  calc
    _≤K*(qcost*(768*(6:ℝ)^(normalizedFactors Q).toFinset.card*Cr ^ᵣ (1/6)*Z^f))*Z^e*
        (𝒩 C*D.absNorm)^θ*F:=by
      apply mul_le_mul_of_nonneg_right _ hF
      apply mul_le_mul_of_nonneg_right _ <| Real.rpow_nonneg (by positivity) _
      apply mul_le_mul_of_nonneg_right _ <| Real.rpow_nonneg hz.le _
      exact mul_le_mul_of_nonneg_left hc hK.le
    _=_:=by
      have hpow:Z^(f+e)=Z^f*Z^e:=Real.rpow_add hz _ _
      change K*(qcost*(768*(6:ℝ)^(normalizedFactors Q).toFinset.card*Cr ^ᵣ (1/6)*Z^f))*Z^e*
        (𝒩 C*D.absNorm)^θ*F=K*qcost*(768*(6:ℝ)^(normalizedFactors Q).toFinset.card*Cr ^ᵣ (1/6))*
        Z^(f+2*ε+δ-max (max (rLeft-Real.logb Z 𝒩 C) 0)
          (max (rRight-Real.logb Z 𝒩 D) 0))*(𝒩 C*D.absNorm)^θ*F
      rw [show f+2*ε+δ-max (max (rLeft-Real.logb Z 𝒩 C) 0)
          (max (rRight-Real.logb Z 𝒩 D) 0)=f+e by ring,hpow]
      ring

end OAI.SevenEighths.CenteredMomentFiniteProfileExceptionalFixedQ
