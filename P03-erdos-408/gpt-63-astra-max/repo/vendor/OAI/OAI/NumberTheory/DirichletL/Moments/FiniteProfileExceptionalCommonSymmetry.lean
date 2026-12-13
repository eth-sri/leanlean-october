module

public import OAI.NumberTheory.DirichletL.Moments.CommonExceptionalMass
public import OAI.NumberTheory.DirichletL.Moments.FiniteProfileExceptionalCommonGates

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentFiniteProfileExceptionalCommon

section
open scoped Classical
open HeckeFamily CenteredMomentCommonLinearNormalization CenteredMomentCommonRadialData
open CenteredMomentCommonExceptionalCost CenteredMomentCommonAllocationSum
open CenteredMomentAllocatedDetectorAmplitude CenteredMomentCommonExceptionalMass
open CenteredMomentFiniteProfileExceptional
variable {ι:Type*} [Fintype ι] [DecidableEq ι] {wlo whi:ℝ}

lemma common_pair_profile_bound (Sprofile:Finset (ℕ×ℕ)) (s v:Input ι)(C D R:HeckeIdeal)(hC:C≠0)(hD:D≠0)
    (B:actualAllocations s.pools C)(E:actualAllocations v.pools D)(p q:Profiles wlo whi)(J:ℕ):
    ‖commonScalar s C R B‖*‖commonScalar v D R E‖*
      profileMass Sprofile (commonData s C R B) (commonData v D R E) p q J≤
        profileMass Sprofile s.toData v.toData p q J*frozenProfile s*frozenProfile v/
          (𝒩 C*Ideal.absNorm D):=by
  have hs:=scalar_profile_volume s C R hC B
  have hprod:=mul_le_mul hs (scalar_profile_volume v D R hD E)
    (mul_nonneg (mul_nonneg (norm_nonneg _) <| slotControl_nonneg _) <| Real.sqrt_nonneg _)
    <| div_nonneg (mul_nonneg (mul_nonneg (slotControl_nonneg _) <| frozenProfile_nonneg _)
      <| Real.sqrt_nonneg _) <| Nat.cast_nonneg _
  convert (mul_le_mul_of_nonneg_left hprod
    <| show 0≤p.control Sprofile*q.control Sprofile*(1+‖s.t‖)^J*(1+‖v.t‖)^J from
      mul_nonneg (mul_nonneg (mul_nonneg (Profiles.control_nonneg p Sprofile)
        <| Profiles.control_nonneg q Sprofile) <| by positivity) (by positivity)) using 1 <;> dsimp only [profileMass,commonData] <;> ring

theorem common_profile_mass (δ:ℝ)(hδ:0<δ):
    ∃K:ℝ,0<K ∧ ∀(Sprofile:Finset (ℕ×ℕ))(s v:Input ι)(C D R:HeckeIdeal),C≠0 → D≠0 → ∀(p q:Profiles wlo whi)(J:ℕ),
      (∑B:actualAllocations s.pools C,∑E:actualAllocations v.pools D,
        ‖commonScalar s C R B‖*‖commonScalar v D R E‖*
          profileMass Sprofile (commonData s C R B) (commonData v D R E) p q J)≤
        K*(𝒩 C*Ideal.absNorm D)^δ*
          (profileMass Sprofile s.toData v.toData p q J*frozenProfile s*frozenProfile v/
            (𝒩 C*Ideal.absNorm D)):=by
  obtain ⟨K,hK,hcard⟩:=actualAllocations_small_power (ι:=ι⊕Fin 2) δ hδ
  refine ⟨K^2,sq_pos_of_pos hK,?_⟩
  intro Sprofile s v C D R hC hD p q J
  let A:=profileMass Sprofile s.toData v.toData p q J*frozenProfile s*frozenProfile v/
    (𝒩 C*Ideal.absNorm D)
  calc
    _ ≤ (actualAllocations s.pools C |>.card:ℝ)*(actualAllocations v.pools D |>.card:ℝ)*A :=
      le_of_le_of_eq (Finset.sum_le_sum fun B _=>Finset.sum_le_sum fun E _=>common_pair_profile_bound Sprofile s v C D R hC hD B E p q J) <| by
      simp <;> ring
    _ ≤ _ :=
      le_of_le_of_eq (mul_le_mul_of_nonneg_right (mul_le_mul (hcard s.pools C hC) (hcard v.pools D hD)
        (Nat.cast_nonneg _) <| mul_nonneg hK.le <| Real.rpow_nonneg (Nat.cast_nonneg _) _) <| div_nonneg (mul_nonneg (mul_nonneg (profileMass_nonneg Sprofile _ _ _ _ _)
          <| frozenProfile_nonneg _) <| frozenProfile_nonneg _) <| mul_nonneg (Nat.cast_nonneg _) <| Nat.cast_nonneg _) <| by
      rw [Real.mul_rpow (Nat.cast_nonneg _) <| Nat.cast_nonneg _]
      ring

end
open scoped Classical
open Filter HeckeFamily CanonicalQuadraticSieve UniqueFactorizationMonoid
open CenteredMomentCommonRadialData CenteredMomentCommonAllocationSum
open CenteredMomentCommonLinearNormalization CenteredMomentCommonPairedSource
open CenteredMomentCommonExceptionalCost CenteredMomentExceptionalMaskedSource
open CenteredMomentSecondHeightFamily CenteredMomentFiniteProfileExceptional
universe u
variable {ι:Type u} [Fintype ι] [DecidableEq ι]

variable (wlo whi:ℝ) (hwlo:0<wlo) (hwhi:0≤whi) (lo hi:ι→ℝ) (ε δ θ B Lbound:ℝ) (hε:0<ε) (hδ:0<δ)
  (hθ:0<θ) (hB:0≤B) (hL:0≤Lbound)
include hwlo hwhi hε hδ hθ hB hL

theorem actual_common_exceptional :
    ∃J:ℕ,∃Sprofile:Finset (ℕ×ℕ),(0,0)∈Sprofile ∧ ∀Q:HeckeIdeal,Q≠0 → ∃K:ℝ,0<K ∧ ∀ᶠZ:ℝ in atTop,1<Z ∧
      ∀(s v:Input ι)(p q:Profiles wlo whi),(∀i,v.lo i=lo i) → (∀i,v.hi i=hi i) →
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
      ∀Ds:HeckeIdeals,(∀L∈Ds,(moebius L:ℂ)≠0 → 𝒩 L≤Z^Lbound) →
      (∑L∈Ds,‖(moebius L:ℂ)‖*∑z∈rows,
        ‖normalizedColumn s C hC R seed L z‖*‖normalizedColumn v D hD R seed L z‖)≤
        K*(rows.card:ℝ)*Z^(2*ε+δ-max (rLeft-Real.logb Z 𝒩 C) 0)*
          (𝒩 C*D.absNorm)^θ*
          (profileMass Sprofile s.toData v.toData p q J*frozenProfile s*frozenProfile v/
            (𝒩 C*D.absNorm)):=by
  obtain ⟨J,Sprofile,hSprofile,hJ⟩:=actual_masked_asymmetric wlo whi hwlo hwhi lo hi ε δ B Lbound hε hδ hB hL
  obtain ⟨Km,hKm,hmass⟩:=common_profile_mass (ι:=ι) θ hθ
  refine ⟨J,Sprofile,hSprofile,?_⟩
  intro Q hQ
  obtain ⟨Ka,hKa,hbound⟩:=hJ Q hQ
  refine ⟨Ka*Km,mul_pos hKa hKm,?_⟩
  filter_upwards [hbound] with Z hZ
  refine ⟨hZ.1,?_⟩
  intro s v p q hlo hhi hsP hvP hsW₁ hsW₂ hvW₁ hvW₂ C D hC hD R seed hR hsC hsD
    rLeft rRight hsX₁ hsX₂ hsY₁ hsY₂ hvX₁ hvX₂ hvY₁ hvY₂ rows hn hsEx hvEx hsCond hvCond Ds hDs
  let H:=Ka*(rows.card:ℝ)*Z^(2*ε+δ-max (rLeft-Real.logb Z 𝒩 C) 0)
  have hz :=zero_lt_one.trans hZ.1
  have hH:0≤H:=by dsimp [H];positivity
  have hb (c:actualAllocations s.pools C)(d:actualAllocations v.pools D):
      (∑L∈Ds,‖(moebius L:ℂ)‖*∑z∈rows,
        ‖maskedAmplitude (commonData s C R c) L z‖*
          ‖maskedAmplitude (commonData v D R d) L z‖)≤
        H*profileMass Sprofile (commonData s C R c) (commonData v D R d) p q J:=by
    apply hZ.2 _ _ (commonData s C R c) (commonData v D R d) p q
      (fun i=>hlo i.val) (fun i=>hhi i.val)
      (rLeft-Real.logb Z 𝒩 C) (rRight-Real.logb Z 𝒩 D) rows
    · intro z hz
      exact common_admissible s p C R Q hC.1 hR c Z B rLeft hZ.1 z (hn z hz) hsP
        (hsEx z hz) (hsCond z hz) hsW₁ hsW₂ hsX₁ hsX₂ hsY₁ hsY₂
    · intro z hz
      exact common_admissible v q D R Q hD.1 hR d Z B rRight hZ.1 z (hn z hz) hvP
        (hvEx z hz) (hvCond z hz) hvW₁ hvW₂ hvX₁ hvX₂ hvY₁ hvY₂
    · exact hDs
  apply whole_paired_columns s v C D hC hD R seed hsC hsD Ds rows |>.trans
  calc
    _≤∑c:actualAllocations s.pools C,∑d:actualAllocations v.pools D,
      ‖commonScalar s C R c‖*‖commonScalar v D R d‖*
        (H*profileMass Sprofile (commonData s C R c) (commonData v D R d) p q J):=by
      apply Finset.sum_le_sum
      intro c hc
      exact Finset.sum_le_sum fun d hd=>mul_le_mul_of_nonneg_left (hb c d)
        <| mul_nonneg (norm_nonneg _) <| norm_nonneg _
    _ ≤ H*(Km*(𝒩 C*D.absNorm)^θ*
      (profileMass Sprofile s.toData v.toData p q J*frozenProfile s*frozenProfile v/
        (𝒩 C*D.absNorm))) :=
      le_of_eq_of_le (by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c hc
      apply Finset.sum_congr rfl
      intro d hd
      ring) <| mul_le_mul_of_nonneg_left (hmass Sprofile s v C D R hC.1 hD.1 p q J) hH
    _=_:=by ring

theorem actual_common_better_side :
    ∃J:ℕ,∃Sprofile:Finset (ℕ×ℕ),(0,0)∈Sprofile ∧ ∀Q:HeckeIdeal,Q≠0 → ∃K:ℝ,0<K ∧ ∀ᶠZ:ℝ in atTop,1<Z ∧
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
      ∀Ds:HeckeIdeals,(∀L∈Ds,(moebius L:ℂ)≠0 → 𝒩 L≤Z^Lbound) →
      (∑L∈Ds,‖(moebius L:ℂ)‖*∑z∈rows,
        ‖normalizedColumn s C hC R seed L z‖*‖normalizedColumn v D hD R seed L z‖)≤
        K*(rows.card:ℝ)*Z^(2*ε+δ-max (max (rLeft-Real.logb Z 𝒩 C) 0)
            (max (rRight-Real.logb Z 𝒩 D) 0))*
          (𝒩 C*D.absNorm)^θ*
          (profileMass Sprofile s.toData v.toData p q J*frozenProfile s*frozenProfile v/
            (𝒩 C*D.absNorm)) :=by
  obtain ⟨J,Sprofile,hSprofile,hJ⟩:=actual_common_exceptional wlo whi hwlo hwhi lo hi ε δ θ B Lbound hε hδ hθ hB hL
  refine ⟨J,Sprofile,hSprofile,?_⟩
  intro Q hQ
  obtain ⟨K,hK,hbound⟩:=hJ Q hQ
  refine ⟨K,hK,?_⟩
  filter_upwards [hbound] with Z hZ
  refine ⟨hZ.1,?_⟩
  intro s v p q hslo hshi hvlo hvhi hsP hvP hsW₁ hsW₂ hvW₁ hvW₂ C D hC hD R seed hR hsC hsD
    rLeft rRight hsX₁ hsX₂ hsY₁ hsY₂ hvX₁ hvX₂ hvY₁ hvY₂ rows hn hsEx hvEx hsCond hvCond Ds hDs
  have hl:=hZ.2 s v p q hvlo hvhi hsP hvP hsW₁ hsW₂ hvW₁ hvW₂ C D hC hD R seed hR hsC hsD
    rLeft rRight hsX₁ hsX₂ hsY₁ hsY₂ hvX₁ hvX₂ hvY₁ hvY₂ rows hn hsEx hvEx hsCond hvCond Ds hDs
  have hr:=hZ.2 v s q p hslo hshi hvP hsP hvW₁ hvW₂ hsW₁ hsW₂ D C hD hC R seed hR hsD hsC
    rRight rLeft hvX₁ hvX₂ hvY₁ hvY₂ hsX₁ hsX₂ hsY₁ hsY₂ rows hn hvEx hsEx hvCond hsCond Ds hDs
  by_cases hc:max (rRight-Real.logb Z 𝒩 D) 0≤max (rLeft-Real.logb Z 𝒩 C) 0
  · rw [max_eq_left hc]
    exact hl
  · rw [max_eq_right <| le_of_not_ge hc]
    have hswap:(∑L∈Ds,‖(moebius L:ℂ)‖*∑z∈rows,
        ‖normalizedColumn s C hC R seed L z‖*‖normalizedColumn v D hD R seed L z‖)=
      ∑L∈Ds,‖(moebius L:ℂ)‖*∑z∈rows,
        ‖normalizedColumn v D hD R seed L z‖*‖normalizedColumn s C hC R seed L z‖:=by
      apply Finset.sum_congr rfl
      intro L hL
      congr 1
      exact Finset.sum_congr rfl fun z hz=>mul_comm _ _
    rw [hswap]
    apply hr.trans_eq
    rw [mul_comm 𝒩 D 𝒩 C]
    unfold profileMass
    ring

end OAI.SevenEighths.CenteredMomentFiniteProfileExceptionalCommon
