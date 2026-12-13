module

public import OAI.NumberTheory.DirichletL.Moments.WholeDivisorShell
public import OAI.NumberTheory.DirichletL.Moments.SecondBlockSupport
public import OAI.NumberTheory.DirichletL.Moments.DetectorPlainSource
public import OAI.NumberTheory.DirichletL.Moments.CommonLiveHeight

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentMobiusHarmonicMass
open scoped Classical
open Filter CenteredMomentWholeDivisorShell CenteredMomentSectorLocalization
open CenteredMomentDivisorBoundary UniqueFactorizationMonoid

lemma shell_mass (Ds:EisIdeals) (n:ℤ) (hn:n∈selectedShells Ds) :
    (∑D∈shell Ds n,‖(moebius D:ℂ)‖/𝒩 D)≤256 := by
  have ht :=
    selected_scale_bounds Ds (∑D∈Ds,𝒩 D)
      (fun D hD _=>Finset.single_le_sum (fun D _=>Nat.cast_nonneg _) hD) n hn |>.1
  have htp :=zero_lt_one.trans_le ht
  have hcard:=divisor_dyad_card (shell Ds n) (dyadicScale n) ht
    (fun D hd=>shell_member_data Ds n D hd |>.2.2.2.1)
    fun D hd=>shell_member_data Ds n D hd |>.2.2.2.2.2
  calc
    _≤∑D∈shell Ds n,1/dyadicScale n:=by
      apply Finset.sum_le_sum
      intro D hd
      exact div_le_div₀ (by norm_num) (moebius_norm_le_one D) htp (shell_member_data Ds n D hd).2.2.2.2.1
    _ ≤ 256 := le_of_eq_of_le (by simp [div_eq_mul_inv]) <| div_le_iff₀ htp |>.mpr hcard

theorem full_mass_subpower (B δ:ℝ) (hB:0≤B) (hδ:0<δ) :
    ∃C:ℝ,0<C ∧ ∀ᶠZ:ℝ in atTop,1<Z ∧ ∀Ds:EisIdeals,
      (∀D∈Ds,(moebius D:ℂ)≠0 → 𝒩 D≤Z^B) →
      (∑D∈Ds,‖(moebius D:ℂ)‖/𝒩 D)≤C*Z^δ := by
  obtain ⟨C,hC,hbound⟩:=selected_card_subpower B δ hB hδ
  refine ⟨256*C,by positivity,?_⟩
  filter_upwards [hbound] with Z hZ
  refine ⟨hZ.1,?_⟩
  intro Ds hn
  have he:=sum_norm_moebius_shells Ds fun D=>1/𝒩 D
  simp only [mul_one_div] at he
  rw [he]
  calc
    _≤_:=Finset.sum_le_sum <| shell_mass Ds
    _ ≤ C*Z^δ*256 :=
      le_of_eq_of_le (by simp) <| mul_le_mul_of_nonneg_right (hZ.2 Ds hn) <| by norm_num
    _=_:=by ring

end OAI.SevenEighths.CenteredMomentMobiusHarmonicMass

namespace OAI.SevenEighths.CenteredMomentSecondSquarefreeBlock
open scoped Classical SchwartzMap ContDiff
open HeckeFamily CanonicalQuadraticSieve CanonicalRowCompletion CompletedGauss
open CenteredMomentSecondSectorColumns CenteredMomentSecondCanonical CenteredMomentCanonicalFirst
open CenteredMomentSecondCanonicalNonunit CenteredMomentSecondCanonicalScalar
open CenteredMomentLogDyadic CenteredMomentSmooth CenteredMomentSupport
open CenteredMomentRestrictedEnergy CenteredMomentMobiusRegroup CenteredMomentHeckeColumnWindow
open CenteredMomentSectorLocalization RayFourExpansion CenteredMomentSecondWindowBudget
open CenteredMomentRestrictedSource CenteredMomentFirstSectors

theorem actual_block_from_squarefree_source (W : 𝒮ℂ) (decay J₁ J₂ : ℕ) :
    ∃B:ℝ,0≤B ∧ ∀r:ℝ,0<r →
      ∀(η:Character) (τ:RayCharacter→Character) (t:ℝ) (S:EisIdeals) (β:EisIdeal→ℂ)
        (C D:EisIdeal) (hC:Supported C) (hD:Supported D),
      primeSupport C=primeSupport D → ∀U:Finset <| CommonIndex C D,
      let A:=commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U
      (∀χ:RayCharacter,∀I:EisIdeal,Supported I → IsCoprime C I ∨ IsCoprime D I → ∀v:ℝ,
        heightCoeff (τ χ) v I=heightCoeff η v I*idealRowHom A I*rayCharacter χ (primaryGenerator I)) →
      ∀(R:ℝ) (rows:Finset Eis) (ρ x:Eis→ℝ) (X Y:ℝ),0<X → 0<Y →
      ∀(Q:EisIdeal) (m:Eis) (χ₀:RayCharacter),Q≤⟮(72:Eis)⟯ →
      ConcretePrimeRowBridge.goodLambda∣m → (2:Eis)∣m →
      (∀z∈rows,nonexceptional η χ₀ Q m A z) →
      ∀(Φ:𝒮ℂ) (H:ℝ),0<H →
      (∀z:Eis,0≤(Φ <| normValue z/H).re) → (∀z∈rows,1≤(Φ <| normValue z/H).re) →
      ∀E₁ E₂:EisIdeal→ℝ,
      (∀L,0≤E₁ L) → (∀L,0≤E₂ L) →
      (∀L∈divisorPool Finset.univ fun J:sectorPool D hD.1 S=>(J:EisIdeal),Squarefree L → ∀χ:RayCharacter,∀v:ℝ,
        sourceRestrictedEnergy (nonexceptional η χ Q m A) (residualPool C hC.1 S)
          (fun I=>if IsCoprime C I ∧ L∣I then β <| C*I else 0)
          (heightCoeff (τ χ) v) Φ H≤E₁ L*(1+‖v‖)^(2*J₁)) →
      (∀L∈divisorPool Finset.univ fun J:sectorPool D hD.1 S=>(J:EisIdeal),Squarefree L → ∀χ:RayCharacter,∀v:ℝ,
        sourceRestrictedEnergy (nonexceptional η χ Q m A) (residualPool D hD.1 S)
          (fun I=>if IsCoprime D I ∧ L∣I then β <| D*I else 0)
          (heightCoeff (τ χ) v) Φ H≤E₂ L*(1+‖v‖)^(2*J₂)) →
      (1+r)^decay*‖∑z∈rows,retainedScalar C D U R z*
        ∑I:sectorPool C hC.1 S,∑J:sectorPool D hD.1 S,
          (if IsCoprime (I:EisIdeal) (J:EisIdeal) then
            idealCorrelation (C*I) (D*J)
              (supported_mul_iff _ _ |>.mpr ⟨hC,sectorPool_supported C hC.1 S I⟩)
              (supported_mul_iff _ _ |>.mpr ⟨hD,sectorPool_supported D hD.1 S J⟩) <| A*z else 0)*
            (β (C*I)*heightCoeff η t I*star (β (D*J)*heightCoeff η t J))*
              wholeKernel W (fun _=>logAnnulus) r (ρ z) (x z)
                (Real.log <| 𝒩 (I:EisIdeal)/X)
                (Real.log <| 𝒩 (J:EisIdeal)/Y)‖≤
        B*∑L∈divisorPool Finset.univ fun J:sectorPool D hD.1 S=>(J:EisIdeal),
          ‖(UniqueFactorizationMonoid.moebius L:ℂ)‖*
            (windowBudget J₁ t (E₁ L)*windowBudget J₂ t (E₂ L)) := by
  obtain ⟨B,hB,hbound⟩:=CenteredMomentSecondRadicalBlock.actual_block_from_masked_source W decay J₁ J₂
  refine ⟨B,hB,?_⟩
  intro r hr η τ t S β C D hC hD hCD U A hτ R rows ρ x X Y hX hY Q m χ₀ hQ hmLam hm2
    hrows Φ H hH hΦ hmajor E₁ E₂ hE₁ hE₂ hleft hright
  let coarse (G:EisIdeal) (hg:G≠0) (L:EisIdeal):ℝ:=
    QuadraticInitialBound.diagonalControl Φ*max 1 H*
      (∑I∈residualPool G hg S,‖if IsCoprime G I ∧ L∣I then β <| G*I else 0‖)^2
  have hcoarse (G:EisIdeal) (hg:G≠0) (L:EisIdeal):0≤coarse G hg L:=
    mul_nonneg (mul_nonneg (QuadraticInitialBound.diagonalControl_nonneg Φ) <| by positivity) <| sq_nonneg _
  let F₁ :=fun L=>if Squarefree L then E₁ L else coarse C hC.1 L
  let F₂ :=fun L=>if Squarefree L then E₂ L else coarse D hD.1 L
  have hF₁ (L:EisIdeal):0≤F₁ L:=by dsimp [F₁];split_ifs;exact hE₁ L;exact hcoarse C hC.1 L
  have hF₂ (L:EisIdeal):0≤F₂ L:=by dsimp [F₂];split_ifs;exact hE₂ L;exact hcoarse D hD.1 L
  have hsource (G:EisIdeal) (hg:G≠0) (L:EisIdeal) (χ:RayCharacter) (v:ℝ) (J:ℕ):
      sourceRestrictedEnergy (nonexceptional η χ Q m A) (residualPool G hg S)
        (fun I=>if IsCoprime G I ∧ L∣I then β <| G*I else 0)
        (heightCoeff (τ χ) v) Φ H≤coarse G hg L*(1+‖v‖)^(2*J):=by
    have hh:=CenteredMomentSourceAbsoluteEnvelope.actual_source_absolute (residualPool G hg S)
      (fun I=>if IsCoprime G I ∧ L∣I then β <| G*I else 0) (τ χ) v
      (nonexceptional η χ Q m A) Φ H hH
    apply hh.trans
    exact le_mul_of_one_le_right (hcoarse G hg L) <| one_le_pow₀ <| by linarith [norm_nonneg v]
  have hh:=hbound r hr η τ t S β C D hC hD hCD U hτ R rows ρ x X Y hX hY Q m χ₀ hQ hmLam hm2
    hrows Φ H hH hΦ hmajor F₁ F₂ hF₁ hF₂
    (by
      intro L hL χ v
      by_cases hs:Squarefree L
      · simpa only [F₁,ite_eq_left hs] using hleft L hL hs χ v
      · simpa only [F₁,ite_eq_right hs] using hsource C hC.1 L χ v J₁)
    (by
      intro L hL χ v
      by_cases hs:Squarefree L
      · simpa only [F₂,ite_eq_left hs] using hright L hL hs χ v
      · simpa only [F₂,ite_eq_right hs] using hsource D hD.1 L χ v J₂)
  apply hh.trans_eq
  congr 1
  apply Finset.sum_congr rfl
  intro L hL
  by_cases hμ:(UniqueFactorizationMonoid.moebius L:ℂ)=0
  · simp only [hμ,norm_zero,zero_mul]
  · simp only [F₁,F₂,ite_eq_left <| CenteredMomentWholeDivisorShell.squarefree_of_moebius_ne_zero L hμ]

end OAI.SevenEighths.CenteredMomentSecondSquarefreeBlock

namespace OAI.SevenEighths.CenteredMomentSecondHarmonicBudget
open scoped Classical
open CenteredMomentSecondWindowBudget

lemma paired_divisor (J₁ J₂:ℕ) (t E₁ E₂ n:ℝ) (hn:0≤n) :
    windowBudget J₁ t (E₁/n)*windowBudget J₂ t (E₂/n)=
      windowBudget J₁ t E₁*windowBudget J₂ t E₂/n := by
  simp only [windowBudget,Real.sqrt_div' _ hn]
  grind

end OAI.SevenEighths.CenteredMomentSecondHarmonicBudget

namespace OAI.SevenEighths.CenteredMomentSecondOriginalChildren
open scoped Classical SchwartzMap ContDiff
open CenteredMomentSectorLocalization CenteredMomentCommonHeightEnvelope
open CenteredMomentCommonRadialData CenteredMomentCommonRadialPointwise
open CenteredMomentRadialEligibleEnergy
variable {ι:Type*} [Fintype ι] [DecidableEq ι]

def core (s:Input ι) (C:EisIdeal) (C0 Z δ E:ℝ) : ℝ :=
  C0*Z^δ*(profileCost s*E)*(s.X₁*s.X₂*∏i,s.P i)/𝒩 C

omit [DecidableEq ι] in
lemma envelope_eq_core (s:Input ι) (C L:EisIdeal) (C0 Z δ E:ℝ) :
    envelope s C L C0 Z δ E=core s C C0 Z δ E/𝒩 L:=by
  unfold envelope core;ring

def sourceRadial (keep:Eis→Prop) (Φ:𝒮ℂ) (H:ℝ) (hH:0<H)
    (hΦ:∀z:Eis,0≤(Φ <| normValue z/H).re) : Radial :=
  ⟨keep,Φ,H,hH,fun z=>by simpa only [normValue_eq_embedding] using hΦ z⟩

end OAI.SevenEighths.CenteredMomentSecondOriginalChildren
