module

public import OAI.NumberTheory.DirichletL.Moments.SecondLiveBlock
public import OAI.NumberTheory.DirichletL.Moments.OriginalCommonHarmonic

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentSecondBlockCount
open scoped Classical
open CanonicalQuadraticSieve CenteredMomentCanonicalFirst CenteredMomentSecondCanonicalFrequency
open CenteredMomentSecondCanonicalNonunit CenteredMomentSecondWholeKernel
open CenteredMomentSecondActiveDyadic CenteredMomentSecondBlockAggregate
open CenteredMomentSectorLocalization CenteredMomentSecondCanonical CenteredMomentRankinRadical
open CenteredMomentDyadicCount

lemma ideal_norm_ge_one (I : EisIdeal) (hI : I≠0) : (1:ℝ)≤Ideal.absNorm I := by
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr <| Ideal.absNorm_eq_zero_iff.not.mpr hI

lemma sourceLower_le_upper (C D : EisIdeal) (A : Eis) (K R H : ℝ) :
    ∀i,sourceLower C D A K i≤sourceUpper C D A K R H i := by
  intro i
  fin_cases i
  · exact le_rfl
  all_goals exact le_max_left _ _

lemma source_ratio_bound (B L Cr Z : ℝ) (hB : 0≤B) (hL : 0≤L)
    (_hCr : 0<Cr) (hZ : 1≤Z)
    (C D : EisIdeal) (hC : C≠0) (hD : D≠0) (A : Eis) (hA : A≠0)
    (K R H : ℝ) (hK : 0<K) (hR : R≤Cr*Z^L) (hH : H≤Z^B) :
    ∀i,sourceUpper C D A K R H i/sourceLower C D A K i≤
      max 1 (4*Cr)*Z^(B+L) := by
  have hz := zero_lt_one.trans_le hZ
  have hp := Real.one_le_rpow hZ <| add_nonneg hB hL
  have hc : 1≤max 1 (4*Cr) := le_max_left _ _
  have hq := one_le_mul_of_one_le_of_one_le hc hp
  have hN := normValue_ge_one A hA
  have hNC := ideal_norm_ge_one C hC
  have hND := ideal_norm_ge_one D hD
  have hLpow : Z^L≤Z^(B+L) := Real.rpow_le_rpow_of_exponent_le hZ <| by linarith
  have hH' :=
    hH.trans <| Real.rpow_le_rpow_of_exponent_le hZ (by linarith) |>.trans <| le_mul_of_one_le_left (zero_le_one.trans hp) hc
  have hR' : 4*R≤max 1 (4*Cr)*Z^(B+L) := le_trans (by linarith)
      <| mul_le_mul (le_max_right _ _) hLpow (Real.rpow_nonneg hz.le _) <| by positivity
  have hn (x d : ℝ) (hd : 1≤d) (hx : x≤max 1 (4*Cr)*Z^(B+L)) :
      max 1 (x/d)≤max 1 (4*Cr)*Z^(B+L) := by
    apply max_le hq
    apply div_le_iff₀ (zero_lt_one.trans_le hd) |>.mpr
    exact hx.trans <| le_mul_of_one_le_right (by positivity) hd
  intro i
  fin_cases i
  · simpa [sourceUpper,sourceLower,
      div_self (secondEffectiveScale_pos C D hC hD A hA K hK).ne'] using hq
  · simpa [sourceUpper,sourceLower] using hn (4*R) (normValue A) hN hR'
  · simpa [sourceUpper,sourceLower] using hn H (Ideal.absNorm C) hNC hH'
  · simpa [sourceUpper,sourceLower] using hn H (Ideal.absNorm D) hND hH'

theorem sourceBlocks_subpower (B L Cr ε : ℝ) (hB : 0≤B) (hL : 0≤L)
    (hCr : 0<Cr) (hε : 0<ε) :
    ∃D₀:ℝ,0<D₀ ∧ ∀ᶠZ:ℝ in Filter.atTop,
      ∀(C D:EisIdeal),Supported C → Supported D →
      ∀(U:Finset <| CommonIndex C D)(K R H:ℝ),0<K →
      R≤Cr*Z^L → H≤Z^B →
      (Fintype.card <| SourceBlocks C D U K R H:ℝ)≤D₀*Z^ε := by
  obtain ⟨D₀,hD₀,hcount⟩ := four_indices_subpower (max 1 <| 4*Cr) (B+L) ε
    (le_max_left _ _) (add_nonneg hB hL) hε
  refine ⟨D₀,hD₀,?_⟩
  filter_upwards [hcount,Filter.eventually_ge_atTop (1:ℝ)] with Z hc hZ
  intro C D hC hD U K R H hK hR hH
  have hA :=
    mul_ne_zero (commonFrequencyGenerator_ne_zero C D hC)
      <| nonunitFrequencyGenerator_ne_zero C D hC U
  exact hc _ _ (sourceLower_pos C D hC.1 hD.1 _ hA K hK)
    (sourceLower_le_upper C D _ K R H)
    <| source_ratio_bound B L Cr Z hB hL hCr hZ C D hC.1 hD.1 _ hA K R H hK hR hH

lemma commonSubset_support (C D : EisIdeal) (U : Finset <| CommonIndex C D) :
    U.image Subtype.val⊆IdealMobiusDivisorSum.primeSupport (commonRadical C D) := by
  intro P hP
  obtain ⟨Q,hQ,rfl⟩ := Finset.mem_image.mp hP
  rw [commonRadical_support]
  exact Q.property

end OAI.SevenEighths.CenteredMomentSecondBlockCount

namespace OAI.SevenEighths.CenteredMomentSecondBlockHarmonicMass
open scoped Classical
open CenteredMomentCanonicalFirst CenteredMomentSecondRetainedAggregate
open CenteredMomentSecondBlockAggregate CenteredMomentSecondBlockCount
open CenteredMomentSecondActiveCount CenteredMomentActiveSource CenteredMomentCommonHarmonicMass

section
variable (S : EisIdeals) (β : EisIdeal→ℂ)

abbrev ActiveSubsets :=
  (p : ActiveLabel S β) × Finset (CommonIndex p.val.1 p.val.2)

abbrev ActiveBlocks (K R H : ℝ) :=
  (q : ActiveSubsets S β) × SourceBlocks q.1.val.1 q.1.val.2 q.2 K R H

end

section
variable (C D : EisIdeal)

def pairWeight : ℝ := 1/Real.sqrt (𝒩 C*D.absNorm)

lemma pairWeight_nonneg : 0≤pairWeight C D := by
  unfold pairWeight
  positivity

end

section
variable (S : EisIdeals) (β : EisIdeal→ℂ)

def activeSubsetLabel
    (q : ActiveSubsets S β) : Label := (q.1.val,q.2.image Subtype.val)

lemma activeSubsetLabel_injective :
    Function.Injective <| activeSubsetLabel S β := by
  rintro ⟨p,U⟩ ⟨q,V⟩ he
  cases (Subtype.ext <| congrArg (fun x=>x.1) he)
  cases (Finset.image_injective Subtype.val_injective
    <| congrArg (fun x=>x.2) he)
  rfl

section
variable (Y : ℝ) (hN : ∀I∈S,β I≠0 → 𝒩 I≤Y)
include hN

lemma active_common_shell (p : ActiveLabel S β) :
    p.val∈commonShell S β Y := by
  have hs := commonLabels_supported (activeSource S β) _ _ p.property
  exact Finset.mem_filter.mpr ⟨p.property,
    commonRadical_norm_le _ _ hs.1.1 hs.2.1 |>.trans <| min_le_left _ _ |>.trans (commonLabel_norm_bounds S β Y hN _ _ p.property).1⟩

lemma activeSubsetLabel_mem (q : ActiveSubsets S β) :
    activeSubsetLabel S β q∈partitionLabels S β Y := mem_partitionLabels S β Y _ |>.mpr
    ⟨active_common_shell S β Y hN q.1,commonSubset_support _ _ q.2⟩

lemma active_mass_le_partition :
    (∑p : ActiveLabel S β,∑_U : Finset (CommonIndex p.val.1 p.val.2),
      pairWeight p.val.1 p.val.2)≤
    ∑v∈partitionLabels S β Y,pairWeight v.1.1 v.1.2 := by
  have he : (∑q : ActiveSubsets S β,pairWeight q.1.val.1 q.1.val.2)=
      ∑p : ActiveLabel S β,∑_U : Finset (CommonIndex p.val.1 p.val.2),
        pairWeight p.val.1 p.val.2 := Fintype.sum_sigma _
  rw [←he]
  let f := activeSubsetLabel S β
  calc
    _ = ∑v∈Finset.univ.image f,pairWeight v.1.1 v.1.2 := by
      rw [Finset.sum_image]
      · rfl
      · exact activeSubsetLabel_injective S β |>.injOn
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
      (by intro v hv;obtain ⟨q,_,rfl⟩:=Finset.mem_image.mp hv
          exact activeSubsetLabel_mem S β Y hN q)
      fun v _ _=>pairWeight_nonneg _ _

end

lemma active_blocks_sum_eq (K R H : ℝ) :
    (∑q : ActiveBlocks S β K R H,pairWeight q.1.1.val.1 q.1.1.val.2)=
      ∑p : ActiveLabel S β,∑U : Finset (CommonIndex p.val.1 p.val.2),
        (Fintype.card <| SourceBlocks p.val.1 p.val.2 U K R H:ℝ)*pairWeight p.val.1 p.val.2 := by
  rw [Fintype.sum_sigma]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact Fintype.sum_sigma _

end

theorem actual_active_harmonic_mass (B δ : ℝ) (hB : 0≤B) (hδ : 0<δ) :
    ∃C:ℝ,0<C ∧ ∀Z:ℝ,2≤Z → ∀seed:EisIdeal,Squarefree seed → seed≠0 →
      ∀(S:EisIdeals)(β:EisIdeal→ℂ),
      (∀I∈S,β I≠0 → seed∣I) →
      (∀I∈S,β I≠0 → 𝒩 I≤Z^B) →
      (∑p : ActiveLabel S β,∑_U : Finset (CommonIndex p.val.1 p.val.2),
        pairWeight p.val.1 p.val.2)≤C*Z^δ/𝒩 seed := by
  obtain ⟨C,hC,hb⟩:=common_harmonic_mass B δ hB hδ
  refine ⟨C,hC,?_⟩
  intro Z hZ seed hs hs0 S β hm hn
  apply active_mass_le_partition S β (Z^B) hn |>.trans
  apply hb Z hZ seed hs hs0 <| partitionLabels S β <| Z^B
  · intro v hv
    obtain ⟨hp,hU⟩:=mem_partitionLabels S β (Z^B) v |>.mp hv
    have hh:=active_common_data S β seed hs hm (Z^B) v.1 hp
    exact ⟨hh.1,hh.2.1,hh.2.2.1,hh.2.2.2.1,hh.2.2.2.2,hU⟩
  · intro v hv
    exact commonLabel_norm_bounds S β (Z^B) hn _ _
      (Finset.mem_filter.mp (mem_partitionLabels S β (Z^B) v |>.mp hv).1).1

theorem actual_block_harmonic_mass (B L Cr ε : ℝ) (hB : 0≤B) (hL : 0≤L)
    (hCr : 0<Cr) (hε : 0<ε) :
    ∃C:ℝ,0<C ∧ ∀ᶠZ:ℝ in Filter.atTop,
      ∀seed:EisIdeal,Squarefree seed → seed≠0 →
      ∀(S:EisIdeals)(β:EisIdeal→ℂ),
      (∀I∈S,β I≠0 → seed∣I) →
      (∀I∈S,β I≠0 → 𝒩 I≤Z^B) →
      ∀K R H:ℝ,0<K → R≤Cr*Z^L → H≤Z^B →
      (∑q : ActiveBlocks S β K R H,pairWeight q.1.1.val.1 q.1.1.val.2)≤
        C*Z^ε/𝒩 seed := by
  obtain ⟨C₁,hC₁,hmass⟩:=actual_active_harmonic_mass B (ε/2) hB <| by positivity
  obtain ⟨C₂,hC₂,hblocks⟩:=sourceBlocks_subpower B L Cr (ε/2) hB hL hCr <| by positivity
  refine ⟨C₂*C₁,mul_pos hC₂ hC₁,?_⟩
  filter_upwards [hblocks,Filter.eventually_ge_atTop (2:ℝ)] with Z hb hZ
  intro seed hs hs0 S β hm hn K R H hK hR hH
  have hsum:=hmass Z hZ seed hs hs0 S β hm hn
  rw [active_blocks_sum_eq]
  calc
    _ ≤ ∑p : ActiveLabel S β,∑U : Finset (CommonIndex p.val.1 p.val.2),
        C₂*Z^(ε/2)*pairWeight p.val.1 p.val.2 := by
      apply Finset.sum_le_sum
      intro p hp
      apply Finset.sum_le_sum
      intro U hU
      have hsupp:=commonLabels_supported (activeSource S β) _ _ p.property
      exact mul_le_mul_of_nonneg_right
        (hb _ _ hsupp.1 hsupp.2 U K R H hK hR hH) <| pairWeight_nonneg _ _
    _ ≤ C₂*Z^(ε/2)*(C₁*Z^(ε/2)/𝒩 seed) :=
      le_of_eq_of_le (by
      simp only [Finset.mul_sum]) <| mul_le_mul_of_nonneg_left hsum <| by positivity
    _ = _ := by
      trans C₂*C₁*(Z^(ε/2)*Z^(ε/2))/𝒩 seed
      · ring
      · rw [←Real.rpow_add (by linarith : 0<Z),add_halves]

end OAI.SevenEighths.CenteredMomentSecondBlockHarmonicMass

namespace OAI.SevenEighths.CenteredMomentSecondBlockRadicalHarmonicMass
open scoped Classical
open CenteredMomentCanonicalFirst CenteredMomentSecondRetainedAggregate
open CenteredMomentSecondBlockAggregate CenteredMomentSecondBlockCount
open CenteredMomentSecondActiveCount CenteredMomentActiveSource CenteredMomentRankinRadical
open CenteredMomentSecondBlockHarmonicMass (ActiveSubsets ActiveBlocks activeSubsetLabel activeSubsetLabel_injective activeSubsetLabel_mem)

section
variable (C D:EisIdeal)

def radicalWeight :ℝ:=1/𝒩 (commonRadical C D)

lemma radicalWeight_nonneg :0≤radicalWeight C D:=by
  unfold radicalWeight
  positivity

end

section
variable (S : EisIdeals) (β : EisIdeal→ℂ)

lemma active_mass_le_partition (Y : ℝ)
    (hN : ∀I∈S,β I≠0 → 𝒩 I≤Y) :
    (∑p : ActiveLabel S β,∑_U : Finset (CommonIndex p.val.1 p.val.2),
      radicalWeight p.val.1 p.val.2)≤
    ∑v∈partitionLabels S β Y,radicalWeight v.1.1 v.1.2 := by
  have he : (∑q : ActiveSubsets S β,radicalWeight q.1.val.1 q.1.val.2)=
      ∑p : ActiveLabel S β,∑_U : Finset (CommonIndex p.val.1 p.val.2),
        radicalWeight p.val.1 p.val.2 := Fintype.sum_sigma _
  rw [←he]
  let f := activeSubsetLabel S β
  calc
    _ = ∑v∈Finset.univ.image f,radicalWeight v.1.1 v.1.2 := by
      rw [Finset.sum_image]
      · rfl
      · exact activeSubsetLabel_injective S β |>.injOn
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
      (by intro v hv;obtain ⟨q,_,rfl⟩:=Finset.mem_image.mp hv
          exact activeSubsetLabel_mem S β Y hN q)
      fun v _ _=>radicalWeight_nonneg _ _

lemma active_blocks_sum_eq (K R H : ℝ) :
    (∑q : ActiveBlocks S β K R H,radicalWeight q.1.1.val.1 q.1.1.val.2)=
      ∑p : ActiveLabel S β,∑U : Finset (CommonIndex p.val.1 p.val.2),
        (Fintype.card <| SourceBlocks p.val.1 p.val.2 U K R H:ℝ)*radicalWeight p.val.1 p.val.2 := by
  rw [Fintype.sum_sigma]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact Fintype.sum_sigma _

end

theorem actual_active_radical_mass (B δ : ℝ) (hB : 0≤B) (hδ : 0<δ) :
    ∃C:ℝ,0<C ∧ ∀Z:ℝ,2≤Z → ∀seed:EisIdeal,Squarefree seed → seed≠0 →
      ∀(S:EisIdeals)(β:EisIdeal→ℂ),
      (∀I∈S,β I≠0 → seed∣I) →
      (∀I∈S,β I≠0 → 𝒩 I≤Z^B) →
      (∑p : ActiveLabel S β,∑_U : Finset (CommonIndex p.val.1 p.val.2),
        radicalWeight p.val.1 p.val.2)≤C*Z^δ/𝒩 seed := by
  obtain ⟨C,hC,hb⟩:=CenteredMomentCommonRadicalHarmonicMass.common_radical_harmonic_mass B δ hB hδ
  refine ⟨C,hC,?_⟩
  intro Z hZ seed hs hs0 S β hm hn
  apply active_mass_le_partition S β (Z^B) hn |>.trans
  apply hb Z hZ seed hs hs0 <| partitionLabels S β <| Z^B
  · intro v hv
    obtain ⟨hp,hU⟩:=mem_partitionLabels S β (Z^B) v |>.mp hv
    have hh:=active_common_data S β seed hs hm (Z^B) v.1 hp
    exact ⟨hh.1,hh.2.1,hh.2.2.1,hh.2.2.2.1,hh.2.2.2.2,hU⟩
  · intro v hv
    exact commonLabel_norm_bounds S β (Z^B) hn _ _
      (Finset.mem_filter.mp (mem_partitionLabels S β (Z^B) v |>.mp hv).1).1

theorem actual_block_radical_mass (B L Cr ε : ℝ) (hB : 0≤B) (hL : 0≤L)
    (hCr : 0<Cr) (hε : 0<ε) :
    ∃C:ℝ,0<C ∧ ∀ᶠZ:ℝ in Filter.atTop,
      ∀seed:EisIdeal,Squarefree seed → seed≠0 →
      ∀(S:EisIdeals)(β:EisIdeal→ℂ),
      (∀I∈S,β I≠0 → seed∣I) →
      (∀I∈S,β I≠0 → 𝒩 I≤Z^B) →
      ∀K R H:ℝ,0<K → R≤Cr*Z^L → H≤Z^B →
      (∑q : ActiveBlocks S β K R H,radicalWeight q.1.1.val.1 q.1.1.val.2)≤
        C*Z^ε/𝒩 seed := by
  obtain ⟨C₁,hC₁,hmass⟩:=actual_active_radical_mass B (ε/2) hB <| by positivity
  obtain ⟨C₂,hC₂,hblocks⟩:=sourceBlocks_subpower B L Cr (ε/2) hB hL hCr <| by positivity
  refine ⟨C₂*C₁,mul_pos hC₂ hC₁,?_⟩
  filter_upwards [hblocks,Filter.eventually_ge_atTop (2:ℝ)] with Z hb hZ
  intro seed hs hs0 S β hm hn K R H hK hR hH
  have hsum:=hmass Z hZ seed hs hs0 S β hm hn
  rw [active_blocks_sum_eq]
  calc
    _ ≤ ∑p : ActiveLabel S β,∑U : Finset (CommonIndex p.val.1 p.val.2),
        C₂*Z^(ε/2)*radicalWeight p.val.1 p.val.2 := by
      apply Finset.sum_le_sum
      intro p hp
      apply Finset.sum_le_sum
      intro U hU
      have hsupp:=commonLabels_supported (activeSource S β) _ _ p.property
      exact mul_le_mul_of_nonneg_right
        (hb _ _ hsupp.1 hsupp.2 U K R H hK hR hH) <| radicalWeight_nonneg _ _
    _ ≤ C₂*Z^(ε/2)*(C₁*Z^(ε/2)/𝒩 seed) :=
      le_of_eq_of_le (by
      simp only [Finset.mul_sum]) <| mul_le_mul_of_nonneg_left hsum <| by positivity
    _ = _ := by
      trans C₂*C₁*(Z^(ε/2)*Z^(ε/2))/𝒩 seed
      · ring
      · rw [←Real.rpow_add (by linarith : 0<Z),add_halves]

end OAI.SevenEighths.CenteredMomentSecondBlockRadicalHarmonicMass

namespace OAI.SevenEighths.CenteredMomentFirstInactiveRadicalMass
open scoped Classical
open ActualEisensteinCubic CenteredMomentCanonicalFirst CenteredMomentFirstDiscardedEnergy
open CenteredMomentSecondBlockRadicalHarmonicMass CenteredMomentRankinRadical
open CenteredMomentSecondBlockAggregate

section
variable (C D:EisIdeal) (E:Finset <| CommonIndex C D) (a:ℝ)

def inactiveWeight :ℝ:=
  ‖(UniqueFactorizationMonoid.moebius <| ∏P∈E,P.val:ℂ)‖/
    𝒩 (∏P∈E,P.val)^a

lemma inactiveWeight_nonneg :
    0 ≤ inactiveWeight C D E a:=by
  exact div_nonneg (norm_nonneg _) <| Real.rpow_nonneg (Nat.cast_nonneg _) _

lemma inactiveWeight_le_one (ha:0≤a):
    inactiveWeight C D E a≤1:=by
  have hn:1≤𝒩 (∏P∈E,P.val):=by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr <| Ideal.absNorm_eq_zero_iff.not.mpr <| by
      have he:=primeSubsetGenerator_ne_zero (fun P:CommonIndex C D=>P.val) E
      have hh:=Ideal.span_singleton_eq_bot.not.mpr he
      simpa only [primeSubsetGenerator,ConcretePrimeRowBridge.span_idealGenerator,
        Ideal.zero_eq_bot] using hh
  have hp :=Real.one_le_rpow hn ha
  exact div_le_self (norm_nonneg _) hp |>.trans <| QuadraticInitialBound.norm_ideal_moebius_le_one _

end

theorem actual_inactive_radical_mass (B ε:ℝ)(hB:0≤B)(hε:0<ε):
    ∃C:ℝ,0<C ∧ ∀Z:ℝ,2≤Z→∀seed:EisIdeal,Squarefree seed→seed≠0→
      ∀(S:EisIdeals)(β:EisIdeal→ℂ),
      (∀I∈S,β I≠0→seed∣I)→(∀I∈S,β I≠0→𝒩 I≤Z^B)→
      ∀a:ℝ,0≤a→
      (∑p:ActiveLabel S β,∑E∈inactiveSubsets p.val.1 p.val.2,
        inactiveWeight p.val.1 p.val.2 E a/
          𝒩 (commonRadical p.val.1 p.val.2))≤C*Z^ε/𝒩 seed:=by
  obtain ⟨C,hC,hb⟩:=actual_active_radical_mass B ε hB hε
  refine ⟨C,hC,?_⟩
  intro Z hZ seed hs hs0 S β hm hn a ha
  apply le_trans _ <| hb Z hZ seed hs hs0 S β hm hn
  apply Finset.sum_le_sum
  intro p hp
  exact le_trans (by
      apply Finset.sum_le_sum
      intro E hE
      exact div_le_div_of_nonneg_right (inactiveWeight_le_one _ _ E a ha) <| Nat.cast_nonneg _)
    <| Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun _ _ _=>radicalWeight_nonneg _ _

end OAI.SevenEighths.CenteredMomentFirstInactiveRadicalMass
