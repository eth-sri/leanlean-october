module

public import OAI.NumberTheory.DirichletL.Moments.FirstAmplificationChoice
public import OAI.NumberTheory.DirichletL.Moments.OriginalCommonHarmonic

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentAmplificationChildInput
open scoped Classical SchwartzMap
open HeckeFamily ConcretePrimeRowBridge RayFourExpansion CenteredMomentCommonRadialData
open CenteredMomentCommonAllocationSum CenteredMomentCommonProfile CenteredMomentSourceRectangle
open CenteredMomentSourceProfileMass CenteredMomentSourceMass CenteredMomentSourceLiveColumn
open CenteredMomentAddedZeroUniform CenteredMomentRemainingBox
open CenteredMomentAmplificationAllocationScale CenteredMomentHeckeColumnWindow
open CenteredMomentAmplificationErrorEnergy CenteredMomentAmplificationLiveMask
open CenteredMomentFirstAmplificationChoice CenteredMomentOriginalChildEnergy
open CenteredMomentSecondHeightFamily CenteredMomentFirstSectors CenteredMomentExtraction
variable {ι : Type*} [Fintype ι]

local instance {κ : Type*} : DecidableEq κ := Classical.decEq _

section
variable (s : Input ι)

def original (R seed : HeckeIdeal) : OriginalData ι where
  S := s.pools
  R := R
  s := seed
  nu := s.ν
  slot := s.W
  lengths := s.P
  W₁ := s.W₁
  W₂ := s.W₂
  X₁ := s.X₁
  X₂ := s.X₂
  Y₁ := s.Y₁
  Y₂ := s.Y₂
  B₁ := 1
  B₂ := 1

def volume : ℝ := s.X₁*s.X₂*∏i,s.P i

theorem volume_pos : 0<volume s :=
  mul_pos (mul_pos s.X₁_pos s.X₂_pos) <| Finset.prod_pos fun i _=>s.P_pos i

end

section
variable (S : HeckeIdeals)

theorem residual_ne (hS : ∀I∈S,I≠0)
    (B : HeckeIdeal) (hB : B≠0) : ∀I∈residualPool B hB S,I≠0 := fun I hI => right_ne_zero_of_mul <| hS (B*I) <| mem_residualPool B hB S I |>.mp hI

theorem residual_one (h : (1:HeckeIdeal)≠0) :
    residualPool 1 h S=S := by
  ext I
  simp

theorem residual_coverage (W : ℝ→ℂ)
    (B : HeckeIdeal) (hB : B≠0) (X Y : ℝ) (h : PlainCoverage S W 1 X Y) :
    PlainCoverage (residualPool B hB S) W 1 (X/B.absNorm) <| Y/B.absNorm := by
  have he := plainCoverage_residualPool S W 1 B hB X Y h
  intro I hi
  apply he I
  simpa only [one_mul,map_mul,map_one,Nat.cast_mul,Nat.cast_one,mul_one,div_div_eq_mul_div,mul_comm] using hi

end

def child (s : Input ι) (C R : HeckeIdeal) (B : actualAllocations s.pools C)
    (τ : Character) (t : ℝ) : Input <| liveIndices B.val where
  toData := {commonData s C R B with η:=τ,t:=t}
  plain₁ := residualPool (B.val <| Sum.inr 0) (alloc_ne s C B _) s.plain₁
  plain₂ := residualPool (B.val <| Sum.inr 1) (alloc_ne s C B _) s.plain₂
  plain₁_ne := residual_ne s.plain₁ s.plain₁_ne _ _
  plain₂_ne := residual_ne s.plain₂ s.plain₂_ne _ _
  coverage₁ := residual_coverage s.plain₁ s.W₁ _ _ _ _ s.coverage₁
  coverage₂ := residual_coverage s.plain₂ s.W₂ _ _ _ _ s.coverage₂
  ν_bound := fun i=>s.ν_bound i.val
  W_bound := fun i=>s.W_bound i.val
  lower := s.lower
  upper := s.upper
  lower_pos := s.lower_pos
  lower_le := fun i=>s.lower_le i.val
  upper_ge := fun i=>s.upper_ge i.val

theorem live_slot_one (B : Tuple ι) (i : liveIndices B) : B (Sum.inl i.val)=1 :=
  Finset.mem_filter.mp i.property |>.2

variable (s : Input ι)

theorem child_tuplePool (C R : HeckeIdeal) (B : actualAllocations s.pools C)
    (τ : Character) (t : ℝ) :
    liveBox s.pools B (allocation_data s.pools C B (Finset.mem_filter.mp B.property).1).1 =
      Fintype.piFinset (child s C R B τ t).pools := by
  ext v
  simp only [liveBox,Fintype.mem_piFinset]
  constructor <;> intro h j
  all_goals
    cases j with
    | inl i =>
      simpa only [remainingSets,child,commonData,Input.pools,Sum.elim_inl,live_slot_one B.val i,
        residual_one] using (h <| Sum.inl i)
    | inr j =>
      fin_cases j
      · exact h <| Sum.inr 0
      · exact h <| Sum.inr 1

theorem child_profile (C R seed : HeckeIdeal) (B : actualAllocations s.pools C)
    (τ : Character) (t : ℝ) :
    maskedLiveProfile B C R seed s.ν s.W s.P s.W₁ s.W₂
      s.X₁ s.X₂ s.Y₁ s.Y₂ 1 1 = (original (child s C R B τ t) (R*C) seed).profile := by
  funext v
  simp only [maskedLiveProfile,OriginalData.profile,original,child,commonData,
    profileCoefficient,one_mul,idealRectangle_extract]
  rfl

section
variable (Q : HeckeIdeal) (hQ : Q≠0) (k : ℕ) (hslot : ∀i,∀I∈s.slots i,IsCoprime Q I) (R : HeckeIdeal)
  (B : actualAllocations s.pools <| Q^k)
include hQ hslot

theorem prime_slots_live : liveIndices B.val=Finset.univ :=
  all_slots_live s.pools Q hQ k (fun i I hI=>⟨s.prime i I hI |>.ne_zero,hslot i I hI⟩) B

theorem child_volume (τ : Character) (t : ℝ) :
    volume (child s (Q^k) R B τ t)=volume s/𝒩 Q^k := by
  change s.X₁/(B.val <| Sum.inr 0).absNorm*(s.X₂/(B.val <| Sum.inr 1).absNorm)*
    (∏i:liveIndices B.val,s.P i.val)=_
  rw [div_mul_div_comm]
  exact remainingRaw_exact s.pools Q hQ k
    (fun i I hI=>⟨s.prime i I hI |>.ne_zero,hslot i I hI⟩) B s.P <| s.X₁*s.X₂

end

section
variable (C R seed : HeckeIdeal) (B : actualAllocations s.pools C) (τ : Character) (t : ℝ)

theorem child_columns :
    finiteColumns (liveBox s.pools B (allocation_data s.pools C B (Finset.mem_filter.mp B.property).1).1)=
      (original (child s C R B τ t) (R*C) seed).columns ∧
    finiteColumnCoefficient
      (liveBox s.pools B (allocation_data s.pools C B (Finset.mem_filter.mp B.property).1).1)
      (maskedLiveProfile B C R seed s.ν s.W s.P s.W₁ s.W₂ s.X₁ s.X₂ s.Y₁ s.Y₂ 1 1)=
      (original (child s C R B τ t) (R*C) seed).beta := by
  dsimp only [OriginalData.columns, OriginalData.beta, original]
  rw [child_tuplePool s C R B τ t,child_profile s C R seed B τ t]
  constructor
  · apply congrArg finiteColumns
    ext v
    simp only [Fintype.mem_piFinset]
  · apply congrArg (finiteColumnCoefficient · _)
    ext v
    simp only [Fintype.mem_piFinset]

theorem child_gauss_source (W : 𝒮ℂ) (K : ℝ) :
    sourceGaussEnergy
      (finiteColumns <| liveBox s.pools B (allocation_data s.pools C B (Finset.mem_filter.mp B.property).1).1)
      (finiteColumnCoefficient
        (liveBox s.pools B (allocation_data s.pools C B (Finset.mem_filter.mp B.property).1).1)
        <| maskedLiveProfile B C R seed s.ν s.W s.P s.W₁ s.W₂ s.X₁ s.X₂ s.Y₁ s.Y₂ 1 1)
      (heightCoeff τ t) W K=
    sourceGaussEnergy (original (child s C R B τ t) (R*C) seed).columns
      (original (child s C R B τ t) (R*C) seed).beta
      (heightCoeff (child s C R B τ t).η (child s C R B τ t).t) W K := by
  obtain ⟨hcols,hcoeff⟩ := child_columns s C R seed B τ t
  rw [hcols,hcoeff]
  rfl

end

def normalizedGaussSource (R seed : HeckeIdeal) (W : 𝒮ℂ) (K : ℝ) : ℝ :=
  (sourceGaussEnergy (original s R seed).columns (original s R seed).beta
    (heightCoeff s.η s.t) W K).re / volume s

def childNormalizedGaussSource (C R seed : HeckeIdeal)
    (B : actualAllocations s.pools C) (τ : Character) (t : ℝ) (W : 𝒮ℂ) (K : ℝ) : ℝ :=
  normalizedGaussSource (child s C R B τ t) (R*C) seed W K

theorem original_childEnergy_eq_inputs (R seed : HeckeIdeal)
    (τ : RayCharacter→Character) (p : HeckeO) (hp : p≠0)
    (hslot : ∀i,∀I∈s.slots i,IsCoprime ⟮p⟯ I)
    (n : ℕ) (t K : ℝ) :
    (original s R seed).childEnergy τ p n t (volume s) K=
      16*(n+2:ℝ)*localErrorCost p n*
        ∑χ:RayCharacter,∑B:actualAllocations s.pools (⟮p⟯^(n+1)),
          childNormalizedGaussSource s (⟮p⟯^(n+1)) R seed B (τ χ) t ballProfile K := by
  have hQ := Ideal.span_singleton_eq_bot.not.mpr hp
  unfold OriginalData.childEnergy
  simp only [original,Finset.sum_div]
  apply congrArg (16*(n+2:ℝ)*localErrorCost p n*·)
  apply Finset.sum_congr rfl
  intro χ hχ
  apply Finset.sum_congr rfl
  intro B hB
  unfold childNormalizedGaussSource normalizedGaussSource
  rw [child_volume s ⟮p⟯ hQ (n+1) hslot R B (τ χ) t,
    child_gauss_source s (⟮p⟯^(n+1)) R seed B (τ χ) t ballProfile K]

end OAI.SevenEighths.CenteredMomentAmplificationChildInput

namespace OAI.SevenEighths.CenteredMomentAmplificationChildSourceCaps
open scoped Classical
open Filter HeckeFamily CenteredMomentCommonRadialData CenteredMomentCommonAllocationSum
open CenteredMomentCommonRawScale CenteredMomentCommonProfile CenteredMomentSourceLiveColumn
open CenteredMomentAddedZeroUniform CenteredMomentAmplificationChildInput
open CenteredMomentOriginalCommonHarmonic CenteredMomentSectorLocalization
variable {ι : Type*} [Fintype ι]

section
variable (N : ℕ) (b b₁ b₂ : ℝ)

def geometry : ℝ := b^(2*N)*b₁*b₂

lemma geometry_ge_one
    (hb : 1≤b) (h₁ : 1≤b₁) (h₂ : 1≤b₂) : 1≤geometry N b b₁ b₂ := by
  unfold geometry
  have hp : 1≤b^(2*N):=one_le_pow₀ hb
  have hp1 : 1≤b^(2*N)*b₁ := by nlinarith
  nlinarith

end

lemma norm_ge_one (I : HeckeIdeal) (hI : I≠0) : (1:ℝ)≤I.absNorm := by
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr <| Ideal.absNorm_eq_zero_iff.not.mpr hI

section
variable (s : Input ι)

section
variable (C : HeckeIdeal) (B : actualAllocations s.pools C)
include B

lemma allocation_product :
    finiteTupleProduct B.val=C := Finset.mem_filter.mp B.property |>.2

lemma allocation_ne : C≠0 := by
  rw [←allocation_product s C B]
  exact Finset.prod_ne_zero_iff.mpr fun i _=>alloc_ne s C B i

end

theorem common_volume (C R : HeckeIdeal) (B : actualAllocations s.pools C)
    (τ : Character) (t : ℝ) :
    CenteredMomentAmplificationChildInput.volume (child s C R B τ t)=
      CenteredMomentAmplificationChildInput.volume s/rawReduction B.val s.P := by
  have hh:=raw_scale_identity B.val (alloc_ne s C B) (s.X₁*s.X₂) s.P
  apply eq_div_iff (rawReduction_pos B.val (alloc_ne s C B) s.P s.P_pos).ne' |>.mpr
  change _ = CenteredMomentAmplificationChildInput.volume s at hh
  rw [←hh]
  congr 1
  unfold CenteredMomentAmplificationChildInput.volume child commonData remainingRaw plainNorm
  dsimp only
  ring

end

lemma live_card_le (B : Tuple ι) : Fintype.card (liveIndices B)≤Fintype.card ι := by
  simpa only [Fintype.card_coe] using (Finset.card_le_univ <| liveIndices B)

theorem common_volume_le (N : ℕ) (b : ℝ) (hb : 1≤b) (s : Input ι)
    (hcard : Fintype.card ι≤N) (hs : s.upper≤b)
    (C R : HeckeIdeal) (B : actualAllocations s.pools C) (τ : Character) (t : ℝ)
    (hne : frozenCoefficient B.val C R s.ν s.W s.P≠0) :
    CenteredMomentAmplificationChildInput.volume (child s C R B τ t)≤
      b^N*CenteredMomentAmplificationChildInput.volume s/𝒩 C := by
  have hc:=norm_ge_one C <| allocation_ne s C B
  have hr:=rawReduction_pos B.val (alloc_ne s C B) s.P s.P_pos
  have hn:=actual_reduction_norm B.val (alloc_ne s C B) C R (allocation_product s C B)
    s.ν s.W s.P s.P_pos s.lower b s.lower_pos
    (fun i x hx=>⟨s.slot_support i hx |>.1,(s.slot_support i hx |>.2).trans hs⟩) hne |>.2
  rw [max_eq_right hb] at hn
  have hn' := hn.trans
    <| mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb hcard) hr.le
  rw [common_volume]
  apply div_le_div_iff₀ hr (zero_lt_one.trans_le hc) |>.mpr
  nlinarith [CenteredMomentAmplificationChildInput.volume_pos s]

theorem radius_le (N : ℕ) (b b₁ b₂ : ℝ) (hb : 1≤b) (h₁ : 0≤b₁) (_h₂ : 0≤b₂)
    (s : Input ι) (hc : Fintype.card ι≤N) (hhi : ∀i,0≤s.hi i) (hhib : ∀i,s.hi i≤b)
    (hs₁ : 0≤s.b₁) (hs₂ : 0≤s.b₂) (hb₁ : s.b₁≤b₁) (hb₂ : s.b₂≤b₂) :
    0≤CenteredMomentOriginalCommonHarmonic.sourceRadius s ∧ CenteredMomentOriginalCommonHarmonic.sourceRadius s≤b^N*b₁*b₂*CenteredMomentAmplificationChildInput.volume s := by
  have hp':(∏i,s.hi i)≤b^N := le_trans
      (Finset.prod_le_prod₀ (fun i _=>hhi i) fun i _=>hhib i)
      <| le_of_eq_of_le (by simp) <| pow_le_pow_right₀ hb hc
  have hpp:=mul_le_mul (mul_le_mul hp' hb₁ hs₁ <| pow_nonneg (zero_le_one.trans hb) _) hb₂ hs₂
    <| mul_nonneg (pow_nonneg (zero_le_one.trans hb) _) h₁
  rw [show CenteredMomentOriginalCommonHarmonic.sourceRadius s=(∏i,s.hi i)*s.b₁*s.b₂*CenteredMomentAmplificationChildInput.volume s by
    unfold CenteredMomentOriginalCommonHarmonic.sourceRadius CenteredMomentAmplificationChildInput.volume; ring]
  exact ⟨mul_nonneg (mul_nonneg (mul_nonneg (Finset.prod_nonneg fun i _=>hhi i) hs₁) hs₂)
    (CenteredMomentAmplificationChildInput.volume_pos s).le,
    mul_le_mul_of_nonneg_right hpp (CenteredMomentAmplificationChildInput.volume_pos s).le⟩

section
variable (s : Input ι)

theorem original_beta (R seed : HeckeIdeal) :
    (original s R seed).beta=coefficient s R seed := rfl

theorem child_column_norm (C R seed : HeckeIdeal) (B : actualAllocations s.pools C)
    (τ : Character) (t : ℝ) (hz₁ : s.W₁ 0=0) (hz₂ : s.W₂ 0=0) (I : HeckeIdeal)
    (hne : (original (child s C R B τ t) (R*C) seed).beta I≠0) :
    I≠0 ∧ seed∣I ∧ 𝒩 I≤CenteredMomentOriginalCommonHarmonic.sourceRadius (child s C R B τ t) := by
  rw [original_beta] at hne
  have hn:=original_column_norm (child s C R B τ t) (R*C) seed I hz₁ hz₂ hne
  exact ⟨hn.1,original_column_mask _ _ _ I hne,hn.2⟩

def nominal (K : ℝ) : ℝ := CenteredMomentAmplificationChildInput.volume s^2/K

lemma nominal_pos (K : ℝ) (hK : 0<K) : 0<nominal s K :=
  div_pos (sq_pos_of_pos <| CenteredMomentAmplificationChildInput.volume_pos s) hK

end

section
variable (b b₁ b₂ : ℝ) (s : Input ι)

def Endpoints : Prop :=
  s.upper≤b ∧ (∀i,0≤s.hi i) ∧ 0≤s.b₁ ∧ s.b₁≤b₁ ∧ 0≤s.b₂ ∧ s.b₂≤b₂

lemma endpoints_child (h : Endpoints b b₁ b₂ s)
    (C R : HeckeIdeal) (B : actualAllocations s.pools C) (τ : Character) (t : ℝ) :
    Endpoints b b₁ b₂ <| child s C R B τ t :=
  ⟨h.1,fun i=>h.2.1 i.val,h.2.2⟩

end

lemma radius_bound (N : ℕ) (b b₁ b₂ : ℝ) (hb : 1≤b) (h₁ : 1≤b₁) (h₂ : 1≤b₂)
    (s : Input ι) (hc : Fintype.card ι≤N) (he : Endpoints b b₁ b₂ s) :
    0≤CenteredMomentOriginalCommonHarmonic.sourceRadius s ∧
    CenteredMomentOriginalCommonHarmonic.sourceRadius s≤
      b^N*b₁*b₂*CenteredMomentAmplificationChildInput.volume s :=
  radius_le N b b₁ b₂ hb (zero_le_one.trans h₁) (zero_le_one.trans h₂) s hc he.2.1
    (fun i=>s.upper_ge i |>.trans he.1) he.2.2.1 he.2.2.2.2.1 he.2.2.2.1 he.2.2.2.2.2

def twiceChild (s : Input ι) (C R : HeckeIdeal) (B : actualAllocations s.pools C)
    (τ : Character) (t : ℝ) (Q : HeckeIdeal) (k : ℕ)
    (Bp : actualAllocations (child s C R B τ t).pools <| Q^k) (υ : Character) (v : ℝ) :=
  child (child s C R B τ t) (Q^k) (R*C) Bp υ v

theorem puncture_norm (R C Q : HeckeIdeal) (k : ℕ) :
    𝒩 (R*C*Q^k)=𝒩 R*𝒩 C*𝒩 Q^k := by
  simp

theorem eventual_geometry (G ε : ℝ) (hG : 1≤G) (hε : 0<ε) :
    ∀ᶠZ:ℝ in atTop,1<Z ∧ G≤Z^ε ∧ G^2≤Z^ε := by
  filter_upwards [eventually_gt_atTop (1:ℝ),((Filter.tendsto_atTop.1 <| tendsto_rpow_atTop hε) <| G^2)] with Z hZ hpow
  exact ⟨hZ,(by nlinarith : G≤G^2).trans hpow,hpow⟩

theorem polynomial_caps (G V X H K Z A D ε ξ : ℝ)
    (hG : 1≤G) (hZ : 1<Z) (hGp : G^2≤Z^ε)
    (hV : 0<V) (hX : 0<X) (_hH : 0≤H) (hK : 0<K)
    (hXV : X≤G*V) (hHV : H≤G*V) (hVp : V≤Z^A) (hKp : K⁻¹≤Z^D) :
    X≤Z^(A+ε) ∧ H≤Z^(A+ε) ∧ X^2/K≤Z^(2*A+D+ε) ∧
    0<frequencyRadius (X^2/K) Z ξ ∧
    frequencyRadius (X^2/K) Z ξ≤Z^(2*A+D+ε+ξ/2) := by
  have hz:=hZ.trans' zero_lt_one
  have hgp := (by nlinarith : G≤G^2).trans hGp
  have hcap:G*V≤Z^(A+ε) := by
    rw [Real.rpow_add hz]
    nlinarith [mul_le_mul hgp hVp hV.le (Real.rpow_pos_of_pos hz ε).le]
  have hsq:X^2≤G^2*(Z^A)^2 := by nlinarith [mul_le_mul_of_nonneg_left hVp (by linarith : 0≤G)]
  have ht:X^2/K≤Z^(2*A+D+ε) := by
    have hm:=mul_le_mul hsq hKp (inv_nonneg.mpr hK.le)
      <| mul_nonneg (sq_nonneg _) <| sq_nonneg _
    calc
      _ ≤ G^2*(Z^A)^2*Z^D := hm
      _ ≤ Z^ε*(Z^A)^2*Z^D := by nlinarith [(mul_le_mul_of_nonneg_right hGp <| mul_nonneg (sq_nonneg <| Z^A) <| Real.rpow_nonneg hz.le D)]
      _ = _ := by rw [pow_two,←Real.rpow_add hz,←Real.rpow_add hz,←Real.rpow_add hz];congr 1;ring
  refine ⟨hXV.trans hcap,hHV.trans hcap,ht,?_,?_⟩
  · exact mul_pos (div_pos (sq_pos_of_pos hX) hK) <| Real.rpow_pos_of_pos hz _
  · unfold frequencyRadius
    rw [Real.rpow_add hz]
    gcongr

end OAI.SevenEighths.CenteredMomentAmplificationChildSourceCaps

namespace OAI.SevenEighths.CenteredMomentSourceInputReindex
open scoped Classical
open HeckeFamily CenteredMomentCommonRadialData CenteredMomentAmplificationChildInput
open CenteredMomentFirstAmplificationChoice CenteredMomentSourceMass
open CenteredMomentSourceProfileMass CenteredMomentAddedZeroUniform
variable {α β : Type*} [Fintype α] [Fintype β]

local instance : DecidableEq (β⊕Fin 2) := Classical.decEq _

variable (e : α≃β)

def reindex (s : Input α) : Input β where
  η := s.η
  m := s.m
  A := s.A
  t := s.t
  slots := fun i=>s.slots <| e.symm i
  prime := fun i=>s.prime <| e.symm i
  ν := fun i=>s.ν <| e.symm i
  W := fun i=>s.W <| e.symm i
  lo := fun i=>s.lo <| e.symm i
  hi := fun i=>s.hi <| e.symm i
  P := fun i=>s.P <| e.symm i
  lo_pos := fun i=>s.lo_pos <| e.symm i
  P_pos := fun i=>s.P_pos <| e.symm i
  support := fun i=>s.support <| e.symm i
  W₁ := s.W₁
  W₂ := s.W₂
  X₁ := s.X₁
  X₂ := s.X₂
  Y₁ := s.Y₁
  Y₂ := s.Y₂
  M := fun i=>s.M <| e.symm i
  M_ge_one := fun i=>s.M_ge_one <| e.symm i
  coefficient_bound := fun i=>s.coefficient_bound <| e.symm i
  b₁ := s.b₁
  b₂ := s.b₂
  support₁ := s.support₁
  support₂ := s.support₂
  X₁_pos := s.X₁_pos
  X₂_pos := s.X₂_pos
  Y₁_pos := s.Y₁_pos
  Y₂_pos := s.Y₂_pos
  same_product := s.same_product
  rows := s.rows
  weight := s.weight
  weight_nonneg := s.weight_nonneg
  plain₁ := s.plain₁
  plain₂ := s.plain₂
  plain₁_ne := s.plain₁_ne
  plain₂_ne := s.plain₂_ne
  coverage₁ := s.coverage₁
  coverage₂ := s.coverage₂
  ν_bound := fun i=>s.ν_bound <| e.symm i
  W_bound := fun i=>s.W_bound <| e.symm i
  lower := s.lower
  upper := s.upper
  lower_pos := s.lower_pos
  lower_le := fun i=>s.lower_le <| e.symm i
  upper_ge := fun i=>s.upper_ge <| e.symm i

def tupleMap : Tuple α≃Tuple β :=
  e.sumCongr (Equiv.refl <| Fin 2) |>.arrowCongr <| Equiv.refl HeckeIdeal

omit [Fintype α] [Fintype β] in
lemma tupleMap_apply (v : Tuple α) (j : β⊕Fin 2) :
    tupleMap e v j = v (e.sumCongr (Equiv.refl <| Fin 2) |>.symm j) := rfl

lemma tupleMap_product (v : Tuple α) :
    finiteTupleProduct (tupleMap e v)=finiteTupleProduct v :=
  e.sumCongr (Equiv.refl <| Fin 2) |>.symm.prod_comp v

variable (s : Input α)

lemma pools_map :
    (Fintype.piFinset s.pools).image (tupleMap e) = Fintype.piFinset (reindex e s).pools := by
  ext v
  simp only [Finset.mem_image,Fintype.mem_piFinset]
  constructor
  · rintro ⟨w,hw,rfl⟩ j
    cases j with
    | inl i => apply hw
    | inr i => apply hw
  · intro hv
    refine ⟨tupleMap e |>.symm v,?_,tupleMap e |>.apply_symm_apply v⟩
    intro j
    cases j with
    | inl i => simpa [tupleMap,Input.pools,reindex] using hv <| Sum.inl <| e i
    | inr i => apply hv

section
variable (R seed : HeckeIdeal)

lemma profile_map (v : Tuple α) :
    (original (reindex e s) R seed).profile (tupleMap e v) =
      (original s R seed).profile v := by
  simp only [OriginalData.profile,original,reindex,profileCoefficient,tupleMap_product,
    tupleMap_apply,Equiv.sumCongr_symm,Equiv.sumCongr_apply,Equiv.refl_symm,
    Equiv.refl_apply,Sum.map_inl,Sum.map_inr]
  congr 3
  exact e.symm.prod_comp fun i=>s.ν i (v <| Sum.inl i)*
    s.W i (𝒩 (v <| Sum.inl i)/s.P i)

lemma coefficient_map :
    (original (reindex e s) R seed).beta=(original s R seed).beta := by
  funext I
  unfold OriginalData.beta finiteColumnCoefficient
  change (∑v∈Fintype.piFinset (reindex e s).pools |>.filter (finiteTupleProduct ·=I),
    (original (reindex e s) R seed).profile v)=_
  rw [←pools_map,Finset.filter_image,
    Finset.sum_image fun v _ w _ h => tupleMap e |>.injective h]
  simp only [tupleMap_product,profile_map]
  rfl

end

lemma volume_map : volume (reindex e s)=volume s := by
  simp only [volume,reindex,e.symm.prod_comp]

lemma sourceRadius_map :
    CenteredMomentOriginalCommonHarmonic.sourceRadius (reindex e s)=
      CenteredMomentOriginalCommonHarmonic.sourceRadius s := by
  simp only [CenteredMomentOriginalCommonHarmonic.sourceRadius,reindex,e.symm.prod_comp]

end OAI.SevenEighths.CenteredMomentSourceInputReindex
