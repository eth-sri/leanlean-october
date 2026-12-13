module

public import OAI.NumberTheory.DirichletL.Moments.AmplifiedChildWidth
public import OAI.NumberTheory.DirichletL.Moments.FirstAmplifiedPaidAdmission
public import OAI.NumberTheory.DirichletL.Energy.AmplifiedRayDictionary

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentEnergyAmplifiedChildWidth
open scoped Classical SchwartzMap
open ActualEisensteinCubic ConcretePrimeRowBridge HeckeFamily CanonicalQuadraticSieve
open CompletedGauss RayFourExpansion CenteredMomentCommonRadialData
open CenteredMomentCommonAllocationSum CenteredMomentSourceLiveColumn
open CenteredMomentAmplificationChildInput CenteredMomentAmplificationChildSourceCaps
open CenteredMomentFirstAmplificationChoice CenteredMomentAmplifiedRetainedRadius
open CenteredMomentFirstAmplifiedActiveCapacitySource CenteredMomentFirstSecondActiveErrorGates
open CenteredMomentFirstAnnularInput CenteredMomentSecondPhysicalBlock
open CenteredMomentSecondCanonical CenteredMomentSecondExceptionalFamily
open CenteredMomentSecondChildRadialWidth CenteredMomentSecondDyadicRowSupport
open CenteredMomentSecondHeightFamily CenteredMomentSectorLocalization CenteredMomentCanonicalFirst
open CenteredMomentCompleteCommon CenteredMomentFirstScale CenteredMomentAmplifiedChildWidth
open CenteredMomentAmplificationRadicalFamily CenteredMomentAmplificationActiveFactor
open CenteredMomentChildRows
variable {ι:Type*} [Fintype ι]

lemma ball_support : Function.support (ballProfile:ℝ→ℂ)⊆Set.Iic (2:ℝ) := by
  intro x hx
  by_cases h:0≤x
  · exact ballProfile_support_upper x h hx |>.le
  · exact lt_of_not_ge h |>.le.trans <| by norm_num

theorem actual_ball_witness (η:Character)(t:ℝ)(S:HeckeIdeals)(β:HeckeIdeal→ℂ)
    (C D:HeckeIdeal)(hC:Supported C)(hD:Supported D)(U:Finset <| CommonIndex C D)
    (R:ℝ)(rows:Finset HeckeO)(W:𝒮ℂ)(K:ℝ)(n:Fin 4→ℤ)
    (hne:physicalBlock η t S β C D hC hD U R rows W K n≠0) :
    ∃z:HeckeO,z≠0 ∧ ballProfile (normValue z/dyadicScale (n 1))=1 := by
  obtain ⟨z,_,hz,hz0,_⟩:=physicalBlock_live_dyadic_witness η t S β C D hC hD U R rows W K n hne
  refine ⟨z,hz0,ballProfile_one _ (div_nonneg (normValue_pos z hz0).le (dyadicScale_pos _).le) ?_⟩
  exact div_le_one (dyadicScale_pos _) |>.mpr (dyadicRows_norm rows n z hz).2.le

section
variable (N:ℕ) (b:ℝ)

def geometry :ℝ := (b^N)^2

variable (hb:1≤b)
include hb

lemma geometry_pos :0<geometry N b := by
  exact sq_pos_of_pos <| pow_pos (zero_lt_one.trans_le hb) _

variable (s:Input ι) (hc:Fintype.card ι≤N) (hs:s.upper≤b) (C R:HeckeIdeal)
  (B:actualAllocations s.pools C) (τ:Character)
include hc hs

lemma main_nominal_cap (t K:ℝ)(hK:0<K)(hne:frozenCoefficient B.val C R s.ν s.W s.P≠0) :
    nominal (child s C R B τ t) K≤geometry N b*((volume s/𝒩 C)^2/K) := by
  have hv:=common_volume_le N b hb s hc hs C R B τ t hne
  have hC:=CenteredMomentAmplificationChildSourceCaps.norm_ge_one C <| allocation_ne s C B
  have hv':volume (child s C R B τ t)≤b^N*(volume s/𝒩 C):=by simpa only [mul_div_assoc] using hv
  have hp:volume (child s C R B τ t)^2≤(b^N)^2*(volume s/𝒩 C)^2:=by
    nlinarith [volume_pos (child s C R B τ t),mul_nonneg (pow_nonneg (zero_le_one.trans hb) N) (div_nonneg (volume_pos s).le <| by positivity)]
  exact div_le_div_of_nonneg_right hp hK.le |>.trans_eq <| by unfold geometry;ring

variable (t:ℝ) (hne:frozenCoefficient B.val C R s.ν s.W s.P≠0) (Q:HeckeIdeal) (hQ:Q≠0) (k:ℕ)
  (hslot:∀i,∀I∈activeInput (child s C R B τ t) |>.slots i,IsCoprime Q I)
  (Bp:actualAllocations (activeInput <| child s C R B τ t).pools <| Q^k) (υ:Character)
include hne hQ hslot

lemma error_volume_cap (v:ℝ) :
    volume (errorInput s C R B τ t Q k Bp υ v)≤
      b^N*(volume s/(𝒩 C*𝒩 Q^k)) := by
  have hv:=common_volume_le N b hb s hc hs C R B τ t hne
  have hq:0≤𝒩 Q^k:=pow_nonneg (Nat.cast_nonneg _) _
  have hh:=div_le_div_of_nonneg_right hv hq
  rw [common_volume] at hh
  rw [active_error_volume s C R B τ t Q hQ k hslot Bp υ v]
  convert hh using 1 <;> ring

lemma error_nominal_cap (v K:ℝ)(hK:0<K) :
    nominal (errorInput s C R B τ t Q k Bp υ v) K≤
      geometry N b*((volume s/(𝒩 C*𝒩 Q^k))^2/K) := by
  have hv:=error_volume_cap N b hb s hc hs C R B τ t hne Q hQ k hslot Bp υ v
  have hh:0≤volume s/(𝒩 C*𝒩 Q^k):=
    div_nonneg (volume_pos s).le <| mul_nonneg (Nat.cast_nonneg _) <| pow_nonneg (Nat.cast_nonneg _) _
  have hp:volume (errorInput s C R B τ t Q k Bp υ v)^2≤
      (b^N)^2*(volume s/(𝒩 C*𝒩 Q^k))^2:=by
    nlinarith [volume_pos (errorInput s C R B τ t Q k Bp υ v),
      mul_nonneg (pow_nonneg (zero_le_one.trans hb) N) hh]
  exact div_le_div_of_nonneg_right hp hK.le |>.trans_eq <| by unfold geometry;ring

end

section
variable (C D:HeckeIdeal)

section
variable (E:Finset <| CommonIndex C D) (K V Z σ δ reserve:ℝ)

def mainRadius :ℝ :=
  mainCommonRadius Z (Real.logb Z 𝒩 D)
    (Real.logb Z <| firstNominalScale C D
      ⟮primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E⟯ K V)
    (Real.logb Z 𝒩 C) σ δ reserve

def errorRadius (p:HeckeO)(k:ℕ):ℝ :=
  errorCommonRadius Z (Real.logb Z 𝒩 D)
    (Real.logb Z <| firstNominalScale C D
      ⟮primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E⟯ K V)
    (Real.logb Z 𝒩 C) σ δ reserve p k

end

variable (hC:Supported C) (hD:Supported D) (hCD:primeSupport C=primeSupport D)
  (E:Finset <| CommonIndex C D) (K V Z σ δ reserve:ℝ)
include hC hD hCD

lemma mainRadius_eq :
    mainRadius C D E K V Z σ δ reserve=
      mainCommonRadius Z (Real.logb Z 𝒩 (commonPart D C))
        (nominalLog C D (∏P∈E,P.val) K V Z)
        (Real.logb Z 𝒩 (commonPart C D)) σ δ reserve := by
  rw [commonPart_eq_left C D hC.1 hCD,commonPart_eq_left D C hD.1 hCD.symm]
  simp only [mainRadius,nominalLog,primeSubsetGenerator,span_idealGenerator]

lemma errorRadius_eq (p:HeckeO)(k:ℕ):
    errorRadius C D E K V Z σ δ reserve p k=
      errorCommonRadius Z (Real.logb Z 𝒩 (commonPart D C))
        (nominalLog C D (∏P∈E,P.val) K V Z)
        (Real.logb Z 𝒩 (commonPart C D)) σ δ reserve p k := by
  rw [commonPart_eq_left C D hC.1 hCD,commonPart_eq_left D C hD.1 hCD.symm]
  simp only [errorRadius,nominalLog,primeSubsetGenerator,span_idealGenerator]

end

variable (N:ℕ) (b σ:ℝ) (hb:1≤b) (hσ:0<σ)

def threshold :ℝ :=
  fixedWidthThreshold 2 (geometry N b) σ (by norm_num) (geometry_pos N b hb) hσ

lemma threshold_gt_one :1<threshold N b σ hb hσ :=
  fixedWidthThreshold_spec 2 (geometry N b) σ (by norm_num) (geometry_pos N b hb) hσ |>.1

variable (Z:ℝ) (hlarge:threshold N b σ hb hσ≤Z) (s:Input ι) (hc:Fintype.card ι≤N) (hs:s.upper≤b)
  (C D R:HeckeIdeal) (hC:Supported C) (hD:Supported D) (hCD:primeSupport C=primeSupport D)
  (E:Finset <| CommonIndex C D) (B:actualAllocations s.pools C) (τ:Character) (t:ℝ)
  (hB:frozenCoefficient B.val C R s.ν s.W s.P≠0)
  (hmod:τ.modulus=s.η.modulus*⟮fixedBadMask⟯*⟮(72:HeckeO)⟯*
    ⟮primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E*activeConductor C D⟯)
  (p:HeckeO) (hp:p≠0) (k:ℕ) (hk:k=0∨k=5∨k=6)
  (hslot:∀i,∀I∈activeInput (child s C R B τ t) |>.slots i,IsCoprime ⟮p⟯ I)
  (Bp:actualAllocations (activeInput <| child s C R B τ t).pools <| ⟮p⟯^(k+1))
  (υ:Character) (χ₀:RayCharacter) (v:ℝ)
  (hN:υ.modulus.absNorm≤radicalBound (childCharacter τ χ₀) fixedBadMask p (errorMovingExponent k))
  (K δ reserve ξ q Mparent:ℝ) (hK:0<K) (hδ:0≤δ) (hr:0≤reserve) (hξ:ξ≤σ/4)
  (hη:(s.η.modulus.absNorm:ℝ)≤Z^q) (hparent:Real.logb Z K+q≤Mparent) (S:HeckeIdeals)
  (β:HeckeIdeal→ℂ) (C₂ D₂:HeckeIdeal) (hC₂:Supported C₂) (hD₂:Supported D₂)
  (U:Finset <| CommonIndex C₂ D₂) (family:RayCharacter→Character)
include hlarge hc hs hC hD hCD hB hmod hK hδ hr hξ hη hparent

theorem main_child_width
    (hf:Family τ C₂ D₂ hC₂ hD₂ U family)(rows:Finset HeckeO)(W:𝒮ℂ)(n:Fin 4→ℤ)
    (hne:physicalBlock τ t S β C₂ D₂ hC₂ hD₂ U
      (frequencyRadius (nominal (child s C R B τ t) <| mainRadius C D E K (volume s) Z σ δ reserve) Z ξ)
      rows W (mainRadius C D E K (volume s) Z σ δ reserve) n≠0)(χ:RayCharacter) :
    Real.logb Z (dyadicScale <| n 1)+Real.logb Z (family χ |>.modulus.absNorm:ℝ)<Mparent-σ/2 := by
  have hZ :=threshold_gt_one N b σ hb hσ |>.trans_le hlarge
  let L:=mainRadius C D E K (volume s) Z σ δ reserve
  have hL:0<L:=by unfold L mainRadius mainCommonRadius;exact Real.rpow_pos_of_pos (zero_lt_one.trans hZ) _
  have he:=mainRadius_eq C D hC hD hCD E K (volume s) Z σ δ reserve
  have hhscale:nominal (child s C R B τ t) L≤geometry N b*
      ((volume s/𝒩 (commonPart C D))^2/L):=by
    simpa only [commonPart_eq_left C D hC.1 hCD] using (main_nominal_cap N b hb s hc hs C R B τ t L hL hB)
  obtain ⟨z,hz,hball⟩:=actual_ball_witness τ t S β C₂ D₂ hC₂ hD₂ U _ rows W L n hne
  have hw:=main_declared_width_drop s.η τ fixedBadMask fixedBadMask_ne_zero C D E
    K (volume s) Z σ δ reserve hK (volume_pos s) hZ hmod hf t S β rows W
    (nominal (child s C R B τ t) L) (geometry N b) ξ (nominal_pos _ L hL)
    (geometry_pos N b hb) (by simpa only [←he] using hhscale) n
    (by simpa only [←he] using hne) χ ballProfile 2 (by norm_num) ball_support z hz
    (by rw [hball];exact one_ne_zero) rfl q hη hσ hδ hr hξ hlarge
  have hlog:Real.logb Z (dyadicScale <| n 1)≤Real.logb Z (max 1 <| 2*dyadicScale (n 1)):=by
    apply Real.logb_le_logb_of_le hZ <| dyadicScale_pos _
    exact (by linarith [dyadicScale_pos (n 1)]:dyadicScale (n 1)≤2*dyadicScale (n 1)).trans <| le_max_right _ _
  linarith

include hp hk hslot hN in
theorem error_child_width
    (hf:Family υ C₂ D₂ hC₂ hD₂ U family)(rows:Finset HeckeO)(W:𝒮ℂ)(n:Fin 4→ℤ)
    (hne:physicalBlock υ v S β C₂ D₂ hC₂ hD₂ U
      (frequencyRadius (nominal (errorInput s C R B τ t ⟮p⟯ (k+1) Bp υ v)
        <| errorRadius C D E K (volume s) Z σ δ reserve p <| k+1) Z ξ)
      rows W (errorRadius C D E K (volume s) Z σ δ reserve p <| k+1) n≠0)(χ:RayCharacter) :
    Real.logb Z (dyadicScale <| n 1)+Real.logb Z (family χ |>.modulus.absNorm:ℝ)<Mparent-σ/2 := by
  have hZ :=threshold_gt_one N b σ hb hσ |>.trans_le hlarge
  have hQ :=Ideal.span_singleton_eq_bot.not.mpr hp
  let L:=errorRadius C D E K (volume s) Z σ δ reserve p <| k+1
  have hL:0<L:=by unfold L errorRadius errorCommonRadius;exact Real.rpow_pos_of_pos (zero_lt_one.trans hZ) _
  have he:=errorRadius_eq C D hC hD hCD E K (volume s) Z σ δ reserve p <| k+1
  have hscale:=error_nominal_cap N b hb s hc hs C R B τ t hB ⟮p⟯ hQ (k+1) hslot Bp υ v L hL
  have hpn:𝒩 ⟮p⟯=normValue p:=rfl
  have hhscale:nominal (errorInput s C R B τ t ⟮p⟯ (k+1) Bp υ v) L≤geometry N b*
      ((volume s/((commonPart C D).absNorm*normValue p^(k+1)))^2/L):=by
    simpa only [commonPart_eq_left C D hC.1 hCD,hpn] using hscale
  obtain ⟨z,hz,hball⟩:=actual_ball_witness υ v S β C₂ D₂ hC₂ hD₂ U _ rows W L n hne
  have hw:=error_declared_width_drop s.η τ fixedBadMask fixedBadMask_ne_zero C D E
    K (volume s) Z σ δ reserve hK (volume_pos s) hZ hmod υ χ₀ p hp k hk hN hf v S β rows W
    (nominal (errorInput s C R B τ t ⟮p⟯ (k+1) Bp υ v) L) (geometry N b) ξ
    (nominal_pos _ L hL) (geometry_pos N b hb) (by simpa only [←he] using hhscale) n
    (by simpa only [←he] using hne) χ ballProfile 2 (by norm_num) ball_support z hz
    (by rw [hball];exact one_ne_zero) rfl q hη hσ hδ hr hξ hlarge
  have hlog:Real.logb Z (dyadicScale <| n 1)≤Real.logb Z (max 1 <| 2*dyadicScale (n 1)):=by
    apply Real.logb_le_logb_of_le hZ <| dyadicScale_pos _
    exact (by linarith [dyadicScale_pos (n 1)]:dyadicScale (n 1)≤2*dyadicScale (n 1)).trans <| le_max_right _ _
  linarith

end OAI.SevenEighths.CenteredMomentEnergyAmplifiedChildWidth
