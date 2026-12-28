module

public import OAI.NumberTheory.DirichletL.Moments.AmplifiedChildWidth
public import OAI.NumberTheory.DirichletL.Moments.FirstAmplifiedActiveCapacitySource
public import OAI.NumberTheory.DirichletL.Energy.AmplifiedRayDictionary
public import OAI.NumberTheory.DirichletL.Moments.FirstAmplifiedCapacityCommon

@[expose] public noncomputable section

namespace OAI

open scoped SchwartzMap

namespace SevenEighths.CenteredMomentEnergyAmplifiedChildWidth

open ActualEisensteinCubic ConcretePrimeRowBridge HeckeFamily CanonicalQuadraticSieve CompletedGauss RayFourExpansion CenteredMomentCommonRadialData CenteredMomentCommonAllocationSum CenteredMomentSourceLiveColumn CenteredMomentAmplificationChildInput CenteredMomentAmplificationChildSourceCaps CenteredMomentFirstAmplificationChoice CenteredMomentAmplifiedRetainedRadius CenteredMomentFirstAmplifiedActiveCapacitySource CenteredMomentFirstSecondActiveErrorGates CenteredMomentFirstAnnularInput CenteredMomentSecondPhysicalBlock CenteredMomentSecondCanonical CenteredMomentSecondExceptionalFamily CenteredMomentSecondChildRadialWidth CenteredMomentSecondDyadicRowSupport CenteredMomentSecondHeightFamily CenteredMomentSectorLocalization CenteredMomentCanonicalFirst CenteredMomentCompleteCommon CenteredMomentFirstScale CenteredMomentAmplifiedChildWidth CenteredMomentAmplificationRadicalFamily CenteredMomentAmplificationActiveFactor CenteredMomentChildRows

local notation "O" => HeckeFamily.O

variable {ι:Type*} [Fintype ι]

lemma ball_support : Function.support ballProfile ⊆Set.Iic 2 := by
  intro x hx
  by_cases h:0≤x
  · exact (ballProfile_support_upper x h hx).le
  grind

theorem actual_ball_witness (η)(t)(S:Finset (Ideal O))(β:Ideal O→ℂ)
    (C D:Ideal O)(hC:Supported C)(hD:Supported D)(U)
    (R)(rows:Finset O)(W)(K)(n)
    (hne:physicalBlock η t S β C D hC hD U R rows W K n≠0) :
    ∃z:O,z≠0 ∧ ballProfile (normValue z/dyadicScale (n 1))=1 := by
  obtain ⟨z,_,hz,hz0,_⟩:=physicalBlock_live_dyadic_witness η t S β C D hC hD U R rows W K n hne
  refine ⟨z,hz0,ballProfile_one _ (div_nonneg (normValue_pos z hz0).le (dyadicScale_pos _).le) ?_⟩
  exact (div_le_one (dyadicScale_pos _)).mpr (dyadicRows_norm rows n z hz).2.le

section
variable (N : ℕ) (b : ℝ)

def geometry := (b^N)^2

lemma geometry_pos(hb:1≤b):0<geometry N b := by
  unfold geometry
  positivity

end

section
variable (C D : Ideal O) (E : Finset (CommonIndex C D)) (K V Z σ δ reserve : ℝ)

def mainRadius :=
  mainCommonRadius Z (Real.logb Z D.absNorm)
    (Real.logb Z (firstNominalScale C D
      (Ideal.span {primeSubsetGenerator (fun P =>P.val) E}) K V))
    (Real.logb Z C.absNorm) σ δ reserve

def errorRadius(p:O)(k) :=
  errorCommonRadius Z (Real.logb Z D.absNorm)
    (Real.logb Z (firstNominalScale C D
      (Ideal.span {primeSubsetGenerator (fun P =>P.val) E}) K V))
    (Real.logb Z C.absNorm) σ δ reserve p k

end

variable (N : ℕ) (b σ : ℝ) (hb : 1≤b) (hσ : 0<σ)

def threshold:ℝ :=
  fixedWidthThreshold 2 (geometry N b) σ (by norm_num) (geometry_pos N b hb) hσ

lemma threshold_gt_one:1<threshold N b σ hb hσ :=
  (fixedWidthThreshold_spec 2 (geometry N b) σ (by norm_num) (geometry_pos N b hb) hσ).1

variable (Z : ℝ) (hlarge : threshold N b σ hb hσ≤Z) (s : Input ι) (hc : Fintype.card ι≤N) (hs : s.upper≤b) (C D R : Ideal O) (hC : Supported C) (hD : Supported D) (hCD : primeSupport C=primeSupport D) (E : Finset (CommonIndex C D)) (B : actualAllocations s.pools C) (τ : Character) (t : ℝ) (hB : frozenCoefficient B.val C R s.ν s.W s.P≠0) (hmod : τ.modulus=s.η.modulus*Ideal.span {fixedBadMask}*Ideal.span {(72:O)}* Ideal.span {primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E*activeConductor C D})
include hlarge hc hs hC hD hCD hB hmod

theorem main_child_width
    (K δ reserve ξ q Mparent)(hK:0<K)(hδ:0≤δ)(hr:0≤reserve)(hξ:ξ≤σ/4)
    (hη: s.η.modulus.absNorm ≤Z^q)(hparent:Real.logb Z K+q≤Mparent)
    (S:Finset (Ideal O))(β:Ideal O→ℂ)(C₂ D₂:Ideal O)(hC₂:Supported C₂)(hD₂:Supported D₂)
    (U)(family)
    (hf:Family τ C₂ D₂ hC₂ hD₂ U family)(rows:Finset O)(W)(n)
    (hne:physicalBlock τ t S β C₂ D₂ hC₂ hD₂ U
      (frequencyRadius (nominal (child s C R B τ t) (mainRadius C D E K (volume s) Z σ δ reserve)) Z ξ)
      rows W (mainRadius C D E K (volume s) Z σ δ reserve) n≠0)(χ) :
    Real.logb Z (dyadicScale (n 1))+Real.logb Z ((family χ).modulus.absNorm)<Mparent-σ/2 := by
  have hZ := (threshold_gt_one N b σ hb hσ).trans_le hlarge
  let L:=mainRadius C D E K (volume s) Z σ δ reserve
  have hL:0<L:=by unfold L mainRadius mainCommonRadius;positivity
  have he:=show mainRadius C D E K (volume s) Z σ δ reserve= mainCommonRadius Z (Real.logb Z ((commonPart D C).absNorm:ℝ)) (nominalLog C D (∏P∈E,P.val) K (volume s) Z) (Real.logb Z ((commonPart C D).absNorm:ℝ)) σ δ reserve by
      rw [commonPart_eq_left C D hC.1 hCD,commonPart_eq_left D C hD.1 hCD.symm]
      simp only [mainRadius,nominalLog,primeSubsetGenerator,span_idealGenerator]
  have hscale:=show nominal (child s C R B τ t) L≤geometry N b*((volume s/(C.absNorm:ℝ))^2/L) by
      have hv:=common_volume_le N b hb s hc hs C R B τ t hB
      have hv':volume (child s C R B τ t)≤b^N*(volume s/C.absNorm):=by grind
      exact (div_le_div_of_nonneg_right (show volume (child s C R B τ t)^2≤(b^N)^2*(volume s/C.absNorm)^2 by nlinarith [volume_pos (child s C R B τ t)]) hL.le).trans_eq (by unfold geometry;ring)
  obtain ⟨z,hz,hball⟩:=actual_ball_witness τ t S β C₂ D₂ hC₂ hD₂ U _ rows W L n hne
  have hlog:Real.logb Z (dyadicScale (n 1))≤Real.logb Z (max 1 (2*dyadicScale (n 1))):=by
    apply Real.logb_le_logb_of_le hZ (dyadicScale_pos _)
    exact (by linarith [dyadicScale_pos (n 1)]:dyadicScale (n 1)≤2*dyadicScale (n 1)).trans (le_max_right _ _)
  linarith [main_declared_width_drop s.η τ fixedBadMask fixedBadMask_ne_zero C D E K (volume s) Z σ δ reserve hK (volume_pos s) hZ hmod hf t S β rows W (nominal (child s C R B τ t) L) (geometry N b) ξ (nominal_pos _ L hL) (geometry_pos N b hb) (by simpa only [←he] using by simpa only [commonPart_eq_left C D hC.1 hCD] using hscale) n (by simpa only [←he] using hne) χ ballProfile 2 (by norm_num) ball_support z hz (by grind) rfl q hη hσ hδ hr hξ hlarge]

theorem error_child_width
    (p:O)(hp:p≠0)(k:ℕ)(hk:k=0∨k=5∨k=6)
    (hslot:∀i,∀I∈(activeInput (child s C R B τ t)).slots i,IsCoprime (Ideal.span {p}) I)
    (Bp:actualAllocations (activeInput (child s C R B τ t)).pools (Ideal.span {p} ^(k+1)))
    (υ:Character)(χ₀:RayCharacter)(v:ℝ)
    (hN:υ.modulus.absNorm≤radicalBound (childCharacter τ χ₀) fixedBadMask p (errorMovingExponent k))
    (K δ reserve ξ q Mparent:ℝ)(hK:0<K)(hδ:0≤δ)(hr:0≤reserve)(hξ:ξ≤σ/4)
    (hη:(s.η.modulus.absNorm:ℝ)≤Z^q)(hparent:Real.logb Z K+q≤Mparent)
    (S:Finset (Ideal O))(β:Ideal O→ℂ)(C₂ D₂:Ideal O)(hC₂:Supported C₂)(hD₂:Supported D₂)
    (U:Finset (CommonIndex C₂ D₂))(family:RayCharacter→Character)
    (hf:Family υ C₂ D₂ hC₂ hD₂ U family)(rows:Finset O)(W:𝓢(ℝ,ℂ))(n:Fin 4→ℤ)
    (hne:physicalBlock υ v S β C₂ D₂ hC₂ hD₂ U
      (frequencyRadius (nominal (errorInput s C R B τ t (Ideal.span {p}) (k+1) Bp υ v)
        (errorRadius C D E K (volume s) Z σ δ reserve p (k+1))) Z ξ)
      rows W (errorRadius C D E K (volume s) Z σ δ reserve p (k+1)) n≠0)(χ:RayCharacter) :
    Real.logb Z (dyadicScale (n 1))+Real.logb Z ((family χ).modulus.absNorm:ℝ)<Mparent-σ/2 := by
  have hZ := (threshold_gt_one N b σ hb hσ).trans_le hlarge
  let L:=errorRadius C D E K (volume s) Z σ δ reserve p (k+1)
  have hL:0<L:=by unfold L errorRadius errorCommonRadius;positivity
  have he:=show errorRadius C D E K (volume s) Z σ δ reserve p (k+1)= errorCommonRadius Z (Real.logb Z ((commonPart D C).absNorm:ℝ)) (nominalLog C D (∏P∈E,P.val) K (volume s) Z) (Real.logb Z ((commonPart C D).absNorm:ℝ)) σ δ reserve p (k+1) by
      rw [commonPart_eq_left C D hC.1 hCD,commonPart_eq_left D C hD.1 hCD.symm]
      simp only [errorRadius,nominalLog,primeSubsetGenerator,span_idealGenerator]
  have hscale:=show nominal (errorInput s C R B τ t (Ideal.span {p}) (k+1) Bp υ v) L≤ geometry N b*((volume s/((C.absNorm:ℝ)*((Ideal.span {p}).absNorm:ℝ)^(k+1)))^2/L) by
      have hv:=show volume (errorInput s C R B τ t (Ideal.span {p}) (k+1) Bp υ v)≤ b^N*(volume s/((C.absNorm:ℝ)*((Ideal.span {p}).absNorm:ℝ)^(k+1))) by
          have hv:=common_volume_le N b hb s hc hs C R B τ t hB
          have hh:=div_le_div_of_nonneg_right hv (show 0≤((Ideal.span {p}).absNorm:ℝ)^(k+1) by positivity)
          rw [common_volume] at hh
          rw [active_error_volume s C R B τ t (Ideal.span {p}) (Ideal.span_singleton_eq_bot.not.mpr hp) (k+1) hslot Bp υ v]
          convert hh using 1 <;> ring
      exact (div_le_div_of_nonneg_right (show volume (errorInput s C R B τ t (Ideal.span {p}) (k+1) Bp υ v)^2≤ (b^N)^2*(volume s/((C.absNorm:ℝ)*((Ideal.span {p}).absNorm:ℝ)^(k+1)))^2 by nlinarith [volume_pos (errorInput s C R B τ t (Ideal.span {p}) (k+1) Bp υ v)]) hL.le).trans_eq (by unfold geometry;ring)
  obtain ⟨z,hz,hball⟩:=actual_ball_witness υ v S β C₂ D₂ hC₂ hD₂ U _ rows W L n hne
  have hlog:Real.logb Z (dyadicScale (n 1))≤Real.logb Z (max 1 (2*dyadicScale (n 1))):=by
    apply Real.logb_le_logb_of_le hZ (dyadicScale_pos _)
    exact (by linarith [dyadicScale_pos (n 1)]:dyadicScale (n 1)≤2*dyadicScale (n 1)).trans (le_max_right _ _)
  linarith [error_declared_width_drop s.η τ fixedBadMask fixedBadMask_ne_zero C D E K (volume s) Z σ δ reserve hK (volume_pos s) hZ hmod υ χ₀ p hp k hk hN hf v S β rows W (nominal (errorInput s C R B τ t (Ideal.span {p}) (k+1) Bp υ v) L) (geometry N b) ξ (nominal_pos _ L hL) (geometry_pos N b hb) (by simpa only [←he] using by simpa only [commonPart_eq_left C D hC.1 hCD,show (Ideal.span {p}).absNorm =normValue p from rfl] using hscale) n (by simpa only [←he] using hne) χ ballProfile 2 (by norm_num) ball_support z hz (by rw [hball];exact one_ne_zero) rfl q hη hσ hδ hr hξ hlarge]
