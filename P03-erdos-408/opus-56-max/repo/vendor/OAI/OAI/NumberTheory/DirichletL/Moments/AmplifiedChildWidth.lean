module

public import OAI.NumberTheory.DirichletL.Moments.AmplificationRadicalChoice
public import OAI.NumberTheory.DirichletL.Moments.SecondChildRadialWidth
public import OAI.NumberTheory.DirichletL.Moments.CommonRadiusSaving
public import OAI.NumberTheory.DirichletL.Moments.FirstPhysicalLedger

@[expose] public noncomputable section

namespace OAI

open scoped SchwartzMap

namespace SevenEighths.CenteredMomentAmplifiedChildWidth

open ActualEisensteinCubic HeckeFamily CanonicalQuadraticSieve RayFourExpansion CenteredMomentCanonicalFirst CenteredMomentCompleteCommon CenteredMomentFirstCanonicalFamily CenteredMomentFirstScale CenteredMomentFirstAmplificationChoice CenteredMomentAmplifiedRetainedRadius CenteredMomentAmplificationRadicalFamily CenteredMomentAmplificationActiveFactor CenteredMomentChildRows CenteredMomentSecondRadicalBudget CenteredMomentSecondExceptionalFamily CenteredMomentSecondChildRadialWidth CenteredMomentSecondPhysicalBlock CenteredMomentSecondCanonical CenteredMomentSecondHeightFamily CenteredMomentSectorLocalization

local notation "O" => HeckeFamily.O

theorem modulus_pos (η:Character) : 0<(η.modulus.absNorm:ℝ) :=
  norm_pos _ η.modulus_ne_bot

theorem span_pos (m:O)(hm:m≠0) : 0<((Ideal.span {m}).absNorm:ℝ) :=
  norm_pos _ (Ideal.span_singleton_eq_bot.not.mpr hm)

theorem canonical_modulus_log (η ρ:Character)(m)(hm:m≠0)
    (I J:Ideal O)(A)(Z)
    (hmod:ρ.modulus=η.modulus*Ideal.span {m}*Ideal.span {(72:O)}*
      Ideal.span {primeSubsetGenerator (fun P:CommonIndex I J=>P.val) A*activeConductor I J}) :
    Real.logb Z (ρ.modulus.absNorm:ℝ)=
      Real.logb Z η.modulus.absNorm +Real.logb Z ((Ideal.span {m}).absNorm)+
      Real.logb Z ((Ideal.span {(72:O)}).absNorm)+
      Real.logb Z ((∏P∈A,P.val).absNorm)+
      Real.logb Z ((Ideal.span {activeConductor I J}).absNorm) := by
  have he:0<((∏P∈A,P.val).absNorm:ℝ) := by
    apply norm_pos
    exact Finset.prod_ne_zero_iff.mpr (fun P _=>(IdealMobiusDivisorSum.support_prime (Finset.mem_inter.mp P.property).1).ne_zero)
  rw [hmod,first_displayed_norm]
  push_cast
  rw [Real.logb_mul (mul_pos (mul_pos (modulus_pos η) (span_pos m hm))
      (span_pos 72 (by norm_num))).ne' (mul_pos he (active_norm_pos I J)).ne',
    Real.logb_mul (mul_pos (modulus_pos η) (span_pos m hm)).ne'
      (span_pos 72 (by norm_num)).ne',
    Real.logb_mul (modulus_pos η).ne' (span_pos m hm).ne',
    Real.logb_mul he.ne' (active_norm_pos I J).ne']
  ring

theorem physical_declared_budget {η }{C D:Ideal O}
    {hC:Supported C}{hD:Supported D}{U }
    {τ }(h:Family η C D hC hD U τ)
    (t)(S:Finset (Ideal O))(β:Ideal O→ℂ)(rows:Finset O)(W)
    (Z H L Tsec Csec ξ)(hZ:1<Z)(hH:0<H)(hL:0<L)(hT:0<Tsec)(hCs:0<Csec)
    (hscale:Tsec≤Csec*(H^2/L))(n)
    (hne:physicalBlock η t S β C D hC hD U (frequencyRadius Tsec Z ξ) rows W L n≠0)
    (χ)(Φ:ℝ→ℂ)(b)(hb:0<b)(hs:Function.support Φ⊆Set.Iic b)
    (y:O)(hy0:y≠0)(hy:Φ (normValue y/dyadicScale (n 1))≠0) :
    Real.logb Z (max 1 (b*dyadicScale (n 1)))+Real.logb Z ((τ χ).modulus.absNorm)≤
      2*Real.logb Z H-Real.logb Z L+Real.logb Z η.modulus.absNorm +ξ/2+
      Real.logb Z (16*b*Csec* fixedFactor) := by
  have hh:=show Real.logb Z (b*dyadicScale (n 1))+Real.logb Z ((τ χ).modulus.absNorm:ℝ)≤ 2*Real.logb Z H-Real.logb Z L+Real.logb Z (η.modulus.absNorm:ℝ)- Real.logb Z (normValue (commonFrequencyGenerator C D))+ Real.logb Z ((∏P∈U,P.val).absNorm:ℝ)+ξ/2+ Real.logb Z (16*b*Csec*(fixedFactor:ℝ)) by
      have hw:=show Real.logb Z (b*dyadicScale (n 1))+Real.logb Z ((τ χ).modulus.absNorm:ℝ)≤ Real.logb Z (frequencyRadius Tsec Z ξ)+Real.logb Z (η.modulus.absNorm:ℝ)- Real.logb Z (normValue (commonFrequencyGenerator C D))+ Real.logb Z ((∏P∈U,P.val).absNorm:ℝ)+Real.logb Z (16*b*(fixedFactor:ℝ)) by
          have hF:0<fixedFactor:=by exact_mod_cast fixedFactor_pos
          rw [Real.logb_mul hb.ne' (dyadicScale_pos (n 1)).ne',show Real.logb Z (16*b*fixedFactor)= Real.logb Z b+Real.logb Z (16*fixedFactor) by
              rw [←Real.logb_mul hb.ne' (by positivity)]
              congr 1
              ring]
          linarith [show Real.logb Z (dyadicScale (n 1))+Real.logb Z ((τ χ).modulus.absNorm:ℝ)≤ Real.logb Z (frequencyRadius Tsec Z ξ)+Real.logb Z (η.modulus.absNorm:ℝ)- Real.logb Z (normValue (commonFrequencyGenerator C D))+ Real.logb Z ((∏P∈U,P.val).absNorm:ℝ)+Real.logb Z (16*(fixedFactor:ℝ)) by
              obtain ⟨z,hzl,_,hz0,hscale⟩:=physicalBlock_live_dyadic_witness η t S β C D hC hD U (frequencyRadius Tsec Z ξ) rows W L n hne
              have hh:=Real.logb_le_logb_of_le hZ (dyadicScale_pos (n 1)) hscale.le
              rw [Real.logb_mul (by norm_num) (normValue_pos z hz0).ne'] at hh
              have hF:0<fixedFactor:=by exact_mod_cast fixedFactor_pos
              have hf:Real.logb Z (16*fixedFactor)=
                  Real.logb Z 4+Real.logb Z (4*fixedFactor) := by
                rw [←Real.logb_mul (by norm_num) (by positivity)]
                congr 1
                ring
              linarith [(h.physical_budget t S β (frequencyRadius Tsec Z ξ) rows W L hL n hne χ).2 Z hZ z hzl]]
      have hl:=Real.logb_le_logb_of_le hZ hT hscale
      rw [Real.logb_mul hCs.ne' (div_pos (sq_pos_of_pos hH) hL).ne',
        Real.logb_div (sq_pos_of_pos hH).ne' hL.ne',Real.logb_pow] at hl
      have hr:Real.logb Z (frequencyRadius Tsec Z ξ)≤
          2*Real.logb Z H-Real.logb Z L+ξ/2+Real.logb Z Csec := by
        rw [frequencyRadius,Real.logb_mul hT.ne'
          (Real.rpow_pos_of_pos (zero_lt_one.trans hZ) _).ne',
          Real.logb_rpow (zero_lt_one.trans hZ) hZ.ne']
        grind
      have hF:0<fixedFactor:=by exact_mod_cast fixedFactor_pos
      have hf:Real.logb Z (16*b*Csec*fixedFactor)=
          Real.logb Z Csec+Real.logb Z (16*b*fixedFactor) := by
        rw [←Real.logb_mul hCs.ne' (by positivity)]
        congr 1
        ring
      grind
  have hc:=show Real.logb Z ((∏P∈U,P.val).absNorm:ℝ)≤Real.logb Z (normValue (commonFrequencyGenerator C D)) by
      have hh:=OAI.SevenEighths.CenteredMomentDescentLedger.common_log_ge_unit (commonPrime C D) (commonPrime_supported C D hC)
        (leftExponent C D) (rightExponent C D) (leftExponent_pos C D) (rightExponent_pos C D) U Z hZ
      rw [←OAI.SevenEighths.CenteredMomentSecondCanonicalLedger.commonFrequencyGenerator_span C D hC] at hh
      simpa only [OAI.SevenEighths.CenteredMomentPartitionNorm.unitIdeal,commonPrime_span C D hC,normValue] using hh
  have hbH:1≤b*dyadicScale (n 1):=(normValue_ge_one y hy0).trans
    (radial_support_bound n Φ b hs y hy)
  grind

def presentationFactor  :=
  (Ideal.span {(72:O)}).absNorm *(fixedFactor:ℝ)

theorem presentationFactor_pos : 0<presentationFactor :=
  mul_pos (span_pos 72 (by norm_num)) (by exact_mod_cast fixedFactor_pos)

theorem presentationFactor_log (Z) : Real.logb Z presentationFactor=
    2*Real.logb Z ((Ideal.span {(72:O)}).absNorm)+
      Real.logb Z ((Ideal.span {(12:O)}).absNorm)+
      Real.logb Z ((Ideal.span {fixedBadMask}).absNorm) := by
  unfold presentationFactor fixedFactor
  push_cast
  rw [Real.logb_mul (span_pos 72 (by norm_num)).ne'
      (mul_pos (mul_pos (span_pos 12 (by norm_num)) (span_pos fixedBadMask fixedBadMask_ne_zero))
        (span_pos 72 (by norm_num))).ne',
    Real.logb_mul (mul_pos (span_pos 12 (by norm_num)) (span_pos fixedBadMask fixedBadMask_ne_zero)).ne'
      (span_pos 72 (by norm_num)).ne',
    Real.logb_mul (span_pos 12 (by norm_num)).ne' (span_pos fixedBadMask fixedBadMask_ne_zero).ne']
  ring

theorem exists_fixed_width_threshold (b Csec σ)(hb:0<b)(hCs:0<Csec)(hσ:0<σ) :
    ∃Z₀,1<Z₀ ∧ ∀Z,Z₀≤Z→∀ξ,ξ≤σ/4→
      Real.logb Z ((Ideal.span {fixedBadMask}).absNorm)+ξ/2+
      Real.logb Z (16*b*Csec* fixedFactor *presentationFactor)<σ/2 := by
  have hF:0<fixedFactor:=by exact_mod_cast fixedFactor_pos
  let C:ℝ:= (Ideal.span {fixedBadMask}).absNorm *(16*b*Csec*fixedFactor*presentationFactor)
  obtain ⟨Z₀,hZ₀⟩:=Filter.eventually_atTop.1 (((Filter.tendsto_atTop.1 (tendsto_rpow_atTop (show 0<σ/4 by linarith))) C).and (Filter.eventually_gt_atTop 1))
  refine ⟨max 2 Z₀,lt_of_lt_of_le (by norm_num) (le_max_left _ _),?_⟩
  intro Z hZ ξ hξ
  obtain ⟨hCZ,hZ1⟩:=hZ₀ Z ((le_max_right _ _).trans hZ)
  have hh := (Real.logb_le_iff_le_rpow hZ1 (show 0<C from mul_pos (span_pos fixedBadMask fixedBadMask_ne_zero)
        (mul_pos (by positivity) presentationFactor_pos))).mpr hCZ
  rw [Real.logb_mul (span_pos fixedBadMask fixedBadMask_ne_zero).ne'
    (mul_pos (by positivity) presentationFactor_pos).ne'] at hh
  linarith

section
variable (b Csec σ : ℝ) (hb : 0<b) (hCs : 0<Csec) (hσ : 0<σ)

def fixedWidthThreshold  :=
  (exists_fixed_width_threshold b Csec σ hb hCs hσ).choose

theorem fixedWidthThreshold_spec :
    1<fixedWidthThreshold b Csec σ hb hCs hσ ∧
    ∀Z,fixedWidthThreshold b Csec σ hb hCs hσ≤Z→∀ξ,ξ≤σ/4→
      Real.logb Z ((Ideal.span {fixedBadMask}).absNorm)+ξ/2+
      Real.logb Z (16*b*Csec* fixedFactor *presentationFactor)<σ/2 :=
  (exists_fixed_width_threshold b Csec σ hb hCs hσ).choose_spec

end

section

variable (η ρ:Character)(m:O)(hm:m≠0)(I J:Ideal O)(A:Finset (CommonIndex I J))
  (K X Z σ δ reserve:ℝ)(hK:0<K)(hX:0<X)(hZ:1<Z)
  (hmod:ρ.modulus=η.modulus*Ideal.span {m}*Ideal.span {(72:O)}*
    Ideal.span {primeSubsetGenerator (fun P:CommonIndex I J=>P.val) A*activeConductor I J})

local notation "cc" => Real.logb Z (Ideal.absNorm (commonPart I J):ℝ)

local notation "dd" => Real.logb Z (Ideal.absNorm (commonPart J I):ℝ)

local notation "kk" => nominalLog I J (∏P∈A,Subtype.val P) K X Z

local notation "Lm" => mainCommonRadius Z dd kk cc σ δ reserve

local notation "Hx" => X/Ideal.absNorm (commonPart I J)

local notation "parentWidth" => Real.logb Z K+Real.logb Z (Ideal.absNorm (Character.modulus η):ℝ)+Real.logb Z (Ideal.absNorm (Ideal.span (Singleton.singleton m)):ℝ)

include σ δ reserve hm hK hX hZ hmod

theorem main_declared_width_drop {C D:Ideal O}{hC:Supported C}{hD:Supported D}
    {U }{τ }(h:Family ρ C D hC hD U τ)
    (t)(S:Finset (Ideal O))(β:Ideal O→ℂ)(rows:Finset O)(W)
    (Tsec Csec ξ)(hT:0<Tsec)(hCs:0<Csec)(hscale:Tsec≤Csec*(Hx^2/Lm))
    (n)
    (hne:physicalBlock ρ t S β C D hC hD U (frequencyRadius Tsec Z ξ) rows W Lm n≠0)
    (χ)(Φ:ℝ→ℂ)(b)(hb:0<b)(hs:Function.support Φ⊆Set.Iic b)
    (y:O)(hy0:y≠0)(hy:Φ (normValue y/dyadicScale (n 1))≠0)
    (hmask:m=fixedBadMask)(q)(hcap: η.modulus.absNorm ≤Z^q)
    (hσ:0<σ)(hδ:0≤δ)(hr:0≤reserve)(hξ:ξ≤σ/4)
    (hlarge:fixedWidthThreshold b Csec σ hb hCs hσ≤Z) :
    Real.logb Z (max 1 (b*dyadicScale (n 1)))+Real.logb Z ((τ χ).modulus.absNorm)<
      Real.logb Z K+q-σ/2 := by
  have hw:=show Real.logb Z (max 1 (b*dyadicScale (n 1)))+Real.logb Z ((τ χ).modulus.absNorm:ℝ)≤ parentWidth-2*σ-δ-reserve+ξ/2+ Real.logb Z (16*b*Csec*(fixedFactor:ℝ)*presentationFactor) by
      have hF:0<fixedFactor:=by exact_mod_cast fixedFactor_pos
      rw [Real.logb_mul (by positivity : 0<16*b*Csec*fixedFactor).ne' presentationFactor_pos.ne']
      linarith [physical_declared_budget h t S β rows W Z Hx Lm Tsec Csec ξ hZ (div_pos hX (norm_pos _ (commonPart_ne_zero I J))) (Real.rpow_pos_of_pos (zero_lt_one.trans hZ) _) hT hCs hscale n hne χ Φ b hb hs y hy0 hy, show 2*Real.logb Z Hx-Real.logb Z Lm+Real.logb Z (ρ.modulus.absNorm:ℝ)≤ parentWidth+Real.logb Z presentationFactor-2*σ-δ-reserve by
          linarith [show Real.logb Z ((Ideal.span {(72:O)}).absNorm:ℝ)≤Real.logb Z presentationFactor by
              apply Real.logb_le_logb_of_le hZ (span_pos 72 (by norm_num))
              exact le_mul_of_one_le_right (span_pos 72 (by norm_num)).le (by exact_mod_cast fixedFactor_pos), show 2*Real.logb Z (X/(commonPart I J).absNorm)- Real.logb Z (mainCommonRadius Z (Real.logb Z (Ideal.absNorm (commonPart J I):ℝ)) (nominalLog I J (∏P∈A,P.val) K X Z) (Real.logb Z (Ideal.absNorm (commonPart I J):ℝ)) σ δ reserve)+ Real.logb Z (ρ.modulus.absNorm:ℝ)≤ Real.logb Z K+Real.logb Z (η.modulus.absNorm:ℝ)+ Real.logb Z ((Ideal.span {m}).absNorm:ℝ)+Real.logb Z ((Ideal.span {(72:O)}).absNorm:ℝ)- 2*σ-δ-reserve by
              rw [Real.logb_div hX.ne' (norm_pos _ (commonPart_ne_zero I J)).ne',
                mainCommonRadius,Real.logb_rpow (zero_lt_one.trans hZ) hZ.ne',
                nominalLog,CenteredMomentFirstPhysicalLedger.nominal_log I J _ (Finset.prod_ne_zero_iff.mpr (fun P _=>(IdealMobiusDivisorSum.support_prime (Finset.mem_inter.mp P.property).1).ne_zero)) Z K X hK hX,
                canonical_modulus_log η ρ m hm I J A Z hmod]
              grind]]
  have hq:Real.logb Z η.modulus.absNorm≤q:=
    (Real.logb_le_iff_le_rpow hZ (modulus_pos η)).mpr hcap
  have hc:=(fixedWidthThreshold_spec b Csec σ hb hCs hσ).2 Z hlarge ξ hξ
  grind

theorem error_declared_width_drop (θ)(χ₀)(p:O)(hp:p≠0)
    (k)(hk:k=0∨k=5∨k=6)
    (hN:θ.modulus.absNorm≤radicalBound (childCharacter ρ χ₀) fixedBadMask p (errorMovingExponent k))
    {C D:Ideal O}{hC:Supported C}{hD:Supported D}{U }
    {τ }(h:Family θ C D hC hD U τ)
    (t)(S:Finset (Ideal O))(β:Ideal O→ℂ)(rows:Finset O)(W)
    (Tsec Csec ξ)(hT:0<Tsec)(hCs:0<Csec)
    (hscale:Tsec≤Csec*((X/((commonPart I J).absNorm* normValue p ^(k+1)))^2/
      errorCommonRadius Z dd kk cc σ δ reserve p (k+1)))
    (n)
    (hne:physicalBlock θ t S β C D hC hD U (frequencyRadius Tsec Z ξ) rows W
      (errorCommonRadius Z dd kk cc σ δ reserve p (k+1)) n≠0)
    (χ)(Φ:ℝ→ℂ)(b)(hb:0<b)(hs:Function.support Φ⊆Set.Iic b)
    (y:O)(hy0:y≠0)(hy:Φ (normValue y/dyadicScale (n 1))≠0)
    (hmask:m=fixedBadMask)(q)(hcap: η.modulus.absNorm ≤Z^q)
    (hσ:0<σ)(hδ:0≤δ)(hr:0≤reserve)(hξ:ξ≤σ/4)
    (hlarge:fixedWidthThreshold b Csec σ hb hCs hσ≤Z) :
    Real.logb Z (max 1 (b*dyadicScale (n 1)))+Real.logb Z ((τ χ).modulus.absNorm)<
      Real.logb Z K+q-σ/2 := by
  have hw:=show Real.logb Z (max 1 (b*dyadicScale (n 1)))+Real.logb Z ((τ χ).modulus.absNorm:ℝ)≤ parentWidth-σ-δ-reserve+ξ/2+ Real.logb Z (16*b*Csec*(fixedFactor:ℝ)*presentationFactor) by
      have hF:0<fixedFactor:=by exact_mod_cast fixedFactor_pos
      rw [Real.logb_mul (by positivity : 0<16*b*Csec*fixedFactor).ne' presentationFactor_pos.ne']
      linarith [physical_declared_budget h t S β rows W Z _ _ Tsec Csec ξ hZ (div_pos hX (mul_pos (norm_pos _ (commonPart_ne_zero I J)) (pow_pos (normValue_pos p hp) _))) (show 0<errorCommonRadius Z dd kk cc σ δ reserve p (k+1) from Real.rpow_pos_of_pos (zero_lt_one.trans hZ) _) hT hCs hscale n hne χ Φ b hb hs y hy0 hy, show 2*Real.logb Z (X/((commonPart I J).absNorm* normValue p ^(k+1)))- Real.logb Z (errorCommonRadius Z dd kk cc σ δ reserve p (k+1))+ Real.logb Z (θ.modulus.absNorm:ℝ)≤ parentWidth+Real.logb Z presentationFactor-σ-δ-reserve by
          rw [presentationFactor_log]
          linarith [show 2*Real.logb Z (X/((commonPart I J).absNorm* normValue p ^(k+1)))- Real.logb Z (errorCommonRadius Z (Real.logb Z (Ideal.absNorm (commonPart J I):ℝ)) (nominalLog I J (∏P∈A,P.val) K X Z) (Real.logb Z (Ideal.absNorm (commonPart I J):ℝ)) σ δ reserve p (k+1))+ Real.logb Z (θ.modulus.absNorm:ℝ)≤ Real.logb Z K+Real.logb Z (η.modulus.absNorm:ℝ)+ Real.logb Z ((Ideal.span {m}).absNorm:ℝ)+Real.logb Z ((Ideal.span {fixedBadMask}).absNorm:ℝ)+ 2*Real.logb Z ((Ideal.span {(72:O)}).absNorm:ℝ)+ Real.logb Z ((Ideal.span {(12:O)}).absNorm:ℝ)-σ-δ-reserve by
              have hm₁ := fixedBadMask_ne_zero
              have hq:=show Real.logb Z (θ.modulus.absNorm:ℝ)≤ Real.logb Z (ρ.modulus.absNorm:ℝ)+Real.logb Z ((Ideal.span {fixedBadMask}).absNorm:ℝ)+ Real.logb Z ((Ideal.span {(12:O)}).absNorm:ℝ)+ Real.logb Z ((Ideal.span {(72:O)}).absNorm:ℝ)+errorMoving p Z (k+1) by
                  have hmpos:=span_pos fixedBadMask hm₁
                  have h12:=span_pos 12 (by norm_num)
                  have h72:=span_pos 72 (by norm_num)
                  have hρ:=modulus_pos ρ
                  have hh:=Real.logb_le_logb_of_le hZ (modulus_pos θ) (show (θ.modulus.absNorm:ℝ)≤ (ρ.modulus.absNorm:ℝ)*(Ideal.span {(12:O)}).absNorm * (Ideal.span {fixedBadMask}).absNorm*(Ideal.span {(72:O)}).absNorm*Z^ errorMoving p Z (k+1) by
                      have hh:(θ.modulus.absNorm:ℝ)≤ radicalBound (childCharacter ρ χ₀) fixedBadMask p (errorMovingExponent k) :=by exact_mod_cast hN
                      rw [radicalBound_error_power _ fixedBadMask p hp Z hZ k hk] at hh
                      exact hh.trans (mul_le_mul_of_nonneg_right
                        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast child_modulus_bound ρ χ₀) (by positivity))
                          (by positivity)) (by positivity)))
                  rw [Real.logb_mul (by positivity : (0:ℝ)<
                      (ρ.modulus.absNorm:ℝ)*(Ideal.span {(12:O)}).absNorm *
                      (Ideal.span {fixedBadMask}).absNorm*(Ideal.span {(72:O)}).absNorm).ne'
                      (Real.rpow_pos_of_pos (zero_lt_one.trans hZ) _).ne',
                    Real.logb_mul (by positivity : (0:ℝ)<
                      (ρ.modulus.absNorm:ℝ)*(Ideal.span {(12:O)}).absNorm *(Ideal.span {fixedBadMask}).absNorm).ne'
                      (span_pos 72 (by norm_num)).ne',
                    Real.logb_mul (mul_pos (modulus_pos ρ) (span_pos 12 (by norm_num))).ne' (span_pos fixedBadMask hm₁).ne',
                    Real.logb_mul (modulus_pos ρ).ne' (span_pos 12 (by norm_num)).ne',
                    Real.logb_rpow (zero_lt_one.trans hZ) hZ.ne'] at hh
                  linarith
              rw [canonical_modulus_log η ρ m hm I J A Z hmod] at hq
              rw [show Real.logb Z (X/((commonPart I J).absNorm* normValue p ^(k + 1)))= Real.logb Z X-Real.logb Z (Ideal.absNorm (commonPart I J):ℝ)-errorRemoval p Z (k + 1) by
                  rw [Real.logb_div hX.ne' (mul_pos (norm_pos _ (commonPart_ne_zero I J))
                    (pow_pos (normValue_pos p hp) (k + 1))).ne',
                    Real.logb_mul (norm_pos _ (commonPart_ne_zero I J)).ne' (pow_pos (normValue_pos p hp) (k + 1)).ne',
                    Real.logb_pow]
                  unfold errorRemoval
                  ring,errorCommonRadius,
                Real.logb_rpow (zero_lt_one.trans hZ) hZ.ne',nominalLog,
                CenteredMomentFirstPhysicalLedger.nominal_log I J _ (Finset.prod_ne_zero_iff.mpr (fun P _=>(IdealMobiusDivisorSum.support_prime (Finset.mem_inter.mp P.property).1).ne_zero)) Z K X hK hX]
              grind]]
  have hq:Real.logb Z η.modulus.absNorm≤q:=
    (Real.logb_le_iff_le_rpow hZ (modulus_pos η)).mpr hcap
  have hc:=(fixedWidthThreshold_spec b Csec σ hb hCs hσ).2 Z hlarge ξ hξ
  grind
