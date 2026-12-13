module

public import OAI.NumberTheory.DirichletL.Moments.Scale
public import OAI.NumberTheory.DirichletL.Moments.SectorLocalization
public import OAI.NumberTheory.DirichletL.Moments.FirstSectorEnergy

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentFirstScale
open scoped Classical
open CenteredMomentCanonicalFirst CenteredMomentCompleteCommon

def firstNominalScale (I J E : EisIdeal) (K X : ℝ) : ℝ :=
  𝒩 E*𝒩 ⟮activeConductor I J⟯*X^2 /
    (K*𝒩 (commonPart I J)*𝒩 (commonPart J I))

theorem norm_pos (I : EisIdeal) (hI : I≠0) : 0<𝒩 I := by
  exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr hI

theorem active_norm_pos (I J : EisIdeal) :
    0<𝒩 ⟮activeConductor I J⟯ := by
  apply norm_pos
  exact Ideal.span_singleton_eq_bot.not.mpr <| ActualEisensteinCubic.finitePrimeModulus_ne_zero _

variable (I J E : EisIdeal)

theorem firstNominalScale_pos (hE : E≠0) (K X : ℝ)
    (hK : 0<K) (hX : 0<X) : 0<firstNominalScale I J E K X := by
  unfold firstNominalScale
  exact div_pos (mul_pos (mul_pos (norm_pos E hE) <| active_norm_pos I J) <| sq_pos_of_pos hX)
    <| mul_pos (mul_pos hK <| norm_pos _ <| commonPart_ne_zero I J) <| norm_pos _ <| commonPart_ne_zero J I

variable (hI : I≠0) (hJ : J≠0) (hE : E≠0)
include hI hJ hE

theorem first_kernel_ratio (K X H : ℝ) (hK : 0<K) (hX : 0<X) :
    K*H/(𝒩 E*𝒩 ⟮activeConductor I J⟯*
      𝒩 (residualPart I J)*𝒩 (residualPart J I)) =
      H/firstNominalScale I J E K X*(X^2/(𝒩 I*𝒩 J)) := by
  have hc := norm_pos _ <| commonPart_ne_zero I J
  have hd := norm_pos _ <| commonPart_ne_zero J I
  have he := norm_pos E hE
  have hr := active_norm_pos I J
  have ha := norm_pos _ <| residualPart_ne_zero I J
  have hb := norm_pos _ <| residualPart_ne_zero J I
  have hi : 𝒩 I=𝒩 (commonPart I J)*𝒩 (residualPart I J) := by
    exact_mod_cast absNorm_reconstruct I J hI
  rw [hi,show 𝒩 J=𝒩 (commonPart J I)*𝒩 (residualPart J I) by
    exact_mod_cast absNorm_reconstruct J I hJ]
  unfold firstNominalScale
  field_simp

theorem first_kernel_lower (K X H HN : ℝ) (hK : 0<K) (hX : 0<X) (hH : 0≤H)
    (hi : 𝒩 I≤Real.exp HN*X)
    (hj : 𝒩 J≤Real.exp HN*X) :
    H/(Real.exp (2*HN)*firstNominalScale I J E K X) ≤
      K*H/(𝒩 E*𝒩 ⟮activeConductor I J⟯*
        𝒩 (residualPart I J)*𝒩 (residualPart J I)) := by
  rw [first_kernel_ratio I J E hI hJ hE K X H hK hX]
  have hnI := norm_pos I hI
  have hnJ := norm_pos J hJ
  have hT := firstNominalScale_pos I J E hE K X hK hX
  have hh : 𝒩 I*𝒩 J≤Real.exp (2*HN)*X^2 := le_of_le_of_eq (mul_le_mul hi hj hnJ.le <| by positivity) <| by rw [show 2*HN=HN+HN by ring,Real.exp_add];ring
  have hr : 1/Real.exp (2*HN) ≤ X^2/(𝒩 I*𝒩 J) := by
    apply div_le_div_iff₀ (Real.exp_pos _) (mul_pos hnI hnJ) |>.mpr
    simpa only [one_mul,mul_comm] using hh
  exact le_of_eq_of_le (by ring)
    <| mul_le_mul_of_nonneg_left hr <| div_nonneg hH hT.le

theorem first_kernel_sector_lower
    (K X H HN Tsec : ℝ) (hK : 0<K) (hX : 0<X) (hH : 0≤H)
    (hi : 𝒩 I≤Real.exp HN*X)
    (hj : 𝒩 J≤Real.exp HN*X)
    (hsec : firstNominalScale I J E K X≤Tsec) :
    Real.exp (-2*HN)/Tsec*H ≤
      K*H/(𝒩 E*𝒩 ⟮activeConductor I J⟯*
        𝒩 (residualPart I J)*𝒩 (residualPart J I)) := by
  exact le_of_eq_of_le
    (by rw [show -2*HN=-(2*HN) by ring,Real.exp_neg];ring)
    <| le_trans
      (div_le_div_of_nonneg_left hH (mul_pos (Real.exp_pos _) <| firstNominalScale_pos I J E hE K X hK hX)
        <| mul_le_mul_of_nonneg_left hsec (Real.exp_pos _).le)
      <| first_kernel_lower I J E hI hJ hE K X H HN hK hX hH hi hj

end OAI.SevenEighths.CenteredMomentFirstScale

namespace OAI.SevenEighths.CenteredMomentFirstDiscarded
open scoped Classical
open CenteredMomentFirstScale CenteredMomentSectorLocalization CenteredMomentCanonicalFirst
open CenteredMomentCompleteCommon ActualEisensteinCubic

theorem actual_first_kernel_reference (I J E : EisIdeal)
    (hI : I≠0) (hJ : J≠0) (hE : E≠0) (K X HN Tsec : ℝ)
    (hK : 0<K) (hX : 0<X)
    (hi : 𝒩 I≤Real.exp HN*X)
    (hj : 𝒩 J≤Real.exp HN*X)
    (hsec : firstNominalScale I J E K X≤Tsec) :
    kernelReference Tsec HN ≤
      K/(𝒩 E*𝒩 ⟮activeConductor I J⟯*
        𝒩 (residualPart I J)*𝒩 (residualPart J I)) := by
  simpa only [kernelReference,mul_one] using
    first_kernel_sector_lower I J E hI hJ hE K X 1 HN Tsec hK hX zero_le_one hi hj hsec

end OAI.SevenEighths.CenteredMomentFirstDiscarded

namespace OAI.SevenEighths.CenteredMomentFirstDiscardedEnergy
open scoped Classical SchwartzMap
open ActualEisensteinCubic ConcreteTraceCRT CubicEisenstein EisensteinSchwartzPoisson
open ConcretePrimeRowBridge CenteredMomentFirstReduced CenteredMomentSectorLocalization
open CenteredMomentCommonSupport CenteredMomentCanonicalFirst CenteredMomentSupportedCorrelation
open CenteredMomentFirstScale CenteredMomentFirstDiscarded CenteredMomentActive
open CenteredMomentCompleteCommon IdealMobiusDivisorSum

section
variable (a b r : Eis) (ha : a≠0) (hb : b≠0) (hr : r≠0) (χa : MulChar (Residue a) ℂ)
  (χb : MulChar (Residue b) ℂ) (G : Residue r → ℂ) (hG : ∀ x,‖G x‖≤1)
include ha hb hG

theorem tripleRow_norm_le_one (z : Eis) :
    ‖tripleRow a b r χa χb G z‖≤1 := by
  let := finite_quotient_span ha
  let := finite_quotient_span hb
  let : Fintype <| Residue a := Fintype.ofFinite _
  let : Fintype <| Residue b := Fintype.ofFinite _
  rw [tripleRow,norm_mul,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (mul_le_of_le_one_left (norm_nonneg _)
      (QuadraticInitialBound.norm_finite_character_le_one χa _) |>.trans
      <| QuadraticInitialBound.norm_finite_character_le_one χb _) |>.trans <| hG _

theorem tripleFourier_norm_le_full (h : Eis) :
    ‖tripleFourier a b r ha hb hr χa χb G h‖≤normValue (a*(b*r)) := by
  let := finite_quotient_span <| mul_ne_zero ha <| mul_ne_zero hb hr
  let : Fintype <| Residue <| a*(b*r) := Fintype.ofFinite _
  rw [tripleFourier,tsum_fintype]
  calc
    _ ≤ ∑ _x : Residue (a*(b*r)),(1:ℝ) :=
      le_trans (norm_sum_le _ _) <| by
      apply Finset.sum_le_sum
      intro x hx
      obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [norm_mul,quotientTrace _ _ |>.norm_apply,mul_one,tripleResidue_mk]
      apply tripleRow_norm_le_one <;> assumption
    _ = _ := by simp [normValue,Ideal.absNorm_apply,Submodule.cardQuot_apply,Nat.card_eq_fintype_card]

end

theorem activeFunction_norm_le_one (I J : EisIdeal) (hI : CanonicalQuadraticSieve.Supported I)
    (x : Residue <| activeConductor I J) : ‖activeFunction I J hI x‖≤1 := by
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective x
  exact le_of_eq_of_le (congrArg norm <| principalSexticRow_mk (activePrime I J) (activeCoprime I J)
        (activeGood I J hI) (CenteredMomentCanonicalFirst.activeExponent I J)
        (activeConductor I J) (span_finitePrimeModulus _) z)
    <| QuadraticInitialBound.finiteSexticRow_norm_le_one _ _ _ z

theorem scaled_discarded_triple_bound (A : ℕ) :
    ∃ (s : Finset (ℕ × ℕ)) (C : ℝ),0<C ∧
      ∀ (W : 𝒮ℂ) (Tsec Z Csec H ξ k : ℝ),
      0<Tsec → 1<Z → 1≤Csec → 0<k →
      (2*H/Real.log Z+Real.log (4*Csec)/Real.log Z<ξ/4) →
      ∀ (a b r : Eis) (ha : a≠0) (hb : b≠0) (hr : r≠0)
        (χa : MulChar (Residue a) ℂ) (χb : MulChar (Residue b) ℂ)
        (G : Residue r → ℂ), (∀ x,‖G x‖≤1) →
      kernelReference Tsec H≤k/normValue (a*(b*r)) →
      ‖((k/normValue (a*(b*r)):ℝ):ℂ)*∑' h : Eis,
        (discardedWeight (frequencyRadius Tsec Z ξ) <| normValue h:ℂ)*
          tripleFourier a b r ha hb hr χa χb G h*
          paperRadialFourier W ((k/normValue (a*(b*r)))*normValue h)‖ ≤
      k*(C*s.sup (schwartzSeminormFamily ℝ ℝ ℂ) W)/
        ((min 1 <| kernelReference Tsec H)^2*(1+Z^(ξ/4))^A) := by
  obtain ⟨s,C,hC,ht⟩ := actual_discarded_lattice_tail A
  refine ⟨s,C,hC,?_⟩
  intro W Tsec Z Csec H ξ k hT hZ hCs hk hthreshold a b r ha hb hr χa χb G hG hscale
  have hN : 0<normValue (a*(b*r)) := norm_pos _
    <| Ideal.span_singleton_eq_bot.not.mpr <| mul_ne_zero ha <| mul_ne_zero hb hr
  have hh := ht W Tsec Z Csec H ξ (k/normValue (a*(b*r))) (normValue <| a*(b*r))
    hT hZ hCs hthreshold hscale hN.le (tripleFourier a b r ha hb hr χa χb G)
    <| tripleFourier_norm_le_full a b r ha hb hr χa χb G hG
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos <| div_pos hk hN]
  apply (mul_le_mul_of_nonneg_left hh (div_pos hk hN).le).trans_eq
  field_simp

section
variable (I J : EisIdeal) (hI : CanonicalQuadraticSieve.Supported I)
  (hJ : CanonicalQuadraticSieve.Supported J) (E : Finset <| CommonIndex I J)
include hI hJ

def canonicalDiscardedTerm (W : 𝒮ℂ) (K Tsec Z ξ : ℝ) : ℂ :=
  let e := primeSubsetGenerator (fun P : CommonIndex I J => P.val) E
  let a := residualGenerator I J
  let b := residualGenerator J I
  let r := activeConductor I J
  let k := K/normValue e
  (UniqueFactorizationMonoid.moebius <| ∏ P∈E,P.val:ℂ)*
    tripleRow a b r (residualCharacter I J hI) (residualCharacter J I hJ)⁻¹ (activeFunction I J hI) e*
    (((k/normValue (a*(b*r)):ℝ):ℂ)*∑' h : Eis,
      (discardedWeight (frequencyRadius Tsec Z ξ) <| normValue h:ℂ)*
        tripleFourier a b r (supported_element_ne_zero _ <| residualGenerator_supported I J hI)
          (supported_element_ne_zero _ <| residualGenerator_supported J I hJ) (finitePrimeModulus_ne_zero _)
          (residualCharacter I J hI) (residualCharacter J I hJ)⁻¹ (activeFunction I J hI) h*
        paperRadialFourier W (k/normValue (a*(b*r))*normValue h))

theorem canonical_kernel_scale (K : ℝ) :
    K/normValue (primeSubsetGenerator (fun P : CommonIndex I J => P.val) E)/
      normValue (residualGenerator I J*(residualGenerator J I*activeConductor I J)) =
      K/(𝒩 (∏ P∈E,P.val)*𝒩 ⟮activeConductor I J⟯*
        𝒩 (CenteredMomentCompleteCommon.residualPart I J)*
        𝒩 (CenteredMomentCompleteCommon.residualPart J I)) := by
  rw [normValue_mul,normValue_mul]
  unfold normValue
  rw [primeSubsetGenerator,span_idealGenerator,residualGenerator_span I J hI,residualGenerator_span J I hJ,div_div]
  congr 1
  ring

end

theorem canonical_discarded_term_bound (A : ℕ) :
    ∃ (s : Finset (ℕ × ℕ)) (C : ℝ),0<C ∧
      ∀ (W : 𝒮ℂ) (I J : EisIdeal)
        (hI : CanonicalQuadraticSieve.Supported I) (hJ : CanonicalQuadraticSieve.Supported J)
        (E : Finset <| CommonIndex I J) (K X HN Tsec Z Csec ξ : ℝ),
      0<K → 0<X → 1<Z → 1≤Csec →
      𝒩 I≤Real.exp HN*X → 𝒩 J≤Real.exp HN*X →
      firstNominalScale I J (∏ P∈E,P.val) K X≤Tsec →
      (2*HN/Real.log Z+Real.log (4*Csec)/Real.log Z<ξ/4) →
      ‖canonicalDiscardedTerm I J hI hJ E W K Tsec Z ξ‖ ≤
      K*(C*s.sup (schwartzSeminormFamily ℝ ℝ ℂ) W)/
        ((min 1 <| kernelReference Tsec HN)^2*(1+Z^(ξ/4))^A) := by
  obtain ⟨s,C,hC,ht⟩ := scaled_discarded_triple_bound A
  refine ⟨s,C,hC,?_⟩
  intro W I J hI hJ E K X HN Tsec Z Csec ξ hK hX hZ hCs hi hj hsec hthreshold
  let e := primeSubsetGenerator (fun P => P.val) E
  have he : e≠0 := primeSubsetGenerator_ne_zero _ _
  have hE : (∏ P∈E,P.val)≠(0:EisIdeal) := by
    simpa only [e,primeSubsetGenerator,span_idealGenerator,Ideal.zero_eq_bot] using (Ideal.span_singleton_eq_bot.not.mpr he)
  have hNe1 : 1≤normValue e := by
    change (1:ℝ)≤𝒩 ⟮e⟯
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr <| Ideal.absNorm_eq_zero_iff.not.mpr <| Ideal.span_singleton_eq_bot.not.mpr he
  have hk := div_pos hK <| norm_pos _ <| Ideal.span_singleton_eq_bot.not.mpr he
  have hkK := div_le_self hK.le hNe1
  have hT := (firstNominalScale_pos I J _ hE K X hK hX).trans_le hsec
  have hscale := actual_first_kernel_reference I J _ hI.1 hJ.1 hE K X HN Tsec hK hX hi hj hsec
  rw [← canonical_kernel_scale I J hI hJ E K] at hscale
  have hb := ht W Tsec Z Csec HN ξ (K/normValue e) hT hZ hCs hk hthreshold
    (residualGenerator I J) (residualGenerator J I) (activeConductor I J)
    (supported_element_ne_zero _ <| residualGenerator_supported I J hI)
    (supported_element_ne_zero _ <| residualGenerator_supported J I hJ) (finitePrimeModulus_ne_zero _)
    (residualCharacter I J hI) (residualCharacter J I hJ)⁻¹ (activeFunction I J hI)
    (activeFunction_norm_le_one I J hI) hscale
  have hm : ‖(UniqueFactorizationMonoid.moebius <| ∏ P∈E,P.val:ℂ)*
      tripleRow (residualGenerator I J) (residualGenerator J I) (activeConductor I J)
        (residualCharacter I J hI) (residualCharacter J I hJ)⁻¹ (activeFunction I J hI) e‖≤1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (QuadraticInitialBound.norm_ideal_moebius_le_one _)).trans
      <| tripleRow_norm_le_one _ _ _ (supported_element_ne_zero _ <| residualGenerator_supported I J hI)
        (supported_element_ne_zero _ <| residualGenerator_supported J I hJ) _ _ _ (activeFunction_norm_le_one I J hI) e
  change ‖_ * _‖≤_
  rw [norm_mul]
  apply (mul_le_mul hm hb (norm_nonneg _) zero_le_one).trans
  rw [one_mul]
  gcongr <;> linarith

variable (I J : EisIdeal)

def inactiveSubsets : Finset <| Finset <| CommonIndex I J :=
  principalSupport (Finset.univ : Finset (CommonIndex I J)) (leftExponent I J) (rightExponent I J) |>.powerset

theorem inactiveSubsets_card :
    (inactiveSubsets I J).card≤2^(primeSupport I).card := by
  rw [inactiveSubsets,Finset.card_powerset]
  apply Nat.pow_le_pow_right <| by norm_num
  calc
    _ ≤ (commonSupport I J).card := le_of_le_of_eq (Finset.card_le_card <| Finset.subset_univ _) <| by simp [CommonIndex]
    _ ≤ _ := Finset.card_le_card Finset.inter_subset_left

end OAI.SevenEighths.CenteredMomentFirstDiscardedEnergy

namespace OAI.SevenEighths.CenteredMomentFirstTailAggregate
open scoped Classical
open ActualEisensteinCubic HeckeFamily CanonicalRowCompletion CenteredMomentFirstScale
open CenteredMomentHeckeExpansion CenteredMomentTwist

theorem rowWeight_norm_le_one (η : Character) (m A z : Eis) (t : ℝ)
    (I : EisIdeal) (hI : I≠0) : ‖rowWeight η m A z t I‖≤1 := by
  have hp := norm_real_imaginary_power 𝒩 I t <| norm_pos I hI
  norm_cast at hp
  change ‖idealCoeff η I*idealRowHom (m^6*(A*z)) I*(Ideal.absNorm I:ℂ)^(Complex.I*t)‖≤1
  rw [norm_mul,norm_mul,hp,mul_one]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (idealCoeff_norm_le_one η I) |>.trans <| idealRowHom_norm _ _

end OAI.SevenEighths.CenteredMomentFirstTailAggregate

namespace OAI.SevenEighths.CenteredMomentSourceInputFirstTailUniform
open scoped Classical
open CenteredMomentCanonicalFirst CenteredMomentCompleteCommon CenteredMomentFirstScale
open ActualEisensteinCubic

variable (I J : EisIdeal) (E : Finset <| CommonIndex I J)

lemma common_subset_product_dvd_right :
    (∏P∈E,P.val)∣commonPart J I := by
  apply Finset.prod_dvd_prod_of_subset E Finset.univ
    (fun P =>P.val) (Finset.subset_univ _) |>.trans
  rw [commonPart_right_product]
  apply Finset.prod_dvd_prod_of_dvd
  intro P hP
  simpa using pow_dvd_pow P.val <| rightExponent_pos I J P

theorem first_nominal_scale_le (K X : ℝ) (hK : 0<K) :
    firstNominalScale I J (∏P∈E,P.val) K X≤X^2/K := by
  have hC := norm_pos (commonPart I J) <| commonPart_ne_zero I J
  have hD := norm_pos (commonPart J I) <| commonPart_ne_zero J I
  have hE : 𝒩 (∏P∈E,P.val)≤Ideal.absNorm (commonPart J I) := by
    exact_mod_cast Nat.le_of_dvd
      (Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr <| commonPart_ne_zero J I)
      <| map_dvd Ideal.absNorm <| common_subset_product_dvd_right I J E
  have hA : 𝒩 ⟮activeConductor I J⟯≤Ideal.absNorm (commonPart I J) := by
    exact_mod_cast Nat.le_of_dvd
      (Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr <| commonPart_ne_zero I J)
      <| map_dvd Ideal.absNorm <| activeConductor_span_dvd I J
  unfold firstNominalScale
  apply div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul hE hA (by positivity) hD.le) <| sq_nonneg X)
    (mul_nonneg (mul_nonneg hK.le hC.le) hD.le) |>.trans_eq
  field_simp

end OAI.SevenEighths.CenteredMomentSourceInputFirstTailUniform

namespace OAI.SevenEighths.CenteredMomentFirstLocalization
open scoped Classical SchwartzMap
open ActualEisensteinCubic EisensteinSchwartzPoisson CenteredMomentFirstDiscardedEnergy
open CenteredMomentSectorLocalization CenteredMomentFirstScale CenteredMomentCanonicalFirst
open CenteredMomentFirstReduced CenteredMomentSupportedCorrelation CenteredMomentSourceRow
open CanonicalQuadraticSieve HeckeFamily CenteredMomentHeckeExpansion

theorem weighted_fourier_summable (W : 𝒮ℂ) (k : ℝ) (hk : 0<k)
    (c w : Eis → ℂ) (B : ℝ) (hc : ∀ h,‖c h‖≤B) (hw : ∀ h,‖w h‖≤1) :
    Summable fun h : Eis => w h*c h*paperRadialFourier W (k*normValue h) := by
  have hs := paperRadialFourier_lattice_summable_norm W k hk
  simp_rw [← normValue_eq_embedding] at hs
  apply Summable.of_norm
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ <| hs.mul_left B
  intro h
  rw [norm_mul,norm_mul]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left (norm_nonneg _) (hw h) |>.trans <| hc h) <| norm_nonneg _

theorem retained_complex_norm (R q : ℝ) : ‖(retainedWeight R q:ℂ)‖≤1 := by
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg <| retainedWeight_nonneg R q]
  exact retainedWeight_bounds R q |>.2

theorem discarded_complex_norm (R q : ℝ) : ‖(discardedWeight R q:ℂ)‖≤1 := by
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg <| discardedWeight_nonneg R q]
  exact discardedWeight_bounds R q |>.2

theorem lattice_fourier_split (W : 𝒮ℂ) (k : ℝ) (hk : 0<k)
    (c : Eis → ℂ) (B : ℝ) (hc : ∀ h,‖c h‖≤B) (R : ℝ) :
    (∑' h : Eis,c h*paperRadialFourier W (k*normValue h))=
      c 0*paperRadialFourier W 0+
        (∑' h : Eis,(retainedWeight R <| normValue h:ℂ)*c h*paperRadialFourier W (k*normValue h))+
        (∑' h : Eis,(discardedWeight R <| normValue h:ℂ)*c h*paperRadialFourier W (k*normValue h)) := by
  have hs := weighted_fourier_summable W k hk c (fun _ => 1) B hc <| by simp
  simp only [one_mul] at hs
  have hr := weighted_fourier_summable W k hk c (fun h => (retainedWeight R <| normValue h:ℂ)) B hc
    fun h => retained_complex_norm R _
  have hd := weighted_fourier_summable W k hk c (fun h => (discardedWeight R <| normValue h:ℂ)) B hc
    fun h => discarded_complex_norm R _
  rw [hs.tsum_eq_add_tsum_ite 0]
  have hzero : normValue (0:Eis)=0 := by simp [normValue]
  simp only [hzero,mul_zero]
  rw [add_assoc,← hr.tsum_add hd]
  congr 1
  apply tsum_congr
  intro h
  by_cases hh : h=0
  · subst h
    simp only [ite_true,hzero,
      retainedWeight_zero_nonpos R 0 le_rfl,discardedWeight_zero_nonpos R 0 le_rfl,
      Complex.ofReal_zero,zero_mul,add_zero]
  · rw [ite_eq_right hh]
    have he : (retainedWeight R <| normValue h:ℂ)+(discardedWeight R <| normValue h:ℂ)=1 := by
      exact_mod_cast retained_add_discarded R (normValue h) <| norm_pos _ <| Ideal.span_singleton_eq_bot.not.mpr hh
    rw [← add_mul,← add_mul,he,one_mul]

section
variable (I J : EisIdeal) (hI : Supported I) (hJ : Supported J)

section
variable (E : Finset <| CommonIndex I J) (W : 𝒮ℂ)

def canonicalRetainedTerm (K Tsec Z ξ : ℝ) : ℂ :=
  let e := primeSubsetGenerator (fun P : CommonIndex I J => P.val) E
  let a := residualGenerator I J
  let b := residualGenerator J I
  let r := activeConductor I J
  let k := K/normValue e
  (UniqueFactorizationMonoid.moebius <| ∏ P∈E,P.val:ℂ)*
    tripleRow a b r (residualCharacter I J hI) (residualCharacter J I hJ)⁻¹ (activeFunction I J hI) e*
    (((k/normValue (a*(b*r)):ℝ):ℂ)*∑' h : Eis,
      (retainedWeight (frequencyRadius Tsec Z ξ) <| normValue h:ℂ)*
        tripleFourier a b r (supported_element_ne_zero _ <| residualGenerator_supported I J hI)
          (supported_element_ne_zero _ <| residualGenerator_supported J I hJ) (finitePrimeModulus_ne_zero _)
          (residualCharacter I J hI) (residualCharacter J I hJ)⁻¹ (activeFunction I J hI) h*
        paperRadialFourier W (k/normValue (a*(b*r))*normValue h))

def canonicalZeroTerm (K : ℝ) : ℂ :=
  let e := primeSubsetGenerator (fun P : CommonIndex I J => P.val) E
  let a := residualGenerator I J
  let b := residualGenerator J I
  let r := activeConductor I J
  let k := K/normValue e
  (UniqueFactorizationMonoid.moebius <| ∏ P∈E,P.val:ℂ)*
    tripleRow a b r (residualCharacter I J hI) (residualCharacter J I hJ)⁻¹ (activeFunction I J hI) e*
    (((k/normValue (a*(b*r)):ℝ):ℂ)*
      (tripleFourier a b r (supported_element_ne_zero _ <| residualGenerator_supported I J hI)
        (supported_element_ne_zero _ <| residualGenerator_supported J I hJ) (finitePrimeModulus_ne_zero _)
        (residualCharacter I J hI) (residualCharacter J I hJ)⁻¹ (activeFunction I J hI) 0*paperRadialFourier W 0))

end

def canonicalZeroPair (W : 𝒮ℂ) (K : ℝ) : ℂ :=
  ∑ E∈inactiveSubsets I J,canonicalZeroTerm I J hI hJ E W K

end

def zeroEnergy (η : Character) (m A : Eis) (t : ℝ)
    (S : EisIdeals) (c : EisIdeal → ℂ) (W : 𝒮ℂ) (K : ℝ) : ℂ :=
  ∑ I : supportedColumns S,∑ J : supportedColumns S,
    c I*rowWeight η m A 1 t I*star (c J*rowWeight η m A 1 t J)*
      canonicalZeroPair I J (Finset.mem_filter.mp I.property).2
        (Finset.mem_filter.mp J.property).2 W K

end OAI.SevenEighths.CenteredMomentFirstLocalization

namespace OAI.SevenEighths.CenteredMomentSourceInputFirstSectorTail
open scoped Classical SchwartzMap
open ActualEisensteinCubic ConcretePrimeRowBridge CenteredMomentSectorLocalization
open CenteredMomentCanonicalFirst CenteredMomentFirstScale CenteredMomentFirstDiscardedEnergy
open CenteredMomentSourceInputFirstTailUniform

lemma local_tail_denominator_mono (Tlocal Tupper H Z ξ:ℝ)(A:ℕ)(B:ℝ)
    (hT:0<Tlocal)(hupper:Tlocal≤Tupper)(hB:0≤B)(hZ:0≤Z):
    B/((min 1 <| kernelReference Tlocal H)^2*(1+Z^(ξ/4))^A)≤
      B/((min 1 <| kernelReference Tupper H)^2*(1+Z^(ξ/4))^A):=by
  have hu :=hT.trans_le hupper
  have hk:kernelReference Tupper H≤kernelReference Tlocal H:=div_le_div_of_nonneg_left (Real.exp_pos _).le hT hupper
  have hm:0<min 1 (kernelReference Tupper H):=lt_min zero_lt_one <| kernelReference_pos _ _ hu
  gcongr

theorem local_discarded_pair_bound (A : ℕ) (ε : ℝ) (hε : 0<ε) :
    ∃ (s : Finset (ℕ × ℕ)) (C : ℝ),0<C ∧
      ∀ (W : 𝒮ℂ) (I J : EisIdeal)
        (hI : CanonicalQuadraticSieve.Supported I) (hJ : CanonicalQuadraticSieve.Supported J)
        (K X HN Tsec Z Csec ξ : ℝ),
      0<K → 0<X → 1<Z → 1≤Csec →
      𝒩 I≤Real.exp HN*X → 𝒩 J≤Real.exp HN*X →
      X^2/K≤Tsec →
      (2*HN/Real.log Z+Real.log (4*Csec)/Real.log Z<ξ/4) →
      ‖∑ E∈inactiveSubsets I J,canonicalDiscardedTerm I J hI hJ E W K
        (firstNominalScale I J (∏ P∈E,P.val) K X) Z ξ‖ ≤
      𝒩 I^ε*K*(C*s.sup (schwartzSeminormFamily ℝ ℝ ℂ) W)/
        ((min 1 <| kernelReference Tsec HN)^2*(1+Z^(ξ/4))^A) := by
  obtain ⟨s,C,hC,ht⟩ := canonical_discarded_term_bound A
  obtain ⟨D,hD,hsub⟩ := SquarefreeDivisorBound.prime_support_subsets_bound ε hε
  refine ⟨s,D*C,mul_pos hD hC,?_⟩
  intro W I J hI hJ K X HN Tsec Z Csec ξ hK hX hZ hCs hi hj hsec hthreshold
  calc
    _ ≤ _ := norm_sum_le _ _
    _ ≤ ((inactiveSubsets I J).card:ℝ)*
        (K*(C*s.sup (schwartzSeminormFamily ℝ ℝ ℂ) W)/
          ((min 1 <| kernelReference Tsec HN)^2*(1+Z^(ξ/4))^A)) :=
      le_of_le_of_eq (Finset.sum_le_sum fun E hE => by
        let Tlocal:=firstNominalScale I J (∏ P∈E,P.val) K X
        have hTl :=firstNominalScale_pos I J _ (by
          have he:=primeSubsetGenerator_ne_zero (fun P:CommonIndex I J=>P.val) E
          have hh:=Ideal.span_singleton_eq_bot.not.mpr he
          simpa only [primeSubsetGenerator,span_idealGenerator,Ideal.zero_eq_bot] using hh) K X hK hX
        have hTu :=(first_nominal_scale_le I J E K X hK).trans hsec
        exact (ht W I J hI hJ E K X HN Tlocal Z Csec ξ hK hX hZ hCs hi hj le_rfl hthreshold).trans <| local_tail_denominator_mono Tlocal Tsec HN Z ξ A
          (K*(C*s.sup (schwartzSeminormFamily ℝ ℝ ℂ) W)) hTl hTu (by positivity) (zero_lt_one.trans hZ).le) <| by simp
    _ ≤ _ := le_of_le_of_eq (mul_le_mul_of_nonneg_right (by
        apply le_trans _ <| hsub I hI.1
        exact_mod_cast inactiveSubsets_card I J) <| by positivity) <| by ring

end OAI.SevenEighths.CenteredMomentSourceInputFirstSectorTail

namespace OAI.SevenEighths.CenteredMomentFirstSectorLocalization
open scoped Classical SchwartzMap
open ActualEisensteinCubic EisensteinSchwartzPoisson CenteredMomentFirstDiscardedEnergy
open CenteredMomentSectorLocalization CenteredMomentFirstScale CenteredMomentCanonicalFirst
open CenteredMomentFirstReduced CenteredMomentSupportedCorrelation CenteredMomentSourceRow
open CanonicalQuadraticSieve HeckeFamily CenteredMomentHeckeExpansion CenteredMomentFirstEnergy
open CenteredMomentFirstLocalization

section
variable (I J : EisIdeal) (hI : Supported I) (hJ : Supported J) (W : 𝒮ℂ) (K X Z ξ : ℝ)

def retainedPair : ℂ :=
  ∑ E∈inactiveSubsets I J,canonicalRetainedTerm I J hI hJ E W K
    (firstNominalScale I J (∏ P∈E,P.val) K X) Z ξ

def discardedPair : ℂ :=
  ∑ E∈inactiveSubsets I J,canonicalDiscardedTerm I J hI hJ E W K
    (firstNominalScale I J (∏ P∈E,P.val) K X) Z ξ

theorem reducedFirstSum_sector_split (hK : 0<K) :
    reducedFirstSum I J hI hJ W K=canonicalZeroPair I J hI hJ W K+
      retainedPair I J hI hJ W K X Z ξ+discardedPair I J hI hJ W K X Z ξ := by
  unfold reducedFirstSum canonicalZeroPair retainedPair discardedPair
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro E hE
  let Tsec:=firstNominalScale I J (∏ P∈E,P.val) K X
  dsimp only [canonicalZeroTerm,canonicalRetainedTerm,canonicalDiscardedTerm]
  simp_rw [← normValue_eq_embedding]
  let a := residualGenerator I J
  let b := residualGenerator J I
  let r := activeConductor I J
  have ha : a≠0 := supported_element_ne_zero _ <| residualGenerator_supported I J hI
  have hb : b≠0 := supported_element_ne_zero _ <| residualGenerator_supported J I hJ
  have hr : r≠0 := finitePrimeModulus_ne_zero _
  have he : primeSubsetGenerator (fun P : CommonIndex I J => P.val) E≠0 := primeSubsetGenerator_ne_zero _ _
  have hk : 0<K/normValue (primeSubsetGenerator (fun P : CommonIndex I J => P.val) E)/normValue (a*(b*r)) :=
    div_pos (div_pos hK <| norm_pos _ <| Ideal.span_singleton_eq_bot.not.mpr he)
      <| norm_pos _ <| Ideal.span_singleton_eq_bot.not.mpr <| mul_ne_zero ha <| mul_ne_zero hb hr
  have hh := lattice_fourier_split W _ hk
    (tripleFourier a b r ha hb hr (residualCharacter I J hI) (residualCharacter J I hJ)⁻¹ <| activeFunction I J hI)
    (normValue <| a*(b*r))
    (tripleFourier_norm_le_full a b r ha hb hr _ _ _ <| activeFunction_norm_le_one I J hI)
    <| frequencyRadius Tsec Z ξ
  let e := primeSubsetGenerator (fun P : CommonIndex I J => P.val) E
  let k := K/normValue e/normValue (a*(b*r))
  let F := tripleFourier a b r ha hb hr (residualCharacter I J hI)
    (residualCharacter J I hJ)⁻¹ <| activeFunction I J hI
  let d := (UniqueFactorizationMonoid.moebius <| ∏ P∈E,P.val:ℂ)*
    tripleRow a b r (residualCharacter I J hI) (residualCharacter J I hJ)⁻¹ (activeFunction I J hI) e
  change d*((k:ℂ)*∑' h : Eis,F h*paperRadialFourier W (K/normValue e*normValue h/normValue (a*(b*r))))=
    d*((k:ℂ)*(F 0*paperRadialFourier W 0))+
      d*((k:ℂ)*∑' h : Eis,(retainedWeight (frequencyRadius Tsec Z ξ) <| normValue h:ℂ)*F h*paperRadialFourier W (k*normValue h))+
      d*((k:ℂ)*∑' h : Eis,(discardedWeight (frequencyRadius Tsec Z ξ) <| normValue h:ℂ)*F h*paperRadialFourier W (k*normValue h))
  have heq (h : Eis) : K/normValue e*normValue h/normValue (a*(b*r))=k*normValue h := by dsimp [k];ring
  simp_rw [heq]
  rw [hh]
  ring

end

variable (η : Character) (m A : Eis) (t : ℝ)

section
variable (S : EisIdeals) (c : EisIdeal → ℂ) (W : 𝒮ℂ) (K X Z ξ : ℝ)

def retainedEnergy : ℂ :=
  ∑ I : supportedColumns S,∑ J : supportedColumns S,
    c I*rowWeight η m A 1 t I*star (c J*rowWeight η m A 1 t J)*
      retainedPair I J (Finset.mem_filter.mp I.property).2
        (Finset.mem_filter.mp J.property).2 W K X Z ξ

def discardedEnergy : ℂ :=
  ∑ I : supportedColumns S,∑ J : supportedColumns S,
    c I*rowWeight η m A 1 t I*star (c J*rowWeight η m A 1 t J)*
      discardedPair I J (Finset.mem_filter.mp I.property).2
        (Finset.mem_filter.mp J.property).2 W K X Z ξ

end

theorem finiteHeckeEnergy_sector_localized
    (hmLam : ConcretePrimeRowBridge.goodLambda∣m) (hm2 : (2:Eis)∣m)
    (S : EisIdeals) (c : EisIdeal → ℂ) (W : 𝒮ℂ)
    (K X Z ξ : ℝ) (hK : 0<K) :
    finiteHeckeEnergy η m A t S c W K=
      zeroEnergy η m A t S c W K+retainedEnergy η m A t S c W K X Z ξ+
        discardedEnergy η m A t S c W K X Z ξ := by
  rw [finiteHeckeEnergy_reduced_poisson η m A t hmLam hm2 S c W K hK]
  simp_rw [reducedFirstSum_sector_split _ _ _ _ W K X Z ξ hK,mul_add,Finset.sum_add_distrib]
  rfl

end OAI.SevenEighths.CenteredMomentFirstSectorLocalization

namespace OAI.SevenEighths.CenteredMomentSourceInputFirstSectorTail
open scoped Classical SchwartzMap
open HeckeFamily CenteredMomentSourceRow CenteredMomentFirstTailAggregate
open CenteredMomentSectorLocalization

private theorem pair_mass {α : Type*} [Fintype α] (c w : α → ℂ) (F : α → α → ℂ)
    (hw : ∀ i,‖w i‖≤1) (B : ℝ) (_hB : 0≤B)
    (hF : ∀ i j,c i≠0 → c j≠0 → ‖F i j‖≤B) :
    ‖∑ i,∑ j,c i*w i*star (c j*w j)*F i j‖≤(∑ i,‖c i‖)^2*B := by
  have ht (i j : α) : ‖c i*w i*star (c j*w j)*F i j‖≤‖c i‖*‖c j‖*B := by
    by_cases hi : c i=0
    · simp [hi]
    by_cases hj : c j=0
    · simp [hj]
    rw [norm_mul,norm_mul,norm_star]
    apply mul_le_mul _ (hF i j hi hj) (norm_nonneg _) <| mul_nonneg (norm_nonneg _) <| norm_nonneg _
    apply mul_le_mul _ _ (norm_nonneg _) <| norm_nonneg _
    · simp [*]
    · simp [*]
  exact le_trans
    (norm_sum_le _ _)
    <| le_of_le_of_eq
      (Finset.sum_le_sum fun i _ => norm_sum_le _ _ |>.trans <| Finset.sum_le_sum fun j _ => ht i j)
      <| by rw [pow_two,Finset.sum_mul,Finset.sum_mul];apply Finset.sum_congr rfl;intro i hi;rw [Finset.mul_sum,Finset.sum_mul]

theorem local_discarded_energy_bound (Adec : ℕ) (ε : ℝ) (hε : 0<ε) :
    ∃ (s : Finset (ℕ×ℕ)) (C : ℝ),0<C ∧
      ∀ (η : Character) (m A : Eis) (t : ℝ) (S : EisIdeals) (c : EisIdeal → ℂ)
        (W : 𝒮ℂ) (K X H Tsec Z Csec ξ : ℝ),0<K → 0<X → 1<Z → 1≤Csec →
      (∀ I∈S,c I≠0 → 𝒩 I≤Real.exp H*X) →
      X^2/K≤Tsec →
      (2*H/Real.log Z+Real.log (4*Csec)/Real.log Z<ξ/4) →
      ‖CenteredMomentFirstSectorLocalization.discardedEnergy η m A t S c W K X Z ξ‖≤
        (∑ I∈S,‖c I‖)^2*(Real.exp H*X)^ε*K*(C*s.sup (schwartzSeminormFamily ℝ ℝ ℂ) W)/
          ((min 1 <| kernelReference Tsec H)^2*(1+Z^(ξ/4))^Adec) := by
  obtain ⟨s,C,hC,ht⟩ := local_discarded_pair_bound Adec ε hε
  refine ⟨s,C,hC,?_⟩
  intro η m A t S c W K X H Tsec Z Csec ξ hK hX hZ hCs hN hsec hthreshold
  let B := (Real.exp H*X)^ε*K*(C*s.sup (schwartzSeminormFamily ℝ ℝ ℂ) W)/
    ((min 1 <| kernelReference Tsec H)^2*(1+Z^(ξ/4))^Adec)
  have hB : 0≤B := by dsimp only [B];positivity
  have hpair (I J : supportedColumns S) (hi : c I≠0) (hj : c J≠0) :
      ‖CenteredMomentFirstSectorLocalization.discardedPair I J (Finset.mem_filter.mp I.property).2
        (Finset.mem_filter.mp J.property).2 W K X Z ξ‖≤B := by
    have hni := hN I (Finset.mem_filter.mp I.property).1 hi
    have hnj := hN J (Finset.mem_filter.mp J.property).1 hj
    apply (ht W I J (Finset.mem_filter.mp I.property).2 (Finset.mem_filter.mp J.property).2
      K X H Tsec Z Csec ξ hK hX hZ hCs hni hnj hsec hthreshold).trans
    apply div_le_div_of_nonneg_right _ <| by positivity
    apply mul_le_mul_of_nonneg_right _ <| by positivity
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (Nat.cast_nonneg _) hni hε.le) hK.le
  have hp := pair_mass (fun I : supportedColumns S => c I)
    (fun I => CenteredMomentHeckeExpansion.rowWeight η m A 1 t I)
    (fun I J => CenteredMomentFirstSectorLocalization.discardedPair I J (Finset.mem_filter.mp I.property).2
      (Finset.mem_filter.mp J.property).2 W K X Z ξ)
    (fun I => rowWeight_norm_le_one η m A 1 t I (Finset.mem_filter.mp I.property).2.1) B hB hpair
  have hm : (∑ I : supportedColumns S,‖c I‖)≤∑ I∈S,‖c I‖ := by
    rw [Finset.sum_coe_sort (supportedColumns S) fun I => ‖c I‖]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => norm_nonneg _
  apply hp.trans
  convert mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (show 0 ≤ ∑ I : supportedColumns S, ‖c I‖ from
      Finset.sum_nonneg (fun I _ => norm_nonneg <| c I)) hm 2) hB using 1 ; ring

end OAI.SevenEighths.CenteredMomentSourceInputFirstSectorTail
