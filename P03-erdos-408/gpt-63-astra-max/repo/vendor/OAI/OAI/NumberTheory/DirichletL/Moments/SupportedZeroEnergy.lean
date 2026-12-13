module

public import OAI.NumberTheory.DirichletL.Moments.SourceInputFirstSectorTailAggregate
public import OAI.NumberTheory.DirichletL.Moments.SourceProfileMassUniform

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentZeroMeanBridge
open scoped Classical SchwartzMap
open ActualEisensteinCubic ConcreteTraceCRT CubicEisenstein EisensteinSchwartzPoisson
open CanonicalQuadraticSieve CanonicalRowCompletion ConcretePrimeRowBridge
open CenteredMomentCommonSupport CenteredMomentFourier CenteredMomentCorrelation
open CenteredMomentSupportedCorrelation CenteredMomentSectorLocalization CenteredMomentFirstReduced
open CenteredMomentCanonicalFirst CenteredMomentActive CenteredMomentFirstDiscardedEnergy
open CenteredMomentFirstLocalization

def quotientMean (a : Eis) (F : Residue a → ℂ) : ℂ :=
  (normValue a : ℂ)⁻¹ * ∑' x : Residue a, F x

lemma normValue_ne_zero (a : Eis) (ha : a ≠ 0) : normValue a ≠ 0 :=
  by
    rw [normValue_eq_embedding]
    exact pow_ne_zero _ <| norm_ne_zero_iff.mpr <| eisEmbedding_ne_zero ha

theorem quotientMean_pullback (a m : Eis) (ha : a ≠ 0) (hm : m ≠ 0)
    (h : a ∣ m) (F : Residue a → ℂ) :
    quotientMean m (fun x => F <| frequencyReduction a m h x) = quotientMean a F := by
  obtain ⟨b, rfl⟩ := h
  have hb := right_ne_zero_of_mul hm
  have hh := conductorFourier_lift a b ha hb F 0
  simp only [mul_zero, conductorFourier, map_zero, zero_mul, AddChar.map_zero_eq_one,
    mul_one] at hh
  have he : frequencyReduction a (a*b) (dvd_mul_right a b) = conductorReduction a b := rfl
  unfold quotientMean
  rw [he, hh, normValue_mul, Complex.ofReal_mul]
  have ha' := Complex.ofReal_ne_zero.mpr <| normValue_ne_zero a ha
  have hb' := Complex.ofReal_ne_zero.mpr <| normValue_ne_zero b hb
  change ((normValue a : ℂ) * (normValue b : ℂ))⁻¹ *
    ((normValue b : ℂ) * _) = _
  field_simp

section
variable (e d : Eis)

section
variable (F : Residue d → ℂ)

def dilationMask (x : Residue <| d*e) : ℂ :=
  if frequencyReduction e (d*e) (dvd_mul_left e d) x = 0 then
    F <| frequencyReduction d (d*e) (dvd_mul_right d e) x else 0

@[simp] theorem dilationMask_mk (z : Eis) :
    dilationMask e d F (Ideal.Quotient.mk _ z) =
      if e ∣ z then F <| Ideal.Quotient.mk _ z else 0 := by
  simp only [dilationMask, frequencyReduction_mk, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton]

end

theorem dilationMask_sum (he : e ≠ 0) (F : Residue d → ℂ) :
    (∑' x : Residue (d*e), dilationMask e d F x) =
      ∑' y : Residue d, F (Ideal.Quotient.mk _ e * y) := by
  have hi := scaledResidue_injective d e (d*e) rfl he
  have hz (x : Residue <| d*e) (hx : x ∉ Set.range (scaledResidue d e (d*e) rfl)) :
      dilationMask e d F x = 0 := by
    obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [dilationMask_mk]
    split_ifs with h
    · obtain ⟨y,rfl⟩ := h
      exact False.elim <| hx ⟨Ideal.Quotient.mk _ y, rfl⟩
    · rfl
  rw [← hi.tsum_eq <| by
    intro x hx
    by_contra hn
    exact hx <| hz x hn]
  apply tsum_congr
  intro y
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [scaledResidue_mk, dilationMask_mk, ite_eq_left <| dvd_mul_right e z, map_mul]

theorem quotientMean_dilation (he : e ≠ 0) (_hd : d ≠ 0)
    (F : Residue d → ℂ) (hF : ∀ x y, F (x*y) = F x * F y) :
    quotientMean (d*e) (dilationMask e d F) =
      (normValue e : ℂ)⁻¹ * F (Ideal.Quotient.mk _ e) * quotientMean d F := by
  rw [quotientMean, dilationMask_sum e d he]
  simp_rw [hF]
  rw [tsum_mul_left, normValue_mul, Complex.ofReal_mul, quotientMean]
  ring

end

section
variable {ι : Type*}

theorem quotientMean_finite_sum [Fintype ι]
    (a : Eis) (ha : a ≠ 0) (F : Residue a → ℂ)
    (d : ι → Eis) (hd : ∀ i, d i ≠ 0) (G : (i : ι) → Residue (d i) → ℂ)
    (c : ι → ℂ)
    (h : ∀ z : Eis, F (Ideal.Quotient.mk _ z) =
      ∑ i, c i * G i (Ideal.Quotient.mk _ z)) :
    quotientMean a F = ∑ i, c i * quotientMean (d i) (G i) := by
  let m := a * ∏ i, d i
  have hm : m ≠ 0 := mul_ne_zero ha <| Finset.prod_ne_zero_iff.mpr fun i _ => hd i
  have haM : a ∣ m := dvd_mul_right _ _
  have hdM (i : ι) := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem d <| Finset.mem_univ i) a
  let := finite_quotient_span hm
  let : Fintype <| Residue m := Fintype.ofFinite _
  rw [← quotientMean_pullback a m ha hm haM F]
  have hh (x : Residue m) : F (frequencyReduction a m haM x) =
      ∑ i, c i * G i (frequencyReduction (d i) m (hdM i) x) := by
    obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective x
    simpa only [frequencyReduction_mk] using h z
  simp_rw [quotientMean, hh, tsum_fintype]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hl := quotientMean_pullback (d i) m (hd i) hm (hdM i) <| G i
  rw [quotientMean, tsum_fintype] at hl
  rw [← Finset.mul_sum, mul_left_comm, hl]
  rfl

variable [DecidableEq ι] (P : ι → EisIdeal) [∀ i, P i |>.IsMaximal] (hinj : Function.Injective P)
  (S : Finset ι)
include hinj

theorem row_mask_expansion (z : Eis) (v : ℂ) :
    rowCoprimeMask P S z * v =
      ∑ E ∈ S.powerset, (UniqueFactorizationMonoid.moebius <| ∏ i∈E,P i : ℂ) *
        (if primeSubsetGenerator P E ∣ z then v else 0) := by
  rw [rowCoprimeMask_subsets, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro E hE
  have hp (i : ι) : Prime <| P i := Ideal.prime_of_isPrime (NeZero.ne _) inferInstance
  rw [prime_product_moebius P hp hinj E]
  rw [show primeSubsetGenerator P E ∣ z ↔ ∀ i ∈ E, z ∈ P i by
    rw [← Ideal.mem_span_singleton, primeSubsetGenerator, span_idealGenerator,
      mem_prime_product_iff P hinj E z]]
  split_ifs <;> ring

theorem quotientMean_mask_expansion (a d : Eis) (ha : a ≠ 0) (hd : d ≠ 0)
    (F : Residue a → ℂ) (G : Residue d → ℂ)
    (hG : ∀ x y, G (x*y) = G x * G y)
    (hFG : ∀ z : Eis, F (Ideal.Quotient.mk _ z) =
      rowCoprimeMask P S z * G (Ideal.Quotient.mk _ z)) :
    quotientMean a F =
      ∑ E ∈ S.powerset, (UniqueFactorizationMonoid.moebius <| ∏ i∈E,P i : ℂ) *
        (normValue <| primeSubsetGenerator P E : ℂ)⁻¹ *
          G (Ideal.Quotient.mk _ <| primeSubsetGenerator P E) * quotientMean d G := by
  have h := quotientMean_finite_sum a ha F
    (fun E : S.powerset => d * primeSubsetGenerator P E.val)
    (fun E => mul_ne_zero hd <| primeSubsetGenerator_ne_zero P E.val)
    (fun E => dilationMask (primeSubsetGenerator P E.val) d G)
    (fun E => (UniqueFactorizationMonoid.moebius <| ∏ i∈E.val,P i : ℂ)) <| by
      intro z
      rw [hFG, row_mask_expansion P hinj S z]
      simp only [dilationMask_mk]
      exact Finset.sum_coe_sort S.powerset _ |>.symm
  simp_rw [quotientMean_dilation _ _ (primeSubsetGenerator_ne_zero P _) hd G hG] at h
  simp only [← mul_assoc] at h
  exact h.trans <| Finset.sum_coe_sort S.powerset fun E : Finset ι =>
    (UniqueFactorizationMonoid.moebius <| ∏ i∈E,P i : ℂ) *
      (normValue <| primeSubsetGenerator P E : ℂ)⁻¹ *
        G (Ideal.Quotient.mk _ <| primeSubsetGenerator P E) * quotientMean d G

end

theorem tripleResidue_mul (a b r : Eis) (χa : MulChar (Residue a) ℂ)
    (χb : MulChar (Residue b) ℂ) (G : Residue r → ℂ)
    (hG : ∀ x y, G (x*y) = G x * G y) (x y : Residue <| a*(b*r)) :
    tripleResidue a b r χa χb G (x*y) =
      tripleResidue a b r χa χb G x * tripleResidue a b r χa χb G y := by
  obtain ⟨u,rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨v,rfl⟩ := Ideal.Quotient.mk_surjective y
  exact tripleRow_mul a b r χa χb G hG u v

section
variable (I J : EisIdeal) (hI : Supported I) (hJ : Supported J)

theorem original_pair_reduced_mask (z : Eis) :
    idealRowHom z I * star (idealRowHom z J) =
      rowCoprimeMask (fun P : CommonIndex I J => P.val)
        (principalSupport Finset.univ (leftExponent I J) <| rightExponent I J) z *
      tripleRow (residualGenerator I J) (residualGenerator J I) (activeConductor I J)
        (residualCharacter I J hI) (residualCharacter J I hJ)⁻¹ (activeFunction I J hI) z := by
  rw [original_pair_factor I J hI hJ]
  rw [common_ideal_pair_active (fun P : CommonIndex I J => P.val) (common_good I J hI)
    (common_odd I J hI) Finset.univ (leftExponent I J) (rightExponent I J)
    (fun P _ => leftExponent_pos I J P |>.ne') fun P _ => rightExponent_pos I J P |>.ne']
  have hactive : activeFunction I J hI (Ideal.Quotient.mk _ z) =
      finiteSexticRow (activePrime I J) (activeGood I J hI)
        (CenteredMomentCanonicalFirst.activeExponent I J) z :=
    principalSexticRow_mk (activePrime I J) (activeCoprime I J) (activeGood I J hI)
      (CenteredMomentCanonicalFirst.activeExponent I J) (activeConductor I J)
      (span_finitePrimeModulus _) z
  simp only [tripleRow, hactive]
  convert mul_left_comm
    (residualCharacter I J hI (Ideal.Quotient.mk _ z) *
      (residualCharacter J I hJ)⁻¹ (Ideal.Quotient.mk _ z))
    (rowCoprimeMask (fun P : CommonIndex I J => P.val)
      (principalSupport Finset.univ (leftExponent I J) <| rightExponent I J) z)
    <| finiteSexticRow (activePrime I J) (activeGood I J hI)
      (CenteredMomentCanonicalFirst.activeExponent I J) z using 1
  congr 2

theorem original_pair_mean :
    let hi : Supported ⟮CompletedGauss.primaryGenerator I⟯ :=
      (CenteredMomentSourceRow.primary_span_supported I hI).symm ▸ hI
    let hj : Supported ⟮CompletedGauss.primaryGenerator J⟯ :=
      (CenteredMomentSourceRow.primary_span_supported J hJ).symm ▸ hJ
    quotientMean (CompletedGauss.primaryGenerator I * CompletedGauss.primaryGenerator J)
      (CenteredMomentRowNorm.pairResidue _ _ hi hj) =
    ∑ E ∈ inactiveSubsets I J,
      (UniqueFactorizationMonoid.moebius <| ∏ P∈E,P.val : ℂ) *
        (normValue <| primeSubsetGenerator (fun P : CommonIndex I J => P.val) E : ℂ)⁻¹ *
      tripleRow (residualGenerator I J) (residualGenerator J I) (activeConductor I J)
        (residualCharacter I J hI) (residualCharacter J I hJ)⁻¹ (activeFunction I J hI)
        (primeSubsetGenerator (fun P : CommonIndex I J => P.val) E) *
      quotientMean (residualGenerator I J * (residualGenerator J I * activeConductor I J))
        (tripleResidue (residualGenerator I J) (residualGenerator J I) (activeConductor I J)
          (residualCharacter I J hI) (residualCharacter J I hJ)⁻¹ <| activeFunction I J hI) := by
  dsimp only
  have h := quotientMean_mask_expansion (fun P => P.val) Subtype.val_injective
    (principalSupport Finset.univ (leftExponent I J) <| rightExponent I J)
    (CompletedGauss.primaryGenerator I * CompletedGauss.primaryGenerator J)
    (residualGenerator I J * (residualGenerator J I * activeConductor I J))
    (mul_ne_zero (supported_primaryGenerator_ne_zero I hI) <| supported_primaryGenerator_ne_zero J hJ)
    (mul_ne_zero (supported_element_ne_zero _ <| residualGenerator_supported I J hI)
      <| mul_ne_zero (supported_element_ne_zero _ <| residualGenerator_supported J I hJ)
        <| finitePrimeModulus_ne_zero _)
    (CenteredMomentRowNorm.pairResidue _ _
      ((CenteredMomentSourceRow.primary_span_supported I hI).symm ▸ hI)
      <| (CenteredMomentSourceRow.primary_span_supported J hJ).symm ▸ hJ)
    (tripleResidue (residualGenerator I J) (residualGenerator J I) (activeConductor I J)
      (residualCharacter I J hI) (residualCharacter J I hJ)⁻¹ <| activeFunction I J hI)
    (tripleResidue_mul _ _ _ _ _ _ <| principalSexticRow_mul _ _ _ _ _ _) <| by
      intro z
      rw [CenteredMomentRowNorm.pairResidue_mk, CenteredMomentSourceRow.primary_span_supported I hI,
        CenteredMomentSourceRow.primary_span_supported J hJ, tripleResidue_mk]
      apply original_pair_reduced_mask
  exact h

variable (E : Finset <| CommonIndex I J) (W : 𝒮ℂ) (K : ℝ)

theorem canonicalZeroTerm_eq_mean :
    canonicalZeroTerm I J hI hJ E W K = (K : ℂ) *
      ((UniqueFactorizationMonoid.moebius <| ∏ P∈E,P.val : ℂ) *
        (normValue <| primeSubsetGenerator (fun P : CommonIndex I J => P.val) E : ℂ)⁻¹ *
      tripleRow (residualGenerator I J) (residualGenerator J I) (activeConductor I J)
        (residualCharacter I J hI) (residualCharacter J I hJ)⁻¹ (activeFunction I J hI)
        (primeSubsetGenerator (fun P : CommonIndex I J => P.val) E) *
      quotientMean (residualGenerator I J * (residualGenerator J I * activeConductor I J))
        (tripleResidue (residualGenerator I J) (residualGenerator J I) (activeConductor I J)
          (residualCharacter I J hI) (residualCharacter J I hJ)⁻¹ <| activeFunction I J hI)) *
      paperRadialFourier W 0 := by
  simp only [canonicalZeroTerm, tripleFourier, map_zero, zero_mul,
    AddChar.map_zero_eq_one, mul_one, quotientMean, div_eq_mul_inv,
    Complex.ofReal_mul, Complex.ofReal_inv]
  ring

theorem canonicalZeroPair_eq_original :
    let hi : Supported ⟮CompletedGauss.primaryGenerator I⟯ :=
      (CenteredMomentSourceRow.primary_span_supported I hI).symm ▸ hI
    let hj : Supported ⟮CompletedGauss.primaryGenerator J⟯ :=
      (CenteredMomentSourceRow.primary_span_supported J hJ).symm ▸ hJ
    canonicalZeroPair I J hI hJ W K =
      ((K / ‖eisEmbedding <| CompletedGauss.primaryGenerator I * CompletedGauss.primaryGenerator J‖^2 : ℝ) : ℂ) *
        CenteredMomentRowNorm.pairFourier (CompletedGauss.primaryGenerator I) (CompletedGauss.primaryGenerator J)
          hi hj 0 * paperRadialFourier W 0 := by
  dsimp only
  rw [canonicalZeroPair]
  simp_rw [canonicalZeroTerm_eq_mean]
  rw [← Finset.sum_mul, ← Finset.mul_sum, ← original_pair_mean I J hI hJ,
    CenteredMomentZeroMode.pairFourier_zero, quotientMean, ← normValue_eq_embedding,
    Complex.ofReal_div, div_eq_mul_inv]
  ring

end

theorem quotientMean_congr (a b : Eis) (ha : a ≠ 0) (hb : b ≠ 0)
    (F : Residue a → ℂ) (G : Residue b → ℂ)
    (h : ∀ z : Eis, F (Ideal.Quotient.mk _ z) = G (Ideal.Quotient.mk _ z)) :
    quotientMean a F = quotientMean b G := by
  simpa using (quotientMean_finite_sum a ha F (fun _ : Unit => b) (fun _ => hb)
    (fun _ => G) (fun _ => (1 : ℂ)) <| by intro z; simpa using h z)

section
variable (I J : EisIdeal) (hI : Supported I) (hJ : Supported J) (a b : Eis)
  (ha : Supported ⟮a⟯) (hb : Supported ⟮b⟯) (haI : ⟮a⟯ = I)
  (hbJ : ⟮b⟯ = J) (W : 𝒮ℂ) (K : ℝ)

theorem scaled_pairFourier_eq_mean :
    ((K / ‖eisEmbedding <| a*b‖^2 : ℝ) : ℂ) * CenteredMomentRowNorm.pairFourier a b ha hb 0 =
      (K : ℂ) * quotientMean (a*b) (CenteredMomentRowNorm.pairResidue a b ha hb) := by
  rw [CenteredMomentZeroMode.pairFourier_zero, quotientMean, ← normValue_eq_embedding,
    Complex.ofReal_div, div_eq_mul_inv]
  ring

include haI hbJ in
theorem canonicalZeroPair_eq_generators :
    canonicalZeroPair I J hI hJ W K =
      ((K / ‖eisEmbedding <| a*b‖^2 : ℝ) : ℂ) * CenteredMomentRowNorm.pairFourier a b ha hb 0 *
        paperRadialFourier W 0 := by
  rw [canonicalZeroPair_eq_original, scaled_pairFourier_eq_mean, scaled_pairFourier_eq_mean]
  congr 2
  apply quotientMean_congr
    _ _ (mul_ne_zero (supported_primaryGenerator_ne_zero I hI) <| supported_primaryGenerator_ne_zero J hJ)
    <| mul_ne_zero (supported_element_ne_zero a ha) <| supported_element_ne_zero b hb
  intro z
  simp only [CenteredMomentRowNorm.pairResidue_mk, CenteredMomentSourceRow.primary_span_supported I hI,
    CenteredMomentSourceRow.primary_span_supported J hJ, haI, hbJ]

end

variable (η : HeckeFamily.Character) (m A : Eis) (t : ℝ) (S : EisIdeals)
  (hS : ∀ I ∈ S, Supported I) (c : EisIdeal → ℂ) (W : 𝒮ℂ) (K : ℝ)

theorem canonical_ideal_zero_sum :
    (∑ I : S, ∑ J : S, c I.val * star (c J.val) *
      canonicalZeroPair I.val J.val (hS I.val I.property) (hS J.val J.property) W K) =
      CenteredMomentZeroMode.idealZeroEnergy S hS c K * paperRadialFourier W 0 := by
  rw [CenteredMomentZeroMode.idealZeroEnergy]
  simp only [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro I hI
  apply Finset.sum_congr rfl
  intro J hJ
  rw [canonicalZeroPair_eq_generators I.val J.val (hS I.val I.property) (hS J.val J.property)
    (CenteredMomentZeroMode.idealColumn S I) (CenteredMomentZeroMode.idealColumn S J)
    (CenteredMomentZeroMode.idealColumn_supported S hS I) (CenteredMomentZeroMode.idealColumn_supported S hS J)
    (CenteredMomentZeroMode.idealColumn_span S I) <| CenteredMomentZeroMode.idealColumn_span S J]
  ring

theorem zeroEnergy_eq_original :
    zeroEnergy η m A t S c W K =
      CenteredMomentZeroMode.idealZeroEnergy (CenteredMomentSourceRow.supportedColumns S)
        (fun _ h => Finset.mem_filter.mp h |>.2)
        (fun I => c I * CenteredMomentHeckeExpansion.rowWeight η m A 1 t I) K * paperRadialFourier W 0 := by
  unfold zeroEnergy
  exact canonical_ideal_zero_sum (CenteredMomentSourceRow.supportedColumns S)
    (fun _ h => Finset.mem_filter.mp h |>.2)
    (fun I => c I * CenteredMomentHeckeExpansion.rowWeight η m A 1 t I) W K

end OAI.SevenEighths.CenteredMomentZeroMeanBridge

namespace OAI.SevenEighths.CenteredMomentSupportedZeroEnergy
open scoped Classical SchwartzMap
open ActualEisensteinCubic ConcreteTraceCRT CanonicalQuadraticSieve IdealMobiusDivisorSum
open CenteredMomentAddedZeroUniform CenteredMomentSourceMass CenteredMomentZeroMode
open CenteredMomentSourceRow CenteredMomentHeckeExpansion CenteredMomentFirstLocalization
open CenteredMomentZeroMeanBridge EisensteinSchwartzPoisson HeckeFamily

section
variable (S : EisIdeals)

theorem idealZeroEnergy_filter (hS : ∀ I∈S,Supported I)
    (c : EisIdeal → ℂ) (K : ℝ) (p : EisIdeal → Prop) [DecidablePred p]
    (hc : ∀ I∈S, ¬p I → c I=0) :
    idealZeroEnergy S hS c K =
      idealZeroEnergy (S.filter p) (fun I h => hS I (Finset.mem_filter.mp h).1) c K := by
  let e : S.filter p → S := fun I => ⟨I.val,Finset.mem_filter.mp I.property |>.1⟩
  let ep : S.filter p × S.filter p → S × S := fun q => (e q.1,e q.2)
  have he : Function.Injective e := by
    intro I J h
    apply Subtype.ext
    exact congrArg (fun x => x.val) h
  have hep : Function.Injective ep := fun q r h => Prod.ext (he <| congrArg Prod.fst h) <| he <| congrArg Prod.snd h
  let f : S × S → ℂ := fun q => c q.1.val * star (c q.2.val) *
    (((K / ‖eisEmbedding <| idealColumn S q.1 * idealColumn S q.2‖^2 : ℝ) : ℂ) *
      CenteredMomentRowNorm.pairFourier (idealColumn S q.1) (idealColumn S q.2)
        (idealColumn_supported S hS q.1) (idealColumn_supported S hS q.2) 0)
  have hs : Function.support f ⊆ Set.range ep := by
    intro q hq
    have hi : p q.1.val := by
      by_contra hn
      exact hq <| by grind
    have hj : p q.2.val := by
      by_contra hn
      exact hq <| by grind
    exact ⟨(⟨q.1.val,Finset.mem_filter.mpr ⟨q.1.property,hi⟩⟩,
      ⟨q.2.val,Finset.mem_filter.mpr ⟨q.2.property,hj⟩⟩),rfl⟩
  simpa only [tsum_fintype,Fintype.sum_prod_type,f,ep,e,idealZeroEnergy,idealColumn] using hep.tsum_eq hs |>.symm

variable (c : EisIdeal → ℂ)

def activeColumns : EisIdeals :=
  supportedColumns S |>.filter fun I => c I≠0

lemma activeColumns_supported
    (I : EisIdeal) (hI : I∈activeColumns S c) : Supported I :=
  Finset.mem_filter.mp (Finset.mem_filter.mp hI).1 |>.2

end

theorem zeroEnergy_eq_active_original (η : Character) (m A : Eis) (t : ℝ)
    (S : EisIdeals) (c : EisIdeal → ℂ) (W : 𝒮ℂ) (K : ℝ) :
    zeroEnergy η m A t S c W K =
      idealZeroEnergy (activeColumns S c) (activeColumns_supported S c)
        (fun I => c I*rowWeight η m A 1 t I) K * paperRadialFourier W 0 := by
  rw [zeroEnergy_eq_original]
  congr 1
  exact idealZeroEnergy_filter (supportedColumns S) (fun I h => Finset.mem_filter.mp h |>.2)
    (fun I => c I*rowWeight η m A 1 t I) K (c ·≠0)
    fun I _ h => by simp_all

section
variable {ι : Type*} [Fintype ι] (S : Finset <| Tuple ι)

theorem finiteColumnCoefficient_witness (β : Tuple ι → ℂ) (I : EisIdeal)
    (hI : finiteColumnCoefficient S β I≠0) :
    ∃ v∈S, β v≠0 ∧ finiteTupleProduct v=I := by
  obtain ⟨v,hv,hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hI
  grind

theorem finite_tuple_fiber_card (I : EisIdeal) (hI : I≠0) :
    (S.filter (finiteTupleProduct ·=I)).card ≤
      (idealDivisors I).card^(Fintype.card ι+2) := by
  let T := S.filter (finiteTupleProduct ·=I)
  let f (v : T) : (ι ⊕ Fin 2) → idealDivisors I := fun i => ⟨v.val i,by
    apply mem_idealDivisors hI |>.mpr
    rw [← Finset.mem_filter.mp v.property |>.2]
    exact Finset.dvd_prod_of_mem v.val <| Finset.mem_univ i⟩
  simpa only [Fintype.card_coe,Fintype.card_fun,Fintype.card_sum,Fintype.card_fin,T]
    using Fintype.card_le_of_injective f <| by
      intro v w he
      apply Subtype.ext
      funext i
      exact congrArg Subtype.val <| congrFun he i

theorem finiteColumnCoefficient_norm_le (β : Tuple ι → ℂ) (B : ℝ) (hB : 0≤B)
    (hβ : ∀ v∈S, finiteTupleProduct v≠0 → ‖β v‖≤B) (I : EisIdeal) (hI : I≠0) :
    ‖finiteColumnCoefficient S β I‖ ≤ B*(idealDivisors I |>.card:ℝ)^(Fintype.card ι+2) := by
  calc
    _ ≤ ∑ _v∈S.filter fun v => finiteTupleProduct v=I,B :=
      le_trans (norm_sum_le _ _) <| by
      apply Finset.sum_le_sum
      grind
    _ = B*((S.filter (finiteTupleProduct ·=I)).card:ℝ) := by simp; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hB
      exact_mod_cast finite_tuple_fiber_card S I hI

end

theorem active_tuple_zero_energy_bound (N : ℕ) (ε : ℝ) (hε : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ {ι : Type*} [Fintype ι], Fintype.card ι≤N →
      ∀ (η : Character) (m A : Eis) (t : ℝ) (S : Finset <| Tuple ι)
        (β : Tuple ι → ℂ) (W : 𝒮ℂ) (X K B : ℝ),
      1≤X → 0≤K → 0≤B →
      (∀ v∈S,finiteTupleProduct v≠0 → ‖β v‖≤B) →
      (∀ I∈supportedColumns <| finiteColumns S,finiteColumnCoefficient S β I≠0 →
        𝒩 I≤X) →
      ‖zeroEnergy η m A t (finiteColumns S) (finiteColumnCoefficient S β) W K‖ ≤
        C*K*B^2*‖paperRadialFourier W 0‖*X^(1+ε) := by
  let δ := ε/(4*(N+2:ℕ))
  have hδ : 0<δ := by dsimp [δ]; positivity
  have hn : (N+2:ℝ)≠0 := by positivity
  have hδn : δ*(N+2:ℕ)=ε/4 := by dsimp [δ]; push_cast; field_simp
  obtain ⟨D,hD,hd⟩ := IdealDivisorBound.ideal_divisor_small_power δ hδ
  obtain ⟨C,hC,hc⟩ := ideal_zero_energy_bound (ε/2) <| by positivity
  refine ⟨C*((1+D)^(N+2))^2,by positivity,?_⟩
  intro ι _ hi η m A t S β W X K B hX hK hB hβ hN
  let c := finiteColumnCoefficient S β
  let Q := activeColumns (finiteColumns S) c
  have hQ : ∀ I∈Q,Supported I := activeColumns_supported _ _
  have hX0 := zero_lt_one.trans_le hX
  have hNX (I : EisIdeal) (hI : I∈Q) : 𝒩 I≤X :=
    hN I (Finset.mem_filter.mp hI).1 (Finset.mem_filter.mp hI).2
  have hbase : 1≤(1+D)*X^δ := by
    have hxδ : 1≤X^δ := Real.one_le_rpow hX hδ.le
    nlinarith
  have hcoeff (I : EisIdeal) (hI : I∈Q) :
      ‖c I*rowWeight η m A 1 t I‖ ≤ B*((1+D)^(N+2)*X^(ε/4)) := by
    have hI0 := hQ I hI |>.1
    have hdI : (idealDivisors I |>.card:ℝ) ≤ (1+D)*X^δ := by
      apply hd I hI0 |>.trans
      apply mul_le_mul (by linarith : D≤1+D)
        (Real.rpow_le_rpow (Nat.cast_nonneg _) (hNX I hI) hδ.le) (by positivity) <| by positivity
    have hp : ((1+D)*X^δ)^(N+2) = (1+D)^(N+2)*X^(ε/4) := by
      rw [mul_pow,←Real.rpow_mul_natCast hX0.le,hδn]
    rw [norm_mul]
    calc
      _ ≤ ‖c I‖*1 := mul_le_mul_of_nonneg_left
        (CenteredMomentFirstTailAggregate.rowWeight_norm_le_one η m A 1 t I hI0) <| norm_nonneg _
      _ = ‖c I‖ := mul_one _
      _ ≤ B*(idealDivisors I |>.card:ℝ)^(Fintype.card ι+2) :=
        finiteColumnCoefficient_norm_le S β B hB hβ I hI0
      _ ≤ B*((1+D)*X^δ)^(Fintype.card ι+2) := by gcongr
      _ ≤ B*((1+D)*X^δ)^(N+2) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hbase <| by omega) hB
      _ = _ := by rw [hp]
  have hb := hc Q hQ (fun I => c I*rowWeight η m A 1 t I)
    X K (B*((1+D)^(N+2)*X^(ε/4))) hX hK (by positivity) hNX hcoeff
  rw [zeroEnergy_eq_active_original,norm_mul]
  apply mul_le_mul_of_nonneg_right hb (norm_nonneg _) |>.trans_eq
  have hxpow : (X^(ε/4))^2*X^(1+ε/2)=X^(1+ε) := by
    rw [←Real.rpow_mul_natCast hX0.le,←Real.rpow_add hX0]
    congr 1
    ring
  grind

end OAI.SevenEighths.CenteredMomentSupportedZeroEnergy
