module

public import OAI.NumberTheory.DirichletL.Moments.FirstLocalization
public import OAI.NumberTheory.DirichletL.Moments.ZeroMode

@[expose] public noncomputable section

namespace OAI

open scoped Classical SchwartzMap

namespace SevenEighths.CenteredMomentZeroMeanBridge

open ActualEisensteinCubic ConcreteTraceCRT CubicEisenstein EisensteinSchwartzPoisson CanonicalQuadraticSieve ConcretePrimeRowBridge CenteredMomentCommonSupport CenteredMomentFourier CenteredMomentCorrelation CenteredMomentSupportedCorrelation CenteredMomentSectorLocalization CenteredMomentFirstReduced CenteredMomentCanonicalFirst CenteredMomentActive CenteredMomentFirstDiscardedEnergy CenteredMomentFirstLocalization

local notation "O" => ActualEisensteinCubic.O

section
variable (a : O)

def quotientMean (F : Residue a → ℂ)  :=
  (normValue a : ℂ)⁻¹ * ∑' x : Residue a, F x

lemma normValue_ne_zero (ha : a ≠ 0) : normValue a ≠ 0 :=
  by
    rw [normValue_eq_embedding]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr (eisEmbedding_ne_zero ha))

theorem quotientMean_pullback (m) (ha : a ≠ 0) (hm : m ≠ 0)
    (h : a ∣ m) (F) :
    quotientMean m (fun x => F (frequencyReduction a m h x)) = quotientMean a F := by
  obtain ⟨b, rfl⟩ := h
  have hb : b ≠ 0 := right_ne_zero_of_mul hm
  have hh := conductorFourier_lift a b ha hb F 0
  simp only [mul_zero, conductorFourier, map_zero, zero_mul, AddChar.map_zero_eq_one,
    mul_one] at hh
  unfold quotientMean
  rw [show frequencyReduction a (a*b) (dvd_mul_right a b) = conductorReduction a b from rfl, hh, normValue_mul, Complex.ofReal_mul]
  have ha' : (normValue a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (normValue_ne_zero a ha)
  have hb' : (normValue b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (normValue_ne_zero b hb)
  change ((normValue a : ℂ) * normValue b)⁻¹ *
    (normValue b * _) = _
  field_simp

end

section
variable (e d : O)

section
variable (F : Residue d → ℂ)

def dilationMask (x)  :=
  if frequencyReduction e (d*e) (dvd_mul_left e d) x = 0 then
    F (frequencyReduction d (d*e) (dvd_mul_right d e) x) else 0

@[simp] theorem dilationMask_mk (z : O) :
    dilationMask e d F (Ideal.Quotient.mk _ z) =
      if e ∣ z then F (Ideal.Quotient.mk _ z) else 0 := by
  simp only [dilationMask, frequencyReduction_mk, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton]

end

section
variable (he : e ≠ 0)
include he

theorem dilationMask_sum (F) :
    ∑' x : Residue (d*e), dilationMask e d F x =
      ∑' y : Residue d, F (Ideal.Quotient.mk _ e * y) := by
  have hz (x : Residue (d*e)) (hx : x ∉ Set.range (scaledResidue d e (d*e) rfl)) :
      dilationMask e d F x = 0 := by
    obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [dilationMask_mk]
    split_ifs with h
    · obtain ⟨y,rfl⟩ := h
      exact False.elim (hx ⟨Ideal.Quotient.mk _ y, rfl⟩)
    · rfl
  rw [← (scaledResidue_injective d e (d*e) rfl he).tsum_eq (by
      intro x hx
      by_contra hn
      exact hx (hz x hn))]
  apply tsum_congr
  intro y
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [scaledResidue_mk, dilationMask_mk, ite_eq_left (dvd_mul_right e z), map_mul]

theorem quotientMean_dilation (_hd : d ≠ 0)
    (F) (hF : ∀ x y, F (x*y) = F x * F y) :
    quotientMean (d*e) (dilationMask e d F) =
      (normValue e : ℂ)⁻¹ * F (Ideal.Quotient.mk _ e) * quotientMean d F := by
  rw [quotientMean, dilationMask_sum e d he]
  simp_rw [hF]
  rw [tsum_mul_left, normValue_mul, Complex.ofReal_mul, quotientMean]
  ring

end

end

section
variable {ι : Type*}

theorem quotientMean_finite_sum [Fintype ι]
    (a) (ha : a ≠ 0) (F)
    (d : ι → O) (hd : ∀ i, d i ≠ 0) (G : (i : ι) → Residue (d i) → ℂ)
    (c : ι → ℂ)
    (h : ∀ z : O, F (Ideal.Quotient.mk _ z) =
      ∑ i, c i * G i (Ideal.Quotient.mk _ z)) :
    quotientMean a F = ∑ i, c i * quotientMean (d i) (G i) := by
  let m := a * ∏ i, d i
  have hm : m ≠ 0 := mul_ne_zero ha (Finset.prod_ne_zero_iff.mpr (fun i _ => hd i))
  have haM : a ∣ m := dvd_mul_right _ _
  have hdM (i : ι) : d i ∣ m := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem d (Finset.mem_univ i)) a
  let := finite_quotient_span hm
  let : Fintype (Residue m) := Fintype.ofFinite _
  rw [← quotientMean_pullback a m ha hm haM F]
  have hh (x : Residue m) : F (frequencyReduction a m haM x) =
      ∑ i, c i * G i (frequencyReduction (d i) m (hdM i) x) := by
    obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective x
    simpa  using h z
  simp_rw [quotientMean, hh, tsum_fintype]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hl := quotientMean_pullback (d i) m (hd i) hm (hdM i) (G i)
  rw [quotientMean, tsum_fintype] at hl
  rw [← Finset.mul_sum, mul_left_comm, hl]
  rfl

section
variable [DecidableEq ι] (P : ι → Ideal O) [∀ i, (P i).IsMaximal] (hinj : Function.Injective P) (S : Finset ι)
include hinj

theorem row_mask_expansion (z) (v : ℂ) :
    rowCoprimeMask P S z * v =
      ∑ E ∈ S.powerset, (UniqueFactorizationMonoid.moebius (∏ i∈E,P i) : ℂ) *
        if primeSubsetGenerator P E ∣ z then v else 0 := by
  rw [rowCoprimeMask_subsets, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro E hE
  have hp (i : ι) : Prime (P i) := Ideal.prime_of_isPrime (NeZero.ne _) inferInstance
  rw [prime_product_moebius P hp hinj E]
  have he : primeSubsetGenerator P E ∣ z ↔ ∀ i ∈ E, z ∈ P i := by
    rw [← Ideal.mem_span_singleton, primeSubsetGenerator, span_idealGenerator,
      mem_prime_product_iff P hinj E z]
  grind

theorem quotientMean_mask_expansion (a d) (ha : a ≠ 0) (hd : d ≠ 0)
    (F) (G)
    (hG : ∀ x y, G (x*y) = G x * G y)
    (hFG : ∀ z, F (Ideal.Quotient.mk _ z) =
      rowCoprimeMask P S z * G (Ideal.Quotient.mk _ z)) :
    quotientMean a F =
      ∑ E ∈ S.powerset, UniqueFactorizationMonoid.moebius (∏ i∈E,P i) *
        (normValue (primeSubsetGenerator P E) : ℂ)⁻¹ *
          G (Ideal.Quotient.mk _ (primeSubsetGenerator P E)) * quotientMean d G := by
  have h := quotientMean_finite_sum a ha F
    (fun E : S.powerset => d * primeSubsetGenerator P E.val)
    (fun E => mul_ne_zero hd (primeSubsetGenerator_ne_zero P E.val))
    (fun E => dilationMask (primeSubsetGenerator P E.val) d G)
    _ (by
      intro z
      rw [hFG, row_mask_expansion P hinj S z]
      simp only [dilationMask_mk]
      exact (Finset.sum_coe_sort S.powerset _).symm)
  simp_rw [quotientMean_dilation _ _ (primeSubsetGenerator_ne_zero P _) hd G hG] at h
  simp only [← mul_assoc] at h
  exact h.trans (Finset.sum_coe_sort S.powerset (fun E : Finset ι =>
    (UniqueFactorizationMonoid.moebius (∏ i∈E,P i) : ℂ) *
      (normValue (primeSubsetGenerator P E) : ℂ)⁻¹ *
        G (Ideal.Quotient.mk _ (primeSubsetGenerator P E)) * quotientMean d G))

end

end

section
variable (I J : Ideal O) (hI : Supported I) (hJ : Supported J)

theorem original_pair_mean :
    let hi : Supported (Ideal.span {CompletedGauss.primaryGenerator I}) :=
      (CenteredMomentSourceRow.primary_span_supported I hI).symm ▸ hI
    let hj : Supported (Ideal.span {CompletedGauss.primaryGenerator J}) :=
      (CenteredMomentSourceRow.primary_span_supported J hJ).symm ▸ hJ
    quotientMean (CompletedGauss.primaryGenerator I * CompletedGauss.primaryGenerator J)
      (CenteredMomentRowNorm.pairResidue _ _ hi hj) =
    ∑ E ∈ inactiveSubsets I J,
      UniqueFactorizationMonoid.moebius (∏ P∈E,P.val) *
        (normValue (primeSubsetGenerator (fun P => P.val) E) : ℂ)⁻¹ *
      tripleRow (residualGenerator I J) (residualGenerator J I) (activeConductor I J)
        (residualCharacter I J hI) (residualCharacter J I hJ)⁻¹ (activeFunction I J hI)
        (primeSubsetGenerator (fun P => P.val) E) *
      quotientMean (residualGenerator I J * (residualGenerator J I * activeConductor I J))
        (tripleResidue (residualGenerator I J) (residualGenerator J I) (activeConductor I J)
          (residualCharacter I J hI) (residualCharacter J I hJ)⁻¹ (activeFunction I J hI)) := by
  dsimp only
  simpa only [inactiveSubsets, tripleResidue_mk] using quotientMean_mask_expansion _ Subtype.val_injective
        (principalSupport Finset.univ (leftExponent I J) (rightExponent I J))
        (CompletedGauss.primaryGenerator I * CompletedGauss.primaryGenerator J)
        (residualGenerator I J * (residualGenerator J I * activeConductor I J))
        (mul_ne_zero (supported_primaryGenerator_ne_zero I hI) (supported_primaryGenerator_ne_zero J hJ))
        (mul_ne_zero (supported_element_ne_zero _ (residualGenerator_supported I J hI))
          (mul_ne_zero (supported_element_ne_zero _ (residualGenerator_supported J I hJ))
            (finitePrimeModulus_ne_zero _)))
        (CenteredMomentRowNorm.pairResidue _ _
          ((CenteredMomentSourceRow.primary_span_supported I hI).symm ▸ hI)
          ((CenteredMomentSourceRow.primary_span_supported J hJ).symm ▸ hJ))
        (tripleResidue (residualGenerator I J) (residualGenerator J I) (activeConductor I J)
          (residualCharacter I J hI) (residualCharacter J I hJ)⁻¹ (activeFunction I J hI))
        (by
            intro x y
            obtain ⟨u,rfl⟩ := Ideal.Quotient.mk_surjective x
            obtain ⟨v,rfl⟩ := Ideal.Quotient.mk_surjective y
            rw [← map_mul, tripleResidue_mk, tripleResidue_mk, tripleResidue_mk]
            exact tripleRow_mul (OAI.SevenEighths.CenteredMomentCanonicalFirst.residualGenerator I J) (OAI.SevenEighths.CenteredMomentCanonicalFirst.residualGenerator J I) (OAI.SevenEighths.CenteredMomentCanonicalFirst.activeConductor I J) (OAI.SevenEighths.CenteredMomentCanonicalFirst.residualCharacter I J hI) ((OAI.SevenEighths.CenteredMomentCanonicalFirst.residualCharacter J I hJ)⁻¹) (OAI.SevenEighths.CenteredMomentCanonicalFirst.activeFunction I J hI) (principalSexticRow_mul _ _ _ _ _ _) u v) (by
          intro z
          rw [CenteredMomentRowNorm.pairResidue_mk, CenteredMomentSourceRow.primary_span_supported I hI,
            CenteredMomentSourceRow.primary_span_supported J hJ, tripleResidue_mk]
          rw [original_pair_factor I J hI hJ, common_ideal_pair_active (fun P : CommonIndex I J => P.val) (common_good I J hI)
            (common_odd I J hI) Finset.univ (leftExponent I J) (rightExponent I J)
            (fun P _ => (leftExponent_pos I J P).ne') (fun P _ => (rightExponent_pos I J P).ne')]
          simp only [tripleRow, show activeFunction I J hI (Ideal.Quotient.mk _ z) = finiteSexticRow (activePrime I J) (activeGood I J hI) (CenteredMomentCanonicalFirst.activeExponent I J) z from principalSexticRow_mk (activePrime I J) (activeCoprime I J) (activeGood I J hI)
                (CenteredMomentCanonicalFirst.activeExponent I J) (activeConductor I J)
                (span_finitePrimeModulus _) z]
          convert mul_left_comm
            ((residualCharacter I J hI) (Ideal.Quotient.mk _ z) *
              (residualCharacter J I hJ)⁻¹ (Ideal.Quotient.mk _ z))
            (rowCoprimeMask (fun P => P.val)
              (principalSupport Finset.univ (leftExponent I J) (rightExponent I J)) z)
            (finiteSexticRow (activePrime I J) (activeGood I J hI)
              (CenteredMomentCanonicalFirst.activeExponent I J) z) using 1
          congr 2)

theorem canonicalZeroTerm_eq_mean
    (E) (W) (K) :
    canonicalZeroTerm I J hI hJ E W K = K *
      (UniqueFactorizationMonoid.moebius (∏ P∈E,P.val) *
        (normValue (primeSubsetGenerator (fun P => P.val) E) : ℂ)⁻¹ *
      tripleRow (residualGenerator I J) (residualGenerator J I) (activeConductor I J)
        (residualCharacter I J hI) (residualCharacter J I hJ)⁻¹ (activeFunction I J hI)
        (primeSubsetGenerator (fun P => P.val) E) *
      quotientMean (residualGenerator I J * (residualGenerator J I * activeConductor I J))
        (tripleResidue (residualGenerator I J) (residualGenerator J I) (activeConductor I J)
          (residualCharacter I J hI) (residualCharacter J I hJ)⁻¹ (activeFunction I J hI))) *
      paperRadialFourier W 0 := by
  simp only [canonicalZeroTerm, tripleFourier, map_zero, zero_mul,
    AddChar.map_zero_eq_one, mul_one, quotientMean, div_eq_mul_inv,
    Complex.ofReal_mul, Complex.ofReal_inv]
  ring

theorem canonicalZeroPair_eq_original
    (W) (K) :
    let hi : Supported (Ideal.span {CompletedGauss.primaryGenerator I}) :=
      (CenteredMomentSourceRow.primary_span_supported I hI).symm ▸ hI
    let hj : Supported (Ideal.span {CompletedGauss.primaryGenerator J}) :=
      (CenteredMomentSourceRow.primary_span_supported J hJ).symm ▸ hJ
    canonicalZeroPair I J hI hJ W K =
      (K / ‖eisEmbedding (CompletedGauss.primaryGenerator I * CompletedGauss.primaryGenerator J)‖^2 : ℝ) *
        CenteredMomentRowNorm.pairFourier (CompletedGauss.primaryGenerator I) (CompletedGauss.primaryGenerator J)
          hi hj 0 * paperRadialFourier W 0 := by
  dsimp only
  rw [canonicalZeroPair]
  simp_rw [canonicalZeroTerm_eq_mean]
  rw [← Finset.sum_mul, ← Finset.mul_sum, ← original_pair_mean I J hI hJ, CenteredMomentZeroMode.pairFourier_zero, quotientMean, ← normValue_eq_embedding,
    Complex.ofReal_div, div_eq_mul_inv]
  ring

end

section
variable (a b : O)

theorem quotientMean_congr (ha : a ≠ 0) (hb : b ≠ 0)
    (F) (G)
    (h : ∀ z, F (Ideal.Quotient.mk _ z) = G (Ideal.Quotient.mk _ z)) :
    quotientMean a F = quotientMean b G := by
  simpa using quotientMean_finite_sum a ha F (fun _ : Unit => b) (fun _ => hb)
        (fun _ => G) (fun _ => (1 : ℂ)) (by intro z; simpa using h z)

theorem scaled_pairFourier_eq_mean
    (ha : Supported (Ideal.span {a})) (hb : Supported (Ideal.span {b})) (K : ℝ) :
    (K / ‖eisEmbedding (a*b)‖^2 : ℝ) * CenteredMomentRowNorm.pairFourier a b ha hb 0 =
      K * quotientMean (a*b) (CenteredMomentRowNorm.pairResidue a b ha hb) := by
  rw [CenteredMomentZeroMode.pairFourier_zero, quotientMean, ← normValue_eq_embedding,
    Complex.ofReal_div, div_eq_mul_inv]
  ring

end

theorem canonicalZeroPair_eq_generators (I J : Ideal O) (hI : Supported I) (hJ : Supported J)
    (a b : O) (ha : Supported (Ideal.span {a})) (hb : Supported (Ideal.span {b}))
    (haI : Ideal.span {a} = I) (hbJ : Ideal.span {b} = J) (W) (K) :
    canonicalZeroPair I J hI hJ W K =
      (K / ‖eisEmbedding (a*b)‖^2 : ℝ) * CenteredMomentRowNorm.pairFourier a b ha hb 0 *
        paperRadialFourier W 0 := by
  rw [canonicalZeroPair_eq_original, scaled_pairFourier_eq_mean, scaled_pairFourier_eq_mean]
  congr 2
  apply quotientMean_congr
    _ _ (mul_ne_zero (supported_primaryGenerator_ne_zero I hI) (supported_primaryGenerator_ne_zero J hJ))
    (mul_ne_zero (supported_element_ne_zero a ha) (supported_element_ne_zero b hb))
  intro z
  simp only [CenteredMomentRowNorm.pairResidue_mk, CenteredMomentSourceRow.primary_span_supported I hI,
    CenteredMomentSourceRow.primary_span_supported J hJ, haI, hbJ]

theorem canonical_ideal_zero_sum (S : Finset (Ideal O)) (hS : ∀ I ∈ S, Supported I)
    (c : Ideal O → ℂ) (W : 𝓢(ℝ,ℂ)) (K) :
    ∑ I : S, ∑ J : S, c I.val * star (c J.val) *
      canonicalZeroPair I.val J.val (hS I.val I.property) (hS J.val J.property) W K =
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
    (CenteredMomentZeroMode.idealColumn_span S I) (CenteredMomentZeroMode.idealColumn_span S J)]
  ring

theorem zeroEnergy_eq_original (η) (m A) (t)
    (S) (c) (W) (K) :
    zeroEnergy η m A t S c W K =
      CenteredMomentZeroMode.idealZeroEnergy (CenteredMomentSourceRow.supportedColumns S)
        (fun _ h => (Finset.mem_filter.mp h).2)
        (fun I => c I * CenteredMomentHeckeExpansion.rowWeight η m A 1 t I) K * paperRadialFourier W 0 := by
  unfold zeroEnergy
  grind [canonical_ideal_zero_sum]
