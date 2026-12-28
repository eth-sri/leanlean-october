module

public import OAI.NumberTheory.DirichletL.GaussSum.ActiveConductor
public import OAI.NumberTheory.DirichletL.GaussSum.CubicTrace

@[expose] public noncomputable section

namespace OAI

open MulChar Filter MeasureTheory Real Finset Complex ActualEisensteinCubic ShortDraftLatticeCount EisensteinEmbedding ConcreteTraceCRT Ideal NumberField RingOfIntegers

open scoped Classical

namespace MixedGaussConversion

abbrev O := ActualEisensteinCubic.O

open FiniteGaussPhase

section
variable (p : O)

section
variable (hp : p ≠ 0) [(Ideal.span {p}).IsMaximal] (hg : lambda ∉ Ideal.span {p})

def localGauss (j : ℕ)  :=
  ConcreteBreveE.normalizedTraceGauss p hp (canonicalSextic (Ideal.span {p}) hg ^ j)

def localCoefficient  :=
  star (angularFactor p) * localGauss p hp hg 2

def localG  :=
  breveLocalG (Ideal.span {p}) hg p rfl hp

theorem norm_localGauss (hchar : ringChar (O ⧸ Ideal.span {p}) ≠ 2)
    (j) (hj0 : j ≠ 0) (hj6 : j < 6) : ‖localGauss p hp hg j‖ = 1 := by
  let q : Unit → O := fun _ => p
  have hcop : Pairwise (Function.onFun IsCoprime (fun i => Ideal.span {q i})) := by
    simp
  have h := norm_canonicalProductGauss q (fun _ => hp) hcop (fun _ => hg)
    (fun _ => hchar) (fun _ => j) (fun _ => hj0) (fun _ => hj6)
  rw [canonicalProductGauss_constant_power q (fun _ => hp) hcop (fun _ => hg) j hj0] at h
  simpa only [q, Fintype.prod_unique, Finset.univ_unique, Finset.erase_singleton,
    Finset.prod_empty, Finset.prod_singleton, one_pow, one_mul, localGauss] using h

end

theorem canonicalSextic_fifth_eq_inverse [(Ideal.span {p}).IsMaximal]
    (hg : lambda ∉ Ideal.span {p}) :
    canonicalSextic (Ideal.span {p}) hg ^ 5 = (canonicalSextic (Ideal.span {p}) hg)⁻¹ := by
  apply DFunLike.ext
  intro x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [MulChar.pow_apply' _ (by decide), ← MulChar.star_apply',
    canonicalSextic_conj_as_row_label]
  ring

section
variable (hp : p ≠ 0) [(Ideal.span {p}).IsMaximal] (hg : lambda ∉ Ideal.span {p})

theorem localGauss_five_eq :
    localGauss p hp hg 5 = breveGammaMinus1 (Ideal.span {p}) hg p rfl hp := by
  rw [localGauss, canonicalSextic_fifth_eq_inverse]
  rfl

section
variable (hchar : ringChar (O ⧸ Ideal.span {p}) ≠ 2) (hprimary : lambda ^ 2 ∣ p - 1)
include hchar hprimary

theorem local_sign_conversion :
    -localGauss p hp hg 1 * star (localG p hp hg) = star (localCoefficient p hp hg) ∧
    -localGauss p hp hg 5 * localG p hp hg =
      canonicalSextic (Ideal.span {p}) hg (Ideal.Quotient.mk (Ideal.span {p}) (-1)) *
        localCoefficient p hp hg := by
  have h := first_poisson_prime_sign_pairing (Ideal.span {p}) hg hchar p rfl hp hprimary 1
  simp only [map_one, mul_one, inv_one] at h
  constructor
  · simpa only [localGauss, localG, localCoefficient, angularFactor, pow_one,
      ConcreteBreveE.normalizedTraceGauss, breveGamma1, breveGamma2, star_mul, star_star,
      mul_comm] using h.2.2.1
  · rw [localGauss_five_eq]
    exact h.2.1

theorem norm_localG : ‖localG p hp hg‖ = 1 := by
  have h := congrArg norm (local_sign_conversion p hp hg hchar hprimary).1
  simp only [norm_mul, norm_neg, norm_star, localCoefficient] at h
  rwa [norm_localGauss p hp hg hchar 1 (by decide) (by decide), one_mul,
    norm_angularFactor p hp,
    norm_localGauss p hp hg hchar 2 (by decide) (by decide), one_mul] at h

end

def convertedLocal (inverse : Bool)  :=
  if inverse then
    canonicalSextic (Ideal.span {p}) hg (Ideal.Quotient.mk (Ideal.span {p}) (-1)) *
      localCoefficient p hp hg / localG p hp hg
  else star (localCoefficient p hp hg) / star (localG p hp hg)

theorem neg_localGauss_eq_converted (hchar : ringChar (O ⧸ Ideal.span {p}) ≠ 2)
    (hprimary : lambda ^ 2 ∣ p - 1) (inverse : Bool) :
    -localGauss p hp hg (if inverse then 5 else 1) = convertedLocal p hp hg inverse := by
  have hG : localG p hp hg ≠ 0 := by
    intro hz
    have hn := norm_localG p hp hg hchar hprimary
    rw [hz, norm_zero] at hn
    exact zero_ne_one hn
  cases inverse
  · exact (eq_div_iff (star_ne_zero.mpr hG)).mpr
      (local_sign_conversion p hp hg hchar hprimary).1
  · exact (eq_div_iff hG).mpr (local_sign_conversion p hp hg hchar hprimary).2

end

end

theorem moebius_mixed_gauss_conversion {ι } [Fintype ι]
    (p : ι → O) (hp : ∀ i, p i ≠ 0) [∀ i, (Ideal.span {p i}).IsMaximal]
    (hcop : Pairwise (Function.onFun IsCoprime (fun i => Ideal.span {p i})))
    (hgood : ∀ i, lambda ∉ Ideal.span {p i})
    (hchar : ∀ i, ringChar (O ⧸ Ideal.span {p i}) ≠ 2)
    (hprimary : ∀ i, lambda ^ 2 ∣ p i - 1) (inverse : ι → Bool) :
    (UniqueFactorizationMonoid.moebius (Ideal.span {∏ i, p i}) : ℂ) *
      canonicalProductGauss p hp hcop hgood (fun i => if inverse i then 5 else 1) =
      (∏ i, ∏ k ∈ Finset.univ.erase i,
        (canonicalSextic (Ideal.span {p i}) (hgood i) ^ if inverse i then 5 else 1)
          (Ideal.Quotient.mk (Ideal.span {p i}) (p k))) *
        ∏ i, convertedLocal (p i) (hp i) (hgood i) (inverse i) := by
  rw [product_moebius_eq_sign p hcop, canonicalProductGauss_cross_factors]
  have hprod : (-1) ^ Fintype.card ι *
      ∏ i, localGauss (p i) (hp i) (hgood i) (if inverse i then 5 else 1) =
      ∏ i, convertedLocal (p i) (hp i) (hgood i) (inverse i) := by
    rw [← Finset.card_univ, ← Finset.prod_neg]
    apply Finset.prod_congr rfl
    intro i _
    exact neg_localGauss_eq_converted _ _ _ (hchar i) (hprimary i) _
  calc
    _ = (∏ i, ∏ k ∈ Finset.univ.erase i,
          (canonicalSextic (Ideal.span {p i}) (hgood i) ^ if inverse i then 5 else 1)
            (Ideal.Quotient.mk (Ideal.span {p i}) (p k))) *
        ((-1) ^ Fintype.card ι *
          ∏ i, localGauss (p i) (hp i) (hgood i) (if inverse i then 5 else 1)) := by
      unfold localGauss
      ring
    _ = _ := by grind

end MixedGaussConversion

namespace GaussGeneratorTransport

open EisensteinSchwartzPoisson FiniteGaussPhase MixedGaussConversion

def activeConvertedGauss
    {ι } [DecidableEq ι] (p : ι → O) (hp : ∀ i, p i ≠ 0)
    [∀ i, (Ideal.span {p i}).IsMaximal]
    (hgood : ∀ i, lambda ∉ Ideal.span {p i}) (S T)  :=
  (∏ i : activeSupport S T,
    ∏ k ∈ @Finset.erase (activeSupport S T)
      (fun a b => Classical.propDecidable (a = b)) Finset.univ i,
    (canonicalSextic (Ideal.span {p i.val}) (hgood i.val) ^ activeExponent S T i)
      (Ideal.Quotient.mk (Ideal.span {p i.val}) (p k.val))) *
    ∏ i : activeSupport S T,
      convertedLocal (p i.val) (hp i.val) (hgood i.val) (decide (i.val ∈ S \ T))

end GaussGeneratorTransport

namespace ConcretePrimeRowBridge

open ShortDraftHeckeBridge EisensteinSchwartzPoisson

noncomputable def mobiusIdealColumn (C : Ideal O → ℂ) (I)  :=
  UniqueFactorizationMonoid.moebius I * C I

noncomputable def conjugateIdealRowSum
    (F : Finset (Ideal O)) (hFpos : ∀ I ∈ F, I ≠ ⊥)
    (hFgood : ∀ I ∈ F,
      ∀ P ∈ UniqueFactorizationMonoid.normalizedFactors I, goodLambda ∉ P)
    (C) (y)  :=
  ∑ I ∈ F, mobiusIdealColumn C I * star (idealSexticRow F hFpos hFgood I y)

end ConcretePrimeRowBridge

open Set

namespace EisensteinSchwartzPoisson

section
variable (b : ℝ)

theorem scaled_cauchy_antitone :
    AntitoneOn (fun x => (1 + (b * x) ^ 2)⁻¹) (Ici 0) := by
  intro x hx y hy hxy
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  apply inv_anti₀ (by positivity)
  nlinarith [mul_nonneg (sq_nonneg b) (show 0 ≤ y ^ 2 - x ^ 2 by nlinarith)]

section
variable (hb : 0 < b)
include hb

theorem summable_scaled_cauchy_nat :
    Summable (fun n : ℕ => (1 + (b * n) ^ 2)⁻¹) := (scaled_cauchy_antitone b).summable_of_integrableOn_Ioi_zero
    (integrable_inv_one_add_mul_sq hb.ne').integrableOn (fun _ _ => by positivity)

theorem summable_scaled_cauchy_int :
    Summable (fun n : ℤ => (1 + (b * n) ^ 2)⁻¹) := by
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · simpa using summable_scaled_cauchy_nat b hb
  · simpa [mul_neg] using summable_scaled_cauchy_nat b hb

end

end

section
variable (K : ℝ) (hK : 0 < K)
include hK

theorem scaled_eisenstein_cauchy_summable :
    Summable (fun h : O => ((1 + K * ‖eisEmbedding h‖ ^ 2) ^ 2)⁻¹) := by
  let b := Real.sqrt K
  have hs := summable_scaled_cauchy_int b (Real.sqrt_pos.mpr hK)
  apply (latticeCoordEquiv.symm.summable_iff).mp
  change Summable (fun p =>
    ((1 + K * ‖eisEmbedding (latticeCoordEquiv.symm p)‖ ^ 2) ^ 2)⁻¹)
  apply Summable.of_nonneg_of_le (fun _ => by positivity) _ ((hs.mul_of_nonneg hs (fun _ => by positivity) (fun _ => by positivity)).mul_left 4)
  intro p
  apply inverse_square_le_cauchy_product (b * p.1) (b * p.2)
    (K * ‖eisEmbedding (latticeCoordEquiv.symm p)‖ ^ 2) (by positivity)
  change ((b * p.1) ^ 2 + (b * p.2) ^ 2) / 2 ≤
    K * ‖eisEmbedding (ActualEisensteinCoordinates.eval p.1 p.2)‖ ^ 2
  rw [eisEmbedding_eval_norm_sq]
  push_cast
  nlinarith [mul_nonneg hK.le (sq_nonneg ((p.1 : ℝ) - p.2)), Real.sq_sqrt hK.le]

theorem scaled_eisenstein_cauchy_small (hK1 : K ≤ 1) :
    K * ∑' h : O, ((1 + K * ‖eisEmbedding h‖ ^ 2) ^ 2)⁻¹ ≤
      4 * (1 + Real.pi) ^ 2 := by
  have hb : 0 < Real.sqrt K := Real.sqrt_pos.mpr hK
  have hb1 : Real.sqrt K ≤ 1 := by simpa using Real.sqrt_le_sqrt hK1
  have hsq := Real.sq_sqrt hK.le
  calc
    _ ≤ _ :=
      mul_le_mul_of_nonneg_left (show ∑' h : O, ((1 + K * ‖eisEmbedding h‖ ^ 2) ^ 2)⁻¹ ≤ 4 * (1 + Real.pi / Real.sqrt K) ^ 2 by
          let b := Real.sqrt K
          have hb := Real.sqrt_pos.mpr hK
          have hbsq : b ^ 2 = K := Real.sq_sqrt hK.le
          have hs := summable_scaled_cauchy_int b hb
          have hp := hs.mul_of_nonneg hs (fun _ => by positivity) (fun _ => by positivity)
          rw [(latticeCoordEquiv.symm.tsum_eq _).symm]
          calc
            _ ≤ _ := by
              apply ((latticeCoordEquiv.symm.summable_iff).mpr
                (scaled_eisenstein_cauchy_summable K hK)).tsum_le_tsum _ (hp.mul_left 4)
              intro p
              apply inverse_square_le_cauchy_product _ _ _ (by positivity)
              change ((b * (p.1 : ℝ)) ^ 2 + (b * p.2) ^ 2) / 2 ≤
                K * ‖eisEmbedding (ActualEisensteinCoordinates.eval p.1 p.2)‖ ^ 2
              rw [eisEmbedding_eval_norm_sq]
              push_cast
              nlinarith [mul_nonneg hK.le (sq_nonneg ((p.1 : ℝ) - p.2))]
            _ = 4 * (∑' n : ℤ, (1 + (b * n) ^ 2)⁻¹) ^ 2 := by
              rw [tsum_mul_left, ← hs.tsum_mul_tsum hs hp, pow_two]
            _ ≤ _ := by
              gcongr
              have hs := summable_scaled_cauchy_nat b hb
              rw [tsum_of_nat_of_neg_add_one
                (f := fun n => (1 + (b * n) ^ 2)⁻¹)
                (by simpa  using hs) (by
                    convert (summable_nat_add_iff 1).mpr hs using 1
                    ext n
                    push_cast
                    congr 1
                    ring)]
              simp only [Int.cast_natCast, Int.cast_neg, Int.cast_add, Int.cast_one, mul_neg,
                neg_sq]
              have hz := hs.tsum_eq_zero_add
              rw [show ∑' n : ℕ, (1 + (b * (↑n + 1)) ^ 2)⁻¹ = ∑' n : ℕ, (1 + (b * n) ^ 2)⁻¹ - 1 by grind]
              have := show ∑' n : ℕ, (1 + (b * (n : ℝ)) ^ 2)⁻¹ ≤ 1 + Real.pi / (2 * b) by
                  have ht := (scaled_cauchy_antitone b).tsum_le_integral ((integrable_inv_one_add_mul_sq hb.ne').integrableOn (s := Set.Ioi 0))
                    (fun t ht => by positivity)
                  have he : ∫ x : ℝ in Set.Ioi 0, (1 + (b * x) ^ 2)⁻¹ = Real.pi / (2 * b) := by
                    rw [integral_comp_mul_left_Ioi (fun x => (1 + x ^ 2)⁻¹) 0 hb]
                    simp only [mul_zero, integral_Ioi_inv_one_add_sq, Real.arctan_zero, sub_zero,
                      smul_eq_mul]
                    ring
                  grind
              have hh : Real.pi / (2 * b) = Real.pi / b / 2 := by ring
              grind) hK.le
    _ = 4 * (Real.sqrt K + Real.pi) ^ 2 := by
      grind
    _ ≤ _ := by gcongr

end

theorem one_le_eisenstein_norm_sq (h : O) (hh : h ≠ 0) :
    1 ≤ ‖eisEmbedding h‖ ^ 2 := by
  rw [eisEmbedding_norm_sq_eq_absNorm_span]
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by
    rwa [ne_eq, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot])

theorem cauchy_large_scale_pointwise (K q : ℝ) (hK : 1 ≤ K) (hq : 1 ≤ q) :
    K * ((1 + K * q) ^ 2)⁻¹ ≤ 4 * ((1 + q) ^ 2)⁻¹ := by
  have hKp : 0 < K := by linarith
  have h2 := pow_le_pow_left₀ (by positivity : 0 ≤ K * (1 + q)) (show K * (1 + q) ≤ 2 * (1 + K * q) by nlinarith) 2
  have h3 : K * (1 + q) ^ 2 ≤ K ^ 2 * (1 + q) ^ 2 := by
    nlinarith
  apply (div_le_div_iff₀ (by positivity)
    (by positivity)).mpr
  nlinarith

theorem lattice_profile_nonzero_scaled_bound
    (F : ℝ → ℂ) (B) (hB : 0 ≤ B)
    (hF : ∀ t : ℝ, 0 ≤ t → (1 + t) ^ 2 * ‖F t‖ ≤ B)
    (K) (hK : 0 < K) :
    K * ∑' h : {h : O // h ≠ 0}, ‖F (K * ‖eisEmbedding h.val‖ ^ 2)‖ ≤
      (4 * (1 + Real.pi) ^ 2 + 4 * eisensteinCauchyMass) * B := by
  have hm (h : O) : ‖F (K * ‖eisEmbedding h‖ ^ 2)‖ ≤
      B * ((1 + K * ‖eisEmbedding h‖ ^ 2) ^ 2)⁻¹ := by
    rw [← div_eq_mul_inv]
    apply (le_div_iff₀ (by positivity)).mpr
    simpa only [mul_comm] using hF (K * ‖eisEmbedding h‖ ^ 2) (by positivity)
  have hs := scaled_eisenstein_cauchy_summable K hK
  have hf := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hm (hs.mul_left B)
  have hsub := hf.subtype (fun h => h ≠ 0)
  by_cases hK1 : K ≤ 1
  · have hbound := hf.tsum_le_tsum hm (hs.mul_left B)
    rw [tsum_mul_left] at hbound
    calc
      _ ≤ _ :=
        mul_le_mul_of_nonneg_left ((hsub.tsum_le_tsum_of_inj Subtype.val Subtype.val_injective
              (fun _ _ => norm_nonneg _) (fun _ => le_rfl) hf).trans hbound) hK.le
      _ = _ := by ring
      _ ≤ _ :=
        mul_le_mul_of_nonneg_left (scaled_eisenstein_cauchy_small K hK hK1) hB
      _ ≤ _ := by nlinarith [eisensteinCauchyMass_nonneg]
  · have hp (h : {h : O // h ≠ 0}) :
        K * ‖F (K * ‖eisEmbedding h.val‖ ^ 2)‖ ≤
          4 * B * ((1 + ‖eisEmbedding h.val‖ ^ 2) ^ 2)⁻¹ := by
      calc
        _ ≤ _ :=
          mul_le_mul_of_nonneg_left (hm h.val) hK.le
        _ = B * (K * ((1 + K * ‖eisEmbedding h.val‖ ^ 2) ^ 2)⁻¹) := by ring
        _ ≤ _ :=
          mul_le_mul_of_nonneg_left (cauchy_large_scale_pointwise K _
            (le_of_not_ge hK1) (one_le_eisenstein_norm_sq h.val h.property)) hB
        _ = _ := by ring
    calc
      _ = _ := tsum_mul_left.symm
      _ ≤ _ :=
        (hsub.mul_left K).tsum_le_tsum hp ((eisenstein_cauchy_summable.subtype (fun h => h ≠ 0)).mul_left (4 * B))
      _ = _ := tsum_mul_left
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (eisensteinCauchyMass_subtype (fun h => h ≠ 0)) (by positivity)
      _ ≤ _ := by nlinarith

theorem paperRadialFourier_nonzero_lattice_uniform :
    ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 < C ∧
      ∀ (W : SchwartzMap ℝ ℂ) (K : ℝ), 0 < K →
        K * ∑' h : {h : O // h ≠ 0},
          ‖paperRadialFourier W (K * ‖eisEmbedding h.val‖ ^ 2)‖ ≤
            C * s.sup (schwartzSeminormFamily ℝ ℝ ℂ) W := by
  obtain ⟨s, C, hC, hb⟩ := paperRadialFourier_source_weighted_bound 2
  refine ⟨s, (4 * (1 + Real.pi) ^ 2 + 4 * eisensteinCauchyMass) * C, ?_, ?_⟩
  · have := eisensteinCauchyMass_nonneg
    positivity
  · intro W K hK
    simpa only [mul_assoc] using lattice_profile_nonzero_scaled_bound
      _ _
        (by positivity) (hb W) K hK
