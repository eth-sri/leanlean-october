module

public import OAI.NumberTheory.DirichletL.Moments.Support
public import OAI.NumberTheory.DirichletL.Detector.Physical

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentFourier
open scoped Classical
open ActualEisensteinCubic CubicEisenstein CenteredMomentCorrelation CenteredMomentCommonSupport
open CenteredMomentSupportedCorrelation

section
variable (d m : Eis) (h : d ∣ m)

def frequencyReduction : Residue m →+* Residue d :=
  Ideal.Quotient.factor <| Ideal.span_singleton_le_span_singleton.mpr h

@[simp] theorem frequencyReduction_mk (x : Eis) :
    frequencyReduction d m h (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ x := rfl

end

theorem quotientTrace_scaled (d a m : Eis) (hm : m = d * a)
    (hd : d ≠ 0) (ha : a ≠ 0) (hm0 : m ≠ 0)
    (h : Residue m) (x : Residue d) :
    quotientTrace m hm0 (h * scaledResidue d a m hm x) =
      quotientTrace d hd (frequencyReduction d m (hm ▸ dvd_mul_right d a) h * x) := by
  subst m
  obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective h
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  have ht := quotientTrace_conductor_scale d a h hd ha <| Ideal.Quotient.mk _ x
  simp only [scaledResidue_mk, frequencyReduction_mk, ← map_mul]
  simpa only [← map_mul, conductorReduction, Ideal.Quotient.factor_mk, mul_assoc,
    mul_left_comm, mul_comm] using ht

def residueGauss (d : Eis) (hd : d ≠ 0) (χ : MulChar (Residue d) ℂ)
    (h : Residue d) : ℂ :=
  ∑' x : Residue d, χ x * quotientTrace d hd (h * x)

theorem residueGauss_supported_mk (d : Eis)
    (hd : CanonicalQuadraticSieve.Supported ⟮d⟯) (h : Eis) :
    residueGauss d (supported_element_ne_zero d hd) (supportedModulusCharacter d hd)
      (Ideal.Quotient.mk _ h) = ProbePhysical.sexticGauss d (supported_element_ne_zero d hd) h := by
  apply tsum_congr
  intro x
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [supportedModulusCharacter_mk, ProbePhysical.sexticGauss_coefficient_mk]

theorem fourierSum_scaled (d a m : Eis) (hm : m = d * a)
    (hd : d ≠ 0) (ha : a ≠ 0) (hm0 : m ≠ 0)
    [Fintype <| Residue d] (χ : MulChar (Residue d) ℂ) (h : Residue m) :
    fourierSum (quotientTrace m hm0) (scaledResidue d a m hm) χ h =
      residueGauss d hd χ (frequencyReduction d m (hm ▸ dvd_mul_right d a) h) := by
  simp only [fourierSum, residueGauss, tsum_fintype, quotientTrace_scaled d a m hm hd ha hm0]

theorem actual_gauss_correlation (u v : Eis) (hu : u ≠ 0) (hv : v ≠ 0)
    [Fintype <| Residue u] [Fintype <| Residue v] [Fintype <| Residue <| u * v]
    (χu : MulChar (Residue u) ℂ) (χv : MulChar (Residue v) ℂ) (j : Eis) :
    (∑ h : Residue (u * v),
      residueGauss u hu χu (frequencyReduction u (u * v) (dvd_mul_right u v) h) *
        star (residueGauss v hv χv <| frequencyReduction v (u * v) (dvd_mul_left v u) h) *
          quotientTrace (u * v) (mul_ne_zero hu hv) (-(h * Ideal.Quotient.mk _ j))) =
      (Fintype.card <| Residue <| u * v : ℂ) * fullModulusCorrelation u v χu χv j := by
  have h := fullModulusCorrelation_fourier u v χu χv j
    (quotientTrace (u * v) <| mul_ne_zero hu hv)
    <| GeneralPrimitiveTrace.eisTraceModChar_breveE_primitive _ _
  simp_rw [fourierSum_scaled u v (u * v) rfl hu hv <| mul_ne_zero hu hv,
    fourierSum_scaled v u (u * v) (mul_comm u v) hv hu <| mul_ne_zero hu hv] at h
  exact h

def normalizedResidueGauss (d : Eis) (hd : d ≠ 0) (χ : MulChar (Residue d) ℂ)
    (h : Residue d) : ℂ :=
  residueGauss d hd χ h / (Real.sqrt 𝒩 ⟮d⟯ : ℂ)

end OAI.SevenEighths.CenteredMomentFourier

namespace OAI.SevenEighths.CenteredMomentPoisson
open scoped Classical SchwartzMap
open ActualEisensteinCubic ConcreteTraceCRT EisensteinSchwartzPoisson CubicEisenstein
open CenteredMomentCorrelation CenteredMomentCommonSupport CenteredMomentSupportedCorrelation
open CenteredMomentFourier

variable (u v : Eis)

section
variable (hu : u ≠ 0) (hv : v ≠ 0) (χu : MulChar (Residue u) ℂ) (χv : MulChar (Residue v) ℂ)
  (W : 𝒮ℂ) (K : ℝ) (hK : 0 < K)
include hK

theorem full_gauss_pair_poisson :
    letI := finite_quotient_span hu
    letI := finite_quotient_span hv
    letI : Fintype <| Residue u := Fintype.ofFinite _
    letI : Fintype <| Residue v := Fintype.ofFinite _
    (∑' z : Eis, residueGauss u hu χu (Ideal.Quotient.mk _ z) *
      star (residueGauss v hv χv <| Ideal.Quotient.mk _ z) * W (‖eisEmbedding z‖ ^ 2 / K)) =
      (K : ℂ) * ∑' j : Eis, fullModulusCorrelation u v χu χv (-j) *
        paperRadialFourier W (K * ‖eisEmbedding j‖ ^ 2 / ‖eisEmbedding <| u * v‖ ^ 2) := by
  let := finite_quotient_span hu
  let := finite_quotient_span hv
  let := finite_quotient_span <| mul_ne_zero hu hv
  let : Fintype <| Residue u := Fintype.ofFinite _
  let : Fintype <| Residue v := Fintype.ofFinite _
  let : Fintype <| Residue <| u * v := Fintype.ofFinite _
  let P := fun h : Residue <| u * v =>
    residueGauss u hu χu (frequencyReduction u (u * v) (dvd_mul_right u v) h) *
      star (residueGauss v hv χv <| frequencyReduction v (u * v) (dvd_mul_left v u) h)
  have hcoeff (j : Eis) :
      (∑ r : Residue (u * v), P r * quotientTrace (u * v) (mul_ne_zero hu hv)
        (Ideal.Quotient.mk _ j * r)) =
      (Fintype.card <| Residue <| u * v : ℂ) * fullModulusCorrelation u v χu χv (-j) := by
    have ht := actual_gauss_correlation u v hu hv χu χv <| -j
    have heq (r : Residue <| u * v) : -(r * Ideal.Quotient.mk _ (-j)) =
        Ideal.Quotient.mk _ j * r := by
      simp only [map_neg, mul_neg, neg_neg]
      exact mul_comm _ _
    simp_rw [heq] at ht
    exact ht
  have hcard : (Fintype.card <| Residue <| u * v : ℂ) = (‖eisEmbedding <| u * v‖ ^ 2 : ℝ) := by
    rw [eisEmbedding_norm_sq_eq_absNorm_span, Ideal.absNorm_apply,
      Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
    norm_cast
  have hpoisson := actual_radial_paper_poisson_trace W K hK (u * v) (mul_ne_zero hu hv) P
  change (∑' z : Eis, P (Ideal.Quotient.mk _ z) * W (‖eisEmbedding z‖ ^ 2 / K)) =
    (K / ‖eisEmbedding <| u * v‖ ^ 2 : ℝ) •
      ∑' j : Eis, (∑ r : Residue (u * v), P r * quotientTrace (u * v) (mul_ne_zero hu hv)
        (Ideal.Quotient.mk _ j * r)) *
          paperRadialFourier W (K * ‖eisEmbedding j‖ ^ 2 / ‖eisEmbedding <| u * v‖ ^ 2) at hpoisson
  simp only [P, frequencyReduction_mk] at hpoisson ⊢
  rw [hpoisson]
  change (K / ‖eisEmbedding <| u * v‖ ^ 2 : ℝ) •
    (∑' j : Eis, (∑ r : Residue (u * v), P r * quotientTrace (u * v) (mul_ne_zero hu hv)
      (Ideal.Quotient.mk _ j * r)) *
      paperRadialFourier W (K * ‖eisEmbedding j‖ ^ 2 / ‖eisEmbedding <| u * v‖ ^ 2)) = _
  simp_rw [hcoeff, hcard, mul_assoc]
  rw [tsum_mul_left, Complex.real_smul, Complex.ofReal_div, ← mul_assoc]
  have hn := pow_ne_zero 2 <| Complex.ofReal_ne_zero.mpr <| norm_ne_zero_iff.mpr
      <| eisEmbedding_ne_zero <| mul_ne_zero hu hv
  rw [Complex.ofReal_pow, div_mul_cancel₀ _ hn]

theorem normalized_gauss_pair_poisson :
    letI := finite_quotient_span hu
    letI := finite_quotient_span hv
    letI : Fintype <| Residue u := Fintype.ofFinite _
    letI : Fintype <| Residue v := Fintype.ofFinite _
    (∑' z : Eis, normalizedResidueGauss u hu χu (Ideal.Quotient.mk _ z) *
      star (normalizedResidueGauss v hv χv <| Ideal.Quotient.mk _ z) * W (‖eisEmbedding z‖ ^ 2 / K)) =
      (K : ℂ) / ((Real.sqrt 𝒩 ⟮u⟯ : ℂ) *
        (Real.sqrt 𝒩 ⟮v⟯ : ℂ)) *
      ∑' j : Eis, fullModulusCorrelation u v χu χv (-j) *
        paperRadialFourier W (K * ‖eisEmbedding j‖ ^ 2 / ‖eisEmbedding <| u * v‖ ^ 2) := by
  let := finite_quotient_span hu
  let := finite_quotient_span hv
  let ru : ℂ := Real.sqrt 𝒩 ⟮u⟯
  let rv : ℂ := Real.sqrt 𝒩 ⟮v⟯
  have hterm (z : Eis) :
      normalizedResidueGauss u hu χu (Ideal.Quotient.mk _ z) *
        star (normalizedResidueGauss v hv χv <| Ideal.Quotient.mk _ z) * W (‖eisEmbedding z‖ ^ 2 / K) =
      (ru * rv)⁻¹ * (residueGauss u hu χu (Ideal.Quotient.mk _ z) *
        star (residueGauss v hv χv <| Ideal.Quotient.mk _ z) * W (‖eisEmbedding z‖ ^ 2 / K)) := by
    simp only [normalizedResidueGauss, star_div₀, Complex.star_def, Complex.conj_ofReal]
    dsimp only [ru, rv]
    ring
  simp_rw [hterm]
  rw [tsum_mul_left, full_gauss_pair_poisson u v hu hv χu χv W K hK]
  ring

end

theorem sextic_gauss_pair_poisson
    (hu : CanonicalQuadraticSieve.Supported ⟮u⟯)
    (hv : CanonicalQuadraticSieve.Supported ⟮v⟯)
    (W : 𝒮ℂ) (K : ℝ) (hK : 0 < K) :
    (∑' z : Eis,
      ProbePhysical.sexticGauss u (supported_element_ne_zero u hu) z /
        (Real.sqrt 𝒩 ⟮u⟯ : ℂ) *
      star (ProbePhysical.sexticGauss v (supported_element_ne_zero v hv) z /
        (Real.sqrt 𝒩 ⟮v⟯ : ℂ)) * W (‖eisEmbedding z‖ ^ 2 / K)) =
      (K : ℂ) / ((Real.sqrt 𝒩 ⟮u⟯ : ℂ) *
        (Real.sqrt 𝒩 ⟮v⟯ : ℂ)) *
      ∑' j : Eis, actualCorrelation u v hu hv (-j) *
        paperRadialFourier W (K * ‖eisEmbedding j‖ ^ 2 / ‖eisEmbedding <| u * v‖ ^ 2) := by
  simpa only [normalizedResidueGauss, residueGauss_supported_mk, actualCorrelation,
    supportedCorrelation] using (normalized_gauss_pair_poisson u v
      (supported_element_ne_zero u hu) (supported_element_ne_zero v hv)
      (supportedModulusCharacter u hu) (supportedModulusCharacter v hv) W K hK)

end OAI.SevenEighths.CenteredMomentPoisson

namespace OAI.SevenEighths.CenteredMomentFirstPoisson
open scoped Classical
open ActualEisensteinCubic ConcreteTraceCRT CubicEisenstein CenteredMomentCorrelation
open CenteredMomentCommonSupport CenteredMomentFourier

section
variable (a b : Eis)

section
variable (hcop : IsCoprime a b)

lemma principalCRT_scaled_left (x : Residue a) :
    principalCRT a b hcop (scaledResidue a b (a * b) rfl x) =
      (Ideal.Quotient.mk _ b * x, 0) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  simp

lemma principalCRT_scaled_right (y : Residue b) :
    principalCRT a b hcop (scaledResidue b a (a * b) (mul_comm a b) y) =
      (0, Ideal.Quotient.mk _ a * y) := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  simp

end

theorem coprime_character_fourier (ha : a ≠ 0) (hb : b ≠ 0)
    (hcop : IsCoprime a b)
    [Fintype <| Residue a] [Fintype <| Residue b] [Fintype <| Residue <| a * b]
    (χa : MulChar (Residue a) ℂ) (χb : MulChar (Residue b) ℂ)
    (h : Residue <| a * b) :
    (∑ x : Residue (a * b),
      χa (frequencyReduction a (a * b) (dvd_mul_right a b) x) *
        χb (frequencyReduction b (a * b) (dvd_mul_left b a) x) *
          quotientTrace (a * b) (mul_ne_zero ha hb) (h * x)) =
      χa (Ideal.Quotient.mk _ b) * χb (Ideal.Quotient.mk _ a) *
        residueGauss a ha χa (frequencyReduction a (a * b) (dvd_mul_right a b) h) *
        residueGauss b hb χb (frequencyReduction b (a * b) (dvd_mul_left b a) h) := by
  let ua := residueUnit a b hcop
  let ub := residueUnit b a hcop.symm
  let e :=
    ua.mulLeft.prodCongr ub.mulLeft |>.trans (principalCRT a b hcop).toEquiv.symm
  have heproj (x : Residue a × Residue b) : principalCRT a b hcop (e x) =
      ((ua : Residue a) * x.1, (ub : Residue b) * x.2) := by
    change (principalCRT a b hcop).toEquiv
      (principalCRT a b hcop |>.toEquiv.symm ((ua : Residue a) * x.1, (ub : Residue b) * x.2)) = _
    exact principalCRT a b hcop |>.toEquiv.apply_symm_apply _
  have he (x : Residue a × Residue b) : e x =
      scaledResidue a b (a * b) rfl x.1 + scaledResidue b a (a * b) (mul_comm a b) x.2 := by
    apply principalCRT a b hcop |>.injective
    rw [heproj, map_add, principalCRT_scaled_left, principalCRT_scaled_right]
    simp only [Prod.mk_add_mk, add_zero, zero_add, ua, ub, residueUnit_coe]
  have hproj (x : Residue <| a * b) :
      (frequencyReduction a (a * b) (dvd_mul_right a b) x,
        frequencyReduction b (a * b) (dvd_mul_left b a) x) = principalCRT a b hcop x := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    simp only [frequencyReduction_mk, principalCRT_mk]
  have hprojA (x : Residue a × Residue b) :
      frequencyReduction a (a * b) (dvd_mul_right a b) (e x) = Ideal.Quotient.mk _ b * x.1 := by
    have ht := congrArg Prod.fst <| hproj <| e x
    rw [heproj] at ht
    simpa only [ua, residueUnit_coe] using ht
  have hprojB (x : Residue a × Residue b) :
      frequencyReduction b (a * b) (dvd_mul_left b a) (e x) = Ideal.Quotient.mk _ a * x.2 := by
    have ht := congrArg Prod.snd <| hproj <| e x
    rw [heproj] at ht
    simpa only [ub, residueUnit_coe] using ht
  rw [← e.sum_comp]
  simp_rw [hprojA, hprojB]
  simp only [map_mul, he, mul_add, AddChar.map_add_eq_mul,
    quotientTrace_scaled a b (a * b) rfl ha hb <| mul_ne_zero ha hb,
    quotientTrace_scaled b a (a * b) (mul_comm a b) hb ha <| mul_ne_zero ha hb]
  simp only [Fintype.sum_prod_type, residueGauss, tsum_fintype]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  ring

end

theorem residueGauss_inverse (d : Eis) (hd : d ≠ 0)
    (χ : MulChar (Residue d) ℂ) (h : Residue d) :
    residueGauss d hd χ⁻¹ h = star (residueGauss d hd χ <| -h) := by
  let := finite_quotient_span hd
  let : Fintype <| Residue d := Fintype.ofFinite _
  have htrace (x : Residue d) : star (quotientTrace d hd x) = quotientTrace d hd (-x) := by
    rw [Complex.star_def, ← Complex.inv_eq_conj <| quotientTrace d hd |>.norm_apply x,
      AddChar.map_neg_eq_inv]
  simp only [residueGauss, tsum_fintype, star_sum, star_mul, MulChar.star_apply', htrace,
    neg_mul, neg_neg]
  apply Finset.sum_congr rfl
  intro x _
  exact mul_comm _ _

end OAI.SevenEighths.CenteredMomentFirstPoisson
