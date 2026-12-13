module

public import OAI.NumberTheory.DirichletL.Detector.Physical

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbePhysical
open scoped Classical
open ActualEisensteinCubic CompletedGauss ConcreteTraceCRT ConcretePrimeRowBridge CubicEisenstein

section
variable {ι T : Type*} [Fintype ι] [CommRing T] (R : ι → Type*) [∀ i, Field <| R i]
  (e : T ≃+* ∀ i, R i) (χ : ∀ i, MulChar (R i) ℂ)

def crtCharacter : MulChar T ℂ where
  toFun x := ∏ i, χ i (e x i)
  map_one' := by simp
  map_mul' x y := by simp [Finset.prod_mul_distrib]
  map_nonunit' x hx := by
    have he : ¬∀ i, IsUnit <| e x i := by
      intro h
      apply hx
      have hu := Pi.isUnit_iff.mpr h |>.map e.symm.toMonoidHom
      simpa using hu
    obtain ⟨i, hi⟩ := not_forall.mp he
    apply Finset.prod_eq_zero <| Finset.mem_univ i
    exact χ i |>.map_nonunit hi

theorem crtCharacter_pow_six (hχ : ∀ i, χ i ^ 6 = 1) :
    crtCharacter R e χ ^ 6 = 1 := by
  apply MulChar.ext
  intro x
  rw [MulChar.pow_apply' _ (by decide : (6 : ℕ) ≠ 0), MulChar.one_apply x.isUnit]
  change (∏ i, χ i (e x i)) ^ 6 = 1
  rw [← Finset.prod_pow]
  apply Finset.prod_eq_one
  intro i _
  have hu : IsUnit <| e x i := (Pi.isUnit_iff.mp <| x.isUnit.map e.toMonoidHom) i
  have he := congrArg (fun f : MulChar (R i) ℂ => f <| e x i) <| hχ i
  simpa only [MulChar.pow_apply' _ (by decide : (6 : ℕ) ≠ 0), MulChar.one_apply hu] using he

end

section
variable (P : EisIdeal) [P.IsMaximal]

theorem residue_char_ne_two_of_lambda_mem
    (hg : goodLambda ∈ P) : ringChar (Eis ⧸ P) ≠ 2 := by
  let : Field <| Eis ⧸ P := Ideal.Quotient.field _
  intro hc
  obtain ⟨k, hk⟩ := (dvd_pow_self goodLambda (by decide : (2 : ℕ) ≠ 0) |>.trans lambda_sq_dvd_three)
  have h3m : (3 : Eis) ∈ P := by rw [hk]; exact P.mul_mem_right k hg
  have h3 : (3 : Eis ⧸ P) = 0 := by
    simpa only [map_ofNat] using Ideal.Quotient.eq_zero_iff_mem.mpr h3m
  have h2 := ringChar.spec (Eis ⧸ P) 2 |>.mpr <| by rw [hc]
  exact one_ne_zero <| by linear_combination h3 - h2

theorem exists_local_calibration :
    ∃ χ : MulChar (Eis ⧸ P) ℂ, χ ≠ 1 ∧ χ ^ 6 = 1 := by
  let : Field <| Eis ⧸ P := Ideal.Quotient.field _
  let : Fintype <| Eis ⧸ P := Fintype.ofFinite _
  by_cases hg : goodLambda ∉ P
  · refine ⟨actualSextic P hg ^ 2, ?_, ?_⟩
    · intro h
      exact ((MulChar.ringHomComp_ne_one_iff eisEmbedding_injective).mpr
        <| cubicChar_ne_one P hg) <| (canonicalSextic_pow_two P hg).symm.trans h
    · calc
        _ = actualSextic P hg ^ (6 * 2) := Eq.trans (pow_mul _ 2 6).symm rfl
        _ = _ := pow_mul _ 6 2
        _ = 1 :=
          Eq.trans (congrArg (· ^ 2)
            <| CanonicalRowCompletion.actualSextic_sixth_one P hg) <| one_pow 2
  · have hchar := residue_char_ne_two_of_lambda_mem P <| not_not.mp hg
    let χ := (quadraticChar (Eis ⧸ P)).ringHomComp <| Int.castRingHom ℂ
    refine ⟨χ, ?_, ?_⟩
    · exact (MulChar.ringHomComp_ne_one_iff Int.cast_injective).mpr <| quadraticChar_ne_one hchar
    · rw [show (6 : ℕ) = 2 * 3 by decide, pow_mul, show χ ^ 2 = 1 by
          dsimp only [χ]
          rw [MulChar.ringHomComp_pow, (quadraticChar_isQuadratic (Eis ⧸ P)).sq_eq_one,
            MulChar.ringHomComp_one], one_pow]

def localCalibration : MulChar (Eis ⧸ P) ℂ :=
  Classical.choose <| exists_local_calibration P

theorem localCalibration_nonprincipal :
    localCalibration P ≠ 1 := Classical.choose_spec (exists_local_calibration P) |>.1

theorem localCalibration_pow_six :
    localCalibration P ^ 6 = 1 := Classical.choose_spec (exists_local_calibration P) |>.2

end

section
variable {ι : Type*} [Fintype ι] (P : ι → EisIdeal) [∀ i, P i |>.IsMaximal]
  (hcop : Pairwise <| Function.onFun IsCoprime P)

def calibrationFromPrimes : CalibrationData := by
  letI (i : ι) : Field <| Eis ⧸ P i := Ideal.Quotient.field _
  exact {
    excluded := Finset.univ.image P
    generator := finitePrimeModulus P
    generator_ne_zero := finitePrimeModulus_ne_zero P
    residue := crtCharacter (fun i => Eis ⧸ P i)
      (Ideal.quotEquivOfEq (span_finitePrimeModulus P) |>.trans
        <| IdealGaussCRT.quotientProdEquivPi P hcop) fun i => localCalibration <| P i }

theorem calibrationFromPrimes_pow_six :
    (calibrationFromPrimes P hcop).residue ^ 6 = 1 := by
  exact crtCharacter_pow_six _ _ _ fun i => localCalibration_pow_six <| P i

theorem calibrationFromPrimes_tau_norm :
    ‖calibrationFromPrimes P hcop |>.tau‖ = 1 := by
  let b := finitePrimeModulus P
  have hb := finitePrimeModulus_ne_zero P
  let := ConcreteTraceCRT.finite_quotient_span hb
  let : Fintype <| Eis ⧸ ⟮b⟯ := Fintype.ofFinite _
  let (i : ι) : Field <| Eis ⧸ P i := Ideal.Quotient.field _
  let (i : ι) : Fintype <| Eis ⧸ P i := Fintype.ofFinite _
  let e :=
    Ideal.quotEquivOfEq (span_finitePrimeModulus P) |>.trans
      <| IdealGaussCRT.quotientProdEquivPi P hcop
  let ψ := quotientTrace b hb
  have hg := IdealGaussCRT.norm_gauss_finite_crt_sq (Eis ⧸ P ·) e
    (fun i => localCalibration <| P i) ψ (fun i => localCalibration_nonprincipal <| P i)
    <| IdealGaussCRT.coordinateAddChar_isPrimitive _ e ψ <| GeneralPrimitiveTrace.eisTraceModChar_breveE_primitive b hb
  rw [show (Fintype.card <| Eis ⧸ ⟮b⟯ : ℝ) = elementNorm b by
    rw [← Nat.card_eq_fintype_card]
    rfl] at hg
  have hQ : 0 < elementNorm b := by
    unfold elementNorm
    exact_mod_cast Nat.pos_of_ne_zero
      <| Ideal.absNorm_eq_zero_iff.not.mpr <| Ideal.span_singleton_eq_bot.not.mpr hb
  have hn : ‖∑ x : Eis ⧸ ⟮b⟯, (∏ i, localCalibration (P i) (e x i)) * ψ x‖ =
      Real.sqrt (elementNorm b) := by
    have hs := Real.sq_sqrt hQ.le
    have hs0 := Real.sqrt_nonneg <| elementNorm b
    have hn0 := norm_nonneg <| ∑ x : Eis ⧸ ⟮b⟯, (∏ i, localCalibration (P i) (e x i)) * ψ x
    nlinarith
  change ‖(∑' d : Eis ⧸ ⟮b⟯, (∏ i, localCalibration (P i) (e d i)) * ψ d) /
    (Real.sqrt <| elementNorm b : ℂ)‖ = 1
  rw [tsum_fintype, norm_div, hn, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg <| Real.sqrt_nonneg _, div_self (Real.sqrt_pos.mpr hQ).ne']

end

section
variable (S : EisIdeals) (hS : ∀ P ∈ S, P.IsMaximal)

def calibrationForSet : CalibrationData := by
  letI (P : S) : P.val.IsMaximal := hS P.val P.property
  exact calibrationFromPrimes (fun P : S => P.val)
    fun P Q hPQ => Ideal.isCoprime_of_isMaximal fun h => hPQ <| Subtype.ext h

theorem calibrationForSet_excluded :
    (calibrationForSet S hS).excluded = S := by
  change Finset.univ.image (fun P : S => P.val) = S
  ext P
  simp

theorem calibrationForSet_span :
    ⟮(calibrationForSet S hS).generator⟯ = ∏ P ∈ S, P := by
  change ⟮finitePrimeModulus (fun P : S => P.val)⟯ = _
  rw [span_finitePrimeModulus]
  exact Finset.prod_coe_sort S fun P => P

theorem calibrationForSet_pow_six :
    (calibrationForSet S hS).residue ^ 6 = 1 := by
  let (P : S) : P.val.IsMaximal := hS P.val P.property
  unfold calibrationForSet
  apply calibrationFromPrimes_pow_six

theorem calibrationForSet_tau_norm :
    ‖calibrationForSet S hS |>.tau‖ = 1 := by
  let (P : S) : P.val.IsMaximal := hS P.val P.property
  unfold calibrationForSet
  apply calibrationFromPrimes_tau_norm

theorem calibrationForSet_tau_ne_zero :
    (calibrationForSet S hS).tau ≠ 0 := norm_ne_zero_iff.mp <| by rw [calibrationForSet_tau_norm]; norm_num

end

def calibrationGauss (C : CalibrationData) (h : Eis) : ℂ :=
  ∑' d : Eis ⧸ ⟮C.generator⟯, C.residue d *
    quotientTrace C.generator C.generator_ne_zero
      (Ideal.Quotient.mk ⟮C.generator⟯ h * d)

theorem calibrationGauss_one (C : CalibrationData) :
    calibrationGauss C 1 = (Real.sqrt <| elementNorm C.generator : ℂ) * C.tau := by
  have hc : (Real.sqrt <| elementNorm C.generator : ℂ) ≠ 0 := by
    exact_mod_cast Real.sqrt_pos.mpr (by
      unfold elementNorm
      exact_mod_cast Nat.pos_of_ne_zero
        <| Ideal.absNorm_eq_zero_iff.not.mpr
          <| Ideal.span_singleton_eq_bot.not.mpr C.generator_ne_zero) |>.ne'
  simp only [calibrationGauss, map_one, one_mul, CalibrationData.tau]
  field_simp

theorem calibrationFromPrimes_gauss {ι : Type*} [Fintype ι]
    (P : ι → EisIdeal) [∀ i, P i |>.IsMaximal]
    (hcop : Pairwise <| Function.onFun IsCoprime P) (h : Eis) :
    calibrationGauss (calibrationFromPrimes P hcop) h =
      (calibrationFromPrimes P hcop |>.residueMonoid h)⁻¹ *
        calibrationGauss (calibrationFromPrimes P hcop) 1 := by
  let b := finitePrimeModulus P
  have hb := finitePrimeModulus_ne_zero P
  let := ConcreteTraceCRT.finite_quotient_span hb
  let : Fintype <| Eis ⧸ ⟮b⟯ := Fintype.ofFinite _
  let (i : ι) : Field <| Eis ⧸ P i := Ideal.Quotient.field _
  let (i : ι) : Fintype <| Eis ⧸ P i := Fintype.ofFinite _
  let e :=
    Ideal.quotEquivOfEq (span_finitePrimeModulus P) |>.trans
      <| IdealGaussCRT.quotientProdEquivPi P hcop
  let ψ := quotientTrace b hb
  have ht := IdealGaussCRT.gauss_transform_finite_crt_scalar (Eis ⧸ P ·) e
    (fun i => localCalibration <| P i) ψ (fun i => localCalibration_nonprincipal <| P i)
    <| Ideal.Quotient.mk ⟮b⟯ h
  change (∑' d : Eis ⧸ ⟮b⟯, (∏ i, localCalibration (P i) (e d i)) *
      ψ (Ideal.Quotient.mk ⟮b⟯ h * d)) =
    (∏ i, localCalibration (P i) (e (Ideal.Quotient.mk ⟮b⟯ h) i))⁻¹ *
      ∑' d : Eis ⧸ ⟮b⟯, (∏ i, localCalibration (P i) (e d i)) *
        ψ (Ideal.Quotient.mk ⟮b⟯ 1 * d)
  simpa only [tsum_fintype, map_one, one_mul] using ht

variable (S : EisIdeals) (hS : ∀ P ∈ S, P.IsMaximal)

theorem calibrationForSet_gauss (h : Eis) :
    calibrationGauss (calibrationForSet S hS) h =
      star (calibrationForSet S hS |>.residueMonoid h) *
        (Real.sqrt <| elementNorm (calibrationForSet S hS).generator : ℂ) *
        (calibrationForSet S hS).tau := by
  let C := calibrationForSet S hS
  let : Finite <| Eis ⧸ ⟮C.generator⟯ :=
    ConcreteTraceCRT.finite_quotient_span C.generator_ne_zero
  have hc : star (C.residueMonoid h) = (C.residueMonoid h)⁻¹ := by
    exact MulChar.star_apply' C.residue (Ideal.Quotient.mk _ h) |>.trans
      <| MulChar.inv_apply_eq_inv' _ _
  have he : calibrationGauss C h = (C.residueMonoid h)⁻¹ * calibrationGauss C 1 := by
    let (P : S) : P.val.IsMaximal := hS P.val P.property
    unfold C calibrationForSet
    apply calibrationFromPrimes_gauss
  rw [he, calibrationGauss_one, ← hc]
  ring

theorem calibrationForSet_residue_sixth
    (a : Eis) (ha : IsCoprime (calibrationForSet S hS).generator a) :
    (calibrationForSet S hS).residueMonoid a ^ 6 = 1 := by
  let C := calibrationForSet S hS
  have hu := isUnit_quotient_span_iff C.generator a |>.mpr ha
  have h6 := congrArg (fun χ : MulChar (Eis ⧸ ⟮C.generator⟯) ℂ =>
    χ <| Ideal.Quotient.mk _ a) <| calibrationForSet_pow_six S hS
  change C.residue (Ideal.Quotient.mk _ a) ^ 6 = 1
  simpa only [MulChar.pow_apply' _ (by decide : (6 : ℕ) ≠ 0), MulChar.one_apply hu] using h6

end OAI.SevenEighths.ProbePhysical
