module

public import OAI.NumberTheory.DirichletL.Detector.FrequencySupport
public import OAI.NumberTheory.DirichletL.Detector.PhysicalReopen

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbePhysical
open scoped Classical
open ActualEisensteinCubic CubicEisenstein GaussianShiftedPartition CanonicalRowCompletion
open CanonicalQuadraticSieve ConcreteTraceCRT CenteredMomentCommonSupport CenteredMomentFourier
open CenteredMomentSupportedCorrelation

lemma sexticGauss_unit_scale (s : Eis) (hs : Supported ⟮s⟯)
    (b h : Eis) (hcop : IsCoprime b s) :
    sexticGauss s (supportedElement_ne_zero s hs) (b*h) =
      (idealRowHom b ⟮s⟯)⁻¹ * sexticGauss s (supportedElement_ne_zero s hs) h := by
  let := finite_quotient_span <| supportedElement_ne_zero s hs
  let : Fintype <| Residue s := Fintype.ofFinite _
  let χ := supportedModulusCharacter s hs
  let ψ := quotientTrace s <| supportedElement_ne_zero s hs
  let u := residueUnit s b hcop.symm
  have he := gaussSum_mulShift_eq χ (ψ.mulShift <| Ideal.Quotient.mk _ h) u
  simp only [gaussSum, AddChar.mulShift_apply, MulChar.inv_apply_eq_inv', u, residueUnit_coe,
    χ, supportedModulusCharacter_mk] at he
  rw [← residueGauss_supported_mk s hs <| b*h, ← residueGauss_supported_mk s hs h]
  simp only [residueGauss, tsum_fintype, map_mul]
  simpa only [ψ, mul_assoc, mul_comm, mul_left_comm] using he

lemma movingQuotient_unit_scale (A s : Eis) (hs : Supported ⟮s⟯)
    (b : Eis) (hcop : IsCoprime b s) (x : Residue <| A*s) :
    movingQuotient A s (supportedElement_ne_zero s hs) (Ideal.Quotient.mk _ b*x) =
      idealRowHom b ⟮A⟯ * (idealRowHom b ⟮s⟯)⁻¹ *
        movingQuotient A s (supportedElement_ne_zero s hs) x := by
  obtain ⟨m,rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [← map_mul, movingQuotient_mk, movingQuotient_mk, idealRowHom_argument_mul,
    show -(b*m)=b*(-m) by ring, sexticGauss_unit_scale s hs b (-m) hcop]
  ring

section
variable (S : EisIdeals) (hS : ∀ P∈S, P.IsMaximal) (A s : Eis) (hA : A≠0)

def barePhysicalFourier (hs : s≠0) (H : Eis) : ℂ :=
  elementFourier (A*s) (mul_ne_zero hA hs)
    (fun m => idealRowHom m ⟮A⟯ * sexticGauss s hs (-m)) H

theorem actualPhysicalFourier_calibration_factor
    (hs : Supported ⟮s⟯)
    (hcop : IsCoprime (calibrationForSet S hS).generator <| A*s) (H : Eis) :
    let C := calibrationForSet S hS
    actualPhysicalFourier C A s hA (supportedElement_ne_zero s hs) H =
      C.residueMonoid (A*s) * star (C.residueMonoid H) *
        (Real.sqrt <| elementNorm C.generator:ℂ) * C.tau *
        idealRowHom C.generator ⟮A⟯ * (idealRowHom C.generator ⟮s⟯)⁻¹ *
      barePhysicalFourier A s hA (supportedElement_ne_zero s hs) H := by
  dsimp only
  let C := calibrationForSet S hS
  have hcs := hcop.of_mul_right_right
  rw [physicalFourier_eq_mixed, calibration_mixed_fourier S hS (A*s)
    (mul_ne_zero hA <| supportedElement_ne_zero s hs) hcop]
  simp_rw [movingQuotient_unit_scale A s hs (calibrationForSet S hS).generator hcs]
  simp only [mul_assoc, tsum_mul_left]
  rfl

end

section
variable (A s : Eis) (hA : A≠0)

def bareCongruenceCoefficient (H : Eis) : ℂ :=
  congruenceCoefficient A s hA (outerQuotient A) (outerQuotient s) H

lemma barePhysicalFourier_eq (hs : s≠0) (H : Eis) :
    barePhysicalFourier A s hA hs H =
      (Ideal.absNorm ⟮s⟯:ℂ)*bareCongruenceCoefficient A s hA H := by
  unfold bareCongruenceCoefficient
  rw [← fullFourier_eq_congruence A s hA hs]
  unfold barePhysicalFourier elementFourier fullFourier
  apply tsum_congr
  intro m
  rw [rawFourier_outer]
  rw [show conductorReduction A s m = Ideal.Quotient.mk ⟮A⟯ (representative (A*s) m) by
    conv_lhs => rw [← representative_spec (A*s) m]
    rfl]
  unfold outerQuotient
  rw [sexticGauss_coefficient_mk]

end

theorem actualCongruenceCoefficient_calibration_factor (S : EisIdeals)
    (hS : ∀ P∈S, P.IsMaximal) (A s : Eis) (hA : A≠0)
    (hs : Supported ⟮s⟯)
    (hcop : IsCoprime (calibrationForSet S hS).generator <| A*s) (H : Eis) :
    let C := calibrationForSet S hS
    actualCongruenceCoefficient C A s hA H =
      C.residueMonoid (A*s) * star (C.residueMonoid H) *
        (Real.sqrt <| elementNorm C.generator:ℂ) * C.tau *
        idealRowHom C.generator ⟮A⟯ * (idealRowHom C.generator ⟮s⟯)⁻¹ *
      bareCongruenceCoefficient A s hA H := by
  dsimp only
  have he := actualPhysicalFourier_calibration_factor S hS A s hA hs hcop H
  dsimp only at he
  rw [actualPhysicalFourier_eq, barePhysicalFourier_eq] at he
  have hn : (Ideal.absNorm ⟮s⟯:ℂ)≠0 := by
    exact_mod_cast Ideal.absNorm_eq_zero_iff.not.mpr
      <| Ideal.span_singleton_eq_bot.not.mpr <| supportedElement_ne_zero s hs
  apply mul_left_cancel₀ hn
  rw [he]
  ring

open CenteredMomentCorrelation CenteredMomentFirstPoisson

theorem coprime_function_fourier (a b : Eis) (ha : a ≠ 0) (hb : b ≠ 0)
    (hcop : IsCoprime a b)
    [Fintype <| Residue a] [Fintype <| Residue b] [Fintype <| Residue <| a * b]
    (Fa : Residue a → ℂ) (F : Residue b → ℂ)
    (h : Residue <| a * b) :
    (∑ x : Residue (a * b),
      Fa (frequencyReduction a (a * b) (dvd_mul_right a b) x) *
        F (frequencyReduction b (a * b) (dvd_mul_left b a) x) *
          quotientTrace (a * b) (mul_ne_zero ha hb) (h * x)) =
      (∑ x : Residue a, Fa (Ideal.Quotient.mk _ b*x) *
        quotientTrace a ha (frequencyReduction a (a*b) (dvd_mul_right a b) h*x)) *
      (∑ y : Residue b, F (Ideal.Quotient.mk _ a*y) *
        quotientTrace b hb (frequencyReduction b (a*b) (dvd_mul_left b a) h*y)) := by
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
  simp only [ he, mul_add, AddChar.map_add_eq_mul,
    quotientTrace_scaled a b (a * b) rfl ha hb <| mul_ne_zero ha hb,
    quotientTrace_scaled b a (a * b) (mul_comm a b) hb ha <| mul_ne_zero ha hb]
  simp only [Fintype.sum_prod_type, ]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

theorem sexticGauss_coprime_product (a b : Eis)
    (ha : Supported ⟮a⟯) (hb : Supported ⟮b⟯)
    (hcop : IsCoprime a b) (H : Eis) :
    sexticGauss (a*b) (mul_ne_zero (supportedElement_ne_zero a ha) <| supportedElement_ne_zero b hb) H =
      idealRowHom b ⟮a⟯ * idealRowHom a ⟮b⟯ *
        sexticGauss a (supportedElement_ne_zero a ha) H *
        sexticGauss b (supportedElement_ne_zero b hb) H := by
  let := finite_quotient_span <| supportedElement_ne_zero a ha
  let := finite_quotient_span <| supportedElement_ne_zero b hb
  let := finite_quotient_span <| mul_ne_zero (supportedElement_ne_zero a ha) <| supportedElement_ne_zero b hb
  let : Fintype <| Residue a := Fintype.ofFinite _
  let : Fintype <| Residue b := Fintype.ofFinite _
  let : Fintype <| Residue <| a*b := Fintype.ofFinite _
  have he := coprime_character_fourier a b (supportedElement_ne_zero a ha) (supportedElement_ne_zero b hb)
    hcop (supportedModulusCharacter a ha) (supportedModulusCharacter b hb) <| Ideal.Quotient.mk _ H
  simp only [frequencyReduction_mk, supportedModulusCharacter_mk,
    residueGauss_supported_mk] at he
  rw [← he]
  unfold sexticGauss
  rw [tsum_fintype]
  apply Finset.sum_congr rfl
  intro x hx
  obtain ⟨m,rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [sexticGauss_coefficient_mk]
  simp only [frequencyReduction_mk, supportedModulusCharacter_mk]
  congr 1
  rw [← Ideal.span_singleton_mul_span_singleton, map_mul]

lemma elementFourier_const_mul (c : Eis) (hc : c≠0) (F : Eis → ℂ) (H : Eis) (B : ℂ) :
    elementFourier c hc (B*F ·) H = B*elementFourier c hc F H := by
  simp only [elementFourier, mul_assoc, tsum_mul_left]

section
variable (A B s r : Eis)

lemma bareMoving_product (hs : Supported ⟮s⟯)
    (hr : Supported ⟮r⟯) (hcop : IsCoprime s r) (m : Eis) :
    idealRowHom m ⟮A*B⟯ *
      sexticGauss (s*r) (mul_ne_zero (supportedElement_ne_zero s hs) <| supportedElement_ne_zero r hr) (-m) =
    idealRowHom r ⟮s⟯ * idealRowHom s ⟮r⟯ *
      (idealRowHom m ⟮A⟯ * sexticGauss s (supportedElement_ne_zero s hs) (-m) *
        (idealRowHom m ⟮B⟯ * sexticGauss r (supportedElement_ne_zero r hr) (-m))) := by
  rw [sexticGauss_coprime_product s r hs hr hcop, ← Ideal.span_singleton_mul_span_singleton, map_mul]
  ring

variable (hA : A≠0) (hB : B≠0) (hs : Supported ⟮s⟯)
  (hr : Supported ⟮r⟯) (hcop : IsCoprime (A*s) <| B*r) (H : Eis)
include hs hr hcop

theorem barePhysicalFourier_product :
    barePhysicalFourier (A*B) (s*r) (mul_ne_zero hA hB)
      (mul_ne_zero (supportedElement_ne_zero s hs) <| supportedElement_ne_zero r hr) H =
    idealRowHom r ⟮s⟯ * idealRowHom s ⟮r⟯ *
      (idealRowHom (B*r) ⟮A⟯ * (idealRowHom (B*r) ⟮s⟯)⁻¹) *
      (idealRowHom (A*s) ⟮B⟯ * (idealRowHom (A*s) ⟮r⟯)⁻¹) *
      barePhysicalFourier A s hA (supportedElement_ne_zero s hs) H *
      barePhysicalFourier B r hB (supportedElement_ne_zero r hr) H := by
  have hsc := hcop.of_mul_left_right.of_mul_right_right
  have hAs := mul_ne_zero hA <| supportedElement_ne_zero s hs
  have hBr := mul_ne_zero hB <| supportedElement_ne_zero r hr
  let := finite_quotient_span hAs
  let := finite_quotient_span hBr
  let := finite_quotient_span <| mul_ne_zero hAs hBr
  let : Fintype <| Residue <| A*s := Fintype.ofFinite _
  let : Fintype <| Residue <| B*r := Fintype.ofFinite _
  let : Fintype <| Residue <| A*s*(B*r) := Fintype.ofFinite _
  have he := coprime_function_fourier (A*s) (B*r) hAs hBr hcop
    (movingQuotient A s <| supportedElement_ne_zero s hs)
    (movingQuotient B r <| supportedElement_ne_zero r hr) <| Ideal.Quotient.mk _ H
  simp only [frequencyReduction_mk] at he
  simp_rw [movingQuotient_unit_scale A s hs (B*r) hcop.of_mul_left_right.symm,
    movingQuotient_unit_scale B r hr (A*s) hcop.of_mul_right_right, mul_assoc] at he
  simp only [← Finset.mul_sum] at he
  have hexpand : elementFourier (A*s*(B*r)) (mul_ne_zero hAs hBr)
      (fun m => idealRowHom m ⟮A⟯ * sexticGauss s (supportedElement_ne_zero s hs) (-m) *
        (idealRowHom m ⟮B⟯ * sexticGauss r (supportedElement_ne_zero r hr) (-m))) H =
      idealRowHom (B*r) ⟮A⟯ * (idealRowHom (B*r) ⟮s⟯)⁻¹ *
      (idealRowHom (A*s) ⟮B⟯ * (idealRowHom (A*s) ⟮r⟯)⁻¹) *
      barePhysicalFourier A s hA (supportedElement_ne_zero s hs) H *
      barePhysicalFourier B r hB (supportedElement_ne_zero r hr) H := by
    unfold elementFourier
    rw [tsum_fintype]
    calc
      _ = _ := by
        apply Finset.sum_congr rfl
        intro x hx
        have hmk := representative_spec (A*s*(B*r)) x
        have hred1 : frequencyReduction (A*s) (A*s*(B*r)) (dvd_mul_right _ _) x =
            Ideal.Quotient.mk _ (representative (A*s*(B*r)) x) := by
          conv_lhs => rw [← hmk]
          rfl
        have hred2 : frequencyReduction (B*r) (A*s*(B*r)) (dvd_mul_left _ _) x =
            Ideal.Quotient.mk _ (representative (A*s*(B*r)) x) := by
          conv_lhs => rw [← hmk]
          rfl
        rw [hred1, hred2, movingQuotient_mk, movingQuotient_mk]
        ring
      _ = _ := Eq.trans he <| by
        simp only [barePhysicalFourier, elementFourier, movingQuotient, tsum_fintype]
        ring
  simp only [barePhysicalFourier] at hexpand
  unfold barePhysicalFourier
  rw [elementFourier_congr (A*B*(s*r)) (A*s*(B*r)) _ (mul_ne_zero hAs hBr) _ H <| by ring]
  simp_rw [bareMoving_product A B s r hs hr hsc]
  rw [elementFourier_const_mul, hexpand]
  ring

theorem bareCongruenceCoefficient_product :
    bareCongruenceCoefficient (A*B) (s*r) (mul_ne_zero hA hB) H =
    idealRowHom r ⟮s⟯ * idealRowHom s ⟮r⟯ *
      (idealRowHom (B*r) ⟮A⟯ * (idealRowHom (B*r) ⟮s⟯)⁻¹) *
      (idealRowHom (A*s) ⟮B⟯ * (idealRowHom (A*s) ⟮r⟯)⁻¹) *
      bareCongruenceCoefficient A s hA H * bareCongruenceCoefficient B r hB H := by
  have he := barePhysicalFourier_product A B s r hA hB hs hr hcop H
  simp only [barePhysicalFourier_eq] at he
  rw [show Ideal.absNorm ⟮s*r⟯ =
      Ideal.absNorm ⟮s⟯ * Ideal.absNorm ⟮r⟯ by
    rw [← Ideal.span_singleton_mul_span_singleton, map_mul], Nat.cast_mul] at he
  have hns : (Ideal.absNorm ⟮s⟯:ℂ)≠0 := by
    exact_mod_cast Ideal.absNorm_eq_zero_iff.not.mpr
      <| Ideal.span_singleton_eq_bot.not.mpr <| supportedElement_ne_zero s hs
  have hnr : (Ideal.absNorm ⟮r⟯:ℂ)≠0 := by
    exact_mod_cast Ideal.absNorm_eq_zero_iff.not.mpr
      <| Ideal.span_singleton_eq_bot.not.mpr <| supportedElement_ne_zero r hr
  apply mul_left_cancel₀ <| mul_ne_zero hns hnr
  rw [he]
  ring

end

lemma idealRowHom_ne_zero_of_coprime (s a : Eis)
    (hs : Supported ⟮s⟯) (hc : IsCoprime s a) :
    idealRowHom a ⟮s⟯≠0 := by
  exact supportedModulusCharacter s hs |>.apply_ne_zero_iff.mpr
    <| isUnit_quotient_span_iff s a |>.mpr hc

theorem bareCongruenceCoefficient_product_reduced (A B s r : Eis) (hA : A≠0) (hB : B≠0)
    (hs : Supported ⟮s⟯) (hr : Supported ⟮r⟯)
    (hcop : IsCoprime (A*s) <| B*r) (H : Eis) :
    bareCongruenceCoefficient (A*B) (s*r) (mul_ne_zero hA hB) H =
      idealRowHom B ⟮A⟯ * idealRowHom r ⟮A⟯ *
       idealRowHom A ⟮B⟯ * idealRowHom s ⟮B⟯ /
      (idealRowHom B ⟮s⟯ * idealRowHom A ⟮r⟯) *
      bareCongruenceCoefficient A s hA H * bareCongruenceCoefficient B r hB H := by
  rw [bareCongruenceCoefficient_product A B s r hA hB hs hr hcop H]
  have hsr := idealRowHom_ne_zero_of_coprime s r hs
    hcop.of_mul_left_right.of_mul_right_right
  have hrs := idealRowHom_ne_zero_of_coprime r s hr
    hcop.of_mul_left_right.of_mul_right_right.symm
  have hsB := idealRowHom_ne_zero_of_coprime s B hs
    hcop.of_mul_left_right.of_mul_right_left
  have hrA := idealRowHom_ne_zero_of_coprime r A hr
    hcop.of_mul_left_left.of_mul_right_right.symm
  simp only [idealRowHom_argument_mul]
  field_simp

end OAI.SevenEighths.ProbePhysical
