module

public import OAI.NumberTheory.DirichletL.Detector.Calibration

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbePhysical

open ActualEisensteinCubic CubicEisenstein

local notation "O" => ActualEisensteinCubic.O

section
variable (C : CalibrationData)

def calibrationGauss (h : O)  :=
  ∑' d : O ⧸ Ideal.span {C.generator}, C.residue d *
    quotientTrace C.generator C.generator_ne_zero
      (Ideal.Quotient.mk (Ideal.span {C.generator}) h * d)

theorem calibrationGauss_one :
    calibrationGauss C 1 = Real.sqrt (elementNorm C.generator) * C.tau := by
  have hn : 0 < elementNorm C.generator := by
    unfold elementNorm
    exact_mod_cast Nat.pos_of_ne_zero
      (Ideal.absNorm_eq_zero_iff.not.mpr
        (Ideal.span_singleton_eq_bot.not.mpr C.generator_ne_zero))
  have hc : (Real.sqrt (elementNorm C.generator) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hn).ne'
  simp only [calibrationGauss, map_one, one_mul, CalibrationData.tau]
  field_simp

end

theorem calibrationFromPrimes_gauss {ι } [Fintype ι]
    (P : ι → Ideal O) [∀ i, (P i).IsMaximal]
    (hcop : Pairwise (Function.onFun IsCoprime P)) (h : O) :
    calibrationGauss (calibrationFromPrimes P hcop) h =
      ((calibrationFromPrimes P hcop).residueMonoid h)⁻¹ *
        calibrationGauss (calibrationFromPrimes P hcop) 1 := by
  let b := finitePrimeModulus P
  have hb := finitePrimeModulus_ne_zero P
  let : Finite (O ⧸ Ideal.span {b}) := ConcreteTraceCRT.finite_quotient_span hb
  let : Fintype (O ⧸ Ideal.span {b}) := Fintype.ofFinite _
  let (i : ι) : Field (O ⧸ P i) := Ideal.Quotient.field _
  let (i : ι) : Fintype (O ⧸ P i) := Fintype.ofFinite _
  let e : O ⧸ Ideal.span {b} ≃+* ∀ i, O ⧸ P i :=
    (Ideal.quotEquivOfEq (span_finitePrimeModulus P)).trans
      (IdealGaussCRT.quotientProdEquivPi P hcop)
  let ψ := quotientTrace b hb
  change ∑' d : O ⧸ Ideal.span {b}, (∏ i, localCalibration (P i) (e d i)) *
      ψ (Ideal.Quotient.mk (Ideal.span {b}) h * d) =
    (∏ i, localCalibration (P i) (e (Ideal.Quotient.mk (Ideal.span {b}) h) i))⁻¹ *
      ∑' d : O ⧸ Ideal.span {b}, (∏ i, localCalibration (P i) (e d i)) *
        ψ (Ideal.Quotient.mk (Ideal.span {b}) 1 * d)
  simpa  using IdealGaussCRT.gauss_transform_finite_crt_scalar (fun i => O ⧸ P i) e
        (fun i => localCalibration (P i)) ψ (fun i => localCalibration_nonprincipal (P i))
        (Ideal.Quotient.mk (Ideal.span {b}) h)

variable (S : Finset (Ideal O)) (hS : ∀ P ∈ S, P.IsMaximal)

theorem calibrationForSet_gauss
    (h : O) :
    calibrationGauss (calibrationForSet S hS) h =
      star ((calibrationForSet S hS).residueMonoid h) *
        Real.sqrt (elementNorm (calibrationForSet S hS).generator) *
        (calibrationForSet S hS).tau := by
  let C := calibrationForSet S hS
  let : Finite (O ⧸ Ideal.span {C.generator}) :=
    ConcreteTraceCRT.finite_quotient_span C.generator_ne_zero
  rw [show calibrationGauss C h = (C.residueMonoid h)⁻¹ * calibrationGauss C 1 by
      let (P : S) : P.val.IsMaximal := hS P.val P.property
      unfold C calibrationForSet
      apply calibrationFromPrimes_gauss, calibrationGauss_one, ← show star (C.residueMonoid h) = (C.residueMonoid h)⁻¹ by
      exact (MulChar.star_apply' C.residue (Ideal.Quotient.mk _ h)).trans
        (MulChar.inv_apply_eq_inv' _ _)]
  ring

theorem calibrationForSet_residue_sixth
    (a) (ha : IsCoprime (calibrationForSet S hS).generator a) :
    (calibrationForSet S hS).residueMonoid a ^ 6 = 1 := by
  let C := calibrationForSet S hS
  have h6 := congrArg (fun χ : MulChar (O ⧸ Ideal.span {C.generator}) ℂ =>
    χ (Ideal.Quotient.mk _ a)) (show (calibrationForSet S hS).residue ^ 6 = 1 by
        let (P : S) : P.val.IsMaximal := hS P.val P.property
        unfold calibrationForSet
        apply calibrationFromPrimes_pow_six)
  change C.residue (Ideal.Quotient.mk _ a) ^ 6 = 1
  simpa only [MulChar.pow_apply' _ (by decide : 6 ≠ 0), MulChar.one_apply ((isUnit_quotient_span_iff C.generator a).mpr ha)] using h6
