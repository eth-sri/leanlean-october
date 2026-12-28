module

public import OAI.NumberTheory.DirichletL.Detector.FixedEuler
public import OAI.NumberTheory.DirichletL.Detector.GlobalCorrection

public section

namespace OAI.SevenEighths.ProbePhysical

open HeckeFamily CanonicalQuadraticSieve

local notation "O" => ActualEisensteinCubic.O

local notation "Id" => Ideal O

theorem principalHigh_L_factorization (S) (hS : ∀P∈S,Prime P)
    (hgood : ∀P : PrimeIdeal,P.val∉S → Supported P.val) (htail : CorrectionTail S)
    (η) (x w z) (hx : 3/2<x.re) (hw : 2<w.re) (hz : 1/6<z.re) :
    markedIdealHighSeries S 1 η 1 x w z =
      LFunction (fixedSourcePrincipal S hS) (6*z) * LFunction (fixedSourcePrincipal S hS) w /
        LFunction (η.excludePrimes S hS) x * globalClosedCorrection η S x w z := by
  have hx1 : 1<x.re := by linarith
  have he := (((fixedSourcePrincipal_hasProd S hS (6*z) (by
      norm_num [Complex.mul_re]
      linarith)).mul
    (fixedSourcePrincipal_hasProd S hS w (by linarith))).mul
      ((LFunction_hasProd_outside _ S _ (excludedTarget_prime η S hS) x hx1).inv₀
        (LFunction_ne_zero_of_one_lt_re (η.excludePrimes S hS) hx1))).mul (globalClosedCorrection_multipliable η S htail x w z (by linarith) (by linarith) (by linarith)).hasProd
  have hlocal (P : {P : PrimeIdeal // P.val∉S}) :
      (1-CubicEisenstein.fullIdealWeight (6*z) P.val.val)⁻¹ *
       (1-CubicEisenstein.fullIdealWeight w P.val.val)⁻¹ *
       (1-idealCoeff η P.val.val*CubicEisenstein.fullIdealWeight x P.val.val)⁻¹ ⁻¹ *
       idealClosedCorrection η P.val x w z = idealHighLocalFactor η P.val.val x w z := by
    rw [idealHighLocalFactor_rational η P.val (hgood P.val P.property) x w z hx hw hz]
    simp only [CubicEisenstein.fullIdealWeight,P.val.property.ne_zero,ite_false,
      Complex.ofReal_natCast,div_eq_mul_inv,mul_inv_rev,inv_inv]
    grind
  exact (show HasProd (fun P : {P : PrimeIdeal // P.val∉S}=>idealHighLocalFactor η P.val.val x w z) (markedIdealHighSeries S 1 η 1 x w z) by
      have h := excludedIdealHighSeries_hasProd S hS η x w z hx hw hz
      simp only [excludedHighLocalFactor S hS η x w z hx hw hz] at h
      apply (hasProd_subtype_iff_mulIndicator
        (s:={P : PrimeIdeal | P.val∉S})
        (f:=fun P=>idealHighLocalFactor η P.val x w z)).mpr
      convert h using 1
      funext P
      simp only [Set.mulIndicator,Set.mem_ofPred_eq]
      simp).unique (by simpa only [hlocal,div_eq_mul_inv,globalClosedCorrection] using he)
