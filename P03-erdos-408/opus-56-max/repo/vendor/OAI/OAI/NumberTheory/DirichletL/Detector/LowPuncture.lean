module

public import OAI.NumberTheory.DirichletL.Detector.LowPeriod
public import OAI.NumberTheory.DirichletL.Detector.CalibrationSupport

public section

namespace OAI

open scoped Classical

namespace SevenEighths.ProbePhysical

open ProbeRow CanonicalRowCompletion CanonicalQuadraticSieve RayFourExpansion SecondPassArithmetic

local notation "O" => ActualEisensteinCubic.O

local notation "Id" => Ideal O

section
variable (S : Finset Id) (hS : ∀P∈S,P.IsMaximal)

lemma calibration_generator_dvd
    (a) (ha : Ideal.span {a}∈S) : a∣(calibrationForSet S hS).generator := by
  apply Ideal.span_singleton_dvd_span_singleton_iff_dvd.mp
  rw [calibrationForSet_span]
  exact Finset.dvd_prod_of_mem (fun P=>P) ha

lemma calibration_generator_bad (hbad : fixedBadPrimes⊆S) :
    λ₀∣(calibrationForSet S hS).generator ∧ 2 ∣(calibrationForSet S hS).generator := by
  constructor
  · apply calibration_generator_dvd S hS
    apply hbad
    simp only [fixedBadPrimes,Finset.mem_insert,Finset.mem_singleton]
    exact Or.inl rfl
  · apply calibration_generator_dvd S hS
    apply hbad
    simp only [fixedBadPrimes,Finset.mem_insert,Finset.mem_singleton]
    exact Or.inr trivial

end

lemma supported_of_coprime_bad (B n : O) (hBL : λ₀∣B) (hB2 : (2:O)∣B)
    (hc : IsCoprime B n) : Supported (Ideal.span {n}) := by
  apply supported_span_iff n |>.mpr
  constructor
  · exact PrimaryIdealUnitReindex.lambda_prime_actual.irreducible.coprime_iff_not_dvd.mp
      (hc.of_isCoprime_of_dvd_left hBL)
  · simpa  using negative_two_prime.irreducible.coprime_iff_not_dvd.mp ((hc.of_isCoprime_of_dvd_left hB2).neg_left)

section
variable (η : HeckeFamily.Character) (C : CalibrationData) (B : O) (D : GoodMaskRowData B 1 C.generator)

lemma lowPeriodicBase_zero_of_not_coprime (s : O) (hs : Supported (Ideal.span {s}))
    (χ) (n) (hc : ¬IsCoprime B n) : lowPeriodicBase η C B D s hs χ n=0 := by
  have hm : coprimalityMask B n=0 := by change (if IsCoprime B n then 1 else 0)=0;grind
  change rayMonoid χ n*targetMonoid η n *star (C.residueMonoid n*
      ((1:O→*ℂ) n*coprimalityMask B n *
        numeratorBadTwist D.numeratorUnit D.numeratorLambda D.numeratorTwo D.numeratorGood D.numeratorSupported n *
        movingNumeratorRow D.numeratorGood D.numeratorSupported n)) *sexticReciprocityPhase s n=0
  grind

lemma lowPeriodicRow_eq_primary (hBL : λ₀∣B) (hB2 : 2 ∣B)
    (s : O) (hs : Supported (Ideal.span {s})) (χ) (z n : O) (hpn : λ₀^2∣n-1) :
    rowTwist (lowPeriodicBase η C B D s hs χ) B 1 z n=
      (coprimalityMask B*(rayMonoid χ*rowCoefficient η C.Xi s hs z)) n := by
  by_cases hc : IsCoprime B n
  · have hn := supported_of_coprime_bad B n hBL hB2 hc
    rw [rowTwist_extract_sixth_mask _ _ _ _ _ hn, show lowPeriodicBase η C B D s hs χ n=(rayMonoid χ*physicalRowBase η C.Xi s hs) n by
        change rayMonoid χ n*targetMonoid η n *star (periodicCalibrationXi C B D n) *sexticReciprocityPhase s n=
          rayMonoid χ n*(targetMonoid η n*star (C.Xi n) *sexticReciprocityPhase s n)
        grind [periodicCalibrationXi_eq_primary]]
    simp only [MonoidHom.mul_apply,show coprimalityMask B n=1 by
        change (if IsCoprime B n then 1 else 0)=1
        grind,mul_one,one_pow,one_mul]
    change rayMonoid χ n*(targetMonoid η n*star (C.Xi n) *sexticReciprocityPhase s n) *
      idealRowHom z (Ideal.span {n})=rayMonoid χ n*
        (targetMonoid η n*star (C.Xi n) *sexticReciprocityPhase s n *idealRowHom z (Ideal.span {n}))
    ring
  · have hm : coprimalityMask B n=0 := by change (if IsCoprime B n then 1 else 0)=0;grind
    change lowPeriodicBase η C B D s hs χ n*idealRowHom (B^6*1^4*z) (Ideal.span {n})=
      coprimalityMask B n*(rayMonoid χ n*rowCoefficient η C.Xi s hs z n)
    grind [lowPeriodicBase_zero_of_not_coprime]

end

lemma calibration_coprime_iff_excluded_span (S) (hS : ∀P∈S,P.IsMaximal) (a) :
    IsCoprime (calibrationForSet S hS).generator a ↔ ∀P∈S,¬P∣Ideal.span {a} := by
  rw [calibrationForSet_coprime_iff]
  simp
