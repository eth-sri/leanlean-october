module

public import OAI.NumberTheory.DirichletL.Detector.LowGramProfile
public import OAI.NumberTheory.DirichletL.Detector.LowPeriod

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.ProbePhysical

open CanonicalRowCompletion InitialMeanSquare CanonicalCoefficientClass

local notation "O" => ActualEisensteinCubic.O

variable (C : CalibrationData) (B : O) (D : GoodMaskRowData B 1 C.generator)

def gramPeriodicMonoid : O→*ℂ :=
  conjugateMonoid C.residueMonoid*actualPeriodicRow 1 B D.numeratorUnit D.numeratorLambda D.numeratorTwo
    D.numeratorGood D.numeratorSupported

lemma gramPeriodicMonoid_norm (n) : ‖gramPeriodicMonoid C B D n‖≤1 := by
  rw [gramPeriodicMonoid,MonoidHom.mul_apply,norm_mul]
  change ‖star (C.residueMonoid n)‖*_≤1
  rw [norm_star]
  exact (mul_le_of_le_one_left (norm_nonneg _) (C.residueMonoid_norm_le_one n)).trans (actualPeriodicRow_norm 1 (fun _=>by simp) B D.numeratorUnit D.numeratorLambda D.numeratorTwo
      D.numeratorGood D.numeratorSupported n)

lemma gramPeriodicMonoid_periodic :
    FactorsModulo (Ideal.span {C.generator}*calibrationRowModulus C B D) (gramPeriodicMonoid C B D) := by
  intro x y hxy
  change star (C.residueMonoid x)*_=star (C.residueMonoid y)*_
  congr 1
  · apply congrArg star
    apply congrArg C.residue
    exact Ideal.Quotient.eq.mpr (Ideal.mul_le_left hxy)
  · exact (actualPeriodicRow_periodic 1 1 (fun _ _ _=>rfl)
        B D.numeratorUnit D.numeratorLambda D.numeratorTwo D.numeratorGood D.numeratorSupported) x y (Ideal.mul_le_right hxy)

lemma gramPeriodicMonoid_zero (n) (hn : ¬IsCoprime B n) :
    gramPeriodicMonoid C B D n=0 := by
  have hm : coprimalityMask B n=0 := by change (if IsCoprime B n then 1 else 0)=0;grind
  change star (C.residueMonoid n)*
    ((1:O→*ℂ) n*coprimalityMask B n *
      numeratorBadTwist D.numeratorUnit D.numeratorLambda D.numeratorTwo D.numeratorGood D.numeratorSupported n *
      movingNumeratorRow D.numeratorGood D.numeratorSupported n)=0
  grind
