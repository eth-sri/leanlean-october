module

public import OAI.NumberTheory.DirichletL.Detector.HighRowsMultiplicative

public section

namespace OAI

open scoped Classical

namespace SevenEighths.ProbePhysical

open CanonicalRowCompletion CompletedGauss CubicEisenstein ProbePhase

local notation "O" => ActualEisensteinCubic.O

variable (η : HeckeFamily.Character) (u : O)

@[simp] theorem bareIdealHighCoefficient_row_one :
    bareIdealHighCoefficient η u 1 1 1 1=1 := by
  have hs := supported_one_ideal
  unfold bareIdealHighCoefficient
  rw [dite_eq_left ⟨squarefree_one,hs,hs,hs,hs⟩]
  simp only [primaryGenerator_one,one_pow,mul_one]
  unfold bareSourceCoefficient correctedFiniteCoefficient reciprocityCoefficient
  rw [gaussTwo_one,G_one,angularFactor_one, reciprocitySign_one_left 1 (supported_residue_odd 1 (by
        rwa [Ideal.span_singleton_one,←Ideal.one_eq_top])),
    bareCongruenceCoefficient_inner_one 1 one_ne_zero,outerQuotient_mk]
  simp only [map_one,star_one,one_mul,Ideal.span_singleton_one,←Ideal.one_eq_top]

@[simp] theorem bareIdealHighSummand_row_one (x w z : ℂ) :
    bareIdealHighSummand η u x w z 1 1 1 1=1 := by
  have hw (t : ℂ) : fullIdealWeight t 1=1 := (IdealEuler.normWeight t).map_one
  simp only [bareIdealHighSummand,bareIdealHighCoefficient_row_one,hw,one_mul]
