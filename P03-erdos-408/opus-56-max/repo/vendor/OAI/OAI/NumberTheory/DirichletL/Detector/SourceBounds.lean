module

public import OAI.NumberTheory.DirichletL.Detector.SourceCoefficient
public import OAI.NumberTheory.DirichletL.CubicSieve.GaussNorm

public section

namespace OAI.SevenEighths.ProbePhysical

open CanonicalRowCompletion CanonicalQuadraticSieve ProbePhase ProbeRow

local notation "O" => ActualEisensteinCubic.O

theorem bareCongruenceCoefficient_norm_le (A s) (hA : A≠0) (hs : s≠0) (H) :
    ‖bareCongruenceCoefficient A s hA H‖ ≤
      Ideal.absNorm (Ideal.span {s}) * Ideal.absNorm (Ideal.span {A}) := by
  apply congruenceCoefficient_norm_le A s hA hs
  · intro m
    exact idealRowHom_norm _ _
  · intro m
    exact idealRowHom_norm _ _

theorem bareSourceCoefficient_norm_le (η)
    (I) (hI : CubicSieve.Admissible I) (A s : O)
    (hA : Supported (Ideal.span {A})) (hs : Supported (Ideal.span {s})) (H) :
    ‖bareSourceCoefficient η I hI.2 A s (supportedElement_ne_zero A hA) H‖ ≤
      Ideal.absNorm (Ideal.span {s}) * Ideal.absNorm (Ideal.span {A}) := by
  have ht := targetMonoid_norm_le_one η A
  calc
    _ = _ := by
      simp only [bareSourceCoefficient, correctedFiniteCoefficient, reciprocityCoefficient,
        norm_mul,norm_star,CubicSieve.gaussTwo_norm_one I hI,
        FiniteGaussPhase.norm_angularFactor A (supportedElement_ne_zero A hA),
        G_norm_one_of_odd A (supported_residue_odd A hA),one_mul,mul_one]
      ring
    _ ≤ _ :=
      mul_le_of_le_one_left (norm_nonneg _) ((mul_le_of_le_one_left (norm_nonneg _) ht).trans (show ‖reciprocitySign A s‖≤1 from sexticReciprocityPhase_norm A s))
    _ ≤ _ := bareCongruenceCoefficient_norm_le A s _
      (supportedElement_ne_zero s hs) H
