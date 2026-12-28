module

public import OAI.NumberTheory.DirichletL.Reflection.AnnularNormalization

public section

namespace OAI.SevenEighths.InverseReflectedPhase

open CompletedGauss

noncomputable section

variable {φ : Type*} [Fintype φ]

lemma frozenExtracted_eq_ideal (F : PrimeFamily φ) (jF) (e) (v) :
    frozenExtracted F jF e v = reflectionExtractedDivisor F.ideal jF e v := by
  simp only [frozenExtracted,PrimeFamily.generator_span]
