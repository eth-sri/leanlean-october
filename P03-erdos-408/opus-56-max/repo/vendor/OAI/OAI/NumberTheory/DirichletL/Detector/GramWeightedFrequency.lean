module

public import OAI.NumberTheory.DirichletL.Detector.GramCanonicalBlock

public section

namespace OAI.SevenEighths.ProbeGramCommon

local notation "O" => ActualEisensteinCubic.O

lemma frequencyScale_ratio (C) (k : GramFrequency) (Y Q) :
    frequencyScale C k.val Y Q=(Ideal.absNorm (Ideal.span {k.val}):ℝ)/(Y^2/Q /Ideal.absNorm C.val) := by
  rw [frequencyScale,ActualEisensteinCubic.eisEmbedding_norm_sq_eq_absNorm_span,div_div_eq_mul_div]
  grind
