module

public import OAI.NumberTheory.DirichletL.CubicSieve.Norm

public section

namespace OAI.SevenEighths.CubicSieve

local notation "O" => ActualEisensteinCubic.O

theorem extracted_norm_product (I : Ideal O) (hI : I ≠ 0) :
    (Ideal.absNorm I : ℝ) = (Ideal.absNorm (firstPart I) : ℝ) *
      (Ideal.absNorm (secondPart I) : ℝ) ^ 2 * (Ideal.absNorm (cubePart I) : ℝ) ^ 3 := by
  conv_lhs => rw [cubic_factorization I hI]
  simp
