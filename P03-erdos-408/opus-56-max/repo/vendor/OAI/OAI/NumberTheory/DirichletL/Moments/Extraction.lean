module

public import OAI.NumberTheory.DirichletL.Moments.Rectangle
public import OAI.NumberTheory.DirichletL.Moments.Support

public section

namespace OAI

open scoped Classical

local notation "O" => ActualEisensteinCubic.O

namespace SevenEighths.CenteredMomentExtraction

open CenteredMomentRectangle

theorem idealRectangle_extract (W₁ W₂)
    (X₁ X₂ Y₁ Y₂) (B₁ B₂ I J) :
    idealRectangle W₁ W₂ X₁ X₂ Y₁ Y₂ (B₁ * I) (B₂ * J) =
      idealRectangle W₁ W₂
        (X₁ / Ideal.absNorm B₁) (X₂ / Ideal.absNorm B₂)
        (Y₁ / Ideal.absNorm B₁) (Y₂ / Ideal.absNorm B₂) I J := by
  simp only [idealRectangle, map_mul, Nat.cast_mul, div_div_eq_mul_div]
  grind
