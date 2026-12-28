module

public import OAI.NumberTheory.DirichletL.Moments.PlainEnergy
public import OAI.NumberTheory.DirichletL.Moments.Cauchy

public section

namespace OAI.SevenEighths.CenteredMomentPlainChildEnergy

open CanonicalRowCompletion CenteredMomentRowNorm CenteredMomentCauchy CenteredMomentSmooth

local notation "O" => ActualEisensteinCubic.O

variable {α : Type*} (S : Finset α) (a : α → O) (c : α → ℂ) (V : ℝ → ℂ) (u : α → ℝ) (z : O) (t : ℝ)

theorem leftColumn_eq_rowPolynomial :
    leftColumn S (fun i => c i * idealRowHom z (Ideal.span {a i})) V u t =
      rowPolynomial S a (fun i => c i * columnPhase V (u i) t) z := by
  unfold leftColumn rowPolynomial
  grind

theorem rightColumn_eq_star_rowPolynomial :
    rightColumn S (fun i => c i * idealRowHom z (Ideal.span {a i})) V u t =
      star (rowPolynomial S a (fun i => c i * star (columnPhase V (u i) t)) z) := by
  simp only [rightColumn, rowPolynomial, star_sum, star_mul, star_star]
  grind
