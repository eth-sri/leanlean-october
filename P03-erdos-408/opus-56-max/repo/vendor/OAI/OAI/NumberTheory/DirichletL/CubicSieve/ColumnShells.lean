module

public import OAI.NumberTheory.DirichletL.CubicSieve.QuotientColumns

@[expose] public section

namespace OAI.SevenEighths.CubicSieve

open CompletedGauss CanonicalQuadraticSieve

noncomputable section

local notation "O" => ActualEisensteinCubic.O

def cubicColumnLabel {n : Type*} (cols : n → Ideal O) (N) (j)  := divisorDyadicLabel N (cols j)

abbrev CubicColumnShell {n : Type*} (cols) (N)
    (l) := {j : n // cubicColumnLabel cols N j = l}

lemma cubicColumnShell_bounds {n } (cols : n → Ideal O) (N)
    (hc : ∀ j, Admissible (cols j)) (hn : ∀ j, (Ideal.absNorm (cols j) : ℝ) ≤ N)
    (l : Fin (columnDyadicLength N + 1)) (j : CubicColumnShell cols N l) :
    (2 : ℝ)^l.val/2 ≤ (Ideal.absNorm (cols j.val) : ℝ) ∧
      (Ideal.absNorm (cols j.val) : ℝ) ≤ (2 : ℝ)^l.val := by
  have hb := divisorDyadicLabel_bounds N (cols j.val) (by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr
        (primaryGenerator_ne_zero_ideal _ (hc j.val).2))) (hn j.val)
  have hj := j.property
  change divisorDyadicLabel N (cols j.val) = l at hj
  grind
