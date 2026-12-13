module

public import OAI.NumberTheory.DirichletL.CubicSieve.QuotientColumns

@[expose] public noncomputable section

namespace OAI.SevenEighths.CubicSieve
open scoped Classical
open ActualEisensteinCubic CompletedGauss CanonicalQuadraticSieve

variable {n : Type*}

section
variable (cols : n → EisIdeal) (N : ℝ)

def cubicColumnLabel (j : n) :
    Fin <| columnDyadicLength N + 1 := divisorDyadicLabel N <| cols j

abbrev CubicColumnShell
    (l : Fin <| columnDyadicLength N + 1) := {j : n // cubicColumnLabel cols N j = l}

variable (hc : ∀ j, Admissible <| cols j) (hn : ∀ j, 𝒩 (cols j) ≤ N)
  (l : Fin <| columnDyadicLength N + 1) (j : CubicColumnShell cols N l)
include hc hn j

lemma cubicColumnShell_bounds :
    (2 : ℝ)^l.val/2 ≤ 𝒩 (cols j.val) ∧
      𝒩 (cols j.val) ≤ (2 : ℝ)^l.val := by
  have hb := divisorDyadicLabel_bounds N (cols j.val) (by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr <| Ideal.absNorm_eq_zero_iff.not.mpr
      <| primaryGenerator_ne_zero_ideal _ (hc j.val).2) <| hn j.val
  have hj := j.property
  change divisorDyadicLabel N (cols j.val) = l at hj
  grind

lemma cubicColumnShell_scale_le :
    (2 : ℝ)^l.val ≤ 2*N := by
  have hh := cubicColumnShell_bounds cols N hc hn l j |>.1
  linarith [hn j.val]

end

variable [Fintype n] (cols : n → EisIdeal) (N : ℝ) (a : n → ℂ)

lemma cubicColumnShell_energy :
    (∑ l : Fin (columnDyadicLength N + 1), ∑ j : CubicColumnShell cols N l, ‖a j.val‖^2) =
      ∑ j, ‖a j‖^2 := Fintype.sum_fiberwise (cubicColumnLabel cols N) (‖a ·‖^2)

theorem cubic_energy_column_shells (R : Finset Eis) :
    (∑ z ∈ R, ‖∑ j, cubicRow (cols j) z * a j‖^2) ≤
      (columnDyadicLength N + 1 : ℝ) *
        ∑ l : Fin (columnDyadicLength N + 1), ∑ z ∈ R,
          ‖∑ j : CubicColumnShell cols N l, cubicRow (cols j.val) z * a j.val‖^2 := by
  have hp (z : Eis) : ‖∑ j, cubicRow (cols j) z*a j‖^2 ≤
      (columnDyadicLength N + 1 : ℝ)*∑ l : Fin (columnDyadicLength N + 1),
        ‖∑ j : CubicColumnShell cols N l, cubicRow (cols j.val) z*a j.val‖^2 := by
    rw [← Fintype.sum_fiberwise (cubicColumnLabel cols N) fun j => cubicRow (cols j) z*a j]
    exact le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2) (by
        simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one,
          Finset.card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one] using
          (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ))
            (‖∑ j : CubicColumnShell cols N ·, cubicRow (cols j.val) z*a j.val‖)))
  exact le_of_le_of_eq (Finset.sum_le_sum fun z hz => hp z) <| by rw [← Finset.mul_sum, Finset.sum_comm]

end OAI.SevenEighths.CubicSieve
