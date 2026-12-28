module

public import Erdos821.P5.Basic
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Algebra.Order.Star.Real

@[expose] public noncomputable section

namespace Erdos821.P5Core

open Blueprint.Analytic

def tupleProduct {s : Finset ℕ} {j } (z : Fin j → ↥s)  :=
  ∏ i, (z i).val

section
variable (s : Finset ℕ) (b : ℕ → ℂ) (j : ℕ)

def primePowerCoefficient (n)  :=
  ∑ z : Fin j → ↥s, if tupleProduct z = n then
    ∏ i, b (z i).val / (z i).val else 0

/-- Expanding the power retains repeated primes and all ordered tuples. -/
theorem prime_polynomial_power
    (hprime : ∀ p ∈ s, p.Prime) (t) :
    dp (Finset.Icc 1 (s.sup id ^ j)) (primePowerCoefficient s b j) t =
      primePolynomial s b t ^ j := by
  classical
  let w := fun z : Fin j → ↥s => ∏ i, b (z i).val / ((z i).val : ℂ)
  have hsupport (z : Fin j → ↥s) : tupleProduct z ∈ Finset.Icc 1 (s.sup id ^ j) :=
    Finset.mem_Icc.mpr ⟨Finset.prod_pos (fun i _ => (hprime _ (z i).property).pos), by
        calc
          _ ≤ _ :=
            Finset.prod_le_prod (fun i _ => Finset.le_sup (f := id) (z i).property)
          _ = _ := by simp⟩
  have hfiber (n : ℕ) : primePowerCoefficient s b j n * mellin n t =
      ∑ z ∈ Finset.univ.filter
        (fun z => tupleProduct z = n), w z * mellin (tupleProduct z) t := by
    rw [primePowerCoefficient, Finset.sum_mul, Finset.sum_filter]
    grind
  have hmellin (z : Fin j → ↥s) :
      mellin (tupleProduct z) t = ∏ i, mellin (z i).val t := by
    rw [tupleProduct, Nat.cast_prod]
    exact mellin_prod _ _ t (fun i _ => by exact_mod_cast (hprime _ (z i).property).pos)
  calc
    _ = ∑ n ∈ Finset.Icc 1 (s.sup id ^ j),
        ∑ z ∈ Finset.univ.filter
          (fun z => tupleProduct z = n), w z * mellin (tupleProduct z) t := by
      unfold dp
      grind
    _ = _ :=
      Finset.sum_fiberwise_of_maps_to (fun z _ => hsupport z) _
    _ = _ := by
      simp_rw [hmellin, w, ← Finset.prod_mul_distrib]
      exact (Fintype.sum_pow
        (fun p : ↥s => b p.val / (p.val : ℂ) * mellin p.val t) j).symm
    _ = _ := by
      congr 1
      exact (Finset.sum_subtype s (by simp)
        (fun p => b p / p * mellin p t)).symm

end

/-- A finite fiber Cauchy bound, independent of the prime-polynomial application. -/
theorem norm_sum_sq_le_card_mul_sum {ι } (s) (f : ι → ℂ) :
    ‖∑ n ∈ s, f n‖ ^ 2 ≤ (s.card : ℝ) * ∑ n ∈ s, ‖f n‖ ^ 2 := by
  calc
    _ ≤ _ :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ _ := sq_sum_le_card_mul_sum_sq
