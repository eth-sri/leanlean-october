module

public import OAI.NumberTheory.DirichletL.Reflection.InactiveAggregation

public section

namespace OAI.SevenEighths.InverseReflectedPhase

variable {ι κ : Type*} (L : Finset ι) (rows : Finset κ) (w : ι→ℂ) (f : ι→κ→ℂ)

lemma weighted_finite_row_energy :
    ∑ k∈rows, ‖∑ i∈L, w i*f i k‖^2 ≤
      (∑ i∈L, ‖w i‖)*∑ i∈L, ‖w i‖* ∑ k∈rows, ‖f i k‖^2 := by
  calc
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro k hk
      simpa  using
        DescentWeightedCauchy.weighted_cauchy_sq L w (fun i => f i k) (fun _ => 1)
    _ = _ := by
      rw [← Finset.sum_mul,Finset.sum_comm]
      simp only [← Finset.mul_sum]
      ring

lemma weighted_finite_row_energy_uniform (B)
    (hf : ∀ i∈L, ∑ k∈rows, ‖f i k‖^2 ≤B) :
    ∑ k∈rows, ‖∑ i∈L, w i*f i k‖^2 ≤(∑ i∈L, ‖w i‖)^2*B := by
  apply (weighted_finite_row_energy L rows w f).trans
  calc
    _ ≤ (∑ i∈L, ‖w i‖)*∑ i∈L, ‖w i‖*B := by
      apply mul_le_mul_of_nonneg_left _ (Finset.sum_nonneg (fun i hi => norm_nonneg _))
      exact Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hf i hi) (norm_nonneg _))
    _ = _ := by rw [← Finset.sum_mul]; ring
