module
public import MathCollab.Density.Stronger.Atkinson.AtkinsonPrefixVectors
public import GuthMaynard.NativeSource.GuthMaynard.ClassicalLargeValues

@[expose] public section

open Complex Finset GuthMaynard.NativeMoment
open scoped ComplexConjugate
set_option autoImplicit false
noncomputable section
namespace MathCollab.Density.Stronger.Atkinson

export GuthMaynard.NativeMoment
  (phaseAlign norm_phaseAlign_le_one phaseAlign_mul
   norm_sum_mul_sq_le sum_norm_sq_sum_le_gram)

theorem sum_norm_coefficient_vector_sq_le_gram
    {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (s : Finset ι) (W : Finset κ) (d : ι → ℂ) (e : κ → ι → ℂ) :
    (∑ t ∈ W, ‖∑ n ∈ s, d n*e t n‖)^2 ≤
      (∑ n ∈ s, ‖d n‖^2)*
        ∑ t ∈ W, ∑ u ∈ W, ‖∑ n ∈ s, conj (e t n)*e u n‖ := by
  let D : κ → ℂ := fun t => ∑ n ∈ s, d n*e t n
  let c : κ → ℂ := fun t => phaseAlign (D t)
  have hc : ∀ t ∈ W, ‖c t‖ ≤ 1 := fun t _ => norm_phaseAlign_le_one (D t)
  have halign : ‖∑ t ∈ W, c t*D t‖ = ∑ t ∈ W, ‖D t‖ := by
    have he : (∑ t ∈ W, c t*D t) = ((∑ t ∈ W, ‖D t‖ : ℝ) : ℂ) := by
      push_cast
      exact Finset.sum_congr rfl (fun t _ => phaseAlign_mul (D t))
    rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have hexpand : (∑ t ∈ W, c t*D t) =
      ∑ n ∈ s, d n*(∑ t ∈ W, c t*e t n) := by
    simp only [D,Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun t _ => by ring
  have hcs := norm_sum_mul_sq_le s d (fun n => ∑ t ∈ W, c t*e t n)
  rw [← hexpand,halign] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_left
    (sum_norm_sq_sum_le_gram s W c e hc) (by positivity))

end MathCollab.Density.Stronger.Atkinson
