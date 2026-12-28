module

public import PottsDiscontinuity.SixVertex.BlockPerronFrobenius

/-!
# Six-vertex sector maxima and trace bounds

This file packages the finite-sector maximum of the block Perron roots and the trace estimates
used in §3.3.  The full partition function is a sum of the fixed-arrow-number sectors.
-/

@[expose] public section

open Finset Matrix Filter Topology PottsDiscontinuity.PerronFrobenius

namespace PottsDiscontinuity.SixVertex

variable {N M : ℕ} {c : ℝ}

/-- For a symmetric nonnegative matrix, every trace power is bounded by its dimension times the
`M`-th power of its largest eigenvalue. -/
theorem trace_pow_le_card_mul_pfRoot_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (hnn : ∀ i j, 0 ≤ A i j) (_hρ : 0 < pfRoot A) (M : ℕ) :
    (A ^ M).trace ≤ (Fintype.card ι) * pfRoot A ^ M := by
  rw [trace_pow_eq_sum hA]
  calc
    (∑ i, hA.eigenvalues i ^ M) ≤ ∑ _i : ι, pfRoot A ^ M := by
      apply Finset.sum_le_sum
      intro i _
      have hμ := abs_le_pfRoot_of_mem_spectrum hA hnn (hA.eigenvalues_mem_spectrum_real i)
      grind [abs_pow, pow_le_pow_left₀]
    _ = (Fintype.card ι) * pfRoot A ^ M := by simp

/-- For even `M`, the trace of a symmetric nonnegative matrix is at least the `M`-th power of its
largest eigenvalue. -/
theorem trace_pow_ge_pfRoot_pow_even {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {M : ℕ}
    (hM : Even M) : pfRoot A ^ M ≤ (A ^ M).trace := by
  rw [trace_pow_eq_sum hA]
  obtain ⟨i₀, hi₀⟩ := exists_eigenvalues_eq_pfRoot hA
  have hsingle := Finset.single_le_sum
     (f := fun i  => hA.eigenvalues i ^ M)
    (fun i _ => by
      rcases hM with ⟨k, rfl⟩
      simp_all [pow_add, mul_self_nonneg])
    (Finset.mem_univ i₀)
  grind

end PottsDiscontinuity.SixVertex
