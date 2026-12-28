module

public import OAI.NumberTheory.DirichletL.Hecke.LocalEulerIdentities

@[expose] public noncomputable section

namespace OAI

open Finset Complex ActualEisensteinCubic EisensteinEmbedding NumberField

open scoped Classical

namespace FiniteSFactor

abbrev O := NumberField.RingOfIntegers (CyclotomicField 3 ℚ)

noncomputable def fiber (n)  :=
  (Ideal.finite_setOfPred_absNorm_eq (S := O) n).toFinset

theorem mem_fiber {n } {I } : I ∈ fiber n ↔ Ideal.absNorm I = n := by
  simp [fiber]

end FiniteSFactor

namespace DyadicTransfer

variable (φ : ℝ → ℂ)

noncomputable def annularCutoff (y)  :=
  φ y - φ (2 * y)

theorem annularCutoff_eq_zero_of_two_le
    (hlarge : ∀ y, 2 ≤ y → φ y = 0)
    {y } (hy : 2 ≤ y) : annularCutoff φ y = 0 := by
  simp [annularCutoff, hlarge y hy, hlarge _ (show 2 ≤ 2 * y by linarith)]

theorem partial_partition (x) (K) :
    ∑ k ∈ Finset.range (K + 1),
      annularCutoff φ (x / 2 ^ k) =
      φ (x / 2 ^ K) - φ (2 * x) := by
  induction K with
  | zero =>
      simp [annularCutoff]
  | succ K ih =>
      rw [Finset.sum_range_succ, ih]
      unfold annularCutoff
      grind
