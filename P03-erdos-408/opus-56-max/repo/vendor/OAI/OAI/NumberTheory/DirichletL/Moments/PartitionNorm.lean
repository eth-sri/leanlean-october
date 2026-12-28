module

public import OAI.NumberTheory.DirichletL.Moments.Partition
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentPartitionNorm

open CenteredMomentPartition CanonicalQuadraticSieve

local notation "O" => ActualEisensteinCubic.O

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable (p : ι → O)

def commonIdeal (c d : ι → ℕ)  :=
  ∏ i, Ideal.span {p i} ^ min (c i) (d i)

def unitIdeal (U)  := ∏ i ∈ U, Ideal.span {p i}

omit [Fintype ι] [DecidableEq ι] in
theorem unitIdeal_norm_pos (hp : ∀ i, Supported (Ideal.span {p i}))
    (U) : 0 < (Ideal.absNorm (unitIdeal p U) : ℝ) := by
  simp only [unitIdeal, map_prod, Nat.cast_prod]
  apply Finset.prod_pos
  intro i hi
  exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (hp i).1)

theorem partitionNormalizer_mul_unit_norm (c d)
    (hc : ∀ i, 1 ≤ c i) (hd : ∀ i, 1 ≤ d i) (U) :
    partitionNormalizer p c d U * Ideal.absNorm (unitIdeal p U) =
      Ideal.absNorm (commonIdeal p c d) := by
  simp only [unitIdeal, commonIdeal, map_prod, map_pow, Nat.cast_prod, Nat.cast_pow]
  rw [show ∏ i ∈ U, (Ideal.absNorm (Ideal.span {p i}) : ℝ) = ∏ i, if i ∈ U then (Ideal.absNorm (Ideal.span {p i}) : ℝ) else 1 by simp, partitionNormalizer, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  by_cases hmem : i ∈ U
  · simp only [ite_eq_left hmem]
    rw [← pow_succ, Nat.sub_add_cancel (le_min (hc i) (hd i))]
  grind

theorem partitionNormalizer_eq_norm_ratio
    (hp : ∀ i, Supported (Ideal.span {p i})) (c d)
    (hc : ∀ i, 1 ≤ c i) (hd : ∀ i, 1 ≤ d i) (U) :
    partitionNormalizer p c d U =
      Ideal.absNorm (commonIdeal p c d) / Ideal.absNorm (unitIdeal p U) := by
  grind [unitIdeal_norm_pos, partitionNormalizer_mul_unit_norm]
