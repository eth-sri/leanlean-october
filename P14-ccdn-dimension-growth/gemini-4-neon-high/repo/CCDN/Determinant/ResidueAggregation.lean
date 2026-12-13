/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Determinant.LocalDeterminant
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

@[expose] public section
namespace CCDN
open Finset

private theorem aggregate_local_exponents {ι : Type*} (S : Finset ι)
    (n μ e : ι → ℕ) (he : ∀ i ∈ S, n i ^ 2 ≤ 2 * μ i * (e i + n i)) :
    (∑ i ∈ S, n i) ^ 2 ≤ 2 * (∑ i ∈ S, μ i) * ((∑ i ∈ S, e i) + ∑ i ∈ S, n i) := by
  simpa only [← mul_sum, sum_add_distrib, mul_assoc] using Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S
    (r := n) (f := fun i => 2 * μ i) (g := fun i => e i + n i) (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _) he

theorem aggregate_multiplicity_exponents {ι : Type*} (S : Finset ι)
    (n μ : ι → ℕ) (hμ : ∀ i ∈ S, 0 < μ i) :
    (∑ i ∈ S, n i) ^ 2 ≤ 2 * (∑ i ∈ S, μ i) *
      ((∑ i ∈ S, multiplicityExponent (n i) (μ i)) + ∑ i ∈ S, n i) :=
  aggregate_local_exponents S n μ _ fun i hi => multiplicityExponent_lower_bound _ _ (hμ i hi)

theorem aggregate_exponent_lower {ι : Type*} (S : Finset ι)
    (n μ e : ι → ℕ) (he : ∀ i ∈ S, n i ^ 2 ≤ 2 * μ i * (e i + n i))
    {N : ℝ} (hN : 0 < N) (hμ : (∑ i ∈ S, μ i : ℕ) ≤ N) :
    (∑ i ∈ S, n i : ℕ) ^ 2 / (2 * N) - (∑ i ∈ S, n i : ℕ) ≤
      (∑ i ∈ S, e i : ℕ) := by
  have h : ((∑ i ∈ S, n i : ℕ) : ℝ) ^ 2 ≤
      2 * ((∑ i ∈ S, μ i : ℕ) : ℝ) * (((∑ i ∈ S, e i : ℕ) : ℝ) + (∑ i ∈ S, n i : ℕ)) := by
    exact_mod_cast aggregate_local_exponents S n μ e he
  exact sub_le_iff_le_add.mpr <| (div_le_iff₀ (by positivity : 0 < 2 * N)).mpr (by nlinarith)

end CCDN
