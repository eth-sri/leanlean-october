/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.RingTheory.PowerSeries.Order

/-!
# Linear independence of power series with distinct orders

## Main results

* `PowerSeries.linearIndependent_of_coeff_eq_zero_of_lt`: a family of power series whose first
  nonzero coefficients sit at distinct positions is linearly independent.
* `PowerSeries.linearIndependent_of_order_injective`: power series with distinct finite orders
  are linearly independent.
-/

@[expose] public section

namespace PowerSeries

/-- Distinct finite power-series orders give linear independence. -/
theorem linearIndependent_of_order_injective
    {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (f : ι → PowerSeries K) (n : ι → ℕ) (hn : Function.Injective n)
    (horder : ∀ i, (f i).order = n i) : LinearIndependent K f := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  by_contra hai
  let S := Finset.univ.filter (a · ≠ 0)
  obtain ⟨j, hj, hmin⟩ := S.exists_min_image n ⟨i, by simp [S, hai]⟩
  have he := congrArg (PowerSeries.coeff (n j)) ha
  simp only [map_sum, PowerSeries.coeff_smul, smul_eq_mul, map_zero] at he
  rw [Finset.sum_eq_single j (fun k _ hkj => by
    by_cases hak : a k = 0
    · simp [hak]
    · have hlt : n j < n k :=
        lt_of_le_of_ne (hmin k (by simp [S, hak])) (fun h => hkj (hn h.symm))
      rw [PowerSeries.coeff_of_lt_order (n j) (by rw [horder]; exact_mod_cast hlt), mul_zero])
    (by simp)] at he
  exact mul_ne_zero (Finset.mem_filter.mp hj).2 (PowerSeries.order_eq_nat.mp (horder j)).1 he

end PowerSeries
