/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
namespace CCDN
noncomputable section

abbrev degreeRoot (n d : ℕ) : ℝ := (d : ℝ) ^ (1 / (n + 1 : ℝ))
abbrev factorialRoot (n : ℕ) : ℝ := ((n + 1).factorial : ℝ) ^ (1 / (n + 1 : ℝ))
abbrev heightExponent (n d : ℕ) : ℝ := 1 / ((n + 1 : ℝ) * d * degreeRoot n d)
abbrev boxExponent (n d : ℕ) : ℝ := (n + 2 : ℝ) / ((n + 1 : ℝ) * degreeRoot n d)
abbrev primeSetFactor (bad : Finset ℕ) : ℝ := Real.exp (∑ p ∈ bad, Real.log p / p)

def auxMainTerm (n d : ℕ) (B b H : ℝ) : ℝ :=
  (d : ℝ) ^ (4 - 1 / (n + 1 : ℝ)) * b * B ^ boxExponent n d / H ^ heightExponent n d

def auxDegreeBound (n d : ℕ) (B b H : ℝ) : ℝ :=
  auxMainTerm n d B b H + (d : ℝ) ^ (1 - 1 / (n + 1 : ℝ)) * Real.log B +
    (d : ℝ) ^ (4 - 1 / (n + 1 : ℝ))

lemma le_rpow_four_sub_inv {n d : ℕ} (hd : 0 < d) :
    (d : ℝ) ≤ (d : ℝ) ^ (4 - 1 / (n + 1 : ℝ)) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have := (div_le_one (by positivity : (0 : ℝ) < n + 1)).mpr (show 1 ≤ (n + 1 : ℝ) by linarith [Nat.cast_nonneg (α := ℝ) n])
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hd1 (show (1 : ℝ) ≤ 4 - 1 / (n + 1 : ℝ) by linarith)

end
end CCDN
