module

public import OAI.NumberTheory.DirichletL.Hecke.DetectorFourierActual
public import OAI.NumberTheory.DirichletL.Hecke.DetectorTail

@[expose] public noncomputable section

namespace OAI.SevenEighths.HeckeDetectorCoefficientBounds

open ConcretePrimeRowBridge

local notation "O" => HeckeFamily.O

lemma annular_norm_le_two (V) (hV : ∀ x, ‖V x‖ ≤ 1) (x) :
    ‖DyadicTransfer.annularCutoff V x‖ ≤ 2 := (norm_sub_le _ _).trans (by grind)

variable (U : ℝ)

def expandedSet : Finset (Ideal O) := idealsUpTo ⌈16*U^21⌉₊

lemma expandedSet_count (hU : 1 ≤ U) :
    (expandedSet U).card ≤ 4096*U^21 := by
  have hp : 1 ≤ U^21 := one_le_pow₀ hU
  have h := DescentFiberCost.finite_ideal_count_real (expandedSet U) (⌈16*U^21⌉₊) ((by linarith : (1 : ℝ) ≤ 16*U^21).trans (Nat.le_ceil _))
    (fun I hI => Ideal.absNorm_eq_zero_iff.not.mp (by have := (mem_idealsUpTo.mp hI).1; omega))
    (fun I hI => by exact_mod_cast (mem_idealsUpTo.mp hI).2)
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ 16*U^21 by positivity)
  linarith
