module

public import OAI.NumberTheory.DirichletL.Detector.HighRowsSelectedActual
public import OAI.NumberTheory.DirichletL.Hecke.DeletionBounds

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.ProbeSelectedPrimeSums

local notation "O" => ActualEisensteinCubic.O

lemma finite_ideal_count (S : Finset (Ideal O)) (H : ℝ) (hH : 0≤H)
    (hS : ∀I∈S,I≠0) (hN : ∀I∈S,(Ideal.absNorm I:ℝ)≤H) :
    (S.card:ℝ)≤128*H := by
  by_cases hh : 1≤H
  · exact DescentFiberCost.finite_ideal_count_real S H hh hS hN
  · simp only [show S=∅ by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro I hI
        have hp : (1:ℝ)≤Ideal.absNorm I := by
          exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr (hS I hI))
        grind,Finset.card_empty,Nat.cast_zero]
    positivity

section
variable (a b r : ℝ)

def annularPower  := max (a^r) (b^r)

lemma annularPower_nonneg (ha : 0<a) : 0≤annularPower a b r :=
  (Real.rpow_nonneg ha.le _).trans (le_max_left _ _)

end

lemma annular_rpow (a b P q r) (ha : 0<a) (hb : 0<b) (hP : 0<P)
    (hqa : a*P≤q) (hqb : q≤b*P) : q^r≤annularPower a b r*P^r := by
  by_cases hr : 0≤r
  · calc
      _≤_ := Real.rpow_le_rpow (show 0<q by nlinarith).le hqb hr
      _=_ := Real.mul_rpow hb.le hP.le
      _≤_ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hP.le _)
  · calc
      _≤_ := Real.rpow_le_rpow_of_nonpos (mul_pos ha hP) hqa (by linarith)
      _=_ := Real.mul_rpow ha.le hP.le
      _≤_ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hP.le _)
