module

public import OAI.NumberTheory.DirichletL.Detector.PrimePhase

public section

namespace OAI.SevenEighths.ProbePhase

open ActualEisensteinCubic ActualEisensteinCoordinates QuadraticGaussRay QuadraticAllOddCRT

local notation "O" => ActualEisensteinCubic.O

lemma residue_one_mod_four : residue (1 : O) = (1, 0) := by
  rw [show 1 = eval 1 0 by simp [eval], residue_eval]
  norm_num

lemma odd_residue_one : EisensteinEPrimaryPhase.odd (residue (1 : O)) := by
  rw [residue_one_mod_four]
  decide

variable (a : O)

lemma odd_residue_pow (ha : EisensteinEPrimaryPhase.odd (residue a)) (n : ℕ) :
    EisensteinEPrimaryPhase.odd (residue (a ^ n)) := by
  induction n with
  | zero => simpa  using odd_residue_one
  | succ n ih =>
    rw [pow_succ, residue_mul]
    exact odd_mul _ _ ih ha

lemma reciprocitySign_symm (b) : reciprocitySign a b = reciprocitySign b a := by
  simp only [reciprocitySign, quadraticRaySign_symm]

lemma reciprocitySign_one_left (ha : EisensteinEPrimaryPhase.odd (residue a)) :
    reciprocitySign 1 a = 1 := by
  unfold reciprocitySign
  rw [residue_one_mod_four]
  exact_mod_cast (show ∀ r : EisensteinEPrimaryPhase.Coord, EisensteinEPrimaryPhase.odd r → quadraticRaySign (1, 0) r = 1 by decide) _ ha

section
variable (b : O)

lemma reciprocitySign_mul_left (c) :
    reciprocitySign (a * b) c = reciprocitySign a c * reciprocitySign b c := by
  simp only [reciprocitySign, residue_mul, quadraticRaySign_mul_left, Int.cast_mul]

lemma reciprocitySign_pow_left
    (hb : EisensteinEPrimaryPhase.odd (residue b)) (n) :
    reciprocitySign (a ^ n) b = reciprocitySign a b ^ n := by
  induction n with
  | zero => simp only [pow_zero, reciprocitySign_one_left b hb]
  | succ n ih => rw [pow_succ, reciprocitySign_mul_left, ih, pow_succ]

lemma reciprocitySign_pow_right
    (ha : EisensteinEPrimaryPhase.odd (residue a)) (n) :
    reciprocitySign a (b ^ n) = reciprocitySign a b ^ n := by
  grind [reciprocitySign_symm, reciprocitySign_pow_left]

end

variable (ha : EisensteinEPrimaryPhase.odd (residue a))
include ha

theorem G_pow (n) :
    G (a ^ n) = G a ^ n * reciprocitySign a a ^ n.choose 2 := by
  induction n with
  | zero => simp [by
      simpa only [one_pow, show quadraticRayValue (residue (1 : O)) = 1 by
          rw [residue_one_mod_four]
          change breveGaussianFourTerms 1 0 = 1
          rw [breveGaussianFourTerms_formula]
          norm_num] using G_cube (1 : O) odd_residue_one (cubicTwo_isUnit_of_odd 1 odd_residue_one)]
  | succ n ih =>
    rw [pow_succ, G_mul (a ^ n) a (odd_residue_pow a ha n) ha, ih,
      reciprocitySign_pow_left a a ha n, Nat.choose_succ_succ, Nat.choose_one_right,
      pow_add, pow_succ]
    ring

theorem G_cube_power (l) :
    G (a ^ (3 * l)) = G (a ^ 3) ^ l * reciprocitySign a a ^ l.choose 2 := by
  rw [pow_mul, G_pow (a ^ 3) (odd_residue_pow a ha 3), show reciprocitySign (a ^ 3) (a ^ 3) = reciprocitySign a a by
      rw [reciprocitySign_cube_right (a ^ 3) a (odd_residue_pow a ha 3) ha,
        reciprocitySign_symm, reciprocitySign_cube_right a a ha ha]]
