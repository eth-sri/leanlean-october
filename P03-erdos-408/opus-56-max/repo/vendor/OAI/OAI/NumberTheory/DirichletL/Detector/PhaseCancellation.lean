module

public import OAI.NumberTheory.DirichletL.Detector.Phase

public section

namespace OAI.SevenEighths.ProbePhase

open ActualEisensteinCubic ActualEisensteinCoordinates QuadraticGaussRay ConcreteTraceCRT QuadraticAllOddCRT

local notation "O" => ActualEisensteinCubic.O

variable (a : O) (ha : EisensteinEPrimaryPhase.odd (residue a))
include ha

theorem G_norm_one
    (hu : IsUnit (Ideal.Quotient.mk cubicTwoIdeal a)) : ‖G a‖ = 1 := by
  have hχ := congrArg
    (fun η => η (Ideal.Quotient.mk cubicTwoIdeal a))
    (cubicChar_pow_three cubicTwoIdeal cubicTwoIdeal_good)
  simp only [MulChar.pow_apply' _ (by decide : 3 ≠ 0), MulChar.one_apply hu] at hχ
  have hc := congrArg eisEmbedding hχ
  simp only [map_pow, map_one] at hc
  have hn := Complex.norm_eq_one_of_pow_eq_one hc (by decide : 3 ≠ 0)
  change ‖fixedGValue (residue a)‖ = 1
  simp only [fixedGValue, ← fixed_two_mk_eq_residue_lift, norm_mul, norm_inv,
    hn, inv_one, one_mul]
  rw [quadraticRayValue_eq_fourthRoot (OAI.ActualEisensteinCoordinates.residue a) ha]
  simp [fourthRoot]

theorem cubicTwo_isUnit_of_odd :
    IsUnit (Ideal.Quotient.mk cubicTwoIdeal a) := by
  let : Field (O ⧸ cubicTwoIdeal) := Ideal.Quotient.field _
  apply isUnit_iff_ne_zero.mpr
  intro hz
  have hm := Ideal.Quotient.eq_zero_iff_mem.mp hz
  exact ((odd_residue_iff_not_two_dvd a).mp ha) (by simpa only [cubicTwoIdeal, Ideal.mem_span_singleton, neg_dvd] using hm)

theorem G_norm_one_of_odd : ‖G a‖ = 1 :=
  G_norm_one a ha (cubicTwo_isUnit_of_odd a ha)
