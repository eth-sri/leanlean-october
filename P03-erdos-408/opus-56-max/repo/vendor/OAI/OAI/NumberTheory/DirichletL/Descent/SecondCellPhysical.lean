module

public import OAI.NumberTheory.DirichletL.Descent.PriorityProfile
public import OAI.NumberTheory.DirichletL.Inversion.SecondSourceBlocks

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseMoment

open InverseSecondSourceBlocks

variable (Z X : ℝ)

section
variable (d : BlockIndex)

def secondCellColumnExponent :=
  Real.logb Z (X/(scales d 0*scales d 2))

theorem second_cell_column_scale (hZ:1<Z) (hX:0<X) :
    Z^ secondCellColumnExponent Z X d =X/(scales d 0*scales d 2) := Real.rpow_logb (by linarith) (ne_of_gt hZ)
    (div_pos hX (mul_pos (dyadScale_pos _) (dyadScale_pos _)))

end

theorem second_cell_clipping_ratio (b) (d) (hZ:1<Z) (hX:0<X)
    (hb:1≤b) (hsource:scales d 0*scales d 2≤b*X) :
    1≤Z^(max 0 (secondCellColumnExponent Z X d)-secondCellColumnExponent Z X d) ∧
    Z^(max 0 (secondCellColumnExponent Z X d)-secondCellColumnExponent Z X d)≤b := by
  let N:=secondCellColumnExponent Z X d
  constructor
  · exact Real.one_le_rpow hZ.le (sub_nonneg.mpr (le_max_right _ _))
  · by_cases hN:0≤N
    · rwa [max_eq_right hN,sub_self,Real.rpow_zero]
    · rw [max_eq_left (le_of_not_ge hN),zero_sub,Real.rpow_neg (lt_trans zero_lt_one hZ).le,second_cell_column_scale Z X d hZ hX,inv_div]
      exact (div_le_iff₀ hX).mpr hsource
