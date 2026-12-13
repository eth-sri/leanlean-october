module

public import QPBT.Combining.Witnesses
public import QPBT.Combining.Points.Placement

@[expose] public section

open scoped BigOperators Matrix MatrixOrder ComplexOrder

namespace MIPStarRE.QPBT

open MIPStarRE.LDT hiding Measurement
open MIPStarRE.Quantum

noncomputable section

theorem ProjectiveSetting.place_mul_place_nonneg {P : AdmissibleParams} {ε : ℝ}
    (S : ProjectiveSetting P ε) (p₁ p₂ : Placement) (hopp : p₁.IsOpposite p₂)
    {X : Op (S.ExpandedLocalSpace p₁.side)} {Y : Op (S.ExpandedLocalSpace p₂.side)}
    (hX : 0 ≤ X) (hY : 0 ≤ Y) : 0 ≤ S.place p₁ X * S.place p₂ Y :=
  Commute.mul_nonneg (S.place_nonneg p₁ hX) (S.place_nonneg p₂ hY) (S.place_comm p₁ p₂ hopp X Y)

theorem consistencyDefect_integrand_nonneg {P : AdmissibleParams} {ε : ℝ}
    {α : Type*} [Fintype α] [DecidableEq α] (S : ProjectiveSetting P ε)
    (p₁ p₂ : Placement) (hopp : p₁.IsOpposite p₂)
    (M₁ : MIPStarRE.Quantum.Measurement α (S.ExpandedLocalSpace p₁.side))
    (M₂ : MIPStarRE.Quantum.Measurement α (S.ExpandedLocalSpace p₂.side)) :
    0 ≤ ∑ a : α, ∑ b : α,
      if a = b then 0
      else (inner ℂ S.psiHat ((EuclideanSpace.equiv (SixReg P S.toStrategy.ιA S.toStrategy.ιB) ℂ).symm
        ((S.place p₁ (M₁.effect a) * S.place p₂ (M₂.effect b)).mulVec S.psiHat))).re :=
  Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => by
    split_ifs
    · exact le_rfl
    · exact DistanceCalculus.stateQForm_nonneg S.psiHat (S.place_mul_place_nonneg p₁ p₂ hopp (M₁.pos a) (M₂.pos b))

end

end MIPStarRE.QPBT
