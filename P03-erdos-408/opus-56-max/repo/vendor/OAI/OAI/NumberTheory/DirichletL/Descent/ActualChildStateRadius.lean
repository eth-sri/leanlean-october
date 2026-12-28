module

public import OAI.NumberTheory.DirichletL.Descent.ActualChildStateSupport

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseMoment

open InverseSecondSourceBlocks

variable (Z M ell A t V j eta : ℝ) (d : BlockIndex)

def actualCellRowExponent  :=
  childM M ell A t (secondCellExponent Z d 0) (secondCellExponent Z d 1) V j eta

def actualCellRowRadius  :=
  Z^ actualCellRowExponent Z M ell A t V j eta d
