module

public import OAI.NumberTheory.DirichletL.Descent.FirstLabelCellStepData

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseMomentFirstLabelCell

open InverseMoment SecondPassArithmetic InverseMomentFirstChildWindows InverseFirstPriorityParents InverseInitialArithmetic InverseSecondUniformCutoff

local notation "O" => ActualEisensteinCubic.O

variable {ι : Type*} [DecidableEq ι]

variable (p : ι→O) (hp : ∀i,p i≠0)

def parentWeight (l) (x : Source ι 0)  :=
  (‖commonSelector p (fun _=>1) l x.quotientSupport‖:ℂ)

include hp in
theorem secondCutoff_dominates (pool) (Q) (k) (l j)
    (negative) (Z M r ell V eta tau window) (hZ : 1<Z) (hbin : 2≤Z^eta) :
    ∀y∈InverseFirstGlobalCaps.labelParentCell p pool Q (fun _ _=>1) k l j,∀G E,
      correlatedSecondRadius p (secondParentDivisor p (parent p y)) G E
        (columnScale Z r k l negative*Real.exp window) (firstCellRadius Z M r ell V eta tau k j) (Z^tau)≤
      secondCutoff p Z M r ell V eta tau window k l j negative G E := by
  intro y hy G E
  apply correlated_le_uniform p Z (exponent Z (k 3)) eta _ G E _ _ _
    (by unfold firstCellRadius;positivity)
    (Real.rpow_nonneg (zero_lt_one.trans hZ).le _)
  simpa [secondParentDivisor,parent,InverseFirstGlobalCaps.sourceIdeal_norm,
    primeSubsetGenerator_norm_eq_productNorm] using (InverseFirstGlobalCaps.parentCell_ideal_bounds p hp pool Q (fun _ _=>1) k l
          Z eta hZ hbin y (Finset.mem_filter.mp hy).1).2.1.2
