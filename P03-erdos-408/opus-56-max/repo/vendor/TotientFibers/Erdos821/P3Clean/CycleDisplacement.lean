module

public import Erdos821.P3Clean.ConditionedKernel

/-! The big dilation exponent gives a natural power of one fixed cyclic translation. -/

@[expose] public noncomputable section

namespace Erdos821.P3Clean

open Erdos821.Blueprint.Graph

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

abbrev PendingCycle (P) (B) :=
  TranslationCycle (pendingTranslationEquiv (P := P) B 1)

variable (A : Model F P J m) (B : ℕ)

def dilationCycleStep (forward : Bool)
    (d : SmallLabels P J) : PendingCycle P B :=
  ((if forward then A.k else -A.k) * prefixPrimeProduct J d) •
    cycleStep (pendingTranslationEquiv (P := P) B 1)

variable (ν : Pattern P J F.ell m) (forward : Bool) (d : SmallLabels P J) (a : P.BigLabels (J + F.ell)) (u : P.BigAux J)

def cycleDisplacement  :=
  ν.DBig a u • dilationCycleStep A B forward d

theorem cycleDisplacement_act :
    cycleAct (pendingTranslationEquiv (P := P) B 1)
      (cycleDisplacement A B ν forward d a u) = pendingTranslationEquiv B (bigStep A ν forward d a u) := by
  unfold cycleDisplacement dilationCycleStep
  rw [← natCast_zsmul, ← mul_zsmul, cycleAct_step_zsmul, show ν.DBig a u * ((if forward then A.k else -A.k) * prefixPrimeProduct J d) = bigStep A ν forward d a u by
      unfold bigStep
      ring]
  exact (pendingTranslationEquiv_zpow B (bigStep A ν forward d a u)).symm
