module

public import Erdos821.P3Clean.TwistedKernel
public import Erdos821.P3Clean.PermutationSplit
public import Erdos821.P3Clean.BigRefresh

/-! The signed big kernel at the character frequency, with literal density and ban changes. -/

@[expose] public noncomputable section

attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Clean

open Erdos821.Blueprint.Graph

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

section
variable (A : Model F P J m) (n : ℕ) (theta : ℝ) (forward : Bool) (a b : P.BigLabels (J + F.ell))

def tiltedBannedRaw  :=
  ∑ v : Fin A.patternCount, ∑ u : P.BigAux J,
    if (A.pattern v).matchesBig a b ∧ bigBan (A.pattern v) a b u then
      ( (A.pattern v).bigAuxMass u * tiltedFreshMass F n (A.pattern v) b : ℝ) *
        bigSignedCoefficient A (A.pattern v) forward a b u *
        phase (theta * (A.pattern v).DBig a u) else 0

def tiltedBannedKernel  :=
  bigSymmetryFactor P (J + F.ell) *
    ∑ p : P.BigPermutations (J + F.ell), ∑ q : P.BigPermutations (J + F.ell),
      tiltedBannedRaw A n theta forward (P.actBig p a) (P.actBig q b)

end

theorem phase_add (s t) : phase (s + t) = phase s * phase t := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem bigStep_real (A : Model F P J m) (ν : Pattern P J F.ell m) (forward)
    (d : SmallLabels P J) (a : P.BigLabels (J + F.ell)) (u : P.BigAux J) :
    bigStep A ν forward d a u =
      ((if forward then A.k else -A.k) * prefixPrimeProduct J d : ℤ) *
        (ν.DBig a u : ℝ) := by
  unfold bigStep
  push_cast
  ring
