module

public import Erdos821.P3Clean.LiteralClean

/-! Signed clean coefficients after the exact small normalization. -/

@[expose] public noncomputable section

attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Clean

open Erdos821.Blueprint.Graph Erdos821.S2Core

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

theorem restrictBig_join {M : ℕ} (a : SmallLabels P M) (b) :
    P.restrictBig (joinLabels a b) = b := by funext g; exact joinLabels_big a b g

section
variable (A : Model F P J m)

theorem rawEdgeWeight_empty_join (n) (ν)
    (a c) (b d)
    (v) (u : P.BigAux J) (s t : PendingState P) :
    rawEdgeWeight A n 1 ν (joinLabels v u)
      (s.1, joinLabels a b, s.2) (t.1, joinLabels c d, t.2)
      (emptyTransfer (s.1, joinLabels a b, s.2)) =
      smallAuxMass v * ν.bigAuxMass u * tiltedFreshMass F n ν d *
        smallTargetFactor (P := P) F * smallDamping F J s.1 * smallDamping F J t.1 := by
  simp only [rawEdgeWeight, emptyTransfer, auxMass_join, freshBigFactor_empty,
    Finset.card_empty, Nat.cast_zero, neg_zero, zpow_zero, Finset.prod_const_one,
    one_pow, mul_one]

def smallSignedCoefficient (forward : Bool) (d : SmallLabels P J)  :=
  if forward then imaginaryPower (prefixPrimeProduct J d) A.zeta
  else star (imaginaryPower (prefixPrimeProduct J d) A.zeta)

def bigSignedCoefficient (ν : Pattern P J F.ell m) (forward : Bool)
    (a b) (u)  :=
  if forward then ν.coefficient a b u * imaginaryPower (ν.DBig a u) A.zeta
  else star (ν.coefficient b a u * imaginaryPower (ν.DBig a u) A.zeta)

end

theorem imaginaryPower_norm (n) (zeta) : ‖imaginaryPower n zeta‖ = 1 := by
  simp only [imaginaryPower, Complex.norm_exp, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
    zero_mul, mul_one, add_zero, sub_zero, Real.exp_zero]
