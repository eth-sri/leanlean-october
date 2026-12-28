module

public import Erdos821.P3Clean.PatternAmplitude
public import Erdos821.P3Clean.ProbabilitySchur

/-! Absolute control of signed ideal choices with a bounded local factor. -/

@[expose] public noncomputable section

attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Clean

open Erdos821.Blueprint.Graph

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

def idealMultiplierRaw (A : Model F P J m) (theta)
    (w : Fin A.patternCount → P.BigLabels (J + F.ell) → P.BigLabels (J + F.ell) → P.BigAux J → ℂ)
    (a b)  :=
  ∑ v : Fin A.patternCount, ∑ u : P.BigAux J,
    if (A.pattern v).matchesBig a b then
      ((A.pattern v).bigAuxMass u * (A.pattern v).freshMass b : ℝ) *
        (A.pattern v).coefficient a b u * imaginaryPower ((A.pattern v).DBig a u) A.zeta *
        phase (theta * (A.pattern v).DBig a u) * w v a b u else 0

theorem phase_norm (theta) : ‖phase theta‖ = 1 := by
  simp only [phase, Complex.norm_exp, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    show Complex.im 2 = 0 from rfl, mul_zero, zero_mul, mul_one, add_zero, sub_zero, Real.exp_zero]

variable (ν : Pattern P J F.ell m)

theorem freshMass_nonneg (b) :
    0 ≤ ν.freshMass b := by
  apply Finset.prod_nonneg
  intro g _
  apply Finset.prod_nonneg
  intro i _
  split_ifs
  · exact zero_le_one
  · exact (mu_pos g.val _).le

theorem bigAuxMass_nonneg (u) :
    0 ≤ ν.bigAuxMass u := by
  apply Finset.prod_nonneg
  intro g _
  apply Finset.prod_nonneg
  intro i _
  exact (mu_pos g.val _).le
