module

public import Erdos821.P4Probe.RawLabels
public import Erdos821.P4Probe.FiniteSchur

@[expose] public section

attribute [local instance] Classical.propDecidable

namespace Erdos821.P4Probe

open Blueprint.Graph

noncomputable section

section
variable (P : PrimeGroups) (J ell : ℕ)

def rawTransition
    (a b)  :=
  if (splitBigLabels P J ell a).1 = (splitBigLabels P J ell b).1
    then P.idealMass ((splitBigLabels P J ell b).2) else 0

lemma rawTransition_column (hV : ∀ g, 0 < P.V g)
    (b) :
    ∑ a, P.idealMass a * rawTransition P J ell a b = P.idealMass b := by
  trans ∑ z : P.BigLabels J × P.BigLabels ell,
    P.idealMass z.1 * P.idealMass z.2 *
      if z.1 = (splitBigLabels P J ell b).1 then P.idealMass ((splitBigLabels P J ell b).2) else 0
  · apply Fintype.sum_equiv (splitBigLabels P J ell)
    intro a
    rw [idealMass_split P J ell a]
    rfl
  · rw [Fintype.sum_prod_type]
    simp_rw [mul_ite, mul_zero]
    simp
    rw [← Finset.sum_mul, ← Finset.mul_sum, idealMass_sum P ell hV, mul_one]
    exact (idealMass_split P J ell b).symm

end

lemma imaginaryPower_norm (n) (ζ) : ‖imaginaryPower n ζ‖ = 1 := by
  unfold imaginaryPower
  rw [Complex.norm_exp]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, zero_add, mul_one, Real.exp_zero]

lemma phase_norm (t) : ‖phase t‖ = 1 := by
  simp [phase, Complex.norm_exp, Complex.mul_re]

variable (P : PrimeGroups) (J ell : ℕ)

def rawPrefixKernel (θ ζ)
    (a b)  :=
  rawTransition P J ell a b *
    imaginaryPower (prefixProduct ((splitBigLabels P J ell a).1)) ζ *
    phase (θ * prefixProduct ((splitBigLabels P J ell a).1))

lemma rawPrefixKernel_norm (hV : ∀ g, 0 < P.V g)
    (θ ζ) (a b) :
    ‖rawPrefixKernel P J ell θ ζ a b‖ = rawTransition P J ell a b := by
  simp only [rawPrefixKernel, norm_mul, imaginaryPower_norm, phase_norm, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ rawTransition P J ell a b by
        unfold rawTransition
        split_ifs
        · exact (idealMass_pos P ell hV _).le
        · exact le_rfl)]
