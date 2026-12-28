module

public import Erdos821.P4Probe.PatternProducts

@[expose] public section

attribute [local instance] Classical.propDecidable

namespace Erdos821.P4Probe

open Blueprint.Graph

noncomputable section

variable {P : PrimeGroups} {J ell m : ℕ}

section
variable (ν : Pattern P J ell m)

def sharedLabelMass (a : P.BigLabels (J + ell))  :=
  ∏ g, ∏ i, if ν.shared g.val i then P.mu g.val (a g i) else 1

lemma freshMass_eq_div_shared (hV : ∀ g, 0 < P.V g)
    {a b } (hab : ν.matchesBig a b) :
    ν.freshMass b = P.idealMass b / sharedLabelMass ν a := by
  apply (eq_div_iff (show 0 < sharedLabelMass ν a by
      apply Finset.prod_pos
      intro g _
      apply Finset.prod_pos
      intro i _
      split_ifs
      · exact graph_mu_pos P g.val (hV g.val) (a g i)
      · exact zero_lt_one).ne').mpr
  rw [show sharedLabelMass ν a = sharedLabelMass ν b by
      unfold sharedLabelMass
      apply Finset.prod_congr rfl
      intro g _
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : ν.shared g.val i
      · rw [ite_eq_left hi, ite_eq_left hi, hab g i hi]
      grind]
  simpa [mul_comm] using by
      unfold sharedLabelMass Pattern.freshMass PrimeGroups.idealMass
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro g _
      rw [← Finset.prod_mul_distrib]
      grind

end

lemma idealRaw_eq_targetMass {F } (A : Model F P J m)
    (hV : ∀ g, 0 < P.V g) (θ) (a b : P.BigLabels (J + F.ell)) :
    A.idealRaw θ a b = (P.idealMass b : ℂ) *
      ∑ v : Fin A.patternCount, ∑ u : P.BigAux J,
        if (A.pattern v).matchesBig a b then
          ((A.pattern v).bigAuxMass u / sharedLabelMass (A.pattern v) a : ℝ) *
            (A.pattern v).coefficient a b u * imaginaryPower ((A.pattern v).DBig a u) A.zeta *
            phase (θ * (A.pattern v).DBig a u)
        else 0 := by
  unfold Model.idealRaw
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  by_cases hab : (A.pattern v).matchesBig a b
  · rw [ite_eq_left hab, ite_eq_left hab, freshMass_eq_div_shared _ hV hab]
    simp only [Complex.ofReal_mul, Complex.ofReal_div]
    ring
  grind
