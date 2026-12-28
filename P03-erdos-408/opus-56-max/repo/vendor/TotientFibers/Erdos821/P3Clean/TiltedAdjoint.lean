module

public import Erdos821.P3Clean.TiltedComparison
public import Erdos821.P3Clean.Adjoint
public import Erdos821.P3Clean.MassPositivity

/-! The backward signed big kernel is the weighted adjoint at opposite frequency. -/

public section

attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Clean

open Erdos821.Blueprint.Graph

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

theorem phase_star (theta) : star (phase theta) = phase (-theta) := by
  simp only [phase, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    Complex.conj_I, Complex.ofReal_neg, map_ofNat]
  congr 1
  ring

variable (F : FixedData) (n : ℕ)

theorem tiltedIdealMass_pos
    (hb : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 < baselinePrime F n p.val)
    {M : ℕ} (a : P.BigLabels M) : 0 < tiltedIdealMass F n a := Finset.prod_pos (fun g _ => Finset.prod_pos (fun i _ =>
    tiltedMu_pos F P n g.val (a g i) (hb g _)))

theorem tiltedFreshMass_reversal (ν : Pattern P J F.ell m)
    (a b : P.BigLabels (J + F.ell)) (h : ν.matchesBig a b) :
    tiltedIdealMass F n a * tiltedFreshMass F n ν b =
      tiltedIdealMass F n b * tiltedFreshMass F n ν a :=
  bigFreshMass_reversal ν (fun g q => tiltedMu F P n g.val q) a b h
