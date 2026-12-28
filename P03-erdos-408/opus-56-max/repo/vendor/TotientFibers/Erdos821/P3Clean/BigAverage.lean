module

public import Erdos821.P3Clean.PermutationSplit
public import Erdos821.P3Clean.RawNormAssembly

/-! Big symmetrization remains inside the exact conditioned family. -/

@[expose] public noncomputable section

attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Clean

open Erdos821.Blueprint.Graph

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

section
variable {M B : ℕ} (p : P.BigPermutations M)

def permuteBetween (a : BetweenState P M B) :
    BetweenState P M B := (P.actBig p a.1, a.2)

def permuteCoordinateBig (a : CoordinateState P M B) :
    CoordinateState P M B := (a.1, permuteBetween p a.2)

end

variable (A : Model F P J m) (n : ℕ) (theta : ℝ) (forward : Bool) {B : ℕ}

def bigAveragedRawKernel
    (a b : CoordinateState P (J + F.ell) B)  :=
  bigSymmetryFactor P (J + F.ell) *
    ∑ p : P.BigPermutations (J + F.ell), ∑ q : P.BigPermutations (J + F.ell),
      coordinateRawKernel A n theta forward (permuteCoordinateBig p a) (permuteCoordinateBig q b)

def bigAveragedConditionedKernel
    (d) (a b : BetweenState P (J + F.ell) B)  :=
  bigSymmetryFactor P (J + F.ell) *
    ∑ p : P.BigPermutations (J + F.ell), ∑ q : P.BigPermutations (J + F.ell),
      cutoffConditionedKernel A n theta forward d (permuteBetween p a) (permuteBetween q b)
