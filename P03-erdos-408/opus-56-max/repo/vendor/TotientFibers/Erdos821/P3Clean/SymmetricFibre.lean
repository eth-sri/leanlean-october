module

public import Erdos821.P3Clean.TiltedIdealKernel
public import Erdos821.P3Clean.BigAverage

/-! Big endpoint averaging commutes with the finite cyclic Fourier reduction. -/

@[expose] public noncomputable section

namespace Erdos821.P3Clean

open Erdos821.Blueprint.Graph

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

variable (A : Model F P J m) (n B : ℕ) [Fintype (CutPendingState P B)] (theta : ℝ) (forward : Bool) (d : SmallLabels P J)

def symmetricCycleKernel
    (a b) (r)  :=
  bigSymmetryFactor P (J + F.ell) *
    ∑ p : P.BigPermutations (J + F.ell), ∑ q : P.BigPermutations (J + F.ell),
      regularCycleKernel A n B theta forward d (P.actBig p a) (P.actBig q b) r

theorem symmetricCycleKernel_fibre
    (psi : AddChar (PendingCycle P B) ℂ) (a b) :
    fourierFibre (symmetricCycleKernel A n B theta forward d) psi a b =
      bigSymmetryFactor P (J + F.ell) *
        ∑ p : P.BigPermutations (J + F.ell), ∑ q : P.BigPermutations (J + F.ell),
          fourierFibre (regularCycleKernel A n B theta forward d) psi (P.actBig p a) (P.actBig q b) := by
  unfold fourierFibre symmetricCycleKernel
  simp only [Finset.mul_sum, Finset.sum_mul]
  have h (r : PendingCycle P B) :
      ∑ p : P.BigPermutations (J + F.ell), ∑ q : P.BigPermutations (J + F.ell),
        bigSymmetryFactor P (J + F.ell) *
          regularCycleKernel A n B theta forward d (P.actBig p a) (P.actBig q b) r * psi r =
      ∑ p : P.BigPermutations (J + F.ell), ∑ q : P.BigPermutations (J + F.ell),
        bigSymmetryFactor P (J + F.ell) *
          (regularCycleKernel A n B theta forward d (P.actBig p a) (P.actBig q b) r * psi r) := by
    grind
  simp only [h]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_comm]
