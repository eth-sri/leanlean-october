module

public import QPBT.Algebra.FieldBasis
public import QPBT.Games.Defs

@[expose] public section

open scoped BigOperators Matrix MatrixOrder ComplexOrder

namespace MIPStarRE.QPBT

open MIPStarRE.LDT MIPStarRE.Quantum

noncomputable section

def IsBinaryObservable {ι : Type} [Fintype ι] [DecidableEq ι] (O : Op ι) : Prop :=
  O.IsHermitian ∧ O * O = 1

namespace IsBinaryObservable

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X Y : Op ι}

theorem conjTranspose_eq (hX : IsBinaryObservable X) : Xᴴ = X := hX.1
theorem mul_self_eq_one (hX : IsBinaryObservable X) : X * X = 1 := hX.2
theorem isometry (hX : IsBinaryObservable X) : Xᴴ * X = 1 := by rw [hX.1, hX.2]
theorem one : IsBinaryObservable (1 : Op ι) := ⟨Matrix.isHermitian_one, one_mul 1⟩
theorem mul (hX : IsBinaryObservable X) (hY : IsBinaryObservable Y) (hcomm : X * Y = Y * X) :
    IsBinaryObservable (X * Y) :=
  ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, hX.1, hY.1, ← hcomm],
   by calc X * Y * (X * Y) = X * (Y * X) * Y := by noncomm_ring
        _ = X * (X * Y) * Y := by rw [hcomm]
        _ = X * X * (Y * Y) := by noncomm_ring
        _ = 1 := by rw [hX.2, hY.2, one_mul]⟩

end IsBinaryObservable

theorem isBinaryObservable_heteroKron_one {ι ι' : Type} [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] {O : Op ι} (hO : IsBinaryObservable O) :
    IsBinaryObservable (heteroKron O (1 : Op ι')) :=
  ⟨by unfold heteroKron; simp only [Matrix.kronecker]; rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, hO.1, Matrix.conjTranspose_one],
   by unfold heteroKron; simp only [Matrix.kronecker]; rw [← Matrix.mul_kronecker_mul, hO.2, Matrix.one_mul, Matrix.one_kronecker_one]⟩

theorem isBinaryObservable_one_heteroKron {ι ι' : Type} [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] {O : Op ι'} (hO : IsBinaryObservable O) :
    IsBinaryObservable (heteroKron (1 : Op ι) O) :=
  ⟨by unfold heteroKron; simp only [Matrix.kronecker]; rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, hO.1, Matrix.conjTranspose_one],
   by unfold heteroKron; simp only [Matrix.kronecker]; rw [← Matrix.mul_kronecker_mul, hO.2, Matrix.one_mul, Matrix.one_kronecker_one]⟩

end

end MIPStarRE.QPBT
