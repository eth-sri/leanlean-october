module

public import QPBT.Games.Defs
public import QPBT.Upstream
public import MIPStarRE.Quantum.FiniteMatrix.Basic
public import MIPStarRE.LDT.MakingMeasurementsProjective.Defs
public import MIPStarRE.LDT.Preliminaries.CauchySchwarz
public import MIPStarRE.Quantum.FiniteHilbert

/-!
# Finite-dimensional operator estimates for state-dependent distance

This module contains finite-dimensional operator and finite-sum identities used
by the paper-facing distance theorems. It introduces no new mathematical
assumptions or source-facing statements.

## References

- `references/qpbt-paper/06_nonlocal_games_and_mipstar.tex:295-395`
- `references/ldt-paper/preliminaries.tex:649-666`
-/

@[expose] public section

open scoped BigOperators Matrix MatrixOrder ComplexOrder

namespace MIPStarRE.QPBT.DistanceCalculus

open MIPStarRE.LDT MIPStarRE.Quantum
open MIPStarRE.LDT.MakingMeasurementsProjective

/-- Formalization-only auxiliary lemma for Fact 4.20: evaluation in a fixed
vector preserves operator order. -/
theorem quadratic_form_mono {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    {S T : Op ι} (hST : S ≤ T) (v : EuclideanSpace ℂ ι) :
    (inner ℂ v (applyOperatorToState S v)).re ≤
      (inner ℂ v (applyOperatorToState T v)).re := by
  have hpsd := Matrix.le_iff.mp hST
  have hnonneg := hpsd.dotProduct_mulVec_nonneg v
  have hdiff : 0 ≤ (inner ℂ v (applyOperatorToState (T - S) v)).re := by
    simp only [applyOperatorToState, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, EuclideanSpace.inner_eq_star_dotProduct]
    rw [dotProduct_comm]
    exact (Complex.nonneg_iff.mp hnonneg).1
  rw [show T = S + (T - S) by abel]
  simp only [applyOperatorToState, map_add, LinearMap.add_apply, inner_add_right,
    Complex.add_re]
  exact le_add_of_nonneg_right hdiff

/-- Formalization-only auxiliary lemma for the projective-sum estimate at paper
lines 364--380: distinct effects of a projective measurement are orthogonal. -/
theorem projective_effect_mul_effect_eq_zero {α ι : Type*}
    [Fintype α] [Fintype ι] [DecidableEq ι]
    (M : MIPStarRE.Quantum.Measurement α ι)
    (hM : MIPStarRE.QPBT.Measurement.IsProjective M)
    {a b : α} (hab : a ≠ b) :
    M.effect a * M.effect b = 0 := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl hι =>
      exact Subsingleton.elim _ _
  | inr hι =>
      letI := hι
      let H : FiniteHilbertSpace :=
        { carrier := ι
          instFintype := inferInstance
          instDecidableEq := inferInstance
          instNonempty := inferInstance }
      let P : ProjMeas α ι :=
        { toMeasurement := MatrixMeasurement.toMeasurement (H := H) M
          proj := fun a => (hM a).isIdempotentElem.eq }
      exact P.outcome_orthogonal a b hab

/-- Formalization-only definition for the agreement facts (Facts 4.13 and 4.14):
the real quadratic form of an operator evaluated in a state vector. -/
noncomputable def stateQForm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : EuclideanSpace ℂ ι) (M : Op ι) : ℝ :=
  (inner ℂ ψ (applyOperatorToState M ψ)).re

/-- Tensor placement is additive over finite sums in the left factor. This is
the formalization-only identity `lem:distance-tensor-sum-left`, used to expand
the relabeled overlaps in `lem:ld-sandwich`; detailed source proof
`references/neexp-paper/05_quantum_preliminaries.tex:952-999`. -/
theorem heteroKron_finset_sum_left {β ιA ιB : Type*} (s : Finset β)
    (A : β → Op ιA) (C : Op ιB) :
    heteroKron (∑ b ∈ s, A b) C = ∑ b ∈ s, heteroKron (A b) C := by
  ext; simp [heteroKron, Matrix.kronecker, Matrix.sum_apply, Finset.sum_mul]

/-- Tensor placement is additive over finite sums in the right factor. This is
the formalization-only identity `lem:distance-tensor-sum-right`, used to expand
the relabeled overlaps in `lem:ld-sandwich`; detailed source proof
`references/neexp-paper/05_quantum_preliminaries.tex:952-999`. -/
theorem heteroKron_finset_sum_right {β ιA ιB : Type*} (s : Finset β)
    (A : Op ιA) (C : β → Op ιB) :
    heteroKron A (∑ b ∈ s, C b) = ∑ b ∈ s, heteroKron A (C b) := by
  ext; simp [heteroKron, Matrix.kronecker, Matrix.sum_apply, Finset.mul_sum]

/-- The state quadratic form is additive over finite sums of operators. This is
the formalization-only identity `lem:distance-qform-finset-sum`, used to expand
the relabeled overlaps in `lem:ld-sandwich`; detailed source proof
`references/neexp-paper/05_quantum_preliminaries.tex:952-999`. -/
theorem stateQForm_finset_sum {β ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : EuclideanSpace ℂ ι) (s : Finset β) (M : β → Op ι) :
    stateQForm ψ (∑ b ∈ s, M b) = ∑ b ∈ s, stateQForm ψ (M b) := by
  simp [stateQForm, applyOperatorToState]

/-- The quadratic form of the identity is the squared vector norm. -/
theorem stateQForm_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : EuclideanSpace ℂ ι) :
    stateQForm ψ (1 : Op ι) = ‖ψ‖ ^ 2 := by
  have hone : applyOperatorToState (1 : Op ι) ψ = ψ := by
    simp [applyOperatorToState]
  rw [stateQForm, hone]
  exact (inner_self_eq_norm_sq (𝕜 := ℂ) ψ)

/-- Formalization-only auxiliary lemma for the agreement facts (Facts 4.13 and
4.14): every positive measurement effect is Hermitian. -/
theorem measurement_effect_hermitian {α ι : Type*} [Fintype α]
    [Fintype ι] [DecidableEq ι]
    (M : MIPStarRE.Quantum.Measurement α ι) (a : α) :
    (M.effect a)ᴴ = M.effect a :=
  (Matrix.nonneg_iff_posSemidef.mp (M.pos a)).isHermitian.eq

/-- View the coordinate function of an LDT pure state as a Euclidean vector.

This construction sends a pure state to its Euclidean coordinate vector, and
`pureStateOfUnitVector` above reads a unit Euclidean vector as a pure state.
The theorem `pureState_stateQForm_eq_ev` below identifies the
quadratic form of that vector with evaluation in the associated density state.
Both constructions and that identity are stated here for an arbitrary finite
index type, and are used both by the distance calculus and by the low-degree
consistency transport; the two formulations of consistency they relate are
`references/qpbt-paper/06_nonlocal_games_and_mipstar.tex:295-395` and
`references/ldt-paper/preliminaries.tex:649-666`. -/
noncomputable def pureStateEuclideanVector {ι : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (ψ : PureState ι) : EuclideanSpace ℂ ι :=
  (EuclideanSpace.equiv ι ℂ).symm ψ.vector

/-- Evaluation in a pure LDT density state is the quadratic form of its
Euclidean vector.  This identity relates the density formulation of consistency
to the vector formulation; see
`references/qpbt-paper/06_nonlocal_games_and_mipstar.tex:295-395`. -/
theorem pureState_stateQForm_eq_ev {ι : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (ψ : PureState ι) (T : Op ι) :
    stateQForm (pureStateEuclideanVector ψ) T = ev (ψ : QuantumState ι) T := by
  rw [PureState.ev_eq_re_inner]
  unfold stateQForm applyOperatorToState
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rfl

end MIPStarRE.QPBT.DistanceCalculus
