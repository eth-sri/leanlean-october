module

public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.NumberTheory.Bertrand
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Algebra.Order.Floor.Semifield
public import ThreeSumApsp.Util.Asymptotics.LogU
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import ThreeSumApsp.Programs.LightModel
public import Mathlib.Data.Int.SuccPred
public import ThreeSumApsp.Sec2.Tiling
public import Mathlib.Data.List.OfFn
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Data.Bool.Count
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Data.List.TakeWhile
public import ThreeSumApsp.Lang.Lib.Copy
public import ThreeSumApsp.Lang.Lib.Sqrt
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import ThreeSumApsp.Util.Choose
public import Mathlib.Algebra.Order.Ring.Nat
public import ThreeSumApsp.Lang.RowMajor
public import ThreeSumApsp.Lang.ToMachine
public import Mathlib.Algebra.Order.Field.GeomSum
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.List.Range
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.List.Induction
public import Mathlib.Data.List.Iterate

@[expose] public section

/-!
# From the thin product to Exact Triangle: the statements

The deduction of Section 3 of the paper, for arbitrary parameters. The three statements are about a
time model `M : DetTimeModel`, as upstream's `Claim.Corollary_16`, `Claim.Theorem_17` and
`Claim.Theorem_19_explicit`, whose parameters they generalize.

* `LopClaim M ε γ q`: Lop-AE-SparseTri(n, D) with `w` query pairs is solved, for `D ≤ n^ε`, in time
  `O(n² (log D + 1)²/D^γ + w D^q (log D + 1))`. (Corollary 16 has `γ = 0.063`, `q = 0.437` and
  `ε = 1/18`.)
* `HostBound M MM D g Dc`: the bound of Theorem 17 for the parameters `D(n)` and `g(n)`, with every
  call of the solver charged at the dimension `Dc(n)` of the middle part. For `Dc = D` this is
  `Claim.Theorem_17` (`hostBound_iff_theorem_17`).
* `ExplicitFrom M δ e`: Exact Triangle in time `K κ n^{3-δ} (log n)^e` for weights up to `n^κ`, from
  some size `n₀` on. (`Claim.Theorem_19_explicit` has `n₀ = 16^18`.)
-/

namespace ImprovedExponents

open ThreeSumApsp Light

/-- Exact Triangle is solved by one algorithm that, from some size `n₀` on and for every `κ ≥ 1`,
takes time at most `K κ n^{3-δ} (log n)^e` on weights of absolute value at most `n^κ`. -/
def ExplicitFrom (M : DetTimeModel) (δ : ℝ) e :=
  ∃ (n₀ : ℕ) (K : ℝ) (T : ℕ → ℝ → ℝ), M.exactTriangle T ∧
    ∀ n (κ u : ℝ), n₀ ≤ n → 1 ≤ κ → u ≤ n ^ κ →
      T n u ≤ K * (κ * (↑n ^ (3 - δ) * Real.log n ^ e))

end ImprovedExponents
