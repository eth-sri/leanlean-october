/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module
public import ThreeSumApsp.Programs.Sec3.Theorem21a.ChanHe.Walk
public import ThreeSumApsp.Lang.Lib.Copy
@[expose] public section

namespace Light.Sec3.ChanHe

open ThreeSumApsp ThreeSumApsp.ChanHe Finset

/-- An upper bound on the number of calls of the recursive procedure for one three-set input. -/
def callsB n := 2 * 3 ^ fuel n

/-- The cost of one call of the recursive procedure without the call of the solver. -/
def nodeOwn n V m np := tModulus np n n n V + tNodeArray m n n n V + 3 * tHeavy n V + 360

/-- The time of the recursive procedure, split into its own work and the calls of the solver. -/
theorem tNodes_eq T n V m np calls :
    tNodes T n V m np calls = calls * (nodeOwn n V m np + T (8 * m ^ 2) (60 * V + 40)) := by
  unfold tNodes tNode nodeOwn
  ring

/-- The time of params: four logarithms and a square root. -/
def tParams n V :=
  tLog2 (2 * V) + (18 * Nat.sqrt n + 12) + tLog2 (wPar n V + 1) + tLog2 n +
    (tLog2 (Nat.log 2 n + 2) + 30) + 160

/-- The time for the parameters, sieve and count table. -/
def tSetup n V := tParams 1 n + tParams n V + tPrimes (mPar n V) +
  fillTime (mPar n V * mPar n V) + 300

def askTime T n V :=
  tNodes T n V (mPar n V) #(Nat.primesLE (mPar n V)) (callsB n) + 500*n + 300

def fourTime n t := walkTime n (walkTime n (walkTime n (walkTime n t)))

def coreTime T n V := tSetup n V + fourTime n (askTime T n V)

/-- In addition to the recursion workspace, reserve a context, a prime list, a count
table, three sets and a sparse dictionary. -/
def coreNeed (r : ℕ → ℕ → Need) (n V : ℕ) : Need :=
  let m := mPar n V
  let z := nodesNeed r n V m (fuel n)
  ⟨z.word + 8 * (m+1)^2 + 8 * colors n ^ 2 + n * colors n + colors n + 8*V + 16*n + 100,
    z.cells + m*m + 2*m + 3*n + 2*V + 10, z.depth + 6⟩

/-- params(n, V, out) writes `Lam V`, `mPar n V` and `fuel n` to the three cells from `out`. -/
def ParamsSpec (lim : Limits) (P : Program) (p : ℕ) : Prop :=
  ∀ d n V out μ, out + 3 ≤ lim.space → (lim.space : ℤ) ≤ lim.word →
    ((8 * (mPar n V + 1) ^ 2 + 8 * V + 4 * n + 64 : ℕ) : ℤ) ≤ lim.word → d + 1 ≤ lim.depth →
    Meets lim P p d [n, V, out] μ (tParams n V) fun _ μ' =>
      Seg μ' out [(Lam V : ℤ), mPar n V, fuel n] ∧ SameOutside μ μ' out 3

end Light.Sec3.ChanHe
