/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import ThreeSumApsp.Lang.PolyBounded
public import ThreeSumApsp.Programs.LightModel
public import ThreeSumApsp.Programs.Sec3.Theorem21a.ChanHe.Time
public import ThreeSumApsp.Sec3.Theorem21a.ChanHe.Sizes

/-!
# The arithmetic of the reduction from 3SUM to Convolution-3SUM

Theorem 21(a), after [CH20, Theorem 5.1]. Two statements about the time and
the need of the host (`coreTime`, `coreNeed`), which are explicit expressions in the number n of
integers and the bound on their absolute values.

* The need is polynomially bounded if the need of the solver of Convolution-3SUM is
  (`polyNeed_coreNeed`).
* For inputs of absolute value at most n^κ, the host's own work is n^{3/2} times a polylogarithm, it
  calls the solver polylogarithmically often, and all calls are at the same length, which is n times
  a polylogarithm, and with the same bound on the numbers, which is polynomial in n. This gives the
  transfer of running times (`claim_CH20_Theorem_5_1_of_host`).

Both are proved by following the expressions, in the calculus `Scale.SoftO` of orders of growth:
`SoftOSqrtPow F i` says that F(n) is at most a polylogarithm times (⌊√n⌋ + 1)^i, and `PolyBounded F`
that F(n, U) is at most a polynomial in (n + 1)(U + 1).
-/

@[expose] public section

namespace Light.Sec3.ChanHe

open ThreeSumApsp ThreeSumApsp.ChanHe Finset

/-! ## The host on inputs of absolute value at most `n^k` -/

/-- The bound `V = n^k` with which the host works. -/
abbrev boundAt (k n : ℕ) : ℕ := n ^ k

def len3 k n := 8 * mPar n (n ^ k) ^ 2

/-- The host's own work. -/
def ownAt k n :=
  let V := boundAt k n
  let m := mPar n V
  tSetup n V + fourTime n (callsB n * nodeOwn n V m #(Nat.primesLE m) + 500*n + 300)

def callsAt n := colors n ^ 4 * callsB n

def magAt k n := 60 * boundAt k n + 40

theorem coreTime_eq k n T :
    coreTime T n (boundAt k n) = ownAt k n + callsAt n * T (len3 k n) (magAt k n) := by
  simp [coreTime,ownAt,askTime,fourTime,walkTime,tNodes_eq,callsAt,len3,magAt]
  ring

namespace ClaimF

/-! ## The time functions at the bound `V = n^k`

In `SoftOSqrtPow F i` the index 0 stands for a polylogarithm, 1 for `Õ(√n)`, 2 for `Õ(n)` and 3 for
`Õ(n^{3/2})`.  The bound `m` on the primes has the index 1 (`softO_mPar`). -/

section own

variable (k : ℕ)

/-- The number of candidate primes, which is at most the bound `m` on the primes. -/
abbrev numPrimes n := #(Nat.primesLE (mPar n (boundAt k n)))

/-- The number of candidate primes is `Õ(√n)`. -/
theorem softO_numPrimes : SoftOSqrtPow (numPrimes k) 1 :=
  (softO_mPar k).of_le fun _ _ => Nat.card_primesLE_le _

/-- One remainder takes a step for each binary digit. -/
theorem softO_tEmod : SoftOSqrtPow (fun n => tEmod (boundAt k n)) 0 := by
  unfold tEmod
  growth_sqrt []

/-- The remainders of `n` numbers. -/
theorem softO_tResid : SoftOSqrtPow (fun n => tResid n (boundAt k n)) 2 := by
  unfold tResid
  growth_sqrt [softO_tEmod k]

/-- One pass over `n` remainders. -/
theorem softO_tTally : SoftOSqrtPow (fun n => tTally n) 2 := by
  unfold tTally
  growth_sqrt []

/-- The colliding pairs of a set of `n` numbers modulo one prime. -/
theorem softO_tColl : SoftOSqrtPow (fun n => tColl n (boundAt k n)) 2 := by
  unfold tColl
  growth_sqrt [softO_tResid k, softO_tTally]

/-- The heavy elements of a set of `n` numbers. -/
theorem softO_tHeavy : SoftOSqrtPow (fun n => tHeavy n (boundAt k n)) 2 := by
  unfold tHeavy
  growth_sqrt [softO_tResid k, softO_tTally]

/-- One search goes through the `Õ(√n)` candidate primes, at `Õ(n)` steps each. -/
theorem softO_tSearch : SoftOSqrtPow (fun n => tSearch (numPrimes k n) n n n (boundAt k n)) 3 := by
  unfold tSearch
  growth_sqrt [softO_numPrimes k, softO_tColl k]

/-- The modulus of a node: two searches. -/
theorem softO_tModulus :
    SoftOSqrtPow (fun n => tModulus (numPrimes k n) n n n (boundAt k n)) 3 := by
  unfold tModulus
  growth_sqrt [softO_tSearch k, softO_tColl k]

/-- The array of a node has `O(m²) = Õ(n)` cells. -/
theorem softO_tNodeArray :
    SoftOSqrtPow (fun n => tNodeArray (mPar n (boundAt k n)) n n n (boundAt k n)) 2 := by
  unfold tNodeArray
  growth_sqrt [softO_mPar k, softO_tResid k, softO_tTally]

/-- One call of the recursive procedure, without the call of the solver. -/
theorem softO_nodeOwn :
    SoftOSqrtPow (fun n => nodeOwn n (boundAt k n) (mPar n (boundAt k n)) (numPrimes k n)) 3 := by
  unfold nodeOwn
  growth_sqrt [softO_tModulus k, softO_tNodeArray k, softO_tHeavy k]

/-- The recursive procedure is called polylogarithmically often for one three-set input. -/
theorem softO_callsB : SoftOSqrtPow (fun n => callsB n) 0 := by
  unfold callsB
  growth_sqrt [Scale.SoftO.of_forall_le three_pow_fuel_le]

theorem softO_colors : SoftOSqrtPow colors 0 := by
  unfold colors mPar wPar Lam
  growth_sqrt []

theorem softO_tSetup : SoftOSqrtPow (fun n => tSetup n (boundAt k n)) 2 := by
  unfold tSetup tParams tLog2 tPrimes fillTime
  have h : SoftOSqrtPow (wPar 1) 0 := by unfold wPar Lam; growth_sqrt []
  growth_sqrt [softO_wPar k, softO_mPar k, h]

theorem softO_ownAt : SoftOSqrtPow (ownAt k) 3 := by
  unfold ownAt fourTime walkTime
  growth_sqrt [softO_tSetup k, softO_nodeOwn k, softO_callsB, softO_colors]

theorem softO_callsAt : SoftOSqrtPow callsAt 0 := by
  unfold callsAt
  growth_sqrt [softO_callsB, softO_colors]

end own

end ClaimF

/-- **The need of the host is polynomially bounded** if the need of the solver is.  The number of
binary digits and the number of levels of the recursion are at most linear. -/
theorem polyNeed_coreNeed r (hr : PolyNeed r) : PolyNeed (coreNeed r) := by
  have hfuel : ∀ n, fuel n ≤ 3 * (n + 2) := fun n => by
    have h1 : height n ≤ Nat.log 2 n + 2 := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
    have h2 : Nat.log 2 n ≤ n := Nat.log_le_self _ _
    unfold fuel
    omega
  have hm : PolyBounded fun n U => mPar n U := by
    unfold mPar wPar Lam
    growth_poly []
  have ha : PolyBounded fun n _ => colors n := by
    unfold colors mPar wPar Lam
    growth_poly []
  unfold coreNeed nodesNeed modulusNeed wordNeed
  poly_need [hr.word, hr.cells, hr.depth, hm, ha, Scale.SoftO.of_forall_le hfuel]

end Light.Sec3.ChanHe
