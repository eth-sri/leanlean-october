/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation

@[expose] public section

namespace ThreeSumApsp.Spec

def xList (n D p c0 len rho : ℕ) (RAC : List ℕ) : List ℤ :=
  (List.range (n * D)).map fun i =>
    if i % D / p < len ∧ i % D % p = (RAC.getD (i / D * n + c0 + i % D / p) 0 + rho) % p then 1
    else 0

def yList (n D p c0 len : ℕ) (RBC : List ℕ) : List ℤ :=
  (List.range (D * n)).map fun i =>
    if i / n / p < len ∧ i / n % p = (p - RBC.getD (i % n * n + c0 + i / n / p) 0) % p then 1
    else 0

def scanHit (n : ℕ) (AB BC AC : List ℤ) (a b c0 len : ℕ) : Bool :=
  (List.range len).any fun c =>
    AB.getD (a * n + b) 0 + BC.getD (b * n + c0 + c) 0 + AC.getD (a * n + c0 + c) 0 = 0

end ThreeSumApsp.Spec
