module

public import Chazelle.Auto
public import Chazelle.Core.SignKernelRam

/-!
# The sign kernel (WP-A): `SignKernelSpec`

The kernel `SignK.signProg` (at most `230` steps, writing only band `bSign`):

1. `prelude`: constants;
2. `loadPt` three times: the homogeneous representation `symRep P sᵢ` of each symbolic point
   (`x = (x₀ + ε x₁) / (d₀ + ε d₁)` with eventually positive denominator, `y = y₀ + ε y₁`),
   read from the input `P` by `readX`/`readY`;
3. `polyStmt`: the coefficient lists `xPoly`, `yPoly`, `dPoly` (at most degree `4` in `ε`);
4. `selStmt`: the list of the requested test;
5. `lexStmt`: its lexicographic sign (lowest nonzero coefficient);
6. `finStmt`: the positivity bit for tests `0, 1, 2`, the zero bit for test `3`.

Correctness (`SignK.signTest_iff_lex`): by stability (`StableAt`, from `GoodShear` at
`epsOf P`) the truth value of a test in `Qof P` equals its value for all smaller `ε > 0`, which
for small `ε` is the lexicographic sign of the coefficient list.
-/

namespace Chazelle.Core.SignK

open Machine Programs

@[expose] public section

/-! ## Write sets of the stages -/

variable {c c' : Config} {r ob : ℕ} {s s' : SymPt}

/-- Registers written by `prelude`. -/
def Bpre (r : ℕ) : Bool := decide (10020 ≤ r ∧ r < 10024)
/-- Registers written by `loadPt _ ob`. -/
def Bload (ob r : ℕ) : Bool := decide (10040 ≤ r ∧ r < 10051) || decide (ob ≤ r ∧ r < ob + 6)
/-- Registers written by `polyStmt`. -/
def Bpoly (r : ℕ) : Bool := decide (10200 ≤ r ∧ r < 10302)
/-- Registers written by `selStmt`. -/
def Bsel (r : ℕ) : Bool := decide (10400 ≤ r ∧ r < 10405)
/-- Registers written by `lexStmt`. -/
def Blex (r : ℕ) : Bool := decide (10410 ≤ r ∧ r < 10412)

attribute [grind =] Bpre Bload Bpoly Bsel Blex

/-- **The sign kernel.** -/
def signProg : Stmt :=
  prelude ;; loadPt 10000 10100 ;; loadPt 10003 10110 ;; loadPt 10006 10120 ;;
    polyStmt ;; selStmt ;;
      lexStmt 10020 10410 10411 [10400, 10401, 10402, 10403, 10404] ;; finStmt

section
variable (h : c.SymPtIn r s)
include h

/-- A symbolic point is determined by its registers. -/
theorem symPtIn_unique
    (h' : c.SymPtIn r s') : s = s' := by
  cases s with
  | vtx i =>
    cases s' with
    | vtx i' => simp only [Config.SymPtIn] at h h'; grind
    | onEdge e' h'' => simp only [Config.SymPtIn] at h h'; omega
  | onEdge e hh =>
    cases s' with
    | vtx i' => simp only [Config.SymPtIn] at h h'; omega
    | onEdge e' h'' => simp only [Config.SymPtIn] at h h'; grind

/-- A symbolic point in registers survives when its three registers do. -/
theorem symPtIn_of_eq
    (he : agreesOn j c' c, r ≤ j → j < r + 3) : c'.SymPtIn r s := by
  cases s with
  | vtx i =>
    grind [Config.SymPtIn]
  | onEdge e hh =>
    grind [Config.SymPtIn]

end

/-- A representation in registers survives when its six registers do. -/
theorem repAt_of_eq {r : Rep} (h : RepAt c ob r)
    (he : ∀ j, ob ≤ j → j < ob + 6 → c'.rreg j = c.rreg j) : RepAt c' ob r :=
  ⟨(auto he ob).trans h.1, (auto he (ob + 1)).trans h.2.1,
    (auto he (ob + 2)).trans h.2.2.1,
    (auto he (ob + 3)).trans h.2.2.2.1,
    (auto he (ob + 4)).trans h.2.2.2.2.1,
    (auto he (ob + 5)).trans h.2.2.2.2.2⟩
