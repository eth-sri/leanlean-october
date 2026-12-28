module

public import Chazelle.Core.SweepEvStopTasks3

/-!
# The sweep (WP-D), stage 2, the finish of a stop origin: contract of the stretch labels

`StrLabTask`: from a stretch attachment `(slfSE, slfSH)` of the walk of `C` of a stop chord without a
parent (offset in `(0, Lst)`), the regions `frA`, `frB` of `N₂` faced just after / just before the
counterpart position in the walk of `C₂` (the hypotheses of the second part of `LabTask`).
-/

namespace Chazelle.Core.SweepEv

open Set Machine Programs SweepIo SweepRam Sweep

@[expose] public section

def slfSE : ℕ := sw 4116
def slfSH : ℕ := sw 4117

/-- The registers the stretch labels may write. -/
def StrR (r : ℕ) : Prop :=
  FRR r ∨ (sw 4096 ≤ r ∧ r < sw 4100) ∨ (sw 4110 ≤ r ∧ r < sw 4200)

/-- The judgement of `StrLabTask`. -/
def StrLabOn (sl : Stmt) (κ : ℕ → ℕ) : Prop :=
  ∀ (sh : Stmt) (Bs : Finset ℕ) (F : ℕ → ℕ) (X : MemCtx)
    (Ok : Polygon → Model → Prop) (P : Polygon) (W : ℕ) (c₀ c : Config) (J : Merge.Junction)
    (N₁ N₂ : NF), EvEnv sh Bs F X Ok P W c₀ J N₁ N₂ → IInv W c₀ c →
      c.nreg slfSE < J.whole.model.W.n →
      J.whole.model.ProperPos P.sheared P.n ⟨c.nreg slfSE, c.nreg slfSH⟩ →
      |(J.whole.model.pos P.sheared ⟨c.nreg slfSE, c.nreg slfSH⟩).2| < J.whole.radius →
      (∃ e, e ∈ J.F₂plus (N₂.F J.right.model P.sheared) ∧
        (∀ c ∈ N₂.F J.right.model P.sheared, ¬ e ⊆ c) ∧
        J.whole.model.W.SideAttach e (c.nreg slfSE)
          (J.whole.model.param P.sheared ⟨c.nreg slfSE, c.nreg slfSH⟩)) →
      0 < J.oW (c.nreg slfSE + J.whole.model.param P.sheared ⟨c.nreg slfSE, c.nreg slfSH⟩) →
      J.oW (c.nreg slfSE + J.whole.model.param P.sheared ⟨c.nreg slfSE, c.nreg slfSH⟩) < Lst J →
      c.nreg ALLOC + κ (c₀.nreg (sw 6)) * (c₀.nreg TLR + 1) ≤ W →
      IRS P W c₀ sl c (κ (c₀.nreg (sw 6)) * (c₀.nreg TLR + 1)) fun c' =>
        c'.nreg frA < N₂.nRegions ∧ c'.nreg frB < N₂.nRegions ∧
        (∃ d, d < Lst J ∧
          (J.whole.model.param P.sheared ⟨c.nreg slfSE, c.nreg slfSH⟩ = 0 → d ≠ 0) ∧
          c.nreg slfSE = (gW J + d) % J.whole.model.W.n ∧
          AfterFaces J.right.model (cpA J d)
            (J.whole.model.param P.sheared ⟨c.nreg slfSE, c.nreg slfSH⟩)
            (regOf J.right.model P.sheared N₂ (c'.nreg frA)) ∧
          (0 < J.whole.model.param P.sheared ⟨c.nreg slfSE, c.nreg slfSH⟩ →
            BeforeFaces J.right.model (cpA J d)
              (J.whole.model.param P.sheared ⟨c.nreg slfSE, c.nreg slfSH⟩)
              (regOf J.right.model P.sheared N₂ (c'.nreg frB))) ∧
          (J.whole.model.param P.sheared ⟨c.nreg slfSE, c.nreg slfSH⟩ = 0 →
            BeforeFaces J.right.model (cpB J d) 0
              (regOf J.right.model P.sheared N₂ (c'.nreg frB)))) ∧
        sameBelow (c.nreg ALLOC) c'.nmem c.nmem ∧ c.nreg ALLOC ≤ c'.nreg ALLOC ∧
        (agreesOn r c' c, bandOf r ∉ oracleBands → ¬ StrR r → r ≠ ALLOC)

/-- **Task SL: the stretch labels.** -/
def StrLabTask : Prop :=
  ∃ (sl : Stmt) (κ : ℕ → ℕ), StrLabOn sl κ

attribute [grind =] slfSE slfSH StrR StrLabTask
