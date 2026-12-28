module

public import Chazelle.Core.SpecMerge

/-!
# `SweepSpecH`: the sweep with height-coded queries

`SweepSpec` (`SpecMerge.lean`) with one more precondition: the height code of every query names
the height of its point (`FuseAsmHt.HeightOK`, which the fusion proves for every query it issues).
Without it a query on a horizontal edge of a host chain could carry a code of another height, and
the sweep would have to normalise it.  The fusion (`FuseAsm.fuseSpec_of`) uses `SweepSpecH`.
-/

namespace Chazelle.Core

@[expose] public section

open Chazelle.Machine (Stmt)

/-- **WP-D: the sweep, with height-coded queries** (`SweepSpec` plus the query height condition). -/
def SweepSpecH : Prop :=
  ∃ (mk : Stmt → Stmt) (κ : ℕ → ℕ), ∀ sh Bs F
    X Ok, X.CapLocal → Bs ⊆ oracleBands →
    ShooterOK sh Bs F X Ok →
    Meets (mk sh) (sweepBands ∪ oracleBands)
      (fun P W c => P.GoodEnv ∧ hostWords P.n ≤ W ∧
        X.holds P c.nmem (rd c bSweep 10) (c.nreg ALLOC) ∧
        rd c bSweep 5 ≤ X.cap P c.nmem (rd c bSweep 10) ∧ rd c bSweep 7 ≤ 1 ∧
        JunctionWF P (c.nreg ALLOC) c.nmem (rd c bSweep 0) (rd c bSweep 1) (rd c bSweep 2) ∧
        ∃ H J N₁ N₂ L, JunctionAt c.nmem (rd c bSweep 0) (rd c bSweep 1) (rd c bSweep 2)
            P.sheared H J ∧
          J.P.Simple ∧
          Ok P J.left.model ∧ Ok P J.right.model ∧
          NFWithin c.nmem (rd c bSweep 3) (c.nreg ALLOC) N₁ ∧
          NFWithin c.nmem (rd c bSweep 4) (c.nreg ALLOC) N₂ ∧
          J.left.model.IsNF P.sheared N₁ ∧ J.right.model.IsNF P.sheared N₂ ∧
          J.left.model.DegLe (N₁.F J.left.model P.sheared) (rd c bSweep 6) ∧
          J.right.model.DegLe (N₂.F J.right.model P.sheared) (rd c bSweep 6) ∧
          J.left.model.Semigranular (N₁.F J.left.model P.sheared) (rd c bSweep 5) ∧
          J.right.model.Semigranular (N₂.F J.right.model P.sheared) (rd c bSweep 5) ∧
          rd c bSweep 9 = L.length ∧ rd c bSweep 8 + 3 * L.length ≤ c.nreg ALLOC ∧
          ChordListAt c.nmem (rd c bSweep 8) L ∧
          (∀ q ∈ L, QueryOK J P.sheared (rd c bSweep 7) q) ∧
          (rd c bSweep 7 = 1 → ∃ L₁, L = sweepEndQ N₂.chords ++ L₁ ∧
            L₁.length ≤ 3) ∧
          ∀ q ∈ L, ((J.sideChain (rd c bSweep 7)).model.pos P.sheared ⟨q.1, q.2.1⟩).2 =
            (P.sheared.vtx (q.2.1 - 1)).2)
      (fun P c c' => ∀ H J L,
        JunctionAt c.nmem (rd c bSweep 0) (rd c bSweep 1) (rd c bSweep 2) P.sheared H J →
        rd c bSweep 9 = L.length → ChordListAt c.nmem (rd c bSweep 8) L →
        ∃ R, c.nreg ALLOC ≤ rd c' bSweep 11 ∧
          rd c' bSweep 11 + 4 * L.length ≤ c'.nreg ALLOC ∧ R.length = L.length ∧
          ResultListAt c'.nmem (rd c' bSweep 11) R ∧
          ∀ j, j < L.length →
            SeesInWhole J P.sheared (rd c bSweep 7) (L.getD j (0, 0, 0)) (R.getD j (0, 0, 0, 0)))
      fun _ c => κ (rd c bSweep 6) *
        (c.nmem (rd c bSweep 3) + c.nmem (rd c bSweep 4) + rd c bSweep 9 + 1) *
        (F (rd c bSweep 5) +
          Nat.clog 2 (c.nmem (rd c bSweep 3) + c.nmem (rd c bSweep 4) + rd c bSweep 9 + 1) + 1)

attribute [grind =] SweepSpecH
