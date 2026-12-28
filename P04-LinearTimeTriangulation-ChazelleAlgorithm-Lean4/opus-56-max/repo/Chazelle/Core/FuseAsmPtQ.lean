module

public import Chazelle.Auto
public import Chazelle.Core.FuseAsmHt

/-!
# WP-F fusion assembly, part 14: the answer to a point query

A point query `(z, σ)` of side `i` (a point `z` of `Cᵢ` not above its top, a vertex `hv` of `Q`
at the height of `z`) is answered by `arrivalPos`: either an arrival position `(e', h')`, giving
the sweep query `(e', hv + 1, ρ)` (`ptAns_some`), or none, and then `σ` is not free for `C` at
`z` (`ptAns_none`).  `PtAns` records the outcome as a list of at most one query.
-/

namespace Chazelle.Core.FuseAsm

@[expose] public section


variable {e h' hv e' ρ : ℕ} {z : Point}

variable (J : Merge.Junction) (Q : Polygon)

/-- The answer to a point query `(z, σ)` of side `i`: a list of valid queries at `z` in
direction `σ`, empty only if `σ` is not free for `C` at `z`. -/
def PtAns (i : ℕ) (z : Point) (σ : ℝ) (l : List (ℕ × ℕ × ℕ)) : Prop :=
  (∀ q ∈ l, QueryOK J Q i q ∧ HeightOK J Q i q ∧
    (J.sideChain i).model.pos Q ⟨q.1, q.2.1⟩ = z ∧ dirOf q.2.2 = σ) ∧
    (l = [] → ¬ J.whole.FreeAt z σ)

/-- The parameter of a position does not depend on the height code, among codes of the height of
its point. -/
theorem param_eq_of_pos (M : Model) (hpos : M.pos Q ⟨e, h'⟩ = z)
    (hhv : (Q.vtx hv).2 = z.2) : M.param Q ⟨e, hv + 1⟩ = M.param Q ⟨e, h'⟩ := by
  grind [Model.pos, Model.param]

/-- **An arrival position gives a point query.** -/
theorem ptAns_some (i : ℕ)
    (hA : Sweep.Arrival (J.sideChain i).model.W z (-dirOf ρ) e'
      ((J.sideChain i).model.param Q ⟨e', h'⟩))
    (hhv : (Q.vtx hv).2 = z.2) (hvn : hv < Q.n) (hz2 : z.2 ≤ (J.sideChain i).top.2) :
    PtAns J Q i z (dirOf ρ) [(e', hv + 1, ρ)] := by
  set M := (J.sideChain i).model
  obtain ⟨hq⟩ := auto queryOK_of_arrival J Q i hA (param_eq_of_pos Q M (by
        exact hA.2.2.2.1) hhv)
  grind [PtAns, HeightOK]

/-- **No arrival position: the direction is not free.** -/
theorem ptAns_none (hP : J.P.Simple) (i : ℕ)
    (hz : z ∈ (J.sideChain i).set) (hz2 : z.2 ≤ (J.sideChain i).top.2)
    (hnone : ∀ p t, ¬ Sweep.Arrival (J.sideChain i).model.W z (-dirOf ρ) p t) :
    PtAns J Q i z (dirOf ρ) [] :=
  ⟨by grind, fun _ =>
    not_free_of_none J hP i (SweepPrim.dirOf_cases' ρ) hz hz2 hnone⟩
