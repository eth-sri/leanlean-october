module

public import Chazelle.Core.RestoreNodeEndMath
public import Chazelle.Core.RestoreFEndP

/-!
# WP-E, the search: the candidate at a node chord end

The host position `((g + d) mod n, code)` of a node chord end `(g' + d, h + 1)` in the edge range
is a candidate the test accepts (`CandOK`) with height vertex `h`, in both directions.
-/

namespace Chazelle.Core.Restore

@[expose] public section

open Chazelle.Chain (sideInArc)

variable {e a b h d σb : ℕ}

variable {E : FEnv} {c₀ : Config} {Cα : Chain} {g g' L : ℕ}

theorem pos_of_param {M : Model} {Q : Polygon} (h : M.param Q ⟨e, a⟩ = M.param Q ⟨e, b⟩) :
    M.pos Q ⟨e, a⟩ = M.pos Q ⟨e, b⟩ := by
  grind [Model.pos]

/-- **The candidate at a node chord end.** -/
theorem end_cand (hE : FGood E c₀) (hS : Stretch E.M Cα g g' L) {c : Set Point}
    (hd : d < L) (hpe : PosOK Cα E.P.sheared E.P.n ⟨g' + d, h + 1⟩)
    (hA : Cα.model.W.SideAttach c (g' + d) (Cα.model.param E.P.sheared ⟨g' + d, h + 1⟩))
    (hc : ∀ z ∈ c, z.2 = (E.P.sheared.vtx h).2)
    (hr : InRange c₀ ((g + d) % E.M.W.n)) (hσb : σb ≤ 1) :
    CandOK E ⟨(g + d) % E.M.W.n, endCode Cα E.P.sheared (g' + d) (h + 1)⟩ h σb := by
  set t := Cα.model.param E.P.sheared ⟨g' + d, h + 1⟩ with ht
  obtain ⟨-, ⟨ht0⟩, -⟩ := hpe
  have hn : 0 < E.M.W.n := by have := hS.hg; omega
  -- the parameter and the point
  have hpar : E.M.param E.P.sheared ⟨(g + d) % E.M.W.n, endCode Cα E.P.sheared (g' + d) (h + 1)⟩ = t ∧
      E.M.pos E.P.sheared ⟨(g + d) % E.M.W.n, endCode Cα E.P.sheared (g' + d) (h + 1)⟩ =
        Cα.model.pos E.P.sheared ⟨g' + d, h + 1⟩ := by
    rw [endM_param hS hd, endM_pos hS hd]
    grind [pos_of_param, endCode, Model.key, Model.param]
  obtain ⟨hp, hpos⟩ := hpar
  have hpp : E.M.ProperPos E.P.sheared E.P.n
      ⟨(g + d) % E.M.W.n, endCode Cα E.P.sheared (g' + d) (h + 1)⟩ :=
    ⟨by grind, by grind, by
      unfold endCode; grind⟩
  refine ⟨Nat.mod_lt _ hn, hpp, by grind [endCode, Model.key, Model.param], fun C hM => hE.ehr _ _ (Nat.mod_lt _ hn) hr.1 hr.2 hpp C hM, by grind, by
      rw [hpos, pos_eq_sidePt]
      exact (hc _ hA.2.2.2.1).symm, hσb⟩
