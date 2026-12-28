module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.GranRamLoop
public import Chazelle.Core.OutputNF
public import Chazelle.Core.NFLocateChain

/-!
# WP-F, init part 1: when does a walk position have a nonzero parameter

The bit `pz j` of the state (`StatOK.pz`) records whether the start of ring position `j` lies
strictly inside its walk edge.  With distinct heights of `Q` this is an index comparison:

* interior model (`pz_int`): code `h ≠ 0` and `h - 1` is not the index of the start vertex
  `wv (revOf Q) n e` of the walk edge;
* chain model, tour edge `e = i + 6` (`pz_chain`): code `h ≠ 0`, the two walk vertices (host points
  `sp₁`, `sp₂`) have different height vertices `hv`, and `h - 1 ≠ hv sp₁`.
-/

namespace Chazelle.Core.Gran

@[expose] public section

variable {n e h i : ℕ} {sp sp₁ sp₂ : SymPt} {Q : Polygon}

/-- The height vertex of a symbolic point. -/
def hv : SymPt → ℕ
  | .vtx i => i
  | .onEdge _ h => h

theorem eval_snd (Q : Polygon) (sp : SymPt) : (sp.eval Q).2 = (Q.vtx (hv sp)).2 := by
  cases sp <;> rfl

theorem hv_lt (h : sp.Lt n) : hv sp < n := by
  cases sp with
  | vtx i => exact h
  | onEdge e k => exact h.2

/-- **Interior model**: a position has a nonzero parameter iff its code names a vertex other than
the start of its walk edge. -/
theorem pz_int (hQ : Q.Simple) (hdh : Q.DistinctHeights) (he : e < Q.n)
    (hh : h ≤ Q.n) :
    Q.interiorModel.param Q ⟨e, h⟩ ≠ 0 ↔
      (h ≠ 0 ∧ h - 1 ≠ OutWalk.wv Q.revOf Q.n e) := by
  cases h with
  | zero => simp [Model.param_code_zero]
  | succ k =>
    simp only [ne_eq, Nat.add_one_ne_zero, not_false_eq_true, true_and, Nat.add_sub_cancel]
    constructor
    · intro hne hk
      apply hne
      rw [OutNF.param_eq hQ hdh he k, OutNF.wa_eq he, ← hk, sub_self, zero_div]
    · intro hk
      exact OutNF.param_ne_zero hQ hdh he (by omega) (by omega)

/-- The walk vertices of a tour edge of the chain model. -/
theorem chain_wa_wb (C : Chain) (hi : i < 2 * C.m) :
    C.model.wa (i + 6) = C.vertex (C.sideIdx C.sideBeta i) ∧
      C.model.wb (i + 6) = C.vertex (C.sideIdx C.sideBeta (i + 1)) := by
  simp_wa
  exact ⟨rfl, rfl⟩

/-- **Chain model, tour edge**: a position has a nonzero parameter iff its code is nonzero, the
edge is not horizontal and the code names another height than the start of the edge. -/
theorem pz_chain (C : Chain) (hdh : Q.DistinctHeights) (hi : i < 2 * C.m)
    (hh : h ≤ Q.n) (h1 : C.vertex (C.sideIdx C.sideBeta i) = sp₁.eval Q)
    (h2 : C.vertex (C.sideIdx C.sideBeta (i + 1)) = sp₂.eval Q) (l1 : sp₁.Lt Q.n)
    (l2 : sp₂.Lt Q.n) :
    C.model.param Q ⟨i + 6, h⟩ ≠ 0 ↔ (h ≠ 0 ∧ hv sp₁ ≠ hv sp₂ ∧ h - 1 ≠ hv sp₁) := by
  obtain ⟨ea, eb⟩ := chain_wa_wb C hi
  have ya : (C.model.wa (i + 6)).2 = (Q.vtx (hv sp₁)).2 := by rw [ea, h1, eval_snd]
  have yb : (C.model.wb (i + 6)).2 = (Q.vtx (hv sp₂)).2 := by rw [eb, h2, eval_snd]
  have a1 := hv_lt l1
  have a2 := hv_lt l2
  have hinj : ∀ a b, a < Q.n → b < Q.n → ((Q.vtx a).2 = (Q.vtx b).2 ↔ a = b) := fun a b ha hb =>
    ⟨fun e => by by_contra hne; exact auto hdh a b, by grind⟩
  grind [Model.param]
