module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepIoClass

/-!
# The sweep RAM (WP-D), answers: the symbolic point of a tour position

`absKey` (`SweepPrimAbs`) returns, for a walk position of a tour edge or a tour vertex of a chain
model, a symbolic point of `Q` with the abscissa of the position's point.  For these positions the
symbolic point is the point itself: the tour vertex (`tvLoad`), or the point `onEdge E (h - 1)` of
the edge `E` of `Q` carrying the host edge, at the height of the height code.  `symKey_meets` is
the contract of the same program with this stronger output, used for the shots from a query point
of one chain in the model of the other chain, and for height tests.
-/

namespace Chazelle.Core.SweepIo

open Machine Machine.Stmt Programs SignK SweepPrim
open Chazelle.Chain (sideE sideLeft)

@[expose] public section

variable {P : Polygon} {W e hc : ℕ} {H : Host} {C : Chain}

/-- The output of the symbolic point. -/
def SymOut (P : Polygon) (C : Chain) (c c' : Config) : Prop :=
  c'.nreg 50210 = 1 ∧ ∃ sp, c'.SymPtIn 50211 sp ∧ sp.Lt P.n ∧
    sp.eval P.sheared = C.model.pos P.sheared ⟨c.nreg 50201, c.nreg 50202⟩

/-- The input of the symbolic point: that of `absKey`, and a tour or top position. -/
def SymIn (P : Polygon) (W : ℕ) (C : Chain) (c : Config) : Prop :=
  AbsKeyIn P W C c ∧ ((6 ≤ c.nreg 50201 ∧ c.nreg 50201 < 2 * C.m + 6) ∨
    (c.nreg 50201 = 2 * C.m + 6 ∧
      C.model.param P.sheared ⟨c.nreg 50201, c.nreg 50202⟩ = 0))

section
variable (c : Config) (hE : CEnv P W H C c)
include hE

theorem symVtx_exec
    (h01 : c.nreg 50201 = e) (he6 : 6 ≤ e)
    (hen : e < 2 * C.m + 7) (hpar : C.model.param P.sheared ⟨e, hc⟩ = 0) :
    runs P W absVtx c (27 * H.length + 45) c',
      c'.nreg 50210 = 1 ∧ ∃ sp, c'.SymPtIn 50211 sp ∧ sp.Lt P.n ∧
        sp.eval P.sheared = C.model.pos P.sheared ⟨e, hc⟩ := by
  have_e₁_2
  have hv : C.model.pos P.sheared ⟨e, hc⟩ = C.model.W.vtx (e - 6 + 6) := by
    rw [SweepPrim.pos_eq_sidePt, hpar, Chazelle.Chain.sidePt_zero, show e - 6 + 6 = e by omega]
  refine ⟨_, _, e₁ ;; e₂ ;; Exec.constN e₂.wb_right 50210 1 (by have := hE.hW; omega), by omega, by simp, sp,
    auto symPtIn_of_eq, lsp, ?_⟩
  grind

theorem symInt_exec
    (hreg : HostRegular P.n H) (h01 : c.nreg 50201 = e)
    (h02 : c.nreg 50202 = hc) (he6 : 6 ≤ e) (hen : e < 2 * C.m + 6)
    (ht : 0 < C.model.param P.sheared ⟨e, hc⟩) (ht1 : C.model.param P.sheared ⟨e, hc⟩ < 1)
    (hhn : hc ≤ P.n) :
    runs P W absInt c (60 * H.length + 200) c',
      c'.nreg 50210 = 1 ∧ ∃ sp, c'.SymPtIn 50211 sp ∧ sp.Lt P.n ∧
        sp.eval P.sheared = C.model.pos P.sheared ⟨e, hc⟩ := by
  have hW := hE.hW
  have hNW := hE.NW
  have hNn := hE.n_eq
  have hmN := C.m_lt
  obtain_c₁
  have hlt : e - 6 < 2 * C.m := by omega
  set i := e - 6 with hi
  obtain ⟨c₂, k₂, e₂, hk₂, f₂, hE₂, s₁, i₁, l₁, v₁, x₁⟩ := auto tvLoad_exec c₁ (hE.keep e₁.wb_right
      (auto exec_frameB e₁ (B := fun r => r == 50120 || r == 50143)).2.2.1
      fun r hr => r₁ r (ne_of_mem_of_not_mem hr (by decide)) (ne_of_mem_of_not_mem hr (by decide))) q20
    hlt.le (dst := 50130)
  have_e₃
  have_q02
  have_q32
  obtain ⟨q10, q11⟩ := q
  refine ⟨c₆, _, e₁ ;; auto .ifLtN_true _ (e₂ ;; e₃ ;; e₄ ;;
        e₅ ;; e₆), by omega, q10, _, q11, ⟨hEi, by omega⟩, ?_⟩
  have hy : (C.model.pos P.sheared ⟨e, hc⟩).2 = (P.sheared.vtx (hc - 1)).2 := by
    rw [Model.pos_snd (ne_of_param_pos ht)]
    obtain_h_2
    rfl
  grind [SymPt.eval]

end

/-- **Contract of `absKey` for tour and top positions: the symbolic point of the position.** -/
theorem symKey_meets : Meets absKey primBands (PrimPre SymIn) (PrimPost SymOut)
    (fun _ _ => 16700) := by
  refine prim_meets (by grind) wr_absKey ?_
  intro P W H C c₀ c hC hE ⟨⟨⟨hen, ⟨hp0, hp1, hhn⟩, hy⟩, hreg⟩, hcls⟩ hinp
  have hregH := hreg H hC.1
  have hlen := hE.hlen
  obtain ⟨c', k, ex, hk, hr⟩ := classify_exec (Kb := 27 * H.length + 50)
    (Kv := 27 * H.length + 45) (Ki := 60 * H.length + 200) (R := SymOut P C c₀) c₀ c hE hinp hen
    hp0 hhn hy
    (fun c₂ hE₂ g₂ d₂ he hpos => by omega)
    (fun c₂ hE₂ g₂ h6 hpar => auto symVtx_exec c₂ hE₂ ((by grind)))
    fun c₂ hE₂ g₂ _ h6 hpos => auto symInt_exec c₂
  exact ⟨c', k, ex, by omega, hr⟩
