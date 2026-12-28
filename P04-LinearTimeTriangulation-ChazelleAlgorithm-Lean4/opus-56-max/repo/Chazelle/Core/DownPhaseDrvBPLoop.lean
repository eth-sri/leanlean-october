module

public import Chazelle.Auto
public import Chazelle.Core.DownPhaseDrvBPt

/-!
# Down-phase base (D9), RAM: the points of a region

`ptLoop`: for `k < NP` (`r212017`, `r212016`) the point step `ptS`; the records `recs r` of the
region are appended (`ptLoop_exec`).
-/

namespace Chazelle.Core.DrvB

open Machine Programs SignK
open BuildRam (FrameM FrameM.mono FrameM.trans FrameB.toM)

@[expose] public section

variable {m m' r PA : ℕ}

/-- **The points of a region.** -/
def ptLoop : Stmt := .instr (.constN 212017 0) ;; .whileLtN 212017 212016 ptS

theorem flatMap_range_length_mono {α : Type*} (f : ℕ → List α) (h : m ≤ m') :
    ((List.range m).flatMap f).length ≤ ((List.range m').flatMap f).length := by
  induction m' with
  | zero => grind
  | succ m' ih =>
    rcases Nat.lt_or_ge m (m' + 1) with h' | h'
    · rw [List.range_succ, List.flatMap_append, List.length_append]
      omega
    grind

section exec

variable {P : Polygon} {W : ℕ}

/-- **The points of a region**: its records are appended. -/
theorem ptLoop_exec {E : BEnv} (hE : BGood E) (hr : r < E.K + 1) (c : Config)
    {T : List (ℕ × (ℕ × ℕ × ℕ))} (hS : PtSt E r PA c T)
    (hT : T.length + (E.recs r).length ≤ 2 * E.P.n) :
    runs E.P E.W ptLoop c ((ptK E.Cm + 2) * (E.pts r).length + 3) c',
      PtSt E r PA c' (T ++ (E.recs r).map fun x => (r, x)) ∧ FrameM Bpt c c' ∧
      (∀ a, (a < E.B₂ ∨ E.B₂ + 10 * E.P.n ≤ a) → c'.nmem a = c.nmem a) := by
  set l := E.pts r with hl
  set f := ptRecs E.li E.Q l with hf
  have hrecs : E.recs r = (List.range l.length).flatMap f := regList_eq_flatMap _ _ _
  -- the counter
  have e₀ := Exec.constN (P := E.P) hS.wb 212017 0 (Nat.zero_le _)
  set c₀ := { c with nreg := upd c.nreg 212017 0 } with hc₀
  have f₀ : FrameB (fun q => decide (q = 212017)) c c₀ := by grind
  have S₀ := auto hS.regStep e₀.wb_right _ f₀.2.2.1
  let Inv : ℕ → Config → Prop := fun j e => WordsBounded E.W e ∧ e.nreg 212017 = j ∧
    e.nreg 212016 = l.length ∧ PtSt E r PA e (T ++ ((List.range j).flatMap f).map fun x => (r, x)) ∧
    FrameM Bpt c e ∧ (∀ a, (a < E.B₂ ∨ E.B₂ + 10 * E.P.n ≤ a) → e.nmem a = c.nmem a)
  obtain ⟨c', k, ex, ⟨-, -, -, S', FM', M'⟩, hk⟩ := auto DrvR.forLoop (W := E.W)
    (ir := 212017) (nr := 212016) Inv (ptK E.Cm) l.length
    _
    (fun j e hj ⟨hw, h1, h2, S, FM, M⟩ => by
      obtain ⟨e', k', x, hk', S', h17, FM'', M''⟩ := auto ptS_exec hE hr e S h1 _ (by
          have := flatMap_range_length_mono f (show j + 1 ≤ l.length by omega)
          rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append]
            at this
          grind)
      refine ⟨e', k', x, ⟨x.wb_right, h17, S'.np, ?_, FM.trans FM'', fun a ha => ?_⟩, hk'⟩
      · rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.map_append,
          ← List.append_assoc]
        omega
      · rw [M'' a ha, M a ha])
    ⟨e₀.wb_right, by grind, S₀.np, by grind, by grind,
      by grind⟩ (Nat.zero_le _)
  rw [Nat.sub_zero] at hk
  refine ⟨c', _, e₀ ;; ex, by omega, ?_, FM', M'⟩
  grind
