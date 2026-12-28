module

public import Chazelle.Auto
public import Chazelle.Core.RestoreTestSpec
public import Chazelle.Core.SweepPrimOff
public import Chazelle.Core.SweepPrimAbs
public import Chazelle.Core.SweepPrimArr
public import Chazelle.Core.SweepPrimLeft
public import Chazelle.Core.SweepPrimNF

/-!
# WP-E, the candidate test on the RAM, part 1: calling the chain primitives

The candidate test (`TestOK`) is built from the WP-D2 primitives of the chain model (`offCmp`,
`leftSec`, `turnNext`, `turnPrev`, `absKey`, `absCmp`, `arrivalPos`) and the normal-form readers.
A primitive reads its inputs from `50200 …` (the chain descriptor address in `50200`); the test
keeps its state in band `bRestore` and copies the inputs in before each call.

* `callPrim`: a copy block followed by a primitive with a `PrimPre`/`PrimPost` contract.
* `frame_copies`: the copy block writes only its targets.
-/

namespace Chazelle.Core.Restore

@[expose] public section

open Machine Machine.Stmt Programs SweepPrim

variable {c c₁ : Config} {k K src W : ℕ}

/-- The copy block into the band `bLocate` writes only band `bLocate`. -/
theorem frame_copies {l : List (ℕ × ℕ)}
    (hl : ∀ q ∈ l, 50000 ≤ q.1 ∧ q.1 < 60000)
    (h1 : agreesOn r c₁ c, r ∉ l.map Prod.fst) (h2 : c₁.rreg = c.rreg)
    (h3 : c₁.nmem = c.nmem) (h4 : c₁.rmem = c.rmem) (h5 : c₁.output = c.output) :
    Frame {bLocate} c c₁ k := by
  grind

/-- **Calling a chain primitive**: copy the inputs (among them the descriptor address), run the
primitive. -/
theorem callPrim {p : Stmt} {Inp : Polygon → ℕ → Chain → Config → Prop}
    {Out : Polygon → Chain → Config → Config → Prop}
    (hp : Meets p primBands (PrimPre Inp) (PrimPost Out) fun _ _ => K)
    (l : List (ℕ × ℕ)) (hd : ∀ q ∈ l, ∀ r ∈ l, q.1 ≠ r.2) (hnd : (l.map Prod.fst).Nodup)
    (hl : ∀ q ∈ l, 50000 ≤ q.1 ∧ q.1 < 60000) (hsrc : (50200, src) ∈ l)
    {P : Polygon} (hw : WordsBounded W c) (hG : P.GoodEnv)
    (hW : hostWords P.n ≤ W) {H : Host} {C : Chain}
    (hwf : ChainWF P (c.nreg ALLOC) c.nmem (c.nreg src))
    (hC : ChainDescAt c.nmem (c.nreg src) P.sheared H C)
    (hInp : ∀ c₁ : Config, (∀ q ∈ l, c₁.nreg q.1 = c.nreg q.2) →
      (agreesOn r c₁ c, r ∉ l.map Prod.fst) → c₁.nmem = c.nmem → Inp P W C c₁)
    (hroom : c.nreg ALLOC + K ≤ W) :
    ∃ c₁ c' k, (∀ q ∈ l, c₁.nreg q.1 = c.nreg q.2) ∧
      (agreesOn r c₁ c, r ∉ l.map Prod.fst) ∧ c₁.nmem = c.nmem ∧
      Exec P W (block (copies l) ;; p) c c' k ∧ k ≤ l.length + K ∧ Out P C c₁ c' ∧
      Frame primBands c c' k := by
  obtain ⟨c₁, e₁, h1, h2, h3, h4, h5⟩ := auto copies_exec (P := P) l c
  have hf₁ : Frame {bLocate} c c₁ l.length := by grind
  obtain ⟨c', k, e, hk, hpost, hf⟩ := auto hp P W c₁ e₁.wb_right (by grind [PrimPre])
  refine ⟨c₁, c', l.length + k, h1, h2, h4, e₁ ;; e, by grind, hpost H C ?_, ?_⟩
  · rwa [show c₁.nreg 50200 = c.nreg src from h1 _ hsrc, h4]
  grind
