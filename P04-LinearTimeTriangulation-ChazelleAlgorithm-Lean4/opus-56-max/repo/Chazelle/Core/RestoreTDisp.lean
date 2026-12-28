module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.RestoreTIntKey

/-!
# WP-E, the candidate test on the RAM, part 16: dispatching on the model

The model header (register `83021`, `0` for a chain model, `1` for the interior model) selects
the implementation of a model operation.

* `gKey`: `offCmp` (`keyCmp`) for a chain model, `iKey` for the interior model; `gKey_ok`:
  `KeyOK gKey 11010`.
-/

namespace Chazelle.Core.Restore

@[expose] public section

open Machine Programs SweepPrim NFLoc SignK

variable {P : Polygon} {W : ℕ} {M : Model} {N : NF} {c₀ c : Config}

/-- **The model kind of a run**: a chain model with header `0`, or the interior model with header
`1` and its orientation bit. -/
theorem TGood.kind (hE : TGood P W M N c₀) :
    (c₀.nmem (c₀.nreg 83000) = 0 ∧ ∃ C : Chain, M = C.model) ∨
    (c₀.nmem (c₀.nreg 83000) = 1 ∧ M = P.sheared.interiorModel ∧
      (c₀.nmem (c₀.nreg 83000 + 1) = 1 ↔ P.sheared.LeftInside)) := by
  rcases hE.hMD with ⟨h0, H, C, -, hM⟩ | ⟨h1⟩
  all_goals grind

/-- The walk of the interior model has `n` vertices. -/
theorem interior_n : P.sheared.interiorModel.W.n = P.n := by
  simp only [Polygon.interiorModel]; rw [interiorWalk_n]; exact shear_n _ _

theorem Bik_band (r : ℕ) (h : Bik r = true) : bandOf r ∈ primBands ∧ r ≠ ALLOC := by
  grind

/-- **The key comparison of both models.** -/
def gKey (a b d e : ℕ) : Stmt := .ifLtN 83021 83023 (keyCmp a b d e) (iKey a b d e)

theorem gKey_ok : KeyOK gKey 11010 := by
  intro a b d e ha hb hd he P W M N c₀ c hE hI hx hy hroom
  have h21 := hI.h21
  have h23 := hI.h23
  rcases_kind_2
  · -- a chain model
    obtain_H
    obtain ⟨c', k, ex, hk, b1, b2, hf⟩ := auto keyCmp_exec _ _
      _ _ hI.hw hE.hG hE.hW hwf hC hI.h22 (show PosOK C' P.sheared P.n ⟨c.nreg a, c.nreg b⟩ by
        grind [Core.Model.PosG, PosOK]) (show PosOK C' P.sheared P.n ⟨c.nreg d, c.nreg e⟩ by
        grind [Core.Model.PosG, PosOK])
      (hE.hWm C' hM')
    obtain ⟨hI', hrf, h8⟩ := hI.prim ex.wb_right hf
    refine ⟨c', k + 1, auto .ifLtN_true, by omega, ?_, ?_,
      hI', auto hrf.mono, h8⟩
    all_goals grind
  · -- the interior model
    subst hMi
    have hn := interior_n (P := P)
    obtain ⟨hMD, hwf⟩ := hI.modelDesc hE
    obtain ⟨c', k, ex, hk, b1, b2⟩ := auto iKey_exec
      hE.hG (by have := hE.hW; grind) hI.hw hbit (by rwd [hI.hin, hI.hm _ (by have := hE.hwfMD.1; omega)]) (by have := hwf.1; omega)
      _
      hx.2.1 hy.2.1 (by rw [← hn]; exact hx.1) (by rw [← hn]; exact hy.1)
    obtain ⟨hI', hrf, h8⟩ := hI.prim ex.wb_right (frame_of_frameB (exec_frameB ex (wr_iKey a b d e)) Bik_band k)
    refine ⟨c', k + 2, auto .ifLtN_false, by omega, b1, b2,
      hI', auto hrf.mono, h8⟩
