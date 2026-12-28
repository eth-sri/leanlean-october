module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.RestoreTEnv

/-!
# WP-E, the candidate test on the RAM, part 21: the start of a run

* `tgood_of`: the precondition of `TestOK` gives the fixed data of the run (`TGood`); the walk
  length of a chain model fits the word bound (`hostWords`, `NFLoc.chain_n_le`).
* `tSetup`: the constants `83020 … 83023` (`tSetup_exec`: the run invariant holds after it).
-/

namespace Chazelle.Core.Restore

@[expose] public section

open Machine Machine.Stmt Programs

variable {P : Polygon} {W : ℕ} {M : Model} {N : NF} {c₀ c : Config}

theorem chainModel_n' (C : Chain) : C.model.W.n = 2 * C.m + 7 := C.sideWalk_n _

/-- **The walk of a chain model fits the word bound.** -/
theorem walk_le_W {m : ℕ → ℕ} {MD A : ℕ} (hMD : ModelDescAt m MD P.sheared M)
    (hwf : ModelDescWF P A m MD) (hW : hostWords P.n ≤ W) {C : Chain} (hM : M = C.model) :
    2 * C.m + 7 ≤ W := by
  obtain ⟨hz, H, C', hC, hM'⟩ := chainDesc_of hMD hM
  obtain ⟨hl, hHW, -⟩ := (hwf.2 hz).2 H C' hC
  have hN := auto NFLoc.chain_n_le
  have hm := C'.m_lt
  grind [chainModel_n']

/-- **The fixed data of a run** from the precondition of `TestOK`. -/
theorem tgood_of (hG : P.GoodEnv) (hW : hostWords P.n ≤ W)
    (hMD : ModelDescAt c₀.nmem (c₀.nreg 83000) P.sheared M)
    (hwf : ModelDescWF P (c₀.nreg ALLOC) c₀.nmem (c₀.nreg 83000))
    (hreg : c₀.nmem (c₀.nreg 83000) = 0 → ∀ H C,
      ChainDescAt c₀.nmem (c₀.nreg 83000 + 1) P.sheared H C → HostRegular P.sheared.n H)
    (hsimp : c₀.nmem (c₀.nreg 83000) = 0 → ∀ H C,
      ChainDescAt c₀.nmem (c₀.nreg 83000 + 1) P.sheared H C → C.P.Simple)
    (hkind : OkModel P M ∨ M = P.sheared.interiorModel) (hGM : M.GoodModel)
    (hN : NFWithin c₀.nmem (c₀.nreg 83001) (c₀.nreg ALLOC) N) (hNF : M.IsNF P.sheared N)
    (hr : c₀.nreg 83002 < N.nRegions) (hxe : c₀.nreg 83005 < M.W.n)
    (hxp : M.ProperPos P.sheared P.n ⟨c₀.nreg 83005, c₀.nreg 83006⟩)
    (hxc : c₀.nreg 83006 = 0 ∨ 0 < M.param P.sheared ⟨c₀.nreg 83005, c₀.nreg 83006⟩)
    (hxC : ∀ C : Chain, M = C.model → M.pos P.sheared ⟨c₀.nreg 83005, c₀.nreg 83006⟩ ∈ C.set)
    (hh : c₀.nreg 83007 < P.n)
    (hy : (P.sheared.vtx (c₀.nreg 83007)).2 = (M.pos P.sheared ⟨c₀.nreg 83005, c₀.nreg 83006⟩).2)
    (hσ : c₀.nreg 83008 ≤ 1) : TGood P W M N c₀ :=
  ⟨hG, hW, hMD, hwf, hreg, hsimp, hkind, hGM, fun _C hM => walk_le_W hMD hwf hW hM, hN, hNF, hr, hxe,
    hxp, hxc, hxC, hh, hy, hσ⟩

/-- **The constants of a run.** -/
def tSetup : Stmt :=
  block [.constN 83022 0, .constN 83023 1, .addN 83020 83000 83023, .loadN 83021 83000]

theorem tSetup_exec (hw : WordsBounded W c) (hMD : c.nreg 83000 + 6 ≤ c.nreg ALLOC) :
    ∃ c' k, Exec P W tSetup c c' k ∧ k = 4 ∧ TInv W c c' ∧ RF dBands (c.nreg ALLOC) c c' k := by
  have hAW := hw.1 ALLOC
  obtain ⟨c', k, ex, hk, q22, q23, q20, q21, hr, hrr, hm, hrm, ho⟩ : runsEq P W tSetup c 4 c',
    c'.nreg 83022 = 0 ∧ c'.nreg 83023 = 1 ∧ c'.nreg 83020 = c.nreg 83000 + 1 ∧
      c'.nreg 83021 = c.nmem (c.nreg 83000) ∧
      keeps c' c [83020, 83021, 83022, 83023] ∧
      c'.rreg = c.rreg ∧ c'.nmem = c.nmem ∧ c'.rmem = c.rmem ∧ c'.output = c.output := by
    exec_block
    all_goals grind
  have_hA_7
  refine ⟨c', k, ex, hk, ⟨ex.wb_right, by grind, by omega, by grind, q20, q21, q22, q23⟩, ?_⟩
  exact auto rf_of_regs
