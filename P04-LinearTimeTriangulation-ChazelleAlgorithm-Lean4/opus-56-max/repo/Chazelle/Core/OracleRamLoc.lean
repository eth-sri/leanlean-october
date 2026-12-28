module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.OracleRamChord
public import Chazelle.Core.NFLocateSpec

/-!
# Lemma 3.6 (WP-H), RAM part 11: double identification without writing memory

`myLoc` is double identification (`NFLoc.locStmt`) with the binary search replaced by the search
with the stored table (`tsearch`): the direction procedure `locDir`, the setup `locSetup`, the
search with `keyCmp`, and the choice of the spine position `p = t - 1` (or `A - 1` if `t = 0`),
left in register `120170`.  The arc at spine position `p` is the one of `NFLoc.locate_pick`.

Main result: `myLoc_exec` (no memory written, the allocator unchanged).
-/

namespace Chazelle.Core.OracleR

open Machine Programs SignK WalkKey NFLoc
open Chazelle.Chain (sideInArc)

@[expose] public section

variable {W TB L : ℕ}

/-- The spine position of the answer: `t - 1`, or `A - 1` if `t = 0`. -/
def myFinish : Stmt :=
  .ifLtN 120012 50105 (.instr (.subN 120170 50105 120011)) (.instr (.subN 120170 10504 120011))

/-- **Double identification with the stored table.** -/
def myLoc : Stmt := locDir ;; locSetup ;; tsearch 120041 120042 keyCmp ;; myFinish

/-- The registers written by `myLoc`. -/
def BL (r : ℕ) : Bool :=
  Bdir r || Bloc r || Bcmp r || decide (50100 ≤ r ∧ r ≤ 50116) || decide (r = 120170)

attribute [grind =] BL

/-- **Double identification with the stored table.**  With the model descriptor in `50000`, the
normal form in `50001`, the position in `50002`, `50003`, the table of powers at `TB` (register
`120041`, length `L` in `120042`), it leaves in `120170` a spine position `p` whose arc contains
the key of the position (as in `LocateSpec`). -/
theorem myLoc_exec (hcov : ArcCoverSpec) {P : Polygon} {c : Config}
    (hw : WordsBounded W c) (hD : LocDPre P W c) (hG : P.GoodEnv) (hW : P.n + 3 ≤ W)
    {M : Model} {N : NF} (hM : ModelDescAt c.nmem (c.nreg 50000) P.sheared M) (hGM : M.GoodModel)
    (hN : NFAt c.nmem (c.nreg 50001) N) (hNF : M.IsNF P.sheared N)
    (hx : M.ProperPos P.sheared P.n ⟨c.nreg 50002, c.nreg 50003⟩)
    (hst : ∀ j, j < N.arcs.length → M.ProperPos P.sheared P.n (N.arc j).s)
 (hTBr : c.nreg 120041 = TB) (hLr : c.nreg 120042 = L)
    (h12 : c.nreg 120012 = 0) (h11 : c.nreg 120011 = 1)
    (htab : ∀ j, j < L → c.nmem (TB + j) = 2 ^ j) (hbig : N.arcs.length < 2 ^ L)
    (hB : c.nreg 50001 + 7 ≤ TB)
    (hAB : c.nmem (c.nreg 50001 + 4) + 5 * N.arcs.length ≤ TB)
    (hSB : c.nmem (c.nreg 50001 + 6) + N.arcs.length ≤ TB) (hTW : TB + L ≤ W) :
    runs P W myLoc c (5500 * (L + 1)) c', FrameB BL c c' ∧
      c'.nreg 120170 < N.arcs.length ∧
      (¬ M.IsCut (N.F M P.sheared) (M.key P.sheared ⟨c.nreg 50002, c.nreg 50003⟩) →
        N.F M P.sheared = ∅ ∨ sideInArc (M.key P.sheared (N.arc (N.seq.getD (c'.nreg 120170) 0)).s)
          (M.key P.sheared (N.arc (N.seq.getD (c'.nreg 120170) 0)).e)
          (M.key P.sheared ⟨c.nreg 50002, c.nreg 50003⟩)) ∧
      (M.IsCut (N.F M P.sheared) (M.key P.sheared ⟨c.nreg 50002, c.nreg 50003⟩) →
        M.key P.sheared (N.arc (N.seq.getD (c'.nreg 120170) 0)).s =
            M.key P.sheared ⟨c.nreg 50002, c.nreg 50003⟩ ∨
          M.key P.sheared (N.arc (N.seq.getD (c'.nreg 120170) 0)).e =
            M.key P.sheared ⟨c.nreg 50002, c.nreg 50003⟩) := by
  set B := c.nreg 50001 with hBdef
  set_A
  have hA1 : c.nmem (B + 1) = A := hN.2.1
  have hsl : N.seq.length = A := seq_length hNF
  have hseq : ∀ i, i < A → c.nmem (SB + i) = N.seq.getD i 0 := fun i hi =>
    auto hN.2.2.2.2.2.2.2.2.1 i
  obtain ⟨hcov1, hcov2⟩ := hcov M P.sheared (N.F M P.sheared) hGM hNF.1
  obtain_c₁_7
  obtain ⟨c₂, k₂, e₂, hk₂, q⟩ : runsEq P W locSetup c₁ 14 c₂,
    (c₂.nreg 10500 = c.nreg 50002 ∧ c₂.nreg 10501 = c.nreg 50003 ∧
        c₂.nreg 10502 = c₁.nreg 10502 ∧ c₂.nreg 10503 = AB ∧ c₂.nreg 10504 = A ∧
        c₂.nreg 10505 = SB ∧ c₂.nreg 50103 = SB ∧ c₂.nreg 50104 = A) := by
    exec_block
    · omega
    · grind
    · grind
    · grind
    · grind
    · grind
    · grind
    · refine ⟨rfl, ?_⟩
      config_simp
      grind
  obtain ⟨q500, q501, q502, q503, q504, q505, q103, q104⟩ := q
  have f₂ := exec_frameB e₂ wr_locSetup
  have R₂ : agreesOn r c₂ c, Bloc r = false → Bdir r = false := by grind
  -- 3. the search
  set d := dirCode M x.edge with hd
  have_hpr
  obtain ⟨c₃, k₃, e₃, hk₃, hJ₃, hL₃, m₃, a₃, ht₃, hpre₃, hpost₃⟩ := auto tsearch_exec (keyCmp_predOK hG hW x hx.2.2 d AB A SB TB c.nmem hAB (by omega))
    _ (rT := 120041) (rL := 120042) _
    _ e₂.wb_right ⟨q500, q501, by omega, q503, q504, q505, by grind⟩ (cmpJ_stable x d AB A SB TB c.nmem)
    _ _
    _ _
    _ hTW
    fun i j hij hj hprj => by
      rw [q103, f₂.2.2.1.trans f₁.2.2.1] at hprj ⊢
      rw [q104] at hj
      exact (auto hpr i).2 (auto KeyPred.mono _ (auto seq_sorted))
  rw [q104] at ht₃ hpost₃
  rw [q103, f₂.2.2.1.trans f₁.2.2.1] at hpre₃ hpost₃
  obtain ⟨-, -, -, -, h504, -⟩ := hJ₃
  -- 4. the spine position
  set t := c₃.nreg 50105 with htdef
  have hpick := auto locate_pick _ hNF x (by
      obtain ⟨U, hU, a, b, hab⟩ := hcov1
      obtain ⟨j, hj, -⟩ := auto listed_of_isArc
      omega)
  have c12 : c₃.nreg 120012 = 0 := by
    rwd [hL₃.1,
      R₂, h12]
  have c11 : c₃.nreg 120011 = 1 := by
    rwd [hL₃.1,
      R₂, h11]
  obtain ⟨c₄, k₄, e₄, hk₄, v₄⟩ : runs P W myFinish c₃ 3 c₄,
    c₄.nreg 120170 = (if 0 < t then t - 1 else A - 1) := by
    unfold myFinish
    by_cases h0 : 0 < t
    · exact ⟨_, _, auto .ifLtN_true _ (Exec.subN e₃.wb_right _ _ _), by grind⟩
    · exact ⟨_, _, auto .ifLtN_false _ (Exec.subN e₃.wb_right _ _ _), by omega,
        by config_simp; rw [c11, h504, ite_eq_right h0]⟩
  refine ⟨c₄, _, e₁ ;; e₂ ;; e₃ ;; e₄, ?_, (FrameB.mono f₁ (by grind)).trans
        ((FrameB.mono f₂ (by grind)).trans
          ((FrameB.mono (exec_frameB e₃ (B := fun r => Bcmp r || decide (50100 ≤ r ∧ r ≤ 50116)) (by decide)) (by grind)).trans
            (auto FrameB.mono (exec_frameB e₄ (B := fun r => decide (r = 120170)) (by decide))))), ?_, ?_⟩
  · omega
  · rw [v₄]; split_ifs <;> omega
  grind
