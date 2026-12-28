module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.GranPzExec

/-!
# WP-F, init part 4: the ring position of a chord end

`posStmt` is double identification (`NFLoc.locStmt locDir`) stopped after the binary search:
for a query position `x` (in `lr 2`, `lr 3`) with a nonzero height code whose key is a cut of
the normal form `N`, the partition point `t` of the search is one past the position `j` of the
sequence table with start key `key x`; `posStmt` leaves `j = t - 1` in `r116` (`pos_exec`).
-/

namespace Chazelle.Core.Gran

open Machine Programs SignK SearchR WalkKey NFLoc

@[expose] public section

variable {M : Model} {Q P : Polygon} {N : NF} {t W : ℕ}

/-- **The position of a cut key** in the sequence table: one past it in `lr 105`. -/
def posStmt : Stmt := locDir ;; locSetup ;; searchStmt keyCmp

/-- The partition point is one past the position of the key. -/
theorem pos_pick (hNF : M.IsNF Q N) (hne : (N.F M Q).Nonempty)
    (hGM : M.GoodModel) {x : WPos} (hx1 : x.hgt ≠ 0) (hcut : M.IsCut (N.F M Q) (M.key Q x))
 (ht : t ≤ N.arcs.length)
    (hpre : ∀ i, i < t → KeyPred M Q x (N.arc (N.seq.getD i 0)).s)
    (hpost : t < N.arcs.length → ¬ KeyPred M Q x (N.arc (N.seq.getD t 0)).s) :
    0 < t ∧ t - 1 < N.arcs.length ∧ pk M Q N (t - 1) = M.key Q x := by
  obtain ⟨j, hj, hjk⟩ := auto cut_pk
  have kp : ∀ i, KeyPred M Q x (N.arc (N.seq.getD i 0)).s ↔ pk M Q N i ≤ M.key Q x := by
    grind [KeyPred, pk]
  have htj : t = j + 1 := by
    by_contra hne'
    rcases Nat.lt_or_gt_of_ne hne' with h | h
    · -- `t ≤ j`
      have := hpost (by omega)
      rw [kp] at this
      apply this
      rw [← hjk]
      rcases Nat.lt_or_eq_of_le (show t ≤ j by omega) with h' | h'
      · exact (auto pk_strict).le
      grind
    · have := (kp _).1 (hpre (j + 1) h)
      rw [← hjk] at this
      exact absurd this (not_le.2 (auto pk_strict hNF hne (Nat.lt_succ_self j)))
  grind

theorem pos_exec {c : Config} (hw : WordsBounded W c)
    (hD : LocDPre P W c) (hG : P.GoodEnv) (hW : P.n + 3 ≤ W)
 (hM : ModelDescAt c.nmem (c.nreg 50000) P.sheared M) (hGM : M.GoodModel)
    (hN : NFAt c.nmem (c.nreg 50001) N) (hNF : M.IsNF P.sheared N) (hne : (N.F M P.sheared).Nonempty)
    (hx : M.ProperPos P.sheared P.n ⟨c.nreg 50002, c.nreg 50003⟩) (hx1 : c.nreg 50003 ≠ 0)
    (hcut : M.IsCut (N.F M P.sheared) (M.key P.sheared ⟨c.nreg 50002, c.nreg 50003⟩))
    (hst : ∀ j, j < N.arcs.length → M.ProperPos P.sheared P.n (N.arc j).s)
    (hB : c.nreg 50001 + 7 ≤ c.nreg ALLOC)
    (hAB : c.nmem (c.nreg 50001 + 4) + 5 * N.arcs.length ≤ c.nreg ALLOC)
    (hSB : c.nmem (c.nreg 50001 + 6) + N.arcs.length ≤ c.nreg ALLOC)
    (hroom : c.nreg ALLOC + locCost 5100 N.arcs.length ≤ W) :
    ∃ c' k, Exec P W posStmt c c' k ∧ k ≤ locCost 5100 N.arcs.length ∧
      Frame {bLocate, bSign} c c' k ∧ 0 < c'.nreg 50105 ∧ c'.nreg 50105 - 1 < N.arcs.length ∧
      pk M P.sheared N (c'.nreg 50105 - 1) = M.key P.sheared ⟨c.nreg 50002, c.nreg 50003⟩ := by
  set B := c.nreg 50001 with hBdef
  set_A
  set A₀ := c.nreg ALLOC with hA₀
  have hA1 : c.nmem (B + 1) = A := hN.2.1
  have hsl : N.seq.length = A := seq_length hNF
  have hseq : ∀ i, i < A → c.nmem (SB + i) = N.seq.getD i 0 := fun i hi =>
    auto hN.2.2.2.2.2.2.2.2.1 i
  obtain_c₁_7
  have al₁ : c₁.nreg ALLOC = A₀ := by grind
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
  have al₂ : c₂.nreg ALLOC = A₀ := by grind
  set d := dirCode M x.edge with hd
  have_hpr
  obtain ⟨c₃, k₃, e₃, hk₃, hJ₃, hF₃, ht₃, hpre₃, hpost₃⟩ := searchStmt_exec (keyCmp_predOK hG hW x hx.2.2 d AB A SB A₀ c.nmem hAB (by omega))
    (by decide) e₂.wb_right ⟨q500, q501, by omega, q503, q504, q505, by grind⟩ (by rw [al₂]; exact cmpJ_stable x d AB A SB A₀ c.nmem)
    (by omega)
    (fun i j hij hj hprj => by
      rw [q103, f₂.2.2.1.trans f₁.2.2.1] at hprj ⊢
      rw [q104] at hj
      exact (auto hpr i).2 (auto KeyPred.mono _ (auto seq_sorted)))
    (by grind)
  rw [q104] at ht₃ hk₃ hpost₃
  rw [q103, f₂.2.2.1.trans f₁.2.2.1] at hpre₃ hpost₃
  set t := c₃.nreg 50105 with htdef
  obtain ⟨Chain.tpos, tlt, tpk⟩ := auto pos_pick hNF hne hGM hx1 hcut ht₃
  refine ⟨_, k₁ + (k₂ + k₃), e₁ ;; e₂ ;; e₃, ?_,
    ((frame_of_frameB f₁ Bdir_band k₁).trans ((frame_of_frameB f₂ Bloc_band k₂).trans hF₃)).mono (by simp) le_rfl, Chain.tpos, tlt, tpk⟩
  grind
