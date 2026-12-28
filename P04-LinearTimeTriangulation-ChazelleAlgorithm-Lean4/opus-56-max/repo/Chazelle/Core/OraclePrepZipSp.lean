module

public import Chazelle.Auto
public import Chazelle.Core.OraclePrepZip

/-!
# Lemma 3.6 (WP-H), preprocessing part 12: the special zipper pairs

* `locZ`: double identification of the walk position in `50002`, `50003` (`locZ_exec`);
* `tstS d`: the flag of the key of an end of the located arc being that of a reference position
  (`110210`, `110211`), and the adjusted arc (`tstS_exec`);
* `kiS`: for the walk vertex `X` (`110220`), the located arc `j` (`110227`), the arc before
  (`110223`), the arc after (`110224`), and the sum of the two end flags (`110228`, zero iff `X`
  lies inside the arc `j`) (`kiS_exec`).
-/

namespace Chazelle.Core.OracleR

open Machine Machine.Stmt Programs SignK OracleQ
open Chazelle.Chain (sideInArc)

@[expose] public section

variable {P : Polygon} {W lo pw ph q0 Yw Yz r X : ℕ} {C : Chain} {N : NF} {V : QV} {c : Config}

/-- Double identification of the position in `50002`, `50003`. -/
def locZ : Stmt := block [.copyN 50000 120040, .copyN 50001 120014] ;; myLoc

/-- The registers written by `locZ`. -/
def BLZ (r : ℕ) : Bool := BL r || decide (50000 ≤ r ∧ r ≤ 50003)

attribute [grind =] BLZ

section
variable (hw : WordsBounded W c) (h : ZEnv P W lo C N V c)
include hw h

theorem locZ_exec
    (h2 : c.nreg 50002 = pw)
    (h3 : c.nreg 50003 = ph) (hpw : pw ≤ 2 * C.m + 6)
    (hp : C.model.ProperPos P.sheared P.n ⟨pw, ph⟩) :
    runs P W locZ c (5500 * (V.L + 1) + 2) c', FrameB BLZ c c' ∧
      c'.nreg 120170 < V.A ∧
      (¬ C.model.IsCut (N.F C.model P.sheared) (C.model.key P.sheared ⟨pw, ph⟩) →
        N.F C.model P.sheared = ∅ ∨
          sideInArc (sk C.model P.sheared N (c'.nreg 120170))
            (ek C.model P.sheared N (c'.nreg 120170)) (C.model.key P.sheared ⟨pw, ph⟩)) ∧
      (C.model.IsCut (N.F C.model P.sheared) (C.model.key P.sheared ⟨pw, ph⟩) →
        sk C.model P.sheared N (c'.nreg 120170) = C.model.key P.sheared ⟨pw, ph⟩ ∨
          ek C.model P.sheared N (c'.nreg 120170) = C.model.key P.sheared ⟨pw, ph⟩) := by
  obtain ⟨hL, -⟩ := h.mem
  have hA := hL.A
  obtain ⟨c₁, k₁, e₁, hk₁, n₁, mm₁⟩ : runsEq P W (block [.copyN 50000 120040,
      .copyN 50001 120014]) c 2 c₁,
    c₁.nreg = upd (upd c.nreg 50000 V.MD) 50001 V.NB ∧ c₁.nmem = c.nmem := by
    exec_block
    refine ⟨rfl, ?_, rfl⟩
    rw [h.rMD, h.rNB]
  have R₁ : agreesOn r c₁ c, (r < 50000 ∨ 50001 < r) :=
    fun r a => by rw [n₁]; grind
  have h₁ : ZEnv P W lo C N V c₁ := auto h.stable
  have hPW := h.hW
  have hnW := walk_n C
  have g2 : c₁.nreg 50002 = pw := by grind
  obtain ⟨c₂, k₂, e₂, hk₂, f₂, hq₂, loc1, loc2⟩ := auto myLoc_exec arcCover
    e₁.wb_right ⟨h.good, by omega, by rw [n₁]; config_simp; have := hL.md_le; omega,
      by rw [n₁, mm₁]; exact hL.chwf, C.model,
      by rw [n₁, mm₁]; exact hL.md, by omega⟩
    h.good _ (by rw [n₁, mm₁]; exact hL.md) hL.good
    (by rw [n₁, mm₁]; exact hL.nf) h.isNF _ hL.st
    h₁.rTB h₁.rL h₁.pk.zero h₁.pk.one
    (by rw [mm₁]; exact hL.tab) (by rw [← hA]; exact hL.A_lt)
    (by rw [n₁]; exact hL.NB_le) (by rw [n₁, mm₁]; config_simp; rw [← hA]; exact hL.AB_le)
    (by rw [n₁, mm₁]; config_simp; rw [← hA]; exact hL.SB_le) hL.TB_le
  rw [g2, show c₁.nreg 50003 = ph by grind] at loc1 loc2
  have fr₁ : FrameB BLZ c c₁ := auto exec_frameB
  exact ⟨c₂, _, e₁ ;; e₂, by omega, by grind,
    by omega, loc1, loc2⟩

/-- Test the end of the located arc against the reference position, adjust. -/
def tstS (d : Bool) : Stmt :=
  arcPosS ;; block [.copyN 110212 110100, .copyN 110100 110210] ;;
    posA ;; eqS ;; adjS d

/-- The registers written by `tstS`. -/
def BTS (r : ℕ) : Bool :=
  decide (110100 ≤ r ∧ r ≤ 110108) || decide (110200 ≤ r ∧ r ≤ 110202) ||
    decide (110212 ≤ r ∧ r ≤ 110214)

attribute [grind =] BTS

open Classical in
theorem tstS_exec
    (d : Bool)
    (h03 : c.nreg 110203 = q0) (hq0A : q0 < V.A) (h170 : c.nreg 120170 = q0)
    (ho : c.nreg 110204 = if d then 1 else 3) (h10 : c.nreg 110210 = Yw)
    (h11 : c.nreg 110211 = Yz) (hY6 : 6 ≤ Yw) (hY7 : Yw ≤ 2 * C.m + 6) (hYh : Yz ≤ C.P.n)
    (hYp : 0 ≤ C.model.param C.P ⟨Yw, Yz⟩ ∧ C.model.param C.P ⟨Yw, Yz⟩ < 1)
    (hYnz : nz C Yw Yz = Yz) :
    runs P W (tstS d) c 100 c', FrameB BTS c c' ∧
      c'.nreg 110213 = (if C.model.key P.sheared (endPos N d q0) =
        C.model.key P.sheared ⟨Yw, Yz⟩ then 1 else 0) ∧
      c'.nreg 110214 = adjN d V.A q0 (c'.nreg 110213) := by
  obtain ⟨hL, -⟩ := h.mem
  have hA := hL.A
  obtain ⟨hsq', hjl', hwv', hhv'⟩ := h.endPos_mem hq0A d
  obtain ⟨c₄, k₄, e₄, hk₄, f₄, v₄, v₄'⟩ := auto arcPosS_exec (P := P) hw h.rAB h.rSB h.pk.one
    h03 hq0A ho _ _
    (by have := hL.SB_le; have := hL.TB_le; rw [h.mem.2.2] at *; omega)
    (by have := hL.AB_le; have := hL.TB_le; rw [h.mem.2.1] at *; omega)
  rw [hwv'] at v₄
  rw [hhv'] at v₄'
  set w2 := (endPos N d q0).edge
  set hc2 := (endPos N d q0).hgt
  have h₄ : ZEnv P W lo C N V c₄ := auto h.stable
  have y210 : c₄.nreg 110210 = Yw := by grind
  have y211 : c₄.nreg 110211 = Yz := by grind
  obtain ⟨c₅, k₅, e₅, hk₅, n₅⟩ : runsEq P W (block [.copyN 110212 110100,
      .copyN 110100 110210]) c₄ 2 c₅,
    c₅.nreg = upd (upd c₄.nreg 110212 w2) 110100 Yw := by
    have w₄ := e₄.wb_right
    exec_block
    grind
  have hm₅ :=
    (auto exec_frameB e₅ (B := fun r => decide (r = 110212 ∨ r = 110100))).2.2.1
  have R₅ : keeps c₅ c₄ [110212, 110100] := fun r a b => by
    rw [n₅, auto upd_other, auto upd_other]
  have h₅ : ZEnv P W lo C N V c₅ := auto h₄.stable
  have hPW := h.hW
  obtain ⟨c₆, k₆, e₆, hk₆, f₆, -, rest₆⟩ := auto posA_exec (P := P) e₅.wb_right h₅.pk C.one_le h.m_lt h.s_lt (C.sideS_lt C.sideBeta) (rT_lt C)
  have x101 : c₅.nreg 110101 = hc2 := by grind
  rw [show c₅.nreg 110100 = Yw by rw [n₅]; config_simp, x101] at rest₆
  obtain ⟨-, z₆, -⟩ := rest₆ hY7
  have z₆' : c₆.nreg 110103 = nz C Yw hc2 := by rw [z₆, ← nzN_eq, h.Qn]
  obtain ⟨c₇, k₇, e₇, hk₇, f₇, v₇⟩ := auto eqS_exec (P := P) e₆.wb_right
  have x212 : c₆.nreg 110212 = w2 := by rwd [f₆.1, n₅]; config_simp
  have g170 : c₇.nreg 120170 = q0 := by
    rwd [f₇.1, f₆.1, R₅,
      f₄.1, h170]
  have h₇ : ZEnv P W lo C N V c₇ := auto h₅.stable fun r hr => by
      grind
  obtain ⟨c₈, k₈, e₈, hk₈, f₈, v₈⟩ := auto adjS_exec (P := P) e₇.wb_right d h₇.pk.one h₇.pk.zero h₇.rA
    _ (by
      have a := hL.SB_le; have b := hL.TB_le; have c' := hL.A_lt
      rcases Nat.eq_zero_or_pos V.L with h0 | h0
      all_goals grind)
  have hkeq : C.model.key P.sheared (endPos N d q0) = C.model.key P.sheared ⟨Yw, Yz⟩ ↔
      (w2 = Yw ∧ nz C Yw hc2 = Yz) := by
    obtain ⟨hw72, hh2, hp02, hp12⟩ := auto h.arcEnd (j := sj N q0) _ d
    rw [show (if d then (N.arc (sj N q0)).s else (N.arc (sj N q0)).e) = endPos N d q0 by
        unfold endPos; rfl] at hw72 hh2 hp02 hp12
    have := key_eq_iff C h.hD (w2 := w2) hY6 hY7 hYh
      hh2 hYp ⟨hp02, hp12⟩
    rw [hYnz] at this
    rw [← this, ← h.CQ]
  refine ⟨c₈, _, e₄ ;; e₅ ;; e₆ ;; e₇ ;; e₈, by omega, ?_, ?_, ?_⟩
  · refine (FrameB.mono f₄ fun r hr => ?_).trans ((exec_frameB e₅ (by decide)).trans ((FrameB.mono f₆ (by grind)).trans
      ((FrameB.mono f₇ (by grind)).trans (auto FrameB.mono))))
    all_goals
      simp only [BPA, decide_eq_true_eq] at hr
      simp only [BTS, Bool.or_eq_true, decide_eq_true_eq]
      omega
  all_goals grind

end

/-- **The analysis of a walk vertex `X`** (in `110220`). -/
def kiS : Stmt :=
  block [.copyN 50002 110220, .constN 50003 0, .copyN 110210 110220, .constN 110211 0] ;;
    locZ ;; block [.copyN 110203 120170, .copyN 110204 120011] ;;
      tstS true ;; block [.copyN 110223 110214, .copyN 110225 110213,
          .copyN 110204 110205] ;;
        tstS false ;; block [.copyN 110224 110214, .addN 110228 110225 110213,
          .copyN 110227 120170]

/-- The registers written by `kiS`. -/
def BKI (r : ℕ) : Bool := BLZ r || BTS r || decide (110203 ≤ r ∧ r ≤ 110204) ||
  decide (110210 ≤ r ∧ r ≤ 110211) || decide (110223 ≤ r ∧ r ≤ 110228)

attribute [grind =] BKI

theorem BKI_keep (h : ZKeep r = true ∨ (110229 ≤ r ∧ r ≤ 110299)) : BKI r = false := by
  grind

open Classical in
theorem kiS_exec
    (hw : WordsBounded W c) (h : ZEnv P W lo C N V c) (hX : c.nreg 110220 = X)
    (h6 : 6 ≤ X) (h7 : X ≤ 2 * C.m + 6) :
    runs P W kiS c (5500 * (V.L + 1) + 250) c', FrameB BKI c c' ∧
      c'.nreg 110227 < V.A ∧ c'.nreg 110223 < V.A ∧ c'.nreg 110224 < V.A ∧
      c'.nreg 110228 ≤ 2 ∧ ((N.F C.model P.sheared).Nonempty →
        Before C P.sheared N (c'.nreg 110223) X ∧ After C P.sheared N (c'.nreg 110224) X ∧
        (c'.nreg 110228 = 0 ↔ sideInArc (sk C.model P.sheared N (c'.nreg 110227))
          (ek C.model P.sheared N (c'.nreg 110227)) X) ∧
        ∀ q, q < V.A → sideInArc (sk C.model P.sheared N q) (ek C.model P.sheared N q) X →
          q = c'.nreg 110227) := by
  obtain ⟨hL, -⟩ := h.mem
  have hA := hL.A
  have hQ := h.CQ
  have hkX : C.model.key P.sheared ⟨X, 0⟩ = X := by exact key_zero C X
  have hp0 : C.model.param C.P ⟨X, 0⟩ = 0 := by simp [Model.param]
  -- 1. the copies
  obtain ⟨c₁, k₁, e₁, hk₁, n₁, mm₁⟩ : runsEq P W (block [.copyN 50002 110220,
      .constN 50003 0, .copyN 110210 110220, .constN 110211 0]) c 4 c₁,
    c₁.nreg = upd (upd (upd (upd c.nreg 50002 X) 50003 0) 110210 X) 110211 0 ∧
      c₁.nmem = c.nmem := by
    exec_block
    all_goals grind
  have fr₁ : FrameB BKI c c₁ := auto exec_frameB
  have h₁ : ZEnv P W lo C N V c₁ := auto h.stable
  -- 2. the double identification
  obtain ⟨c₂, k₂, e₂, hk₂, f₂, hq₂, loc1, loc2⟩ := locZ_exec e₁.wb_right h₁
    (by rw [n₁]; config_simp) (by rw [n₁]; config_simp) h7
    ⟨by grind, by grind, Nat.zero_le _⟩
  rw [hkX] at loc1 loc2
  obtain ⟨q0, hq0d⟩ : ∃ q0, c₂.nreg 120170 = q0 := by grind
  rw [hq0d] at hq₂ loc1 loc2
  have h₂ : ZEnv P W lo C N V c₂ := auto h₁.stable
  -- 3. the copies
  obtain ⟨c₃, k₃, e₃, hk₃, n₃⟩ : runsEq P W (block [.copyN 110203 120170,
      .copyN 110204 120011]) c₂ 2 c₃,
    c₃.nreg = upd (upd c₂.nreg 110203 q0) 110204 1 := by
    have w₂ := e₂.wb_right
    exec_block
    refine ⟨rfl, ?_⟩
    rw [hq0d, h₂.pk.one]
  have fr₃ : FrameB BKI c₂ c₃ := auto exec_frameB
  have h₃ : ZEnv P W lo C N V c₃ := auto h₂.stable
  have R₂₃ : keeps c₃ c₂ [110203, 110204] := fun r a b => by
    rw [n₃, auto upd_other, auto upd_other]
  have R₁₂ := f₂.1
  have g10 : c₃.nreg 110210 = X := by
    rwd [R₂₃, R₁₂, n₁]
    config_simp
  have g11 : c₃.nreg 110211 = 0 := by
    rwd [R₂₃, R₁₂, n₁]
    config_simp
  have hq0A := hq₂
  have hnz0 : nz C X 0 = 0 := by unfold nz; simp
  -- 4. the start
  obtain ⟨c₄, k₄, e₄, hk₄, f₄, s₄, a₄⟩ := auto tstS_exec e₃.wb_right h₃ true
    (by rw [n₃]; config_simp) hq0A _
    (by rw [n₃]; grind) g10 g11 h6 h7 (Nat.zero_le _)
  rw [hkX] at s₄
  have h₄ : ZEnv P W lo C N V c₄ := auto h₃.stable
  -- 5. the copies
  obtain ⟨c₅, k₅, e₅, hk₅, n₅⟩ : runsEq P W (block [.copyN 110223 110214,
      .copyN 110225 110213, .copyN 110204 110205]) c₄ 3 c₅,
    c₅.nreg = upd (upd (upd c₄.nreg 110223 (c₄.nreg 110214)) 110225 (c₄.nreg 110213)) 110204 3 := by
    have w₄ := e₄.wb_right
    exec_block
    refine ⟨rfl, ?_⟩
    rw [h₄.r3]
  have fr₅ : FrameB BKI c₄ c₅ := auto exec_frameB
  have h₅ := auto h₄.stable fun r hr => fr₅.1 r (BKI_keep (Or.inl hr))
  have R₄₅ : keeps c₅ c₄ [110223, 110225, 110204] := fun r a b c' => by
    rw [n₅, auto upd_other, auto upd_other, auto upd_other]
  -- 6. the end
  obtain ⟨c₆, k₆, e₆, hk₆, f₆, s₆, a₆⟩ := auto tstS_exec e₅.wb_right h₅ false
    (by rwd [R₄₅, f₄.1, n₃]; config_simp)
    hq0A _
    (by rw [n₅]; grind)
    _
    _
    h6 h7 (Nat.zero_le _)
  rw [hkX] at s₆
  -- 7. the results
  obtain ⟨c₇, k₇, e₇, hk₇, n₇⟩ : runsEq P W (block [.copyN 110224 110214,
      .addN 110228 110225 110213, .copyN 110227 120170]) c₆ 3 c₇,
    c₇.nreg = upd (upd (upd c₆.nreg 110224 (c₆.nreg 110214)) 110228
        (c₆.nreg 110225 + c₆.nreg 110213)) 110227 (c₆.nreg 120170) := by
    have w₆ := e₆.wb_right
    have b1 : c₆.nreg 110225 ≤ 1 := by
      rwd [f₆.1, n₅]; grind
    have hWW := h.hW
    exec_block
    all_goals grind
  have ex : Exec P W kiS c c₇ _ :=
    e₁ ;; e₂ ;; e₃ ;; e₄ ;; e₅ ;; e₆ ;; e₇
  have fr₇ : FrameB BKI c₆ c₇ := auto exec_frameB
  have g170 : c₆.nreg 120170 = q0 := by
    grind
  have v227 : c₇.nreg 110227 = q0 := by rw [n₇]; grind
  have v223 : c₇.nreg 110223 = adjN true V.A q0 (c₄.nreg 110213) := by
    rw [n₇]; config_simp; rwd [f₆.1, n₅]; grind
  have v224 : c₇.nreg 110224 = adjN false V.A q0 (c₆.nreg 110213) := by
    rw [n₇]; grind
  have v228 : c₇.nreg 110228 = c₄.nreg 110213 + c₆.nreg 110213 := by
    rw [n₇]; config_simp; rwd [f₆.1, n₅]; config_simp
  have hadjlt : ∀ d e, adjN d V.A q0 e < V.A := fun d e => by
    unfold adjN; split_ifs
    · exact predP_lt hq0A
    · exact succP_lt hq0A
    omega
  have v228b : c₇.nreg 110228 ≤ 2 := by
    rw [v228, s₄, s₆]; split_ifs <;> omega
  refine ⟨c₇, _, ex, by omega, ?_, by omega, by grind,
    by grind, v228b, fun hne => ?_⟩
  · grind
  · have hN := h.isNF
    have hP := h.simple
    have hq0N : q0 < N.arcs.length := by omega
    have hl1 : ¬ C.model.IsCut (N.F C.model P.sheared) X →
        sideInArc (sk C.model P.sheared N q0) (ek C.model P.sheared N q0) X :=
      fun hc' => by
        rcases loc1 hc' with h0 | h0
        · exact absurd h0 (Set.nonempty_iff_ne_empty.1 hne)
        omega
    have hsk : C.model.key P.sheared (endPos N true q0) = sk C.model P.sheared N q0 := by
      rfl
    have hek : C.model.key P.sheared (endPos N false q0) = ek C.model P.sheared N q0 := by
      rfl
    rw [hsk] at s₄
    rw [hek] at s₆
    refine ⟨?_, ?_, ?_, fun q hq hin => ?_⟩
    · rw [v223, s₄]
      convert auto before_of_loc using 1
      grind [adjN]
    · rw [v224, s₆]
      convert auto after_of_loc using 1
      grind [adjN]
    · grind [sideInArc]
    · rw [v227]
      exact auto interior_unique hN (auto Or.inl) hne _ hq0N hin (hl1 (not_cut_of_int hN hne (by omega) hin))
