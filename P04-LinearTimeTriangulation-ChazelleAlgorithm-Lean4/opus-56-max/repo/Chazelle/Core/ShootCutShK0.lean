module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.ShootCutShP0

/-!
# WP-G, part 48: shooting at a kind-0 piece

`pieceK0`: the piece from `x` (`140250`, `140251`) to `y` (`140252`, `140253`) of the walk of
`chainModel C` (`n = 2m + 7` in `140334`), segment by segment (`edgeH`), each answer merged into
the best answer (`mrg`).  Loop registers: `140330` the segment index `d`, `140331` the last
index `D`, `140332 = D + 1`, `140333` the walk edge of segment `d`.
-/

namespace Chazelle.Core.ShootCut

open Machine Machine.Stmt Programs SignK

@[expose] public section

variable {c c' : Config} {b n sE eE d D j : ℕ} {S S' S₀ : Set Point} {x y : WPos}

/-- The set-up: `D`, `D + 1`, `d = 0`, the first edge. -/
def k0Init : Stmt :=
  .ifLtN 140252 140250 (block [.subN 140331 140334 140250, .addN 140331 140331 140252])
      (.instr (.subN 140331 140252 140250)) ;;
    block [.addN 140332 140331 K1, .constN 140330 0, .copyN 140333 140250]

/-- The ends of segment `d`. -/
def setUV : Stmt :=
  block [.copyN 140262 140333, .copyN 140263 140333] ;;
    .ifLtN 140330 K1 (.instr (.copyN 140264 140251)) (.instr (.constN 140264 0)) ;;
      .ifLtN 140330 140331
        (.instr (.addN 140265 140333 K1) ;;
          .ifLtN 140265 140334 .skip (.instr (.constN 140265 0)) ;;
            .instr (.constN 140266 0))
        (block [.copyN 140265 140252, .copyN 140266 140253])

/-- The next segment. -/
def adv : Stmt :=
  block [.addN 140330 140330 K1, .addN 140333 140333 K1] ;;
    .ifLtN 140333 140334 .skip (.instr (.constN 140333 0))

/-- **A kind-0 piece.** -/
def pieceK0 : Stmt :=
  k0Init ;; .whileLtN 140330 140332 (setUV ;; edgeH ;; mrg ;; adv)

/-- The registers written by `pieceK0`. -/
def Bk0 (r : ℕ) : Bool := Bedge r || Bmrg r || decide (140330 ≤ r ∧ r < 140334)

attribute [grind =] Bk0

theorem Bk0_env (r : ℕ) (h : envR r) : Bk0 r = false := by
  grind

variable {P : Polygon} {W : ℕ} {H : Host} {C : Chain} {z : Point} {σ : ℝ}

section
variable (h : CandAt P C c b S z σ)
include h

theorem CandAt.keep
    (hk : ∀ j, j < 7 → c'.nreg (b + j) = c.nreg (b + j)) : CandAt P C c' b S z σ := by
  have h0 := auto hk 0
  simp only [Nat.add_zero] at h0
  obtain ⟨hb, hn, hy⟩ := h
  refine_h1
  obtain ⟨x, a, f, p, n, q⟩ := auto hy
  rwd [hk, hk]
  exact ⟨x, auto absRec_copy', f, p, n, q⟩

theorem CandAt.of_eq
    (hS : S = S') : CandAt P C c b S' z σ := hS ▸ h

end

/-! ## The set-up -/

theorem k0Init_exec (c : Config) (hw : WordsBounded W c) (h1 : c.nreg K1 = 1)
    (h34 : c.nreg 140334 = n) (h50 : c.nreg 140250 = sE) (h52 : c.nreg 140252 = eE)
    (hs : sE < n) (he : eE < n) (hnW : n + 1 ≤ W) :
    runs P W k0Init c 8 c', c'.nreg 140330 = 0 ∧
      c'.nreg 140331 = pcD n sE eE ∧ c'.nreg 140332 = pcD n sE eE + 1 ∧
      c'.nreg 140333 = sE ∧ (agreesOn r c' c, (r < 140330 ∨ 140334 ≤ r)) ∧
      c'.nmem = c.nmem ∧ sameRest c' c := by
  obtain ⟨c₂, k₂, e₂, hk₂⟩ : runs P W (.ifLtN 140252 140250
      (block [.subN 140331 140334 140250, .addN 140331 140331 140252])
      (.instr (.subN 140331 140252 140250))) c 4 c₂,
    c₂.nreg 140331 = pcD n sE eE ∧
      keeps c₂ c [140331] ∧ c₂ = { c with nreg := c₂.nreg } := by
    unfold pcD
    by_cases hl : eE < sE
    · obtain ⟨c₁, k₁, e₁, hk₁, q31, r₁, m₁⟩ : runsEq P W (block [.subN 140331 140334 140250,
          .addN 140331 140331 140252]) c 2 c₁,
      c₁.nreg 140331 = n - sE + eE ∧
          keeps c₁ c [140331] ∧ c₁ = { c with nreg := c₁.nreg } := by
        exec_block
        all_goals grind
      refine ⟨c₁, _, auto .ifLtN_true, by omega, ?_, r₁, m₁⟩
      rw [q31, auto Nat.mod_eq_of_lt]; omega
    · refine ⟨_, _, auto .ifLtN_false _ (auto Exec.subN), by norm_num,
        ?_, by grind, rfl⟩
      simp only [upd_same]
      rwd [h52, h50, show eE + n - sE = (eE - sE) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt]
  have w₂ := e₂.wb_right
  have hD : pcD n sE eE < n := auto Nat.mod_lt
  obtain ⟨c₃, k₃, e₃, hk₃, q32, q30, q33, r₃⟩ : runsEq P W (block [.addN 140332 140331 K1,
      .constN 140330 0, .copyN 140333 140250]) c₂ 3 c₃,
    c₃.nreg 140332 = pcD n sE eE + 1 ∧ c₃.nreg 140330 = 0 ∧ c₃.nreg 140333 = sE ∧
      keeps c₃ c₂ [140332, 140330, 140333] ∧
      c₃ = { c₂ with nreg := c₃.nreg } := by
    exec_block
    all_goals grind
  refine ⟨c₃, _, e₂ ;; e₃, by omega, q30, ?_, q32, q33, by grind, ?_, ?_, ?_, ?_⟩
  all_goals grind

/-! ## One segment's ends, and the next segment -/

theorem wr_setUV : wr (fun r => decide (140262 ≤ r ∧ r < 140267)) setUV = true := by decide

theorem setUV_exec (c : Config) (hw : WordsBounded W c) (h1 : c.nreg K1 = 1)
 (h30 : c.nreg 140330 = d) (h31 : c.nreg 140331 = D)
    (h33 : c.nreg 140333 = pcEdge n x.edge d) (h34 : c.nreg 140334 = n)
    (h50 : c.nreg 140250 = x.edge) (h51 : c.nreg 140251 = x.hgt) (h52 : c.nreg 140252 = y.edge)
    (h53 : c.nreg 140253 = y.hgt) (hxn : x.edge < n) (hdD : d ≤ D) (hnW : n + 1 ≤ W) :
    runs P W setUV c 12 c', c'.nreg 140262 = pcEdge n x.edge d ∧
      c'.nreg 140263 = (pcU n x d).edge ∧ c'.nreg 140264 = (pcU n x d).hgt ∧
      c'.nreg 140265 = (pcV n x y D d).edge ∧ c'.nreg 140266 = (pcV n x y D d).hgt ∧
      FrameB (fun r => decide (140262 ≤ r ∧ r < 140267)) c c' := by
  have hj : pcEdge n x.edge d < n := auto pcEdge_lt _ d
  have e0 : pcEdge n x.edge 0 = x.edge := by
    unfold pcEdge; rw [Nat.add_zero, Nat.mod_eq_of_lt hxn]
  -- the edge and `U.edge`
  have ea := Exec.copyN (P := P) hw 140262 140333
  have eb := Exec.copyN (P := P) ea.wb_right 140263 140333
  set c₁ := ({ ({ c with nreg := upd c.nreg 140262 (c.nreg 140333) } : Config) with
    nreg := upd (upd c.nreg 140262 (c.nreg 140333)) 140263
      (upd c.nreg 140262 (c.nreg 140333) 140333) }) with hc₁
  have q62 : c₁.nreg 140262 = pcEdge n x.edge d := by grind
  have q63 : c₁.nreg 140263 = pcEdge n x.edge d := by grind
  have p30 : c₁.nreg 140330 = d := by grind
  have pK : c₁.nreg K1 = 1 := by grind
  -- `U.hgt`
  obtain ⟨c₂, k₂, e₂, hk₂⟩ : runs P W (.ifLtN 140330 K1
      (.instr (.copyN 140264 140251)) (.instr (.constN 140264 0))) c₁ 3 c₂,
    c₂.nreg 140264 = (pcU n x d).hgt ∧ keeps c₂ c₁ [140264] := by
    by_cases h0 : d = 0
    · refine ⟨_, _, auto .ifLtN_true _ (Exec.copyN (Exec.block_cons ea (Exec.block_cons eb (Exec.block_nil eb.wb_right))).wb_right _ _), by norm_num, ?_,
        by grind⟩
      grind [pcU]
    · refine ⟨_, _, auto .ifLtN_false _ (Exec.constN (Exec.block_cons ea (Exec.block_cons eb (Exec.block_nil eb.wb_right))).wb_right _ _ (Nat.zero_le _)),
        by norm_num, ?_,
        by grind⟩
      grind [pcU]
  have q30 : c₂.nreg 140330 = d := by grind
  have q31 : c₂.nreg 140331 = D := by grind
  have q33 : c₂.nreg 140333 = pcEdge n x.edge d := by
    grind
  have q34 : c₂.nreg 140334 = n := by grind
  have qK : c₂.nreg K1 = 1 := by grind
  -- `V`
  obtain ⟨c₃, k₃, e₃, hk₃, v5, v6, g₃⟩ : ∃ c₃ k₃, Exec P W (.ifLtN 140330 140331
      (.instr (.addN 140265 140333 K1) ;;
        .ifLtN 140265 140334 .skip (.instr (.constN 140265 0)) ;;
          .instr (.constN 140266 0))
      (block [.copyN 140265 140252, .copyN 140266 140253])) c₂ c₃ k₃ ∧ k₃ ≤ 6 ∧
      c₃.nreg 140265 = (pcV n x y D d).edge ∧ c₃.nreg 140266 = (pcV n x y D d).hgt ∧
      keeps c₃ c₂ [140265, 140266] := by
    by_cases hD : d < D
    · have ea := auto Exec.addN (P := P) e₂.wb_right 140265 140333 K1
      set ca := { c₂ with nreg := upd c₂.nreg 140265 (c₂.nreg 140333 + c₂.nreg K1) }
        with hca
      have a65 : ca.nreg 140265 = pcEdge n x.edge d + 1 := by grind
      have a34 : ca.nreg 140334 = n := by grind
      have ga : keeps ca c₂ [140265] := by grind
      obtain ⟨cb, kb, eb, hkb, b65, gb⟩ : runs P W (.ifLtN 140265 140334 .skip
          (.instr (.constN 140265 0))) ca 3 cb,
        cb.nreg 140265 = (pcEdge n x.edge d + 1) % n ∧
          keeps cb ca [140265] := by
        by_cases hl : pcEdge n x.edge d + 1 < n
        · exact ⟨ca, _, auto .ifLtN_true _ (.skip ea.wb_right),
            by norm_num, by rw [a65, Nat.mod_eq_of_lt hl], by omega⟩
        · refine ⟨_, _, auto .ifLtN_false _
            (Exec.constN ea.wb_right _ _ (Nat.zero_le _)), by norm_num, ?_,
            by grind⟩
          simp only [Config.nreg_mk, upd_same]
          rw [show pcEdge n x.edge d + 1 = n by omega, Nat.mod_self]
      refine ⟨_, _, auto .ifLtN_true _ (ea ;; eb ;; Exec.constN eb.wb_right 140266 0 (Nat.zero_le _)), by omega,
        ?_, ?_, by grind⟩
      · simp only [Config.nreg_mk, upd_other _ _ _ (by decide : 140265 ≠ 140266)]
        rw [b65]; simp [pcV, show d ≠ D by omega, pcEdge_succ]
      all_goals grind [pcV]
    · have ea := Exec.copyN (P := P) e₂.wb_right 140265 140252
      have eb := Exec.copyN (P := P) ea.wb_right 140266 140253
      refine ⟨_, _, auto .ifLtN_false _
        (Exec.block_cons ea (Exec.block_cons eb (Exec.block_nil eb.wb_right))), by norm_num,
        ?_, ?_, by grind⟩
      all_goals grind [pcV]
  refine ⟨c₃, _, Exec.block_cons ea (Exec.block_cons eb (Exec.block_nil eb.wb_right)) ;; e₂ ;; e₃, by omega, ?_, ?_, ?_, v5, v6, exec_frameB (Exec.block_cons ea (Exec.block_cons eb (Exec.block_nil eb.wb_right)) ;; e₂ ;; e₃) wr_setUV⟩
  all_goals grind [pcU]

theorem wr_adv : wr (fun r => r == 140330 || r == 140333) adv = true := by decide

theorem adv_exec (c : Config) (hw : WordsBounded W c) (h1 : c.nreg K1 = 1)
    (h30 : c.nreg 140330 = d) (h33 : c.nreg 140333 = j) (h34 : c.nreg 140334 = n) (hj : j < n)
    (hW : d + 1 ≤ W) (hnW : n + 1 ≤ W) :
    runs P W adv c 5 c', c'.nreg 140330 = d + 1 ∧
      c'.nreg 140333 = (j + 1) % n ∧ FrameB (fun r => r == 140330 || r == 140333) c c' := by
  have ea := auto Exec.addN (P := P) hw 140330 140330 K1
  have eb := auto Exec.addN (P := P) ea.wb_right 140333 140333 K1
  set c₁ := ({ ({ c with nreg := upd c.nreg 140330 (c.nreg 140330 + c.nreg K1) } : Config) with
    nreg := upd (upd c.nreg 140330 (c.nreg 140330 + c.nreg K1)) 140333
      (upd c.nreg 140330 (c.nreg 140330 + c.nreg K1) 140333 +
        upd c.nreg 140330 (c.nreg 140330 + c.nreg K1) K1) }) with hc₁
  have q33 : c₁.nreg 140333 = j + 1 := by grind
  have q34 : c₁.nreg 140334 = n := by grind
  obtain ⟨c₂, k₂, e₂, hk₂, v33, v30⟩ : runs P W (.ifLtN 140333 140334 .skip
      (.instr (.constN 140333 0))) c₁ 3 c₂,
    c₂.nreg 140333 = (j + 1) % n ∧
      c₂.nreg 140330 = d + 1 := by
    by_cases hl : j + 1 < n
    · exact ⟨c₁, _, auto .ifLtN_true _ (.skip (Exec.block_cons ea (Exec.block_cons eb (Exec.block_nil eb.wb_right))).wb_right), by norm_num,
        by rw [q33, Nat.mod_eq_of_lt hl], by grind⟩
    · refine ⟨_, _, auto .ifLtN_false _ (Exec.constN (Exec.block_cons ea (Exec.block_cons eb (Exec.block_nil eb.wb_right))).wb_right _ _
        (Nat.zero_le _)), by norm_num, ?_, by grind⟩
      simp only [Config.nreg_mk, upd_same]
      rw [show j + 1 = n by omega, Nat.mod_self]
  exact ⟨c₂, _, Exec.block_cons ea (Exec.block_cons eb (Exec.block_nil eb.wb_right)) ;; e₂, by omega, v30, v33, exec_frameB (Exec.block_cons ea (Exec.block_cons eb (Exec.block_nil eb.wb_right)) ;; e₂) wr_adv⟩

/-! ## The loop -/

theorem Bmrg_env (r : ℕ) (h : envR r) : Bmrg r = false := by
  grind

/-- The loop invariant of `pieceK0`. -/
def K0Inv (P : Polygon) (W : ℕ) (H : Host) (C : Chain) (z : Point) (σ : ℝ) (x y : WPos)
    (S₀ : Set Point) (A : ℕ) (c₀ c : Config) : Prop :=
  WordsBounded W c ∧ ShEnv P W H C z σ c ∧ ∃ d, d ≤ pcD (2 * C.m + 7) x.edge y.edge + 1 ∧
    c.nreg 140330 = d ∧ c.nreg 140331 = pcD (2 * C.m + 7) x.edge y.edge ∧
    c.nreg 140332 = pcD (2 * C.m + 7) x.edge y.edge + 1 ∧
    c.nreg 140333 = pcEdge (2 * C.m + 7) x.edge d ∧ c.nreg 140334 = 2 * C.m + 7 ∧
    c.nreg 140250 = x.edge ∧ c.nreg 140251 = x.hgt ∧ c.nreg 140252 = y.edge ∧
    c.nreg 140253 = y.hgt ∧ CandAt P C c 140210 (S₀ ∪ segSet C P.sheared x y d) z σ ∧
    c.nreg ALLOC = A ∧ FrameB Bk0 c₀ c

theorem pieceK0_exec (c : Config) (hw : WordsBounded W c) (E : ShEnv P W H C z σ c)
 (h50 : c.nreg 140250 = x.edge) (h51 : c.nreg 140251 = x.hgt)
    (h52 : c.nreg 140252 = y.edge) (h53 : c.nreg 140253 = y.hgt)
    (h34 : c.nreg 140334 = 2 * C.m + 7)
    (hx : C.model.ProperPos P.sheared P.n x) (hy : C.model.ProperPos P.sheared P.n y)
    (hxn : x.edge < 2 * C.m + 7) (hyn : y.edge < 2 * C.m + 7)
    (hwt : C.model.arcWt (C.model.key P.sheared x)
      (C.model.key P.sheared y) ≤ 1)
    (hxe : x.hgt = 0 ∨ |(C.model.pos P.sheared x).2| < C.radius)
    (hye : y.hgt = 0 ∨ |(C.model.pos P.sheared y).2| < C.radius)
    (hz : z ∉ C.model.arcSet (C.model.key P.sheared x) (C.model.key P.sheared y))
 (hB : CandAt P C c 140210 S₀ z σ) (hnW : (2 * C.m + 7) + 1 ≤ W)
    (hroom : c.nreg ALLOC + 600000 ≤ W) :
    runs P W pieceK0 c 600000 c',
      CandAt P C c' 140210 (S₀ ∪ C.model.arcSet (C.model.key P.sheared x)
        (C.model.key P.sheared y)) z σ ∧ FrameB Bk0 c c' := by
  have hnWn := chainModel_n C
  set_n
  set D := pcD n x.edge y.edge with hDdef
  have hD9 : D ≤ 9 := auto piece0_D_le
  have hDn : D < n := auto Nat.mod_lt
  have hfull := segSet_full hx hy hxn hyn hwt
  -- the set-up
  obtain ⟨c₁, k₁, e₁, hk₁, q30, q31, q32, q33, r₁⟩ :=
    auto k0Init_exec (P := P) c hw E.k1
  have I₁ : K0Inv P W H C z σ x y S₀ (c.nreg ALLOC) c c₁ := by
    refine ⟨e₁.wb_right, auto E.frame _ Bk0_env, 0, by omega, q30, q31, q32, ?_, by grind,
      by grind, by grind, by grind,
      by grind, ?_, by grind, by grind⟩
    · rw [q33]; unfold pcEdge; rw [Nat.add_zero, Nat.mod_eq_of_lt hxn]
    · rw [segSet_zero, Set.union_empty]
      exact auto hB.keep
  -- the body
  obtain ⟨c₂, k₂, e₂, I₂, hx₂, hk₂⟩ := Exec.whileLtN_bounded (P := P) (a := 140330)
    (b := 140332) (body := setUV ;; edgeH ;; mrg ;; adv)
    (K0Inv P W H C z σ x y S₀ (c.nreg ALLOC) c) (fun c' => D + 1 - c'.nreg 140330) 50300
    (fun _ h => h.1) (fun c₀ ⟨hw₀, E₀, d, hd, i30, i31, i32, i33, i34, i50, i51, i52, i53, iB,
      iA, iF⟩ hlt => by
      rw [i30, i32] at hlt
      have hdD : d ≤ D := Nat.lt_succ_iff.mp hlt
      -- the ends
      obtain ⟨c₁', k₁', e₁', hk₁', u62, u63, u64, u65, u66, fu⟩ := auto setUV_exec (P := P) c₀ hw₀
        E₀.k1 (n := n) (D := D)
      have E₁' := E₀.frame fu fun r hr => by
        unfold envR at hr; simp only [decide_eq_false_iff_not, K1, ALLOC] at hr ⊢; omega
      have ku : agreesOn r c₁' c₀, (r < 140262 ∨ 140267 ≤ r) := by grind
      -- the segment
      obtain ⟨hU, hV⟩ := pc0_pts (Q := P.sheared) (C := C) hxn hyn (d := d) hdD
      obtain_a0_3
      have hA₁' : c₁'.nreg ALLOC = c.nreg ALLOC := by grind
      obtain ⟨c₂', k₂', e₂', hk₂', ca, fe⟩ := edgeH_exec c₁' e₁'.wb_right E₁' ⟨by
            refine ⟨by rw [u63, u64], ?_, ?_⟩
            · rw [u63, u64]
              unfold pcU; split_ifs
              · omega
              · exact proper_vtx _ _ _ _
            · rw [u63, hnWn]; unfold pcU; split_ifs
              · omega
              · exact auto pcEdge_lt, by rw [u64]; unfold pcU; split_ifs <;> grind⟩ ⟨by
            refine ⟨by rw [u65, u66], ?_, ?_⟩
            · rw [u65, u66]
              unfold pcV; split_ifs
              · omega
              · exact proper_vtx _ _ _ _
            · rw [u65, hnWn]; unfold pcV; split_ifs
              · omega
              · exact auto pcEdge_lt, by rw [u66]; unfold pcV; split_ifs <;> grind⟩ u62 ⟨by rw [hnWn]; exact auto pcEdge_lt, _, _, a0, ab, b1, hU, hV⟩ (fun hm => hz (by
          rw [← hfull]
          unfold segSet
          simp only [Set.mem_iUnion, List.mem_range, exists_prop]
          grind))
        (by omega)
      have E₂' := E₁'.frame fe Bedge_env
      have ke : agreesOn r c₂' c₁', Bedge r = false := fe.1
      obtain ⟨c₃', k₃', e₃', hk₃', cb, fm⟩ := mrg_exec c₂' e₂'.wb_right E₂' (by
          refine iB.keep fun j hj => ?_
          rw [auto ke, auto ku]) ca
      have E₃' := E₂'.frame fm Bmrg_env
      have km : agreesOn r c₃' c₂', Bmrg r = false := fm.1
      -- registers kept through the segment
      have keep3 : agreesOn r c₃' c₀, (140330 ≤ r ∧ r < 140335) ∨ (140250 ≤ r ∧ r < 140254) ∨ r = ALLOC := fun r hr => by
        grind
      obtain ⟨c₄', k₄', e₄', hk₄', v30, v33, fa⟩ := adv_exec (P := P) c₃' e₃'.wb_right E₃'.k1
        (n := n) (j := pcEdge n x.edge d) (d := d)
        (by grind)
        (by grind)
        (by grind) (auto pcEdge_lt)
        (by omega) (by omega)
      have E₄' := E₃'.frame fa fun r hr => by
        unfold envR at hr; simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, K1, ALLOC] at hr ⊢
        omega
      have ka : keeps c₄' c₃' [140330, 140333] := fun r h1 h2 =>
        fa.1 r (by grind)
      have kk : agreesOn r c₄' c₀, (r = 140331 ∨ r = 140332 ∨ r = 140334 ∨ (140250 ≤ r ∧ r < 140254) ∨
          r = ALLOC) := fun r hr => by
        rw [ka r (by unfold ALLOC at hr; omega) (by unfold ALLOC at hr; omega),
          keep3 r (by omega)]
      have fb : FrameB Bk0 c₀ c₄' :=
        (((FrameB.wk fu fun r h => by simp [Bk0, Bedge]; grind).trans
          (FrameB.wk fe (by grind))).trans
          (FrameB.wk fm (by grind))).trans
          (FrameB.wk fa fun r h => by simp at h; simp [Bk0]; omega)
      refine ⟨c₄', _, e₁' ;; e₂' ;; e₃' ;; e₄', ⟨e₄'.wb_right, E₄', d + 1, by omega,
        v30, by grind, by grind,
        by rw [v33, pcEdge_succ], by grind,
        by grind, by grind, by grind,
        by grind, ?_, by grind, iF.trans fb⟩,
        by grind⟩
      refine (cb.keep fun j hj => ka _ (by omega) (by omega)).of_eq ?_
      rw [segSet_succ, Set.union_assoc]) I₁
  obtain ⟨-, E₂, d, hd, i30, -, i32, -, -, -, -, -, -, iB, -, iF⟩ := I₂
  have i32' : c₂.nreg 140332 = D + 1 := i32
  have hd' : d ≤ D + 1 := hd
  rw [i30, i32'] at hx₂
  rw [show d = D + 1 by omega, hfull] at iB
  refine ⟨c₂, _, e₁ ;; e₂, ?_, iB, iF⟩
  omega
