module

public import Chazelle.Auto
public import Chazelle.Core.GranRamJw

/-!
# WP-F, RAM part 4: the front of the worklist body and the merged weight

* `MS`: the machine state of the worklist loop (constants, the state in memory, `top`,
  `nlive`, memory below the allocator of entry kept);
* `frontStmt`: pop the chord `c` (`r62`) and load its live bit (`r63`);
* `xyStmt`: its classes `X = r64`, `Y = r65` and their degrees `r66`, `r67`;
* `ndStmt`: its positions `n1 = r68`, `n2 = r69`, their counts and death bits `r72`, `r73`;
* `muStmt`: `r78 := St.mu E c`.
-/

namespace Chazelle.Core.Gran

open Machine Machine.Stmt Programs SignK

@[expose] public section

variable {E : Env} {st : St} {j W A₀ cc rk rd ra rb : ℕ} {d : Dm} {P : Polygon} {c : Config}

/-- The dimensions agree with the environment. -/
structure DimOK (E : Env) (d : Dm) (W : ℕ) : Prop where
  K : d.K = E.K
  A : d.A = E.A
  R : d.R = E.R
  D : d.D = E.D
  base : d.b0 + d.oEnd ≤ W
  sz : E.sz ≤ W
  W1 : 3 ≤ W

/-- **The machine state of the worklist loop.** -/
structure MS (W : ℕ) (E : Env) (d : Dm) (A₀ : ℕ) (m₀ : ℕ → ℕ) (c : Config) (st : St) : Prop where
  wb : WordsBounded W c
  cst : Cst c E d
  enc : Enc c.nmem d st
  top : c.nreg 90050 = st.top
  nlive : c.nreg 90051 = st.nlive
  low : ∀ a, a < A₀ → c.nmem a = m₀ a

/-- A weight bound of the static arrays. -/
theorem bx_le (hE : E.Good) (h : StatOK E st) (hj : j < E.A) :
    st.eg j + st.pz j ≤ E.sz := by
  have he := edge_lt hE hj
  have hcnt := hE.hcd.2 _ he
  obtain ⟨h1⟩ := h.pz j hj
  rw [h.eg j hj]
  unfold Env.sz cntIn bB
  cases hch : E.ch with
  | false => grind
  | true =>
    have hn := hE.hn hch
    grind

/-! ## Popping -/

/-- `top := top - 1`. -/
def popStmt : Stmt := .instr (.subN 90050 90050 90019)

theorem MS.pop {W : ℕ} {E : Env} {d : Dm} {A₀ : ℕ} {m₀ : ℕ → ℕ} {P : Polygon} {c : Config}
    {st : St} (h : MS W E d A₀ m₀ c st) :
    runsEq P W popStmt c 1 c', MS W E d A₀ m₀ c' st.pop ∧
      keeps c' c [90050] ∧ c'.nmem = c.nmem := by
  have e := Exec.subN (P := P) h.wb 90050 90050 90019
  refine ⟨_, 1, e, rfl, ⟨e.wb_right, h.cst.frame fun r hr _ => ?_, ?_, ?_, ?_, h.low⟩,
    by grind, rfl⟩
  · simp [upd, show r ≠ 90050 by omega]
  · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩ := h.enc
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩
  · simp only [upd, ite_true, St.pop]; rw [h.top, h.cst.one]
  · exact h.nlive

/-! ## The front -/

/-- Pop the chord `c` into `r62` and its live bit into `r63` (`r60 = top - 1`). -/
def frontStmt : Stmt := block [.subN 90060 90050 90019, .addN 90061 90043 90060,
  .loadN 90062 90061, .addN 90061 90030 90062, .loadN 90063 90061]

theorem front_exec {m₀ : ℕ → ℕ}
 (h : MS W E d A₀ m₀ c st) (hI : Inv E st) (hD : DimOK E d W)
    (htop : 0 < st.top) :
    runsEq P W frontStmt c 5 c', c'.nreg 90062 = st.cur ∧
      c'.nreg 90063 = st.live st.cur ∧ st.cur < E.K ∧
      keeps c' c [90060, 90061, 90062, 90063] ∧
      c'.nmem = c.nmem := by
  have hw := h.wb
  have hC := h.cst
  have hb := hD.base
  have hcap : st.top ≤ d.cap := by
    have h1 := hI.topLe
    grind [DimOK.K, DimOK.D, Dm.cap]
  have hcurK : st.cur < E.K := auto hI.stk
  exec_block
  · config_simp; rw [hC.bStk, h.top, hC.one]; dm_simp; omega
  · config_simp; rwd [hC.bStk, h.top, hC.one, hC.bLive, show d.b0 + d.oStk + (st.top - 1) =
      d.b0 + d.oStk + (st.top - 1) from rfl, h.enc.stk]
    unfold St.cur at hcurK; dm_simp; grind [DimOK.K]
  · have e1 : c.nmem (d.b0 + d.oStk + (st.top - 1)) = st.cur := auto h.enc.stk
    refine ⟨rfl, ?_, ?_, hcurK, by grind, rfl⟩
    · config_simp; rw [hC.bStk, h.top, hC.one, e1]
    · config_simp; rw [hC.bStk, h.top, hC.one, e1, hC.bLive, h.enc.live _ (by grind [DimOK.K])]

/-- The classes of `c` and their degrees. -/
def xyStmt : Stmt := block [.addN 90061 90031 90062, .loadN 90064 90061,
  .addN 90061 90032 90062, .loadN 90065 90061, .addN 90061 90035 90064, .loadN 90066 90061,
  .addN 90061 90035 90065, .loadN 90067 90061]

theorem xy_exec
    (hw : WordsBounded W c) (hC : Cst c E d) (henc : Enc c.nmem d st) (hI : Inv E st)
    (hD : DimOK E d W) (hc : cc ∈ st.L E) (h62 : c.nreg 90062 = cc) :
    runsEq P W xyStmt c 8 c', c'.nreg 90064 = st.s0 cc ∧
      c'.nreg 90065 = st.s1 cc ∧ c'.nreg 90066 = st.deg (st.s0 cc) ∧
      c'.nreg 90067 = st.deg (st.s1 cc) ∧
      keeps c' c [90061, 90064, 90065, 90066, 90067] ∧
      c'.nmem = c.nmem := by
  obtain ⟨hX, hY, -⟩ := hI.sides cc hc
  have hcK : cc < d.K := by rw [hD.K]; exact hc.1
  have hb := hD.base
  exec_block
  · rw [hC.bS0, h62]; dm_simp; omega
  · config_simp; rw [hC.bS1, h62]; dm_simp; omega
  · config_simp; rw [hC.bS0, h62, henc.s0 _ hcK, hC.bDeg]; dm_simp; grind [DimOK.R]
  · config_simp; rw [hC.bS1, h62, henc.s1 _ hcK, hC.bDeg]; dm_simp; grind [DimOK.R]
  · refine ⟨rfl, ?_, ?_, ?_, ?_, by grind, rfl⟩
    · config_simp; rw [hC.bS0, h62, henc.s0 _ hcK]
    · config_simp; rw [hC.bS1, h62, henc.s1 _ hcK]
    · config_simp; rw [hC.bS0, h62, henc.s0 _ hcK, hC.bDeg, henc.deg _ (by grind [DimOK.R])]
    · config_simp; rw [hC.bS1, h62, henc.s1 _ hcK, hC.bDeg, henc.deg _ (by grind [DimOK.R])]

/-! ## The positions of `c` -/

/-- The positions of `c`, their counts and death bits. -/
def ndStmt : Stmt :=
  block [.addN 90061 90033 90062, .loadN 90068 90061, .addN 90061 90034 90062,
      .loadN 90069 90061, .addN 90061 90038 90068, .loadN 90070 90061, .addN 90061 90038 90069,
      .loadN 90071 90061] ;;
    .ifLtN 90070 90021 (.instr (.constN 90072 1)) (.instr (.constN 90072 0)) ;;
      .ifLtN 90071 90021 (.instr (.constN 90073 1)) (.instr (.constN 90073 0))

theorem wr_ndStmt : wr (Bin 90061 90074) ndStmt = true := by decide

/-- A death bit from a positive count. -/
theorem bitSet_exec (c : Config) (hw : WordsBounded W c) (hW : 1 ≤ W)
 (h21 : c.nreg 90021 = 2) (hk : 0 < c.nreg rk) :
    runs P W (.ifLtN rk 90021 (.instr (.constN rd 1)) (.instr (.constN rd 0))) c 3 c',
      c'.nreg rd = bit (decide (c.nreg rk = 1)) ∧
      keeps c' c [rd] ∧ c'.nmem = c.nmem := by
  by_cases h : c.nreg rk < 2
  · exact ⟨_, _, auto .ifLtN_true _ (Exec.constN hw rd 1 hW), by omega,
      by grind [bit], by grind, rfl⟩
  · exact ⟨_, _, auto .ifLtN_false _ (auto Exec.constN hw rd 0),
      by omega, by grind [bit], by grind,
      rfl⟩

set_option hygiene false

local macro "obtain_hn0" : tactic => `(tactic| (
    obtain ⟨hn0, -⟩ := hI.stat.nd0 cc hc.1
    obtain ⟨hn1, -⟩ := hI.stat.nd1 cc hc.1
    have hL0 := auto (hI.lv_iff hn0).2
    have hL1 := auto (hI.lv_iff hn1).2
    rw [← hD.A] at hn0 hn1))

theorem nd_exec
    (hw : WordsBounded W c) (hC : Cst c E d) (henc : Enc c.nmem d st) (hI : Inv E st)
    (hD : DimOK E d W) (hc : cc ∈ st.L E) (h62 : c.nreg 90062 = cc) :
    runs P W ndStmt c 14 c', c'.nreg 90068 = st.nd0 cc ∧
      c'.nreg 90069 = st.nd1 cc ∧
      c'.nreg 90072 = bit (decide (st.cnt (st.nd0 cc) = 1)) ∧
      c'.nreg 90073 = bit (decide (st.cnt (st.nd1 cc) = 1)) ∧ FrameB (Bin 90061 90074) c c' := by
  suffices hh : ∃ c' k, Exec P W ndStmt c c' k ∧ k ≤ 14 ∧ c'.nreg 90068 = st.nd0 cc ∧
      c'.nreg 90069 = st.nd1 cc ∧
      c'.nreg 90072 = bit (decide (st.cnt (st.nd0 cc) = 1)) ∧
      c'.nreg 90073 = bit (decide (st.cnt (st.nd1 cc) = 1)) by
    obtain ⟨c', k, e, hk, h1, h2, h3, h4⟩ := hh
    exact ⟨c', k, e, hk, h1, h2, h3, h4, exec_frameB e wr_ndStmt⟩
  have hb := hD.base
  have hcK : cc < d.K := by rw [hD.K]; exact hc.1
  obtain_hn0
  unfold ndStmt
  obtain ⟨c₁, k₁, ex₁, hk₁, q⟩ : runsEq P W (block [.addN 90061 90033 90062,
      .loadN 90068 90061, .addN 90061 90034 90062, .loadN 90069 90061, .addN 90061 90038 90068,
      .loadN 90070 90061, .addN 90061 90038 90069, .loadN 90071 90061]) c 8 c₁,
    (c₁.nreg 90068 = st.nd0 cc ∧ c₁.nreg 90069 = st.nd1 cc ∧
        c₁.nreg 90070 = st.cnt (st.nd0 cc) ∧ c₁.nreg 90071 = st.cnt (st.nd1 cc) ∧
        c₁.nreg 90021 = 2) := by
    exec_block
    · rw [hC.bNd0, h62]; dm_simp; omega
    · config_simp; rw [hC.bNd1, h62]; dm_simp; omega
    · config_simp; rw [hC.bNd0, h62, henc.nd0 _ hcK, hC.bCnt]; dm_simp; omega
    · config_simp; rw [hC.bNd1, h62, henc.nd1 _ hcK, hC.bCnt]; dm_simp; omega
    · refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩ <;> config_simp
      · rw [hC.bNd0, h62, henc.nd0 _ hcK]
      · rw [hC.bNd1, h62, henc.nd1 _ hcK]
      · rw [hC.bNd0, h62, henc.nd0 _ hcK, hC.bCnt, henc.cnt _ hn0]
      · rw [hC.bNd1, h62, henc.nd1 _ hcK, hC.bCnt, henc.cnt _ hn1]
      · exact hC.two
  obtain ⟨q68, q69, q70, q71, q21⟩ := q
  obtain ⟨c₂, k₂, ex₂, hk₂, b₂, r₂, -⟩ := bitSet_exec (P := P) (rd := 90072) c₁
    ex₁.wb_right (by have := hD.W1; omega) q21 (by rwa [q70])
  obtain ⟨c₃, k₃, ex₃, hk₃, b₃, r₃, -⟩ := auto bitSet_exec (P := P) (rk := 90071) (rd := 90073) c₂
    ex₂.wb_right (by have := hD.W1; omega) _
    (by rwd [r₂, q71]; exact hL1)
  refine ⟨c₃, _, ex₁ ;; ex₂ ;; ex₃, by omega, ?_, ?_, ?_, ?_⟩
  all_goals grind

/-! ## The merged weight -/

/-- `rd := max ra rb`. -/
theorem maxSet_exec (c : Config) (hw : WordsBounded W c) :
    runs P W (.ifLtN ra rb (.instr (.copyN rd rb)) (.instr (.copyN rd ra))) c 3 c',
      c'.nreg rd = max (c.nreg ra) (c.nreg rb) ∧
      keeps c' c [rd] ∧ c'.nmem = c.nmem := by
  by_cases h : c.nreg ra < c.nreg rb
  · exact ⟨_, _, .ifLtN_true h (Exec.copyN hw rd rb), by omega,
      by grind, by grind, rfl⟩
  · exact ⟨_, _, .ifLtN_false h (Exec.copyN hw rd ra), by omega,
      by grind, by grind, rfl⟩

/-- `r78 := max (max r74 r75) (max r76 r77)`. -/
def maxStmt : Stmt :=
  .ifLtN 90074 90075 (.instr (.copyN 90079 90075)) (.instr (.copyN 90079 90074)) ;;
    .ifLtN 90076 90077 (.instr (.copyN 90078 90077)) (.instr (.copyN 90078 90076)) ;;
      .ifLtN 90078 90079 (.instr (.copyN 90078 90079)) (.instr (.copyN 90078 90078))

theorem maxStmt_exec (c : Config) (hw : WordsBounded W c) :
    runs P W maxStmt c 9 c',
      c'.nreg 90078 = max (max (c.nreg 90074) (c.nreg 90075)) (max (c.nreg 90076) (c.nreg 90077)) ∧
      keeps c' c [90078, 90079] ∧ c'.nmem = c.nmem := by
  obtain ⟨c₁, k₁, e₁, hk₁⟩ := maxSet_exec (P := P) (ra := 90074) (rb := 90075)
    (rd := 90079) c hw
  obtain ⟨c₂, k₂, e₂, hk₂⟩ := maxSet_exec (P := P) (ra := 90076) (rb := 90077)
    (rd := 90078) c₁ e₁.wb_right
  obtain ⟨c₃, k₃, e₃, hk₃⟩ := maxSet_exec (P := P) (ra := 90078) (rb := 90079)
    (rd := 90078) c₂ e₂.wb_right
  refine ⟨c₃, _, e₁ ;; e₂ ;; e₃, by omega, ?_, by grind⟩
  all_goals grind

/-- **The merged weight** `r78 := St.mu E c`. -/
def muStmt : Stmt :=
  .ifLtN 90019 90051
    (block [.addN 90061 90036 90064, .loadN 90074 90061, .addN 90061 90036 90065,
        .loadN 90075 90061, .copyN 90086 90068, .copyN 90087 90072] ;;
      jwStmt ;; .instr (.copyN 90076 90085) ;;
        block [.copyN 90086 90069, .copyN 90087 90073] ;;
          jwStmt ;; .instr (.copyN 90077 90085) ;; maxStmt)
    (.instr (.copyN 90078 90018))

theorem wr_muStmt : wr (Bin 90061 90100) muStmt = true := by decide

theorem mu_exec
    (hE : E.Good) (hw : WordsBounded W c) (hC : Cst c E d) (henc : Enc c.nmem d st)
    (hI : Inv E st) (hD : DimOK E d W) (hc : cc ∈ st.L E)
    (h64 : c.nreg 90064 = st.s0 cc) (h65 : c.nreg 90065 = st.s1 cc)
    (h68 : c.nreg 90068 = st.nd0 cc) (h69 : c.nreg 90069 = st.nd1 cc)
    (h72 : c.nreg 90072 = bit (decide (st.cnt (st.nd0 cc) = 1)))
    (h73 : c.nreg 90073 = bit (decide (st.cnt (st.nd1 cc) = 1)))
    (h51 : c.nreg 90051 = st.nlive) :
    runs P W muStmt c 260 c', c'.nreg 90078 = st.mu E cc ∧
      FrameB (Bin 90061 90100) c c' := by
  suffices hh : ∃ c' k, Exec P W muStmt c c' k ∧ k ≤ 260 ∧ c'.nreg 90078 = st.mu E cc by
    obtain ⟨c', k, e, hk, h1⟩ := hh
    exact ⟨c', k, e, hk, h1, exec_frameB e wr_muStmt⟩
  have hb := hD.base
  have hW1 : 1 ≤ W := by have := hD.W1; omega
  have hnl : 1 ≤ st.nlive := by rw [hI.nlive]; exact (Set.ncard_pos ((Set.finite_lt_nat E.K).subset fun i hi => hi.1)).2 ⟨cc, hc⟩
  unfold muStmt St.mu
  by_cases h1 : st.nlive = 1
  · refine spec_ifLtN_false (by rw [hC.one, h51]; omega)
      (spec_instr (auto Exec.copyN) fun _ => ⟨by omega, ?_⟩)
    config_simp; rw [ite_eq_left h1, hC.sz]; rfl
  refine spec_ifLtN_true (by rw [hC.one, h51]; omega) ?_
  rw [ite_eq_right h1]
  obtain ⟨hX, hY, -⟩ := hI.sides cc hc
  rw [← hD.R] at hX hY
  obtain ⟨c₁, k₁, ex₁, hk₁, q⟩ : runsEq P W (block [.addN 90061 90036 90064,
      .loadN 90074 90061, .addN 90061 90036 90065, .loadN 90075 90061, .copyN 90086 90068,
      .copyN 90087 90072]) c 6 c₁,
    (c₁.nreg 90074 = st.wt (st.s0 cc) ∧ c₁.nreg 90075 = st.wt (st.s1 cc) ∧
        c₁.nreg 90086 = st.nd0 cc ∧ c₁.nreg 90087 = bit (decide (st.cnt (st.nd0 cc) = 1)) ∧
        keeps c₁ c [90061, 90074, 90075, 90086, 90087] ∧ c₁.nmem = c.nmem) := by
    exec_block
    · rw [hC.bWt, h64]; dm_simp; omega
    · config_simp; rw [hC.bWt, h65]; dm_simp; omega
    · refine ⟨rfl, ?_, ?_, ?_, ?_, by grind,
        rfl⟩ <;> config_simp
      · rw [hC.bWt, h64, henc.wt _ hX]
      · rw [hC.bWt, h65, henc.wt _ hY]
      all_goals omega
  obtain ⟨q74, q75, q86, q87, qr, qm⟩ := q
  -- common facts for the two gaps
  have hring : ∀ j, j < d.A → 0 < st.cnt j → st.prv j < d.A ∧ 0 < st.cnt (st.prv j) ∧
      st.nxt j < d.A ∧ 0 < st.cnt (st.nxt j) := by
    intro j hj hL
    rw [hD.A] at hj ⊢
    obtain ⟨⟨a, b, -⟩, ⟨a', b', -⟩⟩ := hI.ring j hj hL
    exact ⟨a', b', a, b⟩
  have hbx : ∀ j, j < d.A → st.eg j + st.pz j ≤ E.sz := fun j hj =>
    bx_le hE hI.stat (by grind [DimOK.A])
  obtain_hn0
  obtain ⟨c₂, k₂, ex₂, hk₂, j₂, f₂⟩ := auto jwStmt_exec (P := P) c₁ ex₁.wb_right hW1 (hC.frame fun r hr _ => auto qr r)
    _ (cc := cc) q86 q87
    _
    _
    _
    _
    hn0 hL0 hring hbx hD.sz
  obtain ⟨c₃, k₃, e₃, hk₃, q76, q3r, q3m⟩ : runsEq P W (.instr (.copyN 90076 90085)) c₂ 1 c₃,
    c₃.nreg 90076 = c₂.nreg 90085 ∧ keeps c₃ c₂ [90076] ∧
      c₃.nmem = c₂.nmem :=
    ⟨_, 1, Exec.copyN ex₂.wb_right 90076 90085, rfl, by grind,
      by grind, rfl⟩
  obtain ⟨c₄, k₄, ex₄, hk₄, q⟩ : runsEq P W (block [.copyN 90086 90069,
      .copyN 90087 90073]) c₃ 2 c₄,
    (c₄.nreg 90086 = st.nd1 cc ∧ c₄.nreg 90087 = bit (decide (st.cnt (st.nd1 cc) = 1)) ∧
        keeps c₄ c₃ [90086, 90087] ∧ c₄.nmem = c₃.nmem) := by
    have hw₃ := e₃.wb_right
    exec_block
    grind
  obtain ⟨q86', q87', qr', qm'⟩ := q
  have c4r : agreesOn r c₄ c, r < 90080 → r ≠ 90061 → r ≠ 90074 → r ≠ 90075 → r ≠ 90076 := by
    intro r a0 a1 a2 a3 a4
    rw [auto qr' r, q3r r a4, auto f₂.1 r,
      auto qr r]
  obtain ⟨c₅, k₅, ex₅, hk₅⟩ := auto jwStmt_exec (P := P) c₄ ex₄.wb_right hW1 (hC.frame fun r hr _ => auto c4r r)
    _ (cc := cc) q86' q87'
    _
    _
    _
    _
    hn1 hL1 hring hbx hD.sz
  have e₆ := Exec.copyN (P := P) ex₅.wb_right 90077 90085
  obtain ⟨c₇, k₇, ex₇, hk₇, m₇, -⟩ := maxStmt_exec (P := P) _ e₆.wb_right
  refine ⟨c₇, _, ex₁ ;; ex₂ ;; e₃ ;; ex₄ ;; ex₅ ;; e₆ ;; ex₇, by omega, ?_⟩
  grind
