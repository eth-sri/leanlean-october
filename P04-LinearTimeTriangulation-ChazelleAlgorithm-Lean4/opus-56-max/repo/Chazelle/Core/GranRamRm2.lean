module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.GranRamRm

/-!
# WP-F, RAM part 7: the removal, second half

* `wbStmt`: the gathered exit list is written to the exit slots of `X` and pushed on the
  worklist (`wbStmt_exec`);
* `tailStmt`: the degree and weight of `X`, the death of `c`, `top` and `nlive`
  (`tailStmt_exec`);
* `ringStmt`: the dying positions of `c` are unlinked from the ring and the counts drop
  (`ringStmt_exec`).
-/

namespace Chazelle.Core.Gran

open Machine Machine.Stmt Programs

@[expose] public section

/-! ## Writing back -/

variable {P : Polygon} {W X top cc len μ top1 rn j rb A j' n1 n2 : ℕ} {E : Env} {d : Dm}
  {c : Config}

/-- The state with the first `t` entries of `L` written to the exit slots of `X` and to the
worklist from `top1` on. -/
def St.wb (st : St) (X top1 : ℕ) (L : List ℕ) (t : ℕ) : St :=
  { st with
    ex := fun x u => if x = X ∧ u < t then L.getD u 0 else st.ex x u
    stk := fun u => if top1 ≤ u ∧ u < top1 + t then L.getD (u - top1) 0 else st.stk u }

/-- One step: `v := tmp[t]`; `ex X t := v`; `stk (top1 + t) := v`; `t := t + 1`. -/
def wbBody : Stmt := block [.addN 90105 90044 90101, .loadN 90102 90105, .addN 90105 90103 90101,
  .storeN 90105 90102, .addN 90105 90043 90108, .addN 90105 90105 90101, .storeN 90105 90102,
  .addN 90101 90101 90019]

/-- The write-back loop (`r108 := top - 1`). -/
def wbStmt : Stmt :=
  block [.constN 90101 0, .subN 90108 90050 90019] ;; .whileLtN 90101 90100 wbBody

theorem wrS_wb : wrS Brm wbStmt = true := by decide

/-- The facts the write-back loop keeps. -/
structure WbI (W : ℕ) (d : Dm) (S : St) (X top1 : ℕ) (L : List ℕ) (c₀ c : Config) : Prop where
  wb : WordsBounded W c
  t_le : c.nreg 90101 ≤ L.length
  enc : Enc c.nmem d (S.wb X top1 L (c.nreg 90101))
  regs : ∀ r, r ≠ 90101 → r ≠ 90102 → r ≠ 90105 → c.nreg r = c₀.nreg r
  mem : ∀ a, (a < d.b0 + d.oEx ∨ d.b0 + d.oTmp ≤ a) → c.nmem a = c₀.nmem a

section
variable (hw : WordsBounded W c) (hC : Cst c E d)
include hw hC

theorem wbStmt_exec {S : St}
 (henc : Enc c.nmem d S) (hD : DimOK E d W)
 {L : List ℕ} (hX : X < E.R) (hL : L.length ≤ E.D)
    (hcap : top - 1 + L.length ≤ d.cap)
    (h100 : c.nreg 90100 = L.length) (h103 : c.nreg 90103 = d.b0 + d.oEx + d.D * X)
    (h50 : c.nreg 90050 = top)
    (htmp : ∀ i, i < L.length → c.nmem (d.b0 + d.oTmp + i) = L.getD i 0) :
    runs P W wbStmt c (10 * E.D + 5) c',
      Enc c'.nmem d (S.wb X (top - 1) L L.length) ∧ c'.nreg 90108 = top - 1 ∧
      keeps c' c [90101, 90102, 90105, 90108] ∧
      (∀ a, (a < d.b0 + d.oEx ∨ d.b0 + d.oTmp ≤ a) → c'.nmem a = c.nmem a) ∧
      FrameS Brm c c' := by
  suffices hh : ∃ c' k, Exec P W wbStmt c c' k ∧ k ≤ 10 * E.D + 5 ∧
      Enc c'.nmem d (S.wb X (top - 1) L L.length) ∧ c'.nreg 90108 = top - 1 ∧
      keeps c' c [90101, 90102, 90105, 90108] ∧
      (∀ a, (a < d.b0 + d.oEx ∨ d.b0 + d.oTmp ≤ a) → c'.nmem a = c.nmem a) by
    obtain ⟨c', k, e, h1, h2, h3, h4, h5⟩ := hh
    exact ⟨c', k, e, h1, h2, h3, h4, h5, exec_frameS e wrS_wb⟩
  have hb := hD.base
  have hW3 := hD.W1
  obtain ⟨y1⟩ := d.lay
  rw [← hD.R] at hX
  rw [← hD.D] at hL
  -- the head
  obtain ⟨c₁, k₁, e₁, hk₁, q⟩ : runsEq P W (block [.constN 90101 0,
      .subN 90108 90050 90019]) c 2 c₁, (c₁.nreg 90101 = 0 ∧
      c₁.nreg 90108 = top - 1 ∧ keeps c₁ c [90101, 90108] ∧
      c₁.nmem = c.nmem) := by
    exec_block
    · omega
    · refine_rfl_2
      rw [h50, hC.one]
  obtain ⟨q101, q108, qr, qm⟩ := q
  have I0 : WbI W d S X (top - 1) L c₁ c₁ := by
    refine ⟨e₁.wb_right, by omega, ?_, by omega, by omega⟩
    rw [q101, qm]
    refine henc.st_congr (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun x t _ _ => ?_) (fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun t _ => ?_) <;>
      simp [St.wb]
  have k44 : c₁.nreg 90044 = d.b0 + d.oTmp := by rwd [qr, hC.bTmp]
  have k43 : c₁.nreg 90043 = d.b0 + d.oStk := by rwd [qr, hC.bStk]
  have k19 : c₁.nreg 90019 = 1 := by rwd [qr, hC.one]
  have k100 : c₁.nreg 90100 = L.length := by grind
  have k103 : c₁.nreg 90103 = d.b0 + d.oEx + d.D * X := by
    grind
  obtain ⟨c', k, e, I', hx, hk⟩ := Exec.whileLtN_bounded (P := P) (a := 90101) (b := 90100)
    (body := wbBody) (WbI W d S X (top - 1) L c₁) (fun d' => L.length - d'.nreg 90101) 8
    (fun _ h => h.wb)
    (fun c₂ I ht => by
      obtain ⟨hw₂, ht₂, henc₂, hr₂, hm₂⟩ := I
      rw [auto hr₂ 90100, k100] at ht
      generalize htdef : c₂.nreg 90101 = t at ht ht₂ henc₂
      have s := slot_lt hX (show t < d.D by omega)
      have r44 : c₂.nreg 90044 = d.b0 + d.oTmp := by
        grind
      have r43 : c₂.nreg 90043 = d.b0 + d.oStk := by
        grind
      have r19 : c₂.nreg 90019 = 1 := by grind
      have r108 : c₂.nreg 90108 = top - 1 := by
        grind
      exec_block
      · omega
      · grind
      · grind
      · grind
      · grind
      · refine ⟨⟨by assumption, ?_, ?_, ?_, ?_⟩, by omega, ?_⟩
        · grind
        · config_simp
          rw [r44, show c₂.nreg 90103 = d.b0 + d.oEx + d.D * X by
              grind, r43, r108, r19, htdef, show c₂.nmem (d.b0 + d.oTmp + t) = L.getD t 0 by
              grind, show d.b0 + d.oStk + (top - 1) + t = d.b0 + d.oStk + (top - 1 + t) by omega,
            show d.b0 + d.oEx + d.D * X + t = d.b0 + d.oEx + d.D * X + t from rfl]
          refine ((henc₂.set_ex hX (show t < d.D by omega) (L.getD t 0)).set_stk (show top - 1 + t < d.cap by omega) (L.getD t 0)).st_congr (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
            (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun x u _ _ => ?_)
            (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
            fun u _ => ?_
          · simp only [St.wb]
            grind
          grind [St.wb]
        all_goals grind) I0
  obtain ⟨hw', ht', henc', hr', hm'⟩ := I'
  rw [auto hr' 90100, k100] at hx
  rw [show c'.nreg 90101 = L.length by omega] at henc'
  refine ⟨c', _, e₁ ;; e, ?_, henc', ?_, by grind⟩
  · rw [← hD.D]
    omega
  all_goals grind

/-! ## The tail -/

/-- The class `X` gets the merged degree and weight, and `c` dies. -/
def St.tl (S : St) (cc X len μ : ℕ) : St :=
  { S with
    live := Function.update S.live cc 0
    deg := Function.update S.deg X len
    wt := Function.update S.wt X μ }

/-- `deg X := len`; `wt X := μ`; `live c := 0`; `top := top1 + len`; `nlive := nlive - 1`. -/
def tailStmt : Stmt := block [.addN 90105 90035 90064, .storeN 90105 90100,
  .addN 90105 90036 90064, .storeN 90105 90078, .addN 90105 90030 90062, .constN 90106 0,
  .storeN 90105 90106, .addN 90050 90108 90100, .subN 90051 90051 90019]

theorem tailStmt_exec {S : St}
 (henc : Enc c.nmem d S) (hD : DimOK E d W)
 (hX : X < E.R) (hcc : cc < E.K) (hcap : top1 + len ≤ d.cap)
    (h62 : c.nreg 90062 = cc) (h64 : c.nreg 90064 = X) (h100 : c.nreg 90100 = len)
    (h78 : c.nreg 90078 = μ) (h108 : c.nreg 90108 = top1) :
    runsEq P W tailStmt c 9 c', Enc c'.nmem d (S.tl cc X len μ) ∧
      c'.nreg 90050 = top1 + len ∧ c'.nreg 90051 = c.nreg 90051 - 1 ∧
      keeps c' c [90050, 90051, 90105, 90106] ∧
      (∀ a, (a < d.b0 ∨ d.b0 + d.oEx ≤ a) → c'.nmem a = c.nmem a) := by
  have hb := hD.base
  have hW3 := hD.W1
  obtain ⟨y1⟩ := d.lay
  rw [← hD.R] at hX
  rw [← hD.K] at hcc
  exec_block
  · rw [hC.bDeg, h64]; omega
  · config_simp; rw [hC.bWt, h64]; omega
  · config_simp; rw [hC.bLive, h62]; omega
  · omega
  · grind
  · refine ⟨rfl, ?_, ?_, ?_, by grind, ?_⟩ <;>
      config_simp
    · rw [hC.bDeg, h64, hC.bWt, hC.bLive, h62, h100, h78]
      exact ((henc.set_deg hX len).set_wt hX μ).set_live hcc 0
    · omega
    · rw [hC.one]
    · intro a ha
      rw [hC.bDeg, h64, hC.bWt, hC.bLive, h62]
      grind

/-! ## The ring -/

/-- Unlink the position `r rn` from the ring. -/
def unlinkS (rn : ℕ) : Stmt := block [.addN 90105 90040 rn, .loadN 90106 90105,
  .addN 90105 90039 rn, .loadN 90107 90105, .addN 90105 90039 90106, .storeN 90105 90107,
  .addN 90105 90040 90107, .storeN 90105 90106]

/-- Unlink position `j` if `b`. -/
def St.optUnl (S : St) (b : Bool) (j : ℕ) : St :=
  if b then { S with nxt := (St.unl (S.nxt, S.prv) j).1, prv := (St.unl (S.nxt, S.prv) j).2 }
  else S

theorem unlinkS_exec {S : St}
 (henc : Enc c.nmem d S) (hD : DimOK E d W)
 (h5 : rn ≠ 90105) (h6 : rn ≠ 90106) (hj : c.nreg rn = j)
    (hjA : j < d.A) (hp : S.prv j < d.A) (hn : S.nxt j < d.A) :
    runsEq P W (unlinkS rn) c 8 c', Enc c'.nmem d (S.optUnl true j) ∧
      keeps c' c [90105, 90106, 90107] ∧
      (∀ a, (a < d.b0 + d.oNxt ∨ d.b0 + d.oEg ≤ a) → c'.nmem a = c.nmem a) := by
  have hb := hD.base
  obtain ⟨y1⟩ := d.lay
  exec_block
  · rw [hC.bPrv, hj]; omega
  · config_simp; simp only [Machine.upd_other _ _ _ h5, Machine.upd_other _ _ _ h6]; rw [hC.bNxt, hj]; omega
  · config_simp; rw [hC.bNxt, hC.bPrv, hj, henc.prv j hjA]; omega
  · config_simp; simp only [Machine.upd_other _ _ _ h5, Machine.upd_other _ _ _ h6]; rw [hC.bPrv, hC.bNxt, hj, henc.nxt j hjA]; omega
  · refine ⟨rfl, ?_, by grind, ?_⟩ <;> config_simp <;>
      simp only [Machine.upd_other _ _ _ h5, Machine.upd_other _ _ _ h6]
    · rw [hC.bPrv, hC.bNxt, hj, henc.prv j hjA, henc.nxt j hjA]
      exact (henc.set_nxt hp (S.nxt j)).set_prv hn (S.prv j)
    · intro a ha
      rw [hC.bPrv, hC.bNxt, hj, henc.prv j hjA, henc.nxt j hjA]
      grind

/-- Decrement the count at position `r rn`. -/
def decS (rn : ℕ) : Stmt := block [.addN 90105 90038 rn, .loadN 90106 90105,
  .subN 90106 90106 90019, .storeN 90105 90106]

theorem decS_exec {S : St}
 (henc : Enc c.nmem d S) (hD : DimOK E d W)
 (_h5 : rn ≠ 90105) (_h6 : rn ≠ 90106) (hj : c.nreg rn = j) (hjA : j < d.A) :
    runsEq P W (decS rn) c 4 c',
      Enc c'.nmem d { S with cnt := Function.update S.cnt j (S.cnt j - 1) } ∧
      keeps c' c [90105, 90106] ∧
      (∀ a, (a < d.b0 + d.oCnt ∨ d.b0 + d.oNxt ≤ a) → c'.nmem a = c.nmem a) := by
  have hb := hD.base
  obtain ⟨y1⟩ := d.lay
  exec_block
  · rw [hC.bCnt, hj]; omega
  · refine ⟨rfl, ?_, by grind, ?_⟩ <;> config_simp
    · rw [hC.bCnt, hj, henc.cnt j hjA, hC.one]
      exact henc.set_cnt hjA _
    · intro a ha
      rw [hC.bCnt, hj]
      grind

/-- Unlink position `r rn` iff the bit `r rb` is set. -/
theorem optUnl_exec {S : St}
 (henc : Enc c.nmem d S) (hD : DimOK E d W)
 {b : Bool} (h5 : rn ≠ 90105) (h6 : rn ≠ 90106) (h7 : rn ≠ 90107)
    (hj : c.nreg rn = j) (hbit : c.nreg rb = bit b)
    (hjA : j < d.A) (hp : S.prv j < d.A) (hn : S.nxt j < d.A) :
    runs P W (.ifLtN rb 90019 .skip (unlinkS rn)) c 10 c', Enc c'.nmem d (S.optUnl b j) ∧
      keeps c' c [90105, 90106, 90107] ∧
      (∀ a, (a < d.b0 + d.oNxt ∨ d.b0 + d.oEg ≤ a) → c'.nmem a = c.nmem a) := by
  cases b with
  | false =>
    exact ⟨c, _, .ifLtN_true (by rw [hbit, hC.one]; decide) (.skip hw), by omega, henc,
      by grind⟩
  | true =>
    obtain ⟨c', k, e, hk, h1, h2, h3⟩ := unlinkS_exec hw hC henc hD h5 h6 hj hjA hp hn
    exact ⟨c', _, .ifLtN_false (by rw [hbit, hC.one]; decide) e, by omega, h1, h2, h3⟩

end

/-- Unlink the dying positions and decrement the counts. -/
def ringStmt : Stmt :=
  .ifLtN 90072 90019 .skip (unlinkS 90068) ;;
    .ifLtN 90073 90019 .skip (unlinkS 90069) ;; decS 90068 ;; decS 90069

/-- The state after `ringStmt`. -/
def St.rg (S : St) (n1 n2 : ℕ) : St :=
  let S3 := (S.optUnl (decide (S.cnt n1 = 1)) n1).optUnl (decide (S.cnt n2 = 1)) n2
  { S3 with cnt := Function.update (Function.update S.cnt n1 (S.cnt n1 - 1)) n2 (S.cnt n2 - 1) }

theorem optUnl_bound {S : St} (b : Bool) (hn : S.nxt j < A) (hp : S.prv j < A)
    (hn' : S.nxt j' < A) (hp' : S.prv j' < A) :
    (S.optUnl b j).nxt j' < A ∧ (S.optUnl b j).prv j' < A := by
  unfold St.optUnl St.unl
  split_ifs
  all_goals grind

theorem ringStmt_exec {S : St}
    (hw : WordsBounded W c) (hC : Cst c E d) (henc : Enc c.nmem d S) (hD : DimOK E d W)
 (h68 : c.nreg 90068 = n1) (h69 : c.nreg 90069 = n2)
    (h72 : c.nreg 90072 = bit (decide (S.cnt n1 = 1)))
    (h73 : c.nreg 90073 = bit (decide (S.cnt n2 = 1)))
    (hn1 : n1 < d.A) (hn2 : n2 < d.A) (hne : n1 ≠ n2)
    (b1 : S.nxt n1 < d.A ∧ S.prv n1 < d.A) (b2 : S.nxt n2 < d.A ∧ S.prv n2 < d.A) :
    runs P W ringStmt c 28 c', Enc c'.nmem d (S.rg n1 n2) ∧
      keeps c' c [90105, 90106, 90107] ∧
      (∀ a, (a < d.b0 + d.oCnt ∨ d.b0 + d.oEg ≤ a) → c'.nmem a = c.nmem a) := by
  obtain ⟨y1, -, -, -, -, -, -, -, y9, y10, y11, y12, y13, -⟩ := d.lay
  obtain ⟨c₁, k₁, e₁, hk₁, E₁, r₁⟩ := auto optUnl_exec (P := P) hw hC henc hD _ _ _ h68 h72 hn1
    b1.2 b1.1
  have hC₁ : Cst c₁ E d := auto hC.frame
  have bb := optUnl_bound (decide (S.cnt n1 = 1)) b1.1 b1.2 b2.1 b2.2
  obtain ⟨c₂, k₂, e₂, hk₂, E₂, r₂⟩ := auto optUnl_exec (P := P) (rb := 90073) (rn := 90069)
    (b := decide (S.cnt n2 = 1)) e₁.wb_right hC₁ E₁ hD _ _ _
    _
    _ hn2 bb.2 bb.1
  have hC₂ : Cst c₂ E d := auto hC₁.frame
  obtain ⟨c₃, k₃, e₃, hk₃, E₃, r₃⟩ := auto decS_exec (P := P) (rn := 90068) e₂.wb_right hC₂ E₂ hD
    _ _
    _ hn1
  obtain ⟨c₄, k₄, e₄, hk₄⟩ := auto decS_exec (P := P) (rn := 90069) e₃.wb_right (auto hC₂.frame) E₃ hD
    _ _
    _ hn2
  refine ⟨c₄, _, e₁ ;; e₂ ;; e₃ ;; e₄, by omega, by grind [St.optUnl, St.rg], ?_, ?_⟩
  all_goals grind
