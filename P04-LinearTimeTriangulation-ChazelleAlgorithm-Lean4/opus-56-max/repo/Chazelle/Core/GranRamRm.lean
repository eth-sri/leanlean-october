module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.GranRamApp

/-!
# WP-F, RAM part 6: the removal, first half

* `Enc.mem_congr`, `Enc.st_congr`: the encoding only depends on the state area and on the
  fields in range;
* `gatherStmt`: the exit list `St.newEx c` of the merged class is gathered into the scratch
  area (`gather_exec`);
* `relLoop`: the exits of the class `Y` are relabelled to `X` (`relLoop_exec`).
-/

namespace Chazelle.Core.Gran

open Machine Machine.Stmt Programs

@[expose] public section

/-! ## Congruences of the encoding -/

variable {m m' : ℕ → ℕ} {x t D R W cc X Y e : ℕ} {l : List ℕ} {P : Polygon} {E : Env} {c : Config}

theorem Enc.mem_congr {d : Dm} {st : St} (h : Enc m d st)
    (hm : ∀ a, d.b0 ≤ a → a < d.b0 + d.oTmp → m' a = m a) : Enc m' d st := by
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_,
    fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x t hx ht => ?_, fun j hj => ?_,
    fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun t ht => ?_⟩
  · rw [auto hm _ _ (by dm_simp; omega)]; exact h.live i hi
  · rw [auto hm _ _ (by dm_simp; omega)]; exact h.s0 i hi
  · rw [auto hm _ _ (by dm_simp; omega)]; exact h.s1 i hi
  · rw [auto hm _ _ (by dm_simp; omega)]; exact h.nd0 i hi
  · rw [auto hm _ _ (by dm_simp; omega)]; exact h.nd1 i hi
  · rw [auto hm _ _ (by dm_simp; omega)]; exact h.deg x hx
  · rw [auto hm _ _ (by dm_simp; omega)]; exact h.wt x hx
  · rw [auto hm _ _ (by dm_simp; omega)]; exact h.exb x hx
  · have := slot_lt hx ht
    rw [auto hm _ _ (by dm_simp; omega)]; exact h.ex x t hx ht
  · rw [auto hm _ _ (by dm_simp; omega)]; exact h.cnt j hj
  · rw [auto hm _ _ (by dm_simp; omega)]; exact h.nxt j hj
  · rw [auto hm _ _ (by dm_simp; omega)]; exact h.prv j hj
  · rw [auto hm _ _ (by dm_simp; omega)]; exact h.eg j hj
  · rw [auto hm _ _ (by dm_simp; omega)]; exact h.pz j hj
  · rw [auto hm _ _ (by dm_simp; omega)]; exact h.stk t ht

theorem Enc.st_congr {d : Dm} {st st' : St} (h : Enc m d st)
    (h1 : ∀ i, i < d.K → st'.live i = st.live i) (h2 : ∀ i, i < d.K → st'.s0 i = st.s0 i)
    (h3 : ∀ i, i < d.K → st'.s1 i = st.s1 i) (h4 : ∀ i, i < d.K → st'.nd0 i = st.nd0 i)
    (h5 : ∀ i, i < d.K → st'.nd1 i = st.nd1 i) (h6 : ∀ x, x < d.R → st'.deg x = st.deg x)
    (h7 : ∀ x, x < d.R → st'.wt x = st.wt x)
    (h8 : ∀ x t, x < d.R → t < d.D → st'.ex x t = st.ex x t)
    (h9 : ∀ j, j < d.A → st'.cnt j = st.cnt j) (h10 : ∀ j, j < d.A → st'.nxt j = st.nxt j)
    (h11 : ∀ j, j < d.A → st'.prv j = st.prv j) (h12 : ∀ j, j < d.A → st'.eg j = st.eg j)
    (h13 : ∀ j, j < d.A → st'.pz j = st.pz j) (h14 : ∀ t, t < d.cap → st'.stk t = st.stk t) :
    Enc m d st' :=
  ⟨fun i hi => auto (h.live i hi).trans, fun i hi => auto (h.s0 i hi).trans,
    fun i hi => auto (h.s1 i hi).trans, fun i hi => auto (h.nd0 i hi).trans,
    fun i hi => auto (h.nd1 i hi).trans, fun x hx => auto (h.deg x hx).trans,
    fun x hx => auto (h.wt x hx).trans, h.exb,
    fun x t hx ht => auto (h.ex x t hx ht).trans,
    fun j hj => auto (h.cnt j hj).trans, fun j hj => auto (h.nxt j hj).trans,
    fun j hj => auto (h.prv j hj).trans, fun j hj => auto (h.eg j hj).trans,
    fun j hj => auto (h.pz j hj).trans, fun t ht => auto (h.stk t ht).trans⟩

/-! ## List facts -/

theorem exl_length (st : St) (x : ℕ) : (st.exl x).length = st.deg x := by
  grind [St.exl]

theorem exl_getD (st : St) (ht : t < st.deg x) : (st.exl x).getD t 0 = st.ex x t := by
  grind [St.exl]

theorem getD_not_mem_take (hl : l.Nodup) (ht : t < l.length) :
    l.getD t 0 ∉ l.take t := by
  intro hm
  have e := List.take_append_drop t l
  grind

theorem mem_take_succ (ht : t < l.length) (a : ℕ) :
    a ∈ l.take (t + 1) ↔ a ∈ l.take t ∨ a = l.getD t 0 := by
  rw [List.take_add_one, List.getElem?_eq_getElem ht, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem ht]
  grind

theorem slot_le (hx : x < R) (ht : t ≤ D) : D * x + t ≤ R * D := by
  have : D * (x + 1) ≤ D * R := auto Nat.mul_le_mul_left
  grind

/-- Layout facts. -/
theorem Dm.lay (d : Dm) : d.oExb + d.R = d.oEx ∧ d.oEx + d.R * d.D ≤ d.oTmp ∧
    d.oTmp + d.D + 1 ≤ d.oEnd ∧ d.oStk + d.cap = d.oTmp ∧ d.oS0 = d.K ∧ d.oS1 = 2 * d.K ∧
    d.oDeg = 5 * d.K ∧ d.oWt = 5 * d.K + d.R ∧ d.oExb = 5 * d.K + 2 * d.R ∧
    d.oCnt = d.oEx + d.R * d.D ∧ d.oNxt = d.oCnt + d.A ∧ d.oPrv = d.oNxt + d.A ∧
    d.oEg = d.oPrv + d.A ∧ d.oPz = d.oEg + d.A ∧ d.oStk = d.oPz + d.A := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  simp only [Dm.oS0, Dm.oS1, Dm.oDeg, Dm.oWt, Dm.oExb, Dm.oEx,
    Dm.oCnt, Dm.oNxt, Dm.oPrv, Dm.oEg, Dm.oPz, Dm.oStk, Dm.cap, Dm.oTmp, Dm.oList, Dm.oEnd] <;>
  omega

/-! ## Gathering the merged exit list -/

/-- Load the exit bases of `X`, `Y` and clear the counters. -/
def rmHead : Stmt := block [.addN 90105 90037 90064, .loadN 90103 90105,
  .addN 90105 90037 90065, .loadN 90104 90105, .constN 90100 0, .constN 90101 0]

/-- Gather `newEx c` into the scratch area. -/
def gatherStmt : Stmt :=
  rmHead ;; appLoop 90103 90066 ;; .instr (.constN 90101 0) ;; appLoop 90104 90067

/-- The registers `90100 … 90109`. -/
def Brm (r : ℕ) : Bool := decide (90100 ≤ r ∧ r < 90110)

attribute [grind =] Brm

theorem wrS_gather : wrS Brm gatherStmt = true := by decide

theorem gather_exec {d : Dm} {st : St}
    (hw : WordsBounded W c) (hC : Cst c E d) (henc : Enc c.nmem d st) (hD : DimOK E d W)
 (hX : X < E.R) (hY : Y < E.R) (hdX : st.deg X ≤ E.D) (hdY : st.deg Y ≤ E.D)
    (hroom : ((st.exl X).filter (· != cc)).length + st.deg Y ≤ E.D + 1)
    (h62 : c.nreg 90062 = cc) (h64 : c.nreg 90064 = X) (h65 : c.nreg 90065 = Y)
    (h66 : c.nreg 90066 = st.deg X) (h67 : c.nreg 90067 = st.deg Y) :
    runs P W gatherStmt c (28 * E.D + 20) c',
      c'.nreg 90100 = ((st.exl X).filter (· != cc) ++ (st.exl Y).filter (· != cc)).length ∧
      c'.nreg 90103 = d.b0 + d.oEx + d.D * X ∧ c'.nreg 90104 = d.b0 + d.oEx + d.D * Y ∧
      (∀ i, i < c'.nreg 90100 → c'.nmem (d.b0 + d.oTmp + i) =
        ((st.exl X).filter (· != cc) ++ (st.exl Y).filter (· != cc)).getD i 0) ∧
      (∀ a, (a < d.b0 + d.oTmp ∨ d.b0 + d.oTmp + (d.D + 1) ≤ a) → c'.nmem a = c.nmem a) ∧
      FrameS Brm c c' := by
  suffices hh : ∃ c' k, Exec P W gatherStmt c c' k ∧ k ≤ 28 * E.D + 20 ∧
      c'.nreg 90100 = ((st.exl X).filter (· != cc) ++ (st.exl Y).filter (· != cc)).length ∧
      c'.nreg 90103 = d.b0 + d.oEx + d.D * X ∧ c'.nreg 90104 = d.b0 + d.oEx + d.D * Y ∧
      (∀ i, i < c'.nreg 90100 → c'.nmem (d.b0 + d.oTmp + i) =
        ((st.exl X).filter (· != cc) ++ (st.exl Y).filter (· != cc)).getD i 0) ∧
      (∀ a, (a < d.b0 + d.oTmp ∨ d.b0 + d.oTmp + (d.D + 1) ≤ a) → c'.nmem a = c.nmem a) by
    obtain ⟨c', k, e, h1, h2, h3, h4, h5, h6⟩ := hh
    exact ⟨c', k, e, h1, h2, h3, h4, h5, h6, exec_frameS e wrS_gather⟩
  have hb := hD.base
  have hW3 := hD.W1
  obtain ⟨y1, y2, y3, -⟩ := d.lay
  rw [← hD.R] at hX hY
  rw [← hD.D] at hdX hdY hroom
  have eX := henc.exb X hX
  have eY := henc.exb Y hY
  have sX := slot_le (D := d.D) hX (le_refl _)
  have sY := slot_le (D := d.D) hY (le_refl _)
  obtain ⟨c₁, k₁, e₁, hk₁, q⟩ : runsEq P W rmHead c 6 c₁,
    (c₁.nreg 90103 = d.b0 + d.oEx + d.D * X ∧ c₁.nreg 90104 = d.b0 + d.oEx + d.D * Y ∧
        c₁.nreg 90100 = 0 ∧ c₁.nreg 90101 = 0 ∧
        keeps c₁ c [90100, 90101, 90103, 90104, 90105] ∧ c₁.nmem = c.nmem) := by
    exec_block
    · rw [hC.bExb, h64]; omega
    · config_simp; rw [hC.bExb, h65]; omega
    · omega
    · omega
    · refine ⟨rfl, ?_, ?_, ?_, ?_, by grind,
        rfl⟩ <;> config_simp
      · rw [hC.bExb, h64, eX]
      · rw [hC.bExb, h65, eY]
  obtain ⟨q103, q104, q100, q101, qr, qm⟩ := q
  have T44 : c₁.nreg 90044 = d.b0 + d.oTmp := by
    rwd [qr, hC.bTmp]
  have T19 : c₁.nreg 90019 = 1 := by
    rwd [qr, hC.one]
  obtain ⟨c₂, k₂, e₂, hk₂, l₂, t₂, f₂, F₂⟩ := auto appLoop_exec (P := P) (rn := 90066) (D' := d.D + 1) (cc := cc)
    (l := st.exl X) (P₀ := []) c₁ _ _ e₁.wb_right q101 q100 rfl _
    q103 (by grind [exl_length]) _ T44 T19
    (fun t ht => by
      rw [exl_length] at ht
      rwd [qm, henc.ex, exl_getD _ ht])
    (fun t ht => by grind [St.exl])
    (by grind [St.exl]) _ (by grind [St.exl])
  have g₂ := F₂.1
  -- reset the counter
  have e₃ := auto Exec.constN (P := P) e₂.wb_right 90101 0
  obtain ⟨c₄, k₄, e₄, hk₄, l₄, t₄, f₄, F₄⟩ := auto appLoop_exec (P := P) (rs := 90104) (rn := 90067)
    (S := d.b0 + d.oEx + d.D * Y) (T := d.b0 + d.oTmp) (D' := d.D + 1) (cc := cc) (l := st.exl Y)
    (P₀ := (st.exl X).filter (· != cc)) _ _ _ e₃.wb_right _
    _ rfl
    _
    _
    (by grind [exl_length])
    _
    _
    _
    (fun t ht => by
      rw [exl_length] at ht
      rwd [f₂,
        qm, henc.ex, exl_getD _ ht])
    (by grind [exl_length])
    (by grind [exl_length]) _
    (by grind [St.exl])
  refine ⟨c₄, _, e₁ ;; e₂ ;; e₃ ;; e₄, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := exl_length st X; have := exl_length st Y; rw [← hD.D]; omega
  · grind
  · rwd [F₄.1]; grind
  · rwd [F₄.1]; grind
  all_goals grind

/-! ## Relabelling the exits of `Y` -/

/-- The state with the exits in `l` of the class `Y = s1 c` relabelled to `X = s0 c`. -/
def St.rel (st : St) (c : ℕ) (l : List ℕ) : St :=
  { st with
    s0 := fun e => if e ∈ l ∧ e ≠ c ∧ st.s0 e = st.s1 c then st.s0 c else st.s0 e
    s1 := fun e => if e ∈ l ∧ e ≠ c ∧ st.s1 e = st.s1 c then st.s0 c else st.s1 e }

/-- Store `r v` at `r p` iff `r a = r b`. -/
def condStore (a b p v : ℕ) : Stmt := .ifLtN a b .skip (.ifLtN b a .skip (.instr (.storeN p v)))

theorem condStore_exec (c : Config) (hw : WordsBounded W c)
    (a b p v : ℕ) :
    runs P W (condStore a b p v) c 5 c', c'.nreg = c.nreg ∧
      c'.nmem = (if c.nreg a = c.nreg b then upd c.nmem (c.nreg p) (c.nreg v) else c.nmem) := by
  unfold condStore
  by_cases_h1
  · exact ⟨c, _, .ifLtN_true h1 (.skip hw), by omega, rfl,
      by grind⟩
  by_cases_h2
  · exact ⟨c, _, .ifLtN_false h1 (.ifLtN_true h2 (.skip hw)), by omega, rfl,
      by grind⟩
  · exact ⟨_, _, .ifLtN_false h1 (.ifLtN_false h2 (Exec.storeN hw p v)), by omega, rfl,
      by grind⟩

theorem Enc.cond_s0 {d : Dm} {S : St} (h : Enc m d S) (he : e < d.K)
    (X Y : ℕ) : Enc (if S.s0 e = Y then upd m (d.b0 + d.oS0 + e) X else m) d
      { S with s0 := Function.update S.s0 e (if S.s0 e = Y then X else S.s0 e) } := by
  split_ifs
  · exact h.set_s0 he X
  · rw [Function.update_eq_self]; omega

theorem Enc.cond_s1 {d : Dm} {S : St} (h : Enc m d S) (he : e < d.K)
    (X Y : ℕ) : Enc (if S.s1 e = Y then upd m (d.b0 + d.oS1 + e) X else m) d
      { S with s1 := Function.update S.s1 e (if S.s1 e = Y then X else S.s1 e) } := by
  split_ifs
  · exact h.set_s1 he X
  · rw [Function.update_eq_self]; omega

/-- Relabel the chord `e` from class `Y` to `X` on either side. -/
def St.relab (S : St) (e X Y : ℕ) : St :=
  { S with
    s0 := Function.update S.s0 e (if S.s0 e = Y then X else S.s0 e)
    s1 := Function.update S.s1 e (if S.s1 e = Y then X else S.s1 e) }

/-- Relabel the chord `r102` from `Y = r65` to `X = r64` on either side. -/
def relOne : Stmt :=
  block [.addN 90105 90031 90102, .loadN 90106 90105] ;;
    condStore 90106 90065 90105 90064 ;;
      block [.addN 90105 90032 90102, .loadN 90106 90105] ;;
        condStore 90106 90065 90105 90064

theorem relOne_exec {d : Dm} {S : St}
    (hw : WordsBounded W c) (hC : Cst c E d) (henc : Enc c.nmem d S) (hD : DimOK E d W)
 (he : e < d.K) (h102 : c.nreg 90102 = e) (h64 : c.nreg 90064 = X)
    (h65 : c.nreg 90065 = Y) :
    runs P W relOne c 14 c', Enc c'.nmem d (S.relab e X Y) ∧
      keeps c' c [90105, 90106] ∧
      (∀ a, (a < d.b0 + d.oS0 ∨ d.b0 + d.oNd0 ≤ a) → c'.nmem a = c.nmem a) := by
  have hb := hD.base
  obtain ⟨y1, y2, y3, y4, y5, y6, -⟩ := d.lay
  have hN0 : d.oNd0 = 3 * d.K := rfl
  obtain ⟨c₁, k₁, e₁, hk₁, q⟩ : runsEq P W (block [.addN 90105 90031 90102,
      .loadN 90106 90105]) c 2 c₁,
    (c₁.nreg 90105 = d.b0 + d.oS0 + e ∧
      c₁.nreg 90106 = S.s0 e ∧ keeps c₁ c [90105, 90106] ∧
      c₁.nmem = c.nmem) := by
    exec_block
    · rw [hC.bS0, h102]; grind [Dm.oExb]
    · refine_rfl_2
      · rw [hC.bS0, h102]
      · rw [hC.bS0, h102, henc.s0 e he]
  obtain ⟨q105, q106, qr, qm⟩ := q
  obtain ⟨c₂, k₂, e₂, hk₂, r₂, m₂⟩ := condStore_exec (P := P) c₁ e₁.wb_right 90106 90065 90105 90064
  have hw₂ := e₂.wb_right
  rwd [q106, qr, h65, q105, qr, h64, qm] at m₂
  have E₂ : Enc c₂.nmem d
      { S with s0 := Function.update S.s0 e (if S.s0 e = Y then X else S.s0 e) } := by
    rw [m₂]; exact henc.cond_s0 he X Y
  obtain ⟨c₃, k₃, e₃, hk₃, q⟩ : runsEq P W (block [.addN 90105 90032 90102,
      .loadN 90106 90105]) c₂ 2 c₃,
    (c₃.nreg 90105 = d.b0 + d.oS1 + e ∧
      c₃.nreg 90106 = S.s1 e ∧ keeps c₃ c [90105, 90106] ∧
      c₃.nmem = c₂.nmem) := by
    have c32 : c₂.nreg 90032 = d.b0 + d.oS1 := by
      rwd [r₂, qr, hC.bS1]
    have c102 : c₂.nreg 90102 = e := by grind
    exec_block
    · grind [Dm.oExb]
    · refine ⟨rfl, ?_, ?_, by grind, rfl⟩ <;>
        config_simp
      · omega
      · rw [c32, c102, E₂.s1 e he]
  obtain ⟨q105', q106', qr', qm'⟩ := q
  obtain ⟨c₄, k₄, e₄, hk₄, r₄, m₄⟩ := condStore_exec (P := P) c₃ e₃.wb_right 90106 90065 90105 90064
  rwd [q106', qr', h65, q105', qr', h64,
    qm'] at m₄
  refine ⟨c₄, _, e₁ ;; e₂ ;; e₃ ;; e₄, by omega, ?_, ?_, ?_⟩
  · rw [m₄]; exact E₂.cond_s1 he X Y
  · grind
  · intro a ha
    rw [m₄, m₂]
    grind

/-- One step of the relabelling loop: the exit `t` of `Y` (at `r104 + t`), skipped if it is
`c = r62`. -/
def relBody : Stmt :=
  block [.addN 90105 90104 90101, .loadN 90102 90105] ;;
    .ifLtN 90102 90062 relOne (.ifLtN 90062 90102 relOne .skip) ;;
      .instr (.addN 90101 90101 90019)

/-- The relabelling loop. -/
def relStmt : Stmt := .instr (.constN 90101 0) ;; .whileLtN 90101 90067 relBody

theorem wrS_rel : wrS Brm relStmt = true := by decide

/-- The facts the relabelling loop keeps. -/
structure RelI (W : ℕ) (d : Dm) (st : St) (cc : ℕ) (c₀ c : Config) : Prop where
  wb : WordsBounded W c
  t_le : c.nreg 90101 ≤ st.deg (st.s1 cc)
  enc : Enc c.nmem d (st.rel cc ((st.exl (st.s1 cc)).take (c.nreg 90101)))
  regs : ∀ r, r ≠ 90101 → r ≠ 90102 → r ≠ 90105 → r ≠ 90106 → c.nreg r = c₀.nreg r
  mem : ∀ a, (a < d.b0 + d.oS0 ∨ d.b0 + d.oNd0 ≤ a) → c.nmem a = c₀.nmem a

theorem relStmt_exec {d : Dm} {st : St}
    (hw : WordsBounded W c) (hC : Cst c E d) (henc : Enc c.nmem d st) (hD : DimOK E d W)
 (hY : st.s1 cc < E.R) (hdY : st.deg (st.s1 cc) ≤ E.D)
    (hnd : (st.exl (st.s1 cc)).Nodup) (hK : ∀ i ∈ st.exl (st.s1 cc), i < E.K)
    (h62 : c.nreg 90062 = cc) (h64 : c.nreg 90064 = st.s0 cc) (h65 : c.nreg 90065 = st.s1 cc)
    (h67 : c.nreg 90067 = st.deg (st.s1 cc))
    (h104 : c.nreg 90104 = d.b0 + d.oEx + d.D * st.s1 cc) :
    runs P W relStmt c (22 * E.D + 3) c', Enc c'.nmem d (st.rel cc (st.exl (st.s1 cc))) ∧
      keeps c' c [90101, 90102, 90105, 90106] ∧
      (∀ a, (a < d.b0 + d.oS0 ∨ d.b0 + d.oNd0 ≤ a) → c'.nmem a = c.nmem a) ∧
      FrameS Brm c c' := by
  suffices hh : ∃ c' k, Exec P W relStmt c c' k ∧ k ≤ 22 * E.D + 3 ∧
      Enc c'.nmem d (st.rel cc (st.exl (st.s1 cc))) ∧
      keeps c' c [90101, 90102, 90105, 90106] ∧
      (∀ a, (a < d.b0 + d.oS0 ∨ d.b0 + d.oNd0 ≤ a) → c'.nmem a = c.nmem a) by
    obtain ⟨c', k, e, h1, h2, h3, h4⟩ := hh
    exact ⟨c', k, e, h1, h2, h3, h4, exec_frameS e wrS_rel⟩
  have hb := hD.base
  have hW3 := hD.W1
  obtain ⟨y1, y2, y3, -⟩ := d.lay
  rw [← hD.R] at hY
  rw [← hD.D] at hdY
  have hKd : ∀ i ∈ st.exl (st.s1 cc), i < d.K := fun i hi => by rw [hD.K]; grind
  have e₀ := Exec.constN (P := P) hw 90101 0 (by omega)
  have I0 : RelI W d st cc c { c with nreg := upd c.nreg 90101 0 } := by
    refine ⟨e₀.wb_right, by grind, ?_, by grind,
      by grind⟩
    refine henc.st_congr (fun _ _ => rfl) (fun i _ => ?_) (fun i _ => ?_) (fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) <;>
      simp [St.rel]
  obtain ⟨c', k, e, I', hx, hk⟩ := Exec.whileLtN_bounded (P := P) (a := 90101) (b := 90067)
    (body := relBody) (RelI W d st cc c) (fun d' => st.deg (st.s1 cc) - d'.nreg 90101) 20
    (fun _ h => h.wb)
    (fun c₁ I ht => by
      obtain ⟨hw₁, ht₁, henc₁, hr₁, hm₁⟩ := I
      rw [hr₁ 90067 (by decide) (by decide) (by decide) (by decide), h67] at ht
      set t := c₁.nreg 90101 with htdef
      set l := st.exl (st.s1 cc) with hldef
      have htl : t < l.length := by grind [exl_length]
      set e₀ := l.getD t 0 with he₀
      have hnot : e₀ ∉ l.take t := getD_not_mem_take hnd htl
      -- load the exit
      obtain ⟨c₂, k₂, ex₂, hk₂, q⟩ : runsEq P W (block [.addN 90105 90104 90101,
          .loadN 90102 90105]) c₁ 2 c₂, (c₂.nreg 90102 = e₀ ∧
          keeps c₂ c₁ [90105, 90102] ∧ c₂.nmem = c₁.nmem) := by
        have s := slot_le (D := d.D) hY (by omega)
        exec_block
        · grind
        · refine ⟨rfl, ?_, by grind, rfl⟩
          config_simp
          rwd [hr₁, h104,
            henc₁.ex, he₀, exl_getD _ ht]
          rfl
      obtain ⟨q102, qr, qm⟩ := q
      have c62 : c₂.nreg 90062 = cc := by
        grind
      -- the relabelling (or not)
      obtain ⟨c₃, k₃, ex₃, hk₃, enc₃, r₃, m₃⟩ : runs P W (.ifLtN 90102 90062 relOne
          (.ifLtN 90062 90102 relOne .skip)) c₂ 17 c₃,
        Enc c₃.nmem d (st.rel cc (l.take (t + 1))) ∧
          keeps c₃ c₂ [90105, 90106] ∧
          (∀ a, (a < d.b0 + d.oS0 ∨ d.b0 + d.oNd0 ≤ a) → c₃.nmem a = c₂.nmem a) := by
        by_cases hec : e₀ = cc
        · refine ⟨c₂, _, auto .ifLtN_false _ (auto .ifLtN_false _ (.skip ex₂.wb_right)), by omega, ?_,
            by grind⟩
          rw [qm]
          refine henc₁.st_congr (fun _ _ => rfl) (fun i _ => ?_) (fun i _ => ?_) (fun _ _ => rfl)
            (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl)
            (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
            (fun _ _ => rfl) <;>
          grind [St.rel, mem_take_succ]
        · obtain ⟨c₃, k₃, ex₃, hk₃, enc₃, r₃, m₃⟩ := relOne_exec ex₂.wb_right (auto hC.frame)
            (by rw [qm]; omega) hD (auto hKd) q102 (show c₂.nreg 90064 = st.s0 cc by
              grind) (show c₂.nreg 90065 = st.s1 cc by
              grind)
          have fin : Enc c₃.nmem d (st.rel cc (l.take (t + 1))) := by
            refine enc₃.st_congr (fun _ _ => rfl) (fun i _ => ?_) (fun i _ => ?_)
              (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
              (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
              (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) <;>
            · simp only [St.rel, St.relab, mem_take_succ htl, ← he₀]
              grind
          by_cases hlt : e₀ < cc
          · exact ⟨c₃, _, auto .ifLtN_true, by omega, fin, r₃, m₃⟩
          · exact ⟨c₃, _, auto .ifLtN_false _
              (auto .ifLtN_true), by omega, fin, r₃, m₃⟩
      have c101 : c₃.nreg 90101 = t := by grind
      have c19 : c₃.nreg 90019 = 1 := by
        rwd [r₃, qr,
          hr₁, hC.one]
      have ex₄ := auto Exec.addN (P := P) ex₃.wb_right 90101 90101 90019
      refine ⟨_, _, ex₂ ;; ex₃ ;; ex₄, ⟨ex₄.wb_right, ?_, ?_, ?_, ?_⟩, by omega, ?_⟩
      all_goals grind) I0
  obtain ⟨hw', ht', henc', hr', hm'⟩ := I'
  rw [auto hr' 90067, h67] at hx
  rw [show c'.nreg 90101 = st.deg (st.s1 cc) by omega, ← exl_length, List.take_length] at henc'
  refine ⟨c', _, e₀ ;; e, ?_, henc', by grind⟩
  · rw [← hD.D]
    omega
  all_goals grind
