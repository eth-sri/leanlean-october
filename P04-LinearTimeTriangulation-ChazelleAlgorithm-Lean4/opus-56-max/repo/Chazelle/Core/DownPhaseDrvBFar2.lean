module

public import Chazelle.Auto
public import Chazelle.Core.DownPhaseDrvBFar1
public import Chazelle.Core.DownPhaseDrvRLib

/-!
# Down-phase base (D9), RAM: the far-end scan

The far end of the vertex chord of `i = r212070` in direction code `d = r212086` is found by a
scan over walk-edge ranges `t < r212034`: range `t` holds the walk edges `(st + u) mod n`,
`u < cnt`, with `(st, cnt)` loaded by `ldRange` (`K = r212012`):

* `K = 0`: the whole walk, `st = 0`, `cnt = n`;
* `K > 0`: arc `j = mem[lp + t]` of the region (`lp = r212033`, arc records at `AB = r216014`):
  `st = s.edge`, `cnt = (e.edge + n - s.edge) mod n + 1`.

`BestOK`: the running σ-nearest candidate over the visited walk edges (`bestOK_step`).
`farS_exec`: after the scan, `BestOK` over all ranges.
-/

namespace Chazelle.Core.DrvB

open Machine Machine.Stmt Programs SignK WalkKey
open DrvR (qE)

@[expose] public section

/-! ## The running minimum -/

variable {Q : Polygon} {n i f bw bq w' f' bw' bq' t st cnt d nR Cm : ℕ} {σ : ℝ} {li : Bool}
  {ES ES' : ℕ → Prop} {c e : Config} {stF cntF : ℕ → ℕ}

/-- **The running σ-nearest candidate** over the walk edges `ES` (of a walk of `n` edges): flag
`f`, best walk edge `bw` and its edge `bq` of `Q`. -/
def BestOK (Q : Polygon) (n i : ℕ) (σ : ℝ) (li : Bool) (ES : ℕ → Prop) (f bw bq : ℕ) : Prop :=
  f ≤ 1 ∧
  (f = 1 → bw < n ∧ ES bw ∧ bq = qE li n bw ∧ Cand Q i σ bq ∧
    ∀ w, ES w → w < n → Cand Q i σ (qE li n w) →
      σ * edgeXAt Q bq i ≤ σ * edgeXAt Q (qE li n w) i) ∧
  (f = 0 → ∀ w, ES w → w < n → ¬ Cand Q i σ (qE li n w))

theorem BestOK.congr
    (h : ∀ w, ES w ↔ ES' w) (hb : BestOK Q n i σ li ES f bw bq) :
    BestOK Q n i σ li ES' f bw bq := by
  grind [BestOK]

/-- **One visited walk edge** `w'`: a candidate replaces the best if there is none or if it is
strictly nearer. -/
theorem bestOK_step
    (hb : BestOK Q n i σ li ES f bw bq) (hw' : w' < n)
    (hup : Cand Q i σ (qE li n w') ∧ (f = 0 ∨
        σ * edgeXAt Q (qE li n w') i < σ * edgeXAt Q bq i) →
      bw' = w' ∧ bq' = qE li n w' ∧ f' = 1)
    (hkeep : ¬ (Cand Q i σ (qE li n w') ∧ (f = 0 ∨
        σ * edgeXAt Q (qE li n w') i < σ * edgeXAt Q bq i)) →
      bw' = bw ∧ bq' = bq ∧ f' = f) :
    BestOK Q n i σ li (fun w => ES w ∨ w = w') f' bw' bq' := by
  grind [BestOK]

/-- The walk edges of the ranges before `t` and the first `u` walk edges of range `t`. -/
def ESr (n : ℕ) (stF cntF : ℕ → ℕ) (t u w : ℕ) : Prop :=
  (∃ t', t' < t ∧ ∃ u', u' < cntF t' ∧ w = (stF t' + u') % n) ∨
    (∃ u', u' < u ∧ w = (stF t + u') % n)

theorem ESr_succ (n : ℕ) (stF cntF : ℕ → ℕ) (t u w : ℕ) :
    ESr n stF cntF t (u + 1) w ↔ ESr n stF cntF t u w ∨ w = (stF t + u) % n := by
  unfold ESr
  constructor
  · rintro (h | ⟨u', hu', rfl⟩)
    · exact Or.inl (Or.inl h)
    grind
  · rintro ((h | ⟨u', hu', rfl⟩) | rfl)
    · exact Or.inl h
    all_goals grind

theorem ESr_next (n : ℕ) (stF cntF : ℕ → ℕ) (t w : ℕ) :
    ESr n stF cntF t (cntF t) w ↔ ESr n stF cntF (t + 1) 0 w := by
  unfold ESr
  constructor
  · rintro (⟨t', ht', h⟩ | h)
    · exact Or.inl ⟨t', by omega, h⟩
    · exact Or.inl ⟨t, by omega, h⟩
  · rintro (⟨t', ht', h⟩ | ⟨u', hu', -⟩)
    · rcases Nat.lt_succ_iff_lt_or_eq.1 ht' with h' | rfl
      · exact Or.inl ⟨t', h', h⟩
      · exact Or.inr h
    omega

theorem ESr_zero (n : ℕ) (stF cntF : ℕ → ℕ) (w : ℕ) : ¬ ESr n stF cntF 0 0 w := by
  grind [ESr]

/-! ## The program -/

/-- Range loader, `K = 0`: the whole walk. -/
def ldAll : Stmt := block [.constN 212093 0, .copyN 212092 212010]

/-- Range loader, `K > 0`: arc `j = mem[lp + t]`, `st = s.edge`, `cnt = arcCnt`. -/
def ldArcR : Stmt :=
  block [.addN 212037 212033 212036, .loadN 212037 212037,
    .addN 212038 212037 212037, .addN 212038 212038 212038, .addN 212038 212038 212037,
    .addN 212038 212038 216014, .addN 212038 212038 212000, .loadN 212093 212038,
    .addN 212038 212038 212002, .loadN 212092 212038, .addN 212092 212092 212010,
    .subN 212092 212092 212093] ;;
  .ifLtN 212092 212010 .skip (.instr (.subN 212092 212092 212010)) ;;
    .instr (.addN 212092 212092 212000)

/-- The range loader. -/
def ldRange : Stmt := .ifLtN 212001 212012 ldArcR ldAll

/-- One range of the scan. -/
def rangeB : Stmt :=
  ldRange ;; .instr (.constN 212091 0) ;; .whileLtN 212091 212092 visitS ;;
    .instr (.addN 212036 212036 212000)

/-- **The far-end scan.** -/
def farS : Stmt :=
  block [.constN 212099 0, .constN 212036 0] ;; .whileLtN 212036 212034 rangeB

/-- The registers the scan writes. -/
def Bfar (r : ℕ) : Bool := Bk r || decide (212036 ≤ r ∧ r ≤ 212038) || decide (212091 ≤ r ∧ r ≤ 212112)

attribute [grind =] Bfar

theorem bfar_vis (r : ℕ) (h : Bvis r = true) : Bfar r = true := by
  grind

theorem wr_ldRange : wr (fun r => decide (r = 212037) || decide (r = 212038) ||
    decide (r = 212092) || decide (r = 212093)) ldRange = true := by decide

/-- The data of range `t`: the whole walk (`K = 0`) or arc `mem[lp + t]` of the region. -/
def LdOK (c : Config) (n t st cnt : ℕ) : Prop :=
  (c.nreg 212012 = 0 ∧ st = 0 ∧ cnt = n) ∨
  (0 < c.nreg 212012 ∧ st = c.nmem (c.nreg 216014 + 5 * c.nmem (c.nreg 212033 + t) + 1) ∧
    st < n ∧ c.nmem (c.nreg 216014 + 5 * c.nmem (c.nreg 212033 + t) + 3) < n ∧
    cnt = (c.nmem (c.nreg 216014 + 5 * c.nmem (c.nreg 212033 + t) + 3) + n - st) % n + 1)

section
variable (h : LdOK c n t st cnt) (hn : 0 < n)
include h hn

theorem LdOK.st_lt : st < n := by
  grind [LdOK]

theorem LdOK.cnt_le :
    cnt ≤ n := by
  rcases h with ⟨-, -, h⟩ | ⟨-, -, -, -, h⟩
  · omega
  · rw [h]; have := Nat.mod_lt (c.nmem (c.nreg 216014 + 5 * c.nmem (c.nreg 212033 + t) + 3) + n - st) hn
    omega

end

section exec

variable {P : Polygon} {W : ℕ}

/-- **The range loader.** -/
theorem ldRange_exec (c : Config) (hw : WordsBounded W c)
    (hn : c.nreg 212010 = n) (hn0 : 0 < n) (ht : c.nreg 212036 = t) (hld : LdOK c n t st cnt)
    (c0 : c.nreg 212000 = 1) (c1 : c.nreg 212001 = 0) (c2 : c.nreg 212002 = 2)
    (hW : 2 * n + 1 ≤ W)
    (hAB : 0 < c.nreg 212012 → c.nreg 216014 + 5 * c.nmem (c.nreg 212033 + t) + 3 ≤ W)
    (hlp : 0 < c.nreg 212012 → c.nreg 212033 + t ≤ W) :
    runs P W ldRange c 18 c', c'.nreg 212093 = st ∧ c'.nreg 212092 = cnt ∧
      FrameB (fun r => decide (r = 212037) || decide (r = 212038) || decide (r = 212092) ||
        decide (r = 212093)) c c' := by
  rcases hld with ⟨hK, hs, hc⟩ | ⟨hK, hs, hsn, hen, hc⟩
  · obtain ⟨c', k, ex, hk, v1, v2⟩ : runsEq P W ldAll c 2 c',
    c'.nreg 212093 = st ∧ c'.nreg 212092 = cnt := by
      exec_block
      all_goals grind
    exact ⟨c', _, auto .ifLtN_false, by omega, v1, v2, exec_frameB (auto .ifLtN_false) wr_ldRange⟩
  · have hAB := hAB hK
    have hlp := hlp hK
    set j := c.nmem (c.nreg 212033 + t) with hj
    set e := c.nmem (c.nreg 216014 + 5 * j + 3) with he
    obtain ⟨c₁, k₁, e₁, hk₁, v1, v2, v38⟩ : runsEq P W (block [.addN 212037 212033 212036,
        .loadN 212037 212037, .addN 212038 212037 212037, .addN 212038 212038 212038,
        .addN 212038 212038 212037, .addN 212038 212038 216014, .addN 212038 212038 212000,
        .loadN 212093 212038, .addN 212038 212038 212002, .loadN 212092 212038,
        .addN 212092 212092 212010, .subN 212092 212092 212093]) c 12 c₁,
      c₁.nreg 212093 = st ∧ c₁.nreg 212092 = e + n - st ∧ c₁.nreg 212010 = n := by
      exec_block
      all_goals try (config_simp; (try simp only [hn, ht, c0, c2]); omega)
      all_goals grind
    have f₁ : FrameB (fun r => decide (r = 212037) || decide (r = 212038) ||
        decide (r = 212092) || decide (r = 212093)) c c₁ := auto exec_frameB
    have c0' : c₁.nreg 212000 = 1 := by grind
    by_cases hlt : e + n - st < n
    · refine ⟨_, _, auto .ifLtN_true _ (e₁ ;; auto .ifLtN_true _ (.skip e₁.wb_right) ;; auto Exec.addN e₁.wb_right 212092 212092 212000), by omega, ?_, ?_, exec_frameB (auto .ifLtN_true _ (e₁ ;; auto .ifLtN_true _ (.skip e₁.wb_right) ;; auto Exec.addN e₁.wb_right 212092 212092 212000)) wr_ldRange⟩
      · grind
      · simp only [Machine.upd_same]; rw [v2, c0', hc, Nat.mod_eq_of_lt hlt]
    · have e₂ := Exec.subN (P := P) e₁.wb_right 212092 212092 212010
      refine ⟨_, _, auto .ifLtN_true _ (e₁ ;; auto .ifLtN_false ;; auto Exec.addN e₂.wb_right 212092 212092 212000), by omega, ?_, ?_, exec_frameB (auto .ifLtN_true _ (e₁ ;; auto .ifLtN_false ;; auto Exec.addN e₂.wb_right 212092 212092 212000)) wr_ldRange⟩
      · grind
      · simp only [Machine.upd_same]
        rwd [Machine.upd_other, v2, v38, c0', hc,
          Nat.mod_eq_sub_mod, Nat.mod_eq_of_lt]


/-- **The walk edges of one range.** -/
theorem visLoop_exec (hG : P.GoodEnv) (hW : P.n + 3 ≤ W) (hW2 : 2 * P.n + 2 ≤ W) (c : Config)
    (hw : WordsBounded W c)
    (hn : c.nreg 212010 = P.n) (hst : c.nreg 212093 = stF t) (hcnt : c.nreg 212092 = cntF t)
    (hu : c.nreg 212091 = 0) (hsn : stF t < P.n) (hcn : cntF t ≤ P.n)
    (hli : c.nreg 212011 = if li then 1 else 0) (hi : c.nreg 212070 = i) (hin : i < P.n)
    (hd : c.nreg 212086 = d) (hd1 : d ≤ 1)
    (c0 : c.nreg 212000 = 1) (c1 : c.nreg 212001 = 0) (c2 : c.nreg 212002 = 2)
    (hb : BestOK P.sheared P.n i (sgnD d) li (ESr P.n stF cntF t 0)
      (c.nreg 212099) (c.nreg 212097) (c.nreg 212098)) :
    runs P W (.whileLtN 212091 212092 visitS) c ((visK + 2) * cntF t + 2) c', FrameB Bvis c c' ∧
      BestOK P.sheared P.n i (sgnD d) li (ESr P.n stF cntF (t + 1) 0)
        (c'.nreg 212099) (c'.nreg 212097) (c'.nreg 212098) := by
  let Inv : ℕ → Config → Prop := fun u e => WordsBounded W e ∧ e.nreg 212091 = u ∧
    e.nreg 212092 = cntF t ∧ FrameB Bvis c e ∧
    BestOK P.sheared P.n i (sgnD d) li (ESr P.n stF cntF t u)
      (e.nreg 212099) (e.nreg 212097) (e.nreg 212098)
  obtain ⟨c', k, ex, ⟨-, -, -, hf, hb'⟩, hk⟩ := auto DrvR.forLoop (W := W) (ir := 212091)
    (nr := 212092) Inv visK (cntF t) _
    (fun u e hu ⟨hw, h1, h2, hf, hbe⟩ => by
      obtain ⟨hb1, hb2⟩ := id hbe
      obtain ⟨e', k, ex, hk, hf', v91, u1⟩ := auto visitS_exec hG hW hW2 e hw (li := li)
        _ _ h1 hsn _
        _ _ hin
        _ hd1 _
        _ _ hb1
        (by grind [qE])
      refine ⟨e', k, ex, ⟨ex.wb_right, v91, by grind, hf.trans hf', ?_⟩,
        hk⟩
      refine (bestOK_step hbe (auto Nat.mod_lt)
        (fun h => ?_) fun h => ?_).congr fun w => (ESr_succ P.n stF cntF t u w).symm
      all_goals grind)
    (show Inv 0 c by grind) (Nat.zero_le _)
  exact ⟨c', k, ex, by omega, hf, hb'.congr (ESr_next P.n stF cntF t)⟩


theorem LdOK.congr (h : LdOK c n t st cnt)
    (h12 : e.nreg 212012 = c.nreg 212012) (h14 : e.nreg 216014 = c.nreg 216014)
    (h33 : e.nreg 212033 = c.nreg 212033) (hm : e.nmem = c.nmem) : LdOK e n t st cnt := by
  grind [LdOK]

set_option maxHeartbeats 4000000 in
/-- **The far-end scan**: the σ-nearest candidate over the walk edges of all ranges. -/
theorem farS_exec (hG : P.GoodEnv) (hW : P.n + 3 ≤ W) (hW2 : 2 * P.n + 2 ≤ W) (c : Config)
    (hw : WordsBounded W c)
    (hn : c.nreg 212010 = P.n) (hnR : c.nreg 212034 = nR)
    (hld : ∀ t, t < nR → LdOK c P.n t (stF t) (cntF t)) (hCm : ∀ t, t < nR → cntF t ≤ Cm)
    (hAB : ∀ t, t < nR → 0 < c.nreg 212012 →
      c.nreg 216014 + 5 * c.nmem (c.nreg 212033 + t) + 3 ≤ W)
    (hlp : 0 < c.nreg 212012 → c.nreg 212033 + nR ≤ W)
    (hli : c.nreg 212011 = if li then 1 else 0) (hi : c.nreg 212070 = i) (hin : i < P.n)
    (hd : c.nreg 212086 = d) (hd1 : d ≤ 1)
    (c0 : c.nreg 212000 = 1) (c1 : c.nreg 212001 = 0) (c2 : c.nreg 212002 = 2) :
    runs P W farS c (((visK + 2) * Cm + 24) * nR + 4) c', FrameB Bfar c c' ∧
      BestOK P.sheared P.n i (sgnD d) li (ESr P.n stF cntF nR 0)
        (c'.nreg 212099) (c'.nreg 212097) (c'.nreg 212098) := by
  have hn0 : 0 < P.n := by omega
  -- the initialisation
  obtain ⟨c₁, k₁, e₁, hk₁, v99, v36⟩ : runsEq P W (block [.constN 212099 0,
      .constN 212036 0]) c 2 c₁,
    c₁.nreg 212099 = 0 ∧ c₁.nreg 212036 = 0 := by
    exec_block
    all_goals grind
  have f₁ : FrameB Bfar c c₁ := auto exec_frameB
  have g₁ := f₁.1
  let Inv : ℕ → Config → Prop := fun t e => WordsBounded W e ∧ e.nreg 212036 = t ∧
    e.nreg 212034 = nR ∧ FrameB Bfar c e ∧
    BestOK P.sheared P.n i (sgnD d) li (ESr P.n stF cntF t 0)
      (e.nreg 212099) (e.nreg 212097) (e.nreg 212098)
  have I0 : Inv 0 c₁ := ⟨e₁.wb_right, v36, by grind, f₁,
    ⟨by omega, by omega,
      fun _ w hw => absurd hw (ESr_zero P.n stF cntF w)⟩⟩
  obtain ⟨c', k, ex, ⟨-, -, -, hf, hb'⟩, hk⟩ := DrvR.forLoop (P := P) (W := W) (ir := 212036)
    (nr := 212034) (body := rangeB) Inv ((visK + 2) * Cm + 22) nR (by grind)
    (fun t e ht ⟨hw, h1, h2, hf, hbe⟩ => by
      have g := hf.1
      obtain ⟨e₁, k₁, x₁, hk₁, s₁, s₂, f₁⟩ := auto ldRange_exec (P := P) e hw
        _ hn0 h1 ((hld t ht).congr (auto g) (g _ (by decide)) (auto g)
          hf.2.2.1)
      have x₂ := Exec.constN (P := P) x₁.wb_right 212091 0 (Nat.zero_le _)
      set e₂ := { e₁ with nreg := upd e₁.nreg 212091 0 } with he₂
      have g₂ : keeps e₂ e₁ [212091] := by grind
      obtain ⟨e₃, k₃, x₃, hk₃, f₃, hb₃⟩ := auto visLoop_exec hG hW hW2 e₂ x₂.wb_right (li := li)
        _ (by rwd [g₂, s₁])
        (by rwd [g₂, s₂]) _ ((hld t ht).st_lt hn0) ((hld t ht).cnt_le hn0)
        _ _ hin
        _ hd1
      -- the range counter
      have v36 : e₃.nreg 212036 = t := by
        grind
      have v00 : e₃.nreg 212000 = 1 := by grind
      have hnRW : nR ≤ W := by have := hw.1 212034; omega
      have x₄ := auto Exec.addN (P := P) x₃.wb_right 212036 212036 212000
      have f₄ : FrameB (fun r => decide (r = 212036)) e₃ _ := exec_frameB x₄ (by decide)
      have hk₃' : k₃ ≤ (visK + 2) * Cm + 2 := by
        grind
      refine ⟨_, _, x₁ ;; x₂ ;; x₃ ;; x₄, ⟨x₄.wb_right, ?_, ?_, ?_, ?_⟩, by omega⟩
      · grind
      · grind
      · refine hf.trans ((fbMono f₁ fun r h => ?_).trans ((fbMono (exec_frameB x₂ (by decide :
          wr (fun r => decide (r = 212091)) (.instr (.constN 212091 0)) = true)) (by grind)).trans
          (auto (fbMono f₃ bfar_vis).trans)))
        all_goals grind
      grind)
    I0 (Nat.zero_le _)
  have e : ((visK + 2) * Cm + 22 + 2) * (nR - 0) = ((visK + 2) * Cm + 24) * nR := by
    grind
  refine ⟨c', _, e₁ ;; ex, by omega, hf, hb'⟩
