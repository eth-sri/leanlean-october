module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.ClusterBfs
public import Chazelle.Programs.Tactics

/-!
# WP-I, part 3: breadth-first search on the RAM

`bfsStmt`: breadth-first search on a rotation system stored in memory (`ClusterMap.lean`), from
a source `s`, over the unblocked darts between unblocked vertices, writing the label `L`, the
level and the parent dart of every reached vertex and the queue of reached vertices.  The
invariants are those of `ClusterBfs.lean`; the arrays are clamped views (`view`) of memory.

## Registers (band `bCluster = 13`)

| register | role |
|---|---|
| `130001` | the constant `1` (set by the caller) |
| `130100 … 130105` | bases of `opp`, `rot`, `vert`, `first`, `db`, `vb` (read only) |
| `130106 … 130109` | bases of `lab`, `lev`, `par`, `q` (written) |
| `130110`, `130111`, `130112` | `nv` (the sentinel), the label `L`, the source `s` |
| `130120`, `130121` | queue head `h` and tail `t` |
| `130122`, `130123`, `130124` | the head vertex `u`, `first u`, the current dart `d` |
| `130125`, `130130` | the end-of-orbit flag, the dart counter `j` |
| `130126`, `130127`, `130128`, `130129` | scratch address, scratch word, `w`, `lev u + 1` |

## Cost

`bfs_exec`: at most `20 nv + 45 N + 30` steps (`nv` vertices, `N` darts).
-/

namespace Chazelle.Core.Cluster

open Machine Machine.Stmt Programs

@[expose] public section

/-! ## Generic combinators for statements with a cost bound -/

section gen

variable {c c' : Config} {K₁ K₂ K K' a b k x ri rn j₀ : ℕ} {R₁ R₂ R R' : Config → Prop}
  {S body : Stmt}

variable {P : Polygon} {W : ℕ}

/-- Sequencing of two bounded executions. -/
theorem seqX {s t : Stmt}
    (h₁ : runs P W s c K₁ c₁, R₁ c₁)
    (h₂ : ∀ c₁, R₁ c₁ → runs P W t c₁ K₂ c₂, R₂ c₂) :
    runs P W (s ;; t) c (K₁ + K₂) c₂, R₂ c₂ := by
  obtain ⟨c₁, k₁, e₁, hk₁, r₁⟩ := h₁
  obtain ⟨c₂, k₂, e₂, hk₂, r₂⟩ := h₂ c₁ r₁
  exact ⟨c₂, k₁ + k₂, e₁ ;; e₂, by omega, r₂⟩

/-- Weakening of the bound and of the postcondition. -/
theorem weakenX {s : Stmt}
    (h : runs P W s c K c', R c') (hK : K ≤ K') (hR : ∀ c', R c' → R' c') :
    runs P W s c K' c', R' c' := by
  grind

/-- `if x ≠ 1 then S`, with `nreg 130001 = 1`. -/
def ifNe1 (x : ℕ) (S : Stmt) : Stmt := .ifLtN x 130001 S (.ifLtN 130001 x S .skip)

/-- The test `x ≠ 1`. -/
theorem ifNe1_exec (hw : WordsBounded W c)
    (hone : c.nreg 130001 = 1) (x : ℕ)
    (hS : c.nreg x ≠ 1 → runs P W S c K c', R c')
    (hskip : c.nreg x = 1 → R c) :
    runs P W (ifNe1 x S) c (K + 4) c', R c' := by
  unfold ifNe1
  by_cases h1 : c.nreg x < c.nreg 130001
  · obtain ⟨c', k, e, hk, r⟩ := auto hS
    exact ⟨c', k + 1, .ifLtN_true h1 e, by omega, r⟩
  · by_cases h2 : c.nreg 130001 < c.nreg x
    · obtain ⟨c', k, e, hk, r⟩ := auto hS
      exact ⟨c', k + 1 + 2, .ifLtN_false h1 (.ifLtN_true h2 e), by omega, r⟩
    · exact ⟨c, 0 + 2 + 2, .ifLtN_false h1 (.ifLtN_false h2 (.skip hw)), by grind⟩

/-- `whileLtN` with a potential, keeping track of the final potential: the cost plus the final
potential is at most the initial potential plus `2`. -/
theorem whileLtN_pot (I : Config → Prop) (Φ : Config → ℕ)
    (hI : ∀ c, I c → WordsBounded W c)
    (hbody : ∀ c, I c → c.nreg a < c.nreg b →
      ∃ c' k, Exec P W body c c' k ∧ I c' ∧ Φ c' + k + 2 ≤ Φ c)
 (hc : I c) :
    ∃ c' k, Exec P W (.whileLtN a b body) c c' k ∧ I c' ∧ ¬ c'.nreg a < c'.nreg b ∧
      k + Φ c' ≤ Φ c + 2 := by
  induction hn : Φ c using Nat.strong_induction_on generalizing c with
  | _ n ih =>
    by_cases_ht
    · obtain ⟨c₁, k₁, hb, hI₁, hΦ⟩ := hbody c hc ht
      obtain ⟨c', k₂, hl, hI', ht', hk₂⟩ := auto ih (Φ c₁) _ hI₁ rfl
      exact ⟨c', k₁ + 2 + k₂, auto .whileLtN_true, hI', ht', by omega⟩
    · exact ⟨c, 2, .whileLtN_false ht (hI c hc), hc, ht, by omega⟩

/-- `ifNe1` when the flag is not `1`: the body runs, at most `3` extra steps. -/
theorem ifNe1_run (hone : c.nreg 130001 = 1)
    (hx : c.nreg x ≠ 1) (h : Exec P W S c c' k) :
    ∃ k', Exec P W (ifNe1 x S) c c' k' ∧ k' ≤ k + 3 := by
  unfold ifNe1
  by_cases h1 : c.nreg x < c.nreg 130001
  · exact ⟨k + 1, .ifLtN_true h1 h, by omega⟩
  · exact ⟨k + 1 + 2, .ifLtN_false h1 (auto .ifLtN_true), by omega⟩

/-- `ifNe1` when the flag is `1`: nothing happens, in `4` steps. -/
theorem ifNe1_skip (hw : WordsBounded W c) (hone : c.nreg 130001 = 1)
 (hx : c.nreg x = 1) : Exec P W (ifNe1 x S) c c 4 := by
  exact auto .ifLtN_false _ (auto .ifLtN_false _ (.skip hw))

/-- **A counted loop** `while i < n do body`, where the body advances the counter register `ri`
by one and keeps the bound register `rn`: an invariant `I j` indexed by the counter value, a
body cost `≤ B`; total cost `≤ (B + 2) (n - j₀) + 2`. -/
theorem forN (I : ℕ → Config → Prop) (n B : ℕ)
    (hI : ∀ j c, I j c → WordsBounded W c ∧ c.nreg ri = j ∧ c.nreg rn = n)
    (hbody : ∀ j c, j < n → I j c → runs P W body c B c', I (j + 1) c')
 (hc : I j₀ c) (hj₀ : j₀ ≤ n) :
    runs P W (.whileLtN ri rn body) c ((B + 2) * (n - j₀) + 2) c', I n c' := by
  obtain ⟨c', k, e, ⟨j'⟩, htest⟩ := auto Exec.whileLtN_potential (W := W) (b := rn) (fun c => ∃ j, I j c ∧ j ≤ n)
    (fun c => (B + 2) * (n - c.nreg ri)) _
    (fun c ⟨j, h, hjn⟩ htest => by
      obtain_hri_2
      obtain_hri
      omega) ⟨j₀, hc, hj₀⟩
  grind

end gen

/-! ## Layout -/

/-- Two address ranges `[b₁, b₁ + n₁)`, `[b₂, b₂ + n₂)` are disjoint. -/
def Disj (b₁ n₁ b₂ n₂ : ℕ) : Prop := b₁ + n₁ ≤ b₂ ∨ b₂ + n₂ ≤ b₁

attribute [grind =] Disj

/-- The memory layout of a search: bases of the read-only arrays and of the written arrays. -/
structure Lay where
  /-- base of `opp` -/
  bO : ℕ
  /-- base of `rot` -/
  bR : ℕ
  /-- base of `vert` -/
  bV : ℕ
  /-- base of `first` -/
  bF : ℕ
  /-- base of `db` -/
  bDB : ℕ
  /-- base of `vb` -/
  bVB : ℕ
  /-- base of `lab` -/
  bLab : ℕ
  /-- base of `lev` -/
  bLev : ℕ
  /-- base of `par` -/
  bPar : ℕ
  /-- base of `q` -/
  bQ : ℕ
  /-- vertices -/
  nv : ℕ
  /-- darts -/
  N : ℕ

namespace Lay

variable (Y : Lay)

/-- The rotation system read from memory. -/
def env (m : ℕ → ℕ) : Env :=
  ⟨view m Y.bO Y.N, view m Y.bR Y.N, view m Y.bV Y.N, view m Y.bF Y.nv, view m Y.bDB Y.N,
    view m Y.bVB Y.nv, Y.nv, Y.N⟩

/-- The addresses written by the search: the arrays `lab`, `lev`, `par`, `q`. -/
def Written (a : ℕ) : Prop :=
  (Y.bLab ≤ a ∧ a < Y.bLab + Y.nv) ∨ (Y.bLev ≤ a ∧ a < Y.bLev + Y.nv) ∨
    (Y.bPar ≤ a ∧ a < Y.bPar + Y.nv) ∨ (Y.bQ ≤ a ∧ a < Y.bQ + Y.nv)

/-- **A good layout** for the word bound `W`: the written arrays are pairwise disjoint and
disjoint from the read-only ones, and every address and count stays below `W`. -/
structure Good (W : ℕ) : Prop where
  d1 : ∀ b n, (b = Y.bO ∧ n = Y.N) ∨ (b = Y.bR ∧ n = Y.N) ∨ (b = Y.bV ∧ n = Y.N) ∨
      (b = Y.bF ∧ n = Y.nv) ∨ (b = Y.bDB ∧ n = Y.N) ∨ (b = Y.bVB ∧ n = Y.nv) →
    Disj b n Y.bLab Y.nv ∧ Disj b n Y.bLev Y.nv ∧ Disj b n Y.bPar Y.nv ∧ Disj b n Y.bQ Y.nv
  d2 : Disj Y.bLab Y.nv Y.bLev Y.nv ∧ Disj Y.bLab Y.nv Y.bPar Y.nv ∧
    Disj Y.bLab Y.nv Y.bQ Y.nv ∧ Disj Y.bLev Y.nv Y.bPar Y.nv ∧ Disj Y.bLev Y.nv Y.bQ Y.nv ∧
    Disj Y.bPar Y.nv Y.bQ Y.nv
  wO : Y.bO + Y.N ≤ W
  wR : Y.bR + Y.N ≤ W
  wV : Y.bV + Y.N ≤ W
  wF : Y.bF + Y.nv ≤ W
  wDB : Y.bDB + Y.N ≤ W
  wVB : Y.bVB + Y.nv ≤ W
  wLab : Y.bLab + Y.nv ≤ W
  wLev : Y.bLev + Y.nv ≤ W
  wPar : Y.bPar + Y.nv ≤ W
  wQ : Y.bQ + Y.nv ≤ W
  wn : Y.nv + 1 ≤ W
  wN : Y.N + 1 ≤ W

variable {Y}

/-- Memories agreeing outside the written arrays read the same rotation system. -/
@[simp] theorem env_nv (m : ℕ → ℕ) : (Y.env m).nv = Y.nv := rfl

@[simp] theorem env_N (m : ℕ → ℕ) : (Y.env m).N = Y.N := rfl

theorem env_congr {W : ℕ} (hY : Y.Good W) {m m' : ℕ → ℕ} (h : ∀ a, ¬ Y.Written a → m' a = m a) :
    Y.env m' = Y.env m := by
  have key : ∀ b n, (b = Y.bO ∧ n = Y.N) ∨ (b = Y.bR ∧ n = Y.N) ∨ (b = Y.bV ∧ n = Y.N) ∨
      (b = Y.bF ∧ n = Y.nv) ∨ (b = Y.bDB ∧ n = Y.N) ∨ (b = Y.bVB ∧ n = Y.nv) →
      view m' b n = view m b n := by
    intro b n hbn
    obtain ⟨h1⟩ := hY.d1 b n hbn
    refine view_congr fun i hi => h _ ?_
    unfold Written Disj at *
    omega
  grind [env]

end Lay

/-! ## Views of the written arrays after a push -/

set_option hygiene false

local macro "have_he_2" : tactic => `(tactic| (
    have he : (Y.env c0.nmem).rot^[c.nreg 130130] ((Y.env c0.nmem).first
        (qV Y c.nmem (c.nreg 130120))) = c.nreg 130124 := by grind [II.u, II.d, II.d0]
    have hjp' : c.nreg 130130 < per (Y.env c0.nmem).rot (Y.env c0.nmem).N
        ((Y.env c0.nmem).first (qV Y c.nmem (c.nreg 130120))) := by
      grind [Lay.env, II.u, II.d0]))

local macro "obtain_a1" : tactic => `(tactic| (
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hY.d2))

local macro "have_heN" : tactic => `(tactic| (
    have heN : c.nreg 130124 < Y.N := by
      rw [hI.d, hI.d0]; exact hp.ok.injOn.iterate_lt _ (hp.ok.first_lt _ (by rw [hI.u]; exact hI.inv.inv.qlt _ hI.inv.hlt))))

section views

variable {Y : Lay} {W : ℕ}

/-- The written arrays of a configuration's memory. -/
def labV (Y : Lay) (m : ℕ → ℕ) : ℕ → ℕ := view m Y.bLab Y.nv
/-- The level array. -/
def levV (Y : Lay) (m : ℕ → ℕ) : ℕ → ℕ := view m Y.bLev Y.nv
/-- The parent array. -/
def parV (Y : Lay) (m : ℕ → ℕ) : ℕ → ℕ := view m Y.bPar Y.nv
/-- The queue array. -/
def qV (Y : Lay) (m : ℕ → ℕ) : ℕ → ℕ := view m Y.bQ Y.nv

/-- The memory after a push. -/
def pushMem (Y : Lay) (m : ℕ → ℕ) (w t L lu e : ℕ) : ℕ → ℕ :=
  upd (upd (upd (upd m (Y.bLab + w) L) (Y.bLev + w) lu) (Y.bPar + w) e) (Y.bQ + t) w

theorem labV_push (hY : Y.Good W) (m : ℕ → ℕ) {w t : ℕ} (hw : w < Y.nv) (ht : t < Y.nv)
    (L lu e : ℕ) :
    labV Y (pushMem Y m w t L lu e) = Function.update (labV Y m) w L := by
  obtain_a1
  unfold labV pushMem Disj at *
  rwd [view_upd_out, view_upd_out,
    view_upd_out, auto view_upd_in]

theorem levV_push (hY : Y.Good W) (m : ℕ → ℕ) {w t : ℕ} (hw : w < Y.nv) (ht : t < Y.nv)
    (L lu e : ℕ) :
    levV Y (pushMem Y m w t L lu e) = Function.update (levV Y m) w lu := by
  obtain_a1
  unfold levV pushMem Disj at *
  rwd [view_upd_out, view_upd_out,
    auto view_upd_in, view_upd_out]

theorem parV_push (hY : Y.Good W) (m : ℕ → ℕ) {w t : ℕ} (hw : w < Y.nv) (ht : t < Y.nv)
    (L lu e : ℕ) :
    parV Y (pushMem Y m w t L lu e) = Function.update (parV Y m) w e := by
  obtain_a1
  unfold parV pushMem Disj at *
  rwd [view_upd_out, auto view_upd_in,
    view_upd_out, view_upd_out]

theorem qV_push (hY : Y.Good W) (m : ℕ → ℕ) {w t : ℕ} (hw : w < Y.nv) (ht : t < Y.nv)
    (L lu e : ℕ) :
    qV Y (pushMem Y m w t L lu e) = Function.update (qV Y m) t w := by
  obtain_a1
  unfold qV pushMem Disj at *
  rwd [auto view_upd_in, view_upd_out,
    view_upd_out, view_upd_out]

/-- A push writes only the written arrays. -/
theorem pushMem_other (m : ℕ → ℕ) {w t : ℕ} (hw : w < Y.nv) (ht : t < Y.nv) (L lu e : ℕ)
    {a : ℕ} (ha : ¬ Y.Written a) : pushMem Y m w t L lu e a = m a := by
  unfold pushMem Lay.Written at *
  grind

end views

/-! ## Registers and the frame of the search -/

/-- The registers holding the layout, the label, the source and the constant `1`. -/
structure Regs (Y : Lay) (s L : ℕ) (c : Config) : Prop where
  one : c.nreg 130001 = 1
  rO : c.nreg 130100 = Y.bO
  rR : c.nreg 130101 = Y.bR
  rV : c.nreg 130102 = Y.bV
  rF : c.nreg 130103 = Y.bF
  rDB : c.nreg 130104 = Y.bDB
  rVB : c.nreg 130105 = Y.bVB
  rLab : c.nreg 130106 = Y.bLab
  rLev : c.nreg 130107 = Y.bLev
  rPar : c.nreg 130108 = Y.bPar
  rQ : c.nreg 130109 = Y.bQ
  rn : c.nreg 130110 = Y.nv
  rL : c.nreg 130111 = L
  rs : c.nreg 130112 = s

/-- The scratch registers of the search. -/
def Scr (r : ℕ) : Prop := 130120 ≤ r ∧ r ≤ 130130

attribute [grind =] Scr

/-- **The frame of the search** relative to its entry configuration `c0`: only the scratch
registers and the written arrays change. -/
def Fr (Y : Lay) (c0 c : Config) : Prop :=
  (agreesOn r c c0, ¬ Scr r) ∧ c.rreg = c0.rreg ∧ c.rmem = c0.rmem ∧
    c.output = c0.output ∧ ∀ a, ¬ Y.Written a → c.nmem a = c0.nmem a

/-- Changing only scratch registers keeps the frame. -/
theorem Fr.nreg {Y : Lay} {c0 c : Config} (hf : Fr Y c0 c) {f : ℕ → ℕ}
    (hfr : ∀ r, ¬ Scr r → f r = c.nreg r) : Fr Y c0 { c with nreg := f } :=
  ⟨fun r hr => (hfr r hr).trans (hf.1 r hr), hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2⟩

/-- The layout registers survive the frame. -/
theorem Regs.fr {Y : Lay} {s L : ℕ} {c0 c : Config} (h : Regs Y s L c0) (hf : Fr Y c0 c) :
    Regs Y s L c := by
  obtain ⟨h1⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rwa [hf.1 _ (by unfold Scr; omega)])

/-! ## The program -/

/-- Push `w` (address `lab + w` in `130126`): label, level, parent dart, queue entry `t`,
`t := t + 1`. -/
def pushB : Stmt := block [.storeN 130126 130111, .addN 130126 130107 130128,
  .storeN 130126 130129, .addN 130126 130108 130128, .storeN 130126 130124,
  .addN 130126 130109 130121, .storeN 130126 130128, .addN 130121 130121 130001]

/-- Visit `w`: push it unless it is labelled (`lab w < nv`). -/
def visitB : Stmt := block [.addN 130126 130106 130128, .loadN 130127 130126] ;;
  .ifLtN 130127 130110 .skip pushB

/-- An unblocked dart `d`: `w := vert (opp d)`, visit `w` unless it is blocked. -/
def allowB : Stmt := block [.addN 130126 130100 130124, .loadN 130127 130126,
  .addN 130126 130102 130127, .loadN 130128 130126, .addN 130126 130105 130128,
  .loadN 130127 130126] ;; ifNe1 130127 visitB

/-- The current dart `d`: handle it unless it is blocked. -/
def dartB : Stmt := block [.addN 130126 130104 130124, .loadN 130127 130126] ;;
  ifNe1 130127 allowB

/-- Advance: `d := rot d`, `j := j + 1`. -/
def advB : Stmt := block [.addN 130126 130101 130124, .loadN 130124 130126,
  .addN 130130 130130 130001]

/-- End of the orbit: `done := 1` if `d = first u`. -/
def testB : Stmt :=
  .ifLtN 130124 130123 .skip (.ifLtN 130123 130124 .skip (block [.constN 130125 1]))

/-- One dart of the inner loop. -/
def innerBody : Stmt := dartB ;; advB ;; testB

/-- The inner loop: the rotation orbit of `first u`. -/
def innerLoop : Stmt := .whileLtN 130125 130001 innerBody

/-- The head entry: `u := q h`, `lu := lev u + 1`, `d0 := d := first u`, `done := 0`,
`j := 0`. -/
def headB : Stmt := block [.addN 130126 130109 130120, .loadN 130122 130126,
  .addN 130126 130107 130122, .loadN 130129 130126, .addN 130129 130129 130001,
  .addN 130126 130103 130122, .loadN 130123 130126, .copyN 130124 130123, .constN 130125 0,
  .constN 130130 0]

/-- One entry of the queue. -/
def outerBody : Stmt := headB ;; innerLoop ;; .instr (.addN 130120 130120 130001)

/-- The outer loop, while `h < t`. -/
def outerLoop : Stmt := .whileLtN 130120 130121 outerBody

/-- Start: `q 0 := s`, `lab s := L`, `lev s := 0`, `h := 0`, `t := 1`. -/
def initB : Stmt := block [.copyN 130126 130109, .storeN 130126 130112,
  .addN 130126 130106 130112, .storeN 130126 130111, .addN 130126 130107 130112,
  .constN 130127 0, .storeN 130126 130127, .constN 130120 0, .constN 130121 1]

/-- **Breadth-first search.** -/
def bfsStmt : Stmt := initB ;; outerLoop

/-! ## The straight-line pieces -/

section pieces

variable {P : Polygon} {W : ℕ} {Y : Lay} {s L : ℕ}

theorem pushB_exec (hY : Y.Good W) {c : Config} (hw : WordsBounded W c) (hR : Regs Y s L c)
    {w t e lu : ℕ} (hA : c.nreg 130126 = Y.bLab + w) (hW : c.nreg 130128 = w)
    (hT : c.nreg 130121 = t) (hE : c.nreg 130124 = e) (hLU : c.nreg 130129 = lu)
    (hwn : w < Y.nv) (htn : t < Y.nv) :
    runsEq P W pushB c 8 c', c'.nmem = pushMem Y c.nmem w t L lu e ∧ c'.nreg 130121 = t + 1 ∧
      keeps c' c [130126, 130121] ∧
      sameRest c' c := by
  have := hY.wLev; have := hY.wPar; have := hY.wQ; exec_block
  all_goals grind [Regs.rPar, Regs.rLev, Regs.one, pushMem, Regs.rQ, Regs.rL]

end pieces

/-! ## The inner loop -/

/-- **The configuration invariant of the inner loop**: the abstract invariant `InvIn` on the views
of memory, the head vertex `u = q h`, `lu = lev u + 1`, `d0 = first u`, the current dart
`d = rot^[j] d0`, and the flag `done` (`0` while `j < per`, `1` when `j = per`). -/
structure II (Y : Lay) (W s L : ℕ) (lab0 : ℕ → ℕ) (c0 c : Config) : Prop where
  wb : WordsBounded W c
  fr : Fr Y c0 c
  inv : (Y.env c0.nmem).InvIn s L lab0 (labV Y c.nmem) (levV Y c.nmem) (parV Y c.nmem)
    (qV Y c.nmem) (c.nreg 130120) (c.nreg 130121) (c.nreg 130130)
  u : c.nreg 130122 = qV Y c.nmem (c.nreg 130120)
  lu : c.nreg 130129 = levV Y c.nmem (c.nreg 130122) + 1
  d0 : c.nreg 130123 = (Y.env c0.nmem).first (c.nreg 130122)
  d : c.nreg 130124 = (Y.env c0.nmem).rot^[c.nreg 130130] (c.nreg 130123)
  dn : (c.nreg 130125 = 0 ∧ c.nreg 130130 < per (Y.env c0.nmem).rot Y.N (c.nreg 130123)) ∨
    (c.nreg 130125 = 1 ∧ c.nreg 130130 = per (Y.env c0.nmem).rot Y.N (c.nreg 130123))

/-- The state after handling one dart (relative to the registers `R` and memory `m` at the start
of `dartB`, with head index `h`, dart counter `j` and head vertex `u`). -/
def DPost (Y : Lay) (W s L : ℕ) (lab0 : ℕ → ℕ) (c0 : Config) (h j u : ℕ) (R : ℕ → ℕ)
    (m : ℕ → ℕ) (c1 : Config) : Prop :=
  WordsBounded W c1 ∧ Fr Y c0 c1 ∧
    (Y.env c0.nmem).InvIn s L lab0 (labV Y c1.nmem) (levV Y c1.nmem) (parV Y c1.nmem)
      (qV Y c1.nmem) h (c1.nreg 130121) (j + 1) ∧
    (∀ r, r ≠ 130121 → r ≠ 130126 → r ≠ 130127 → r ≠ 130128 → c1.nreg r = R r) ∧
    (∀ i, i < R 130121 → qV Y c1.nmem i = qV Y m i) ∧ R 130121 ≤ c1.nreg 130121 ∧
    levV Y c1.nmem u = levV Y m u

section inner

variable {P : Polygon} {W : ℕ} {Y : Lay} {s L : ℕ} {lab0 : ℕ → ℕ} {c0 : Config}

/-- Reading a read-only array of the entry memory through the frame. -/
theorem Fr.read {c : Config} (hY : Y.Good W) (hf : Fr Y c0 c) {b n i : ℕ}
    (hb : (b = Y.bO ∧ n = Y.N) ∨ (b = Y.bR ∧ n = Y.N) ∨ (b = Y.bV ∧ n = Y.N) ∨
      (b = Y.bF ∧ n = Y.nv) ∨ (b = Y.bDB ∧ n = Y.N) ∨ (b = Y.bVB ∧ n = Y.nv)) (hi : i < n) :
    c.nmem (b + i) = view c0.nmem b n i := by
  rw [view_lt hi]
  refine hf.2.2.2.2 _ ?_
  obtain ⟨h1⟩ := hY.d1 b n hb
  unfold Lay.Written Disj at *
  omega

/-- Visiting `w = head e` for an unblocked dart `e` to an unblocked vertex: skip it if labelled,
push it otherwise. -/
theorem visitB_exec (hY : Y.Good W) (hR0 : Regs Y s L c0) (hp : (Y.env c0.nmem).Pre s L lab0)
    {c c' : Config} (hI : II Y W s L lab0 c0 c) (hjp : c.nreg 130130 <
      per (Y.env c0.nmem).rot Y.N (c.nreg 130123))
    (hw' : WordsBounded W c') (hf' : Fr Y c0 c') (hm' : c'.nmem = c.nmem)
    (hr' : keeps c' c [130126, 130127, 130128])
    (hdb : (Y.env c0.nmem).db (c.nreg 130124) ≠ 1)
    (hW' : c'.nreg 130128 = (Y.env c0.nmem).head (c.nreg 130124))
    (hvb : (Y.env c0.nmem).vb ((Y.env c0.nmem).head (c.nreg 130124)) ≠ 1) :
    runs P W visitB c' 20 c1,
      DPost Y W s L lab0 c0 (c.nreg 130120) (c.nreg 130130) (c.nreg 130122) c.nreg c.nmem c1 := by
  have hR' := hR0.fr hf'
  have hIn := hI.inv
  have hht := hIn.hlt
  have hun : c.nreg 130122 < Y.nv := by rw [hI.u]; exact hIn.inv.qlt _ hht
  have_he_2
  have hfirst : (Y.env c0.nmem).first (c.nreg 130122) < Y.N := hp.ok.first_lt _ hun
  have heN : c.nreg 130124 < Y.N := by
    rw [hI.d, hI.d0]; exact hp.ok.injOn.iterate_lt _ hfirst
  have hwn : (Y.env c0.nmem).head (c.nreg 130124) < Y.nv :=
    hp.ok.vert_lt _ (hp.ok.opp_lt _ heN)
  have hvis := hIn.visited_iff hp heN hdb (by
      rw [← he, hp.ok.vert_iterate _ (by grind [Lay.env, II.u]), hp.ok.vert_first _
        (by grind [Lay.env, II.u])]) hvb
  have := hY.wLab
  refine seqX (K₂ := 18) (R₁ := fun c2 => WordsBounded W c2 ∧ c2.nmem = c.nmem ∧
      c2.nreg 130126 = Y.bLab + (Y.env c0.nmem).head (c.nreg 130124) ∧
      c2.nreg 130127 = labV Y c.nmem ((Y.env c0.nmem).head (c.nreg 130124)) ∧
      keeps c2 c [130126, 130127, 130128] ∧
      c2.nreg 130128 = (Y.env c0.nmem).head (c.nreg 130124) ∧ sameRest c2 c') ?_ ?_
  · exec_block
    · grind [Regs.rLab]
    · refine ⟨by omega, ‹_›, hm', by grind [Regs.rLab], ?_, fun r h1 h2 h3 => ?_,
        by grind, rfl, rfl, rfl⟩
      · config_simp; rw [hR'.rLab, hW', hm', labV, view_lt hwn]
      · config_simp; rw [auto Machine.upd_other, auto Machine.upd_other]
        exact auto hr' r
  · rintro c2 ⟨hw2, hm2, hA2, hX2, hr2, hW2, hrr2⟩
    have hf2 : Fr Y c0 c2 := by
      grind [Fr]
    have hR2 := hR0.fr hf2
    by_cases hv : c2.nreg 130127 < c2.nreg 130110
    · -- already labelled: skip
      refine ⟨c2, 0 + 1, .ifLtN_true hv (.skip hw2), by omega, hw2, hf2, ?_,
        by grind⟩
      rwd [hm2, hr2]
      refine hIn.skip' hjp' he (Or.inr (Or.inr ?_))
      grind [Lay.env, Regs.rn]
    · -- not labelled: push
      rw [hX2, hR2.rn] at hv
      have hnot : ∀ i, i < c.nreg 130121 →
          qV Y c.nmem i ≠ (Y.env c0.nmem).head (c.nreg 130124) := by
        grind [Lay.env]
      have htn : c.nreg 130121 < Y.nv := hIn.inv.t_lt_of_notMem hwn hnot
      obtain ⟨c1, k1, e1, hk1, hm1, hT1, hr1, hrr1, hrm1, ho1⟩ := pushB_exec hY hw2 hR2
        hA2 hW2 (by grind)
        (by rwd [hr2])
        (by rwd [hr2]) hwn htn
      refine ⟨c1, k1 + 2, .ifLtN_false (by grind [Regs.rn]) e1, by omega,
        e1.wb_right, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · refine ⟨fun r hr => ?_, hrr1.trans hf2.2.1, hrm1.trans hf2.2.2.1, ho1.trans hf2.2.2.2.1,
          fun a ha => ?_⟩
        · rw [auto hr1 r]; exact hf2.1 r hr
        · rw [hm1, auto pushMem_other]; exact hf2.2.2.2.2 a ha
      · rw [hm1, hT1, hm2, labV_push hY _ hwn htn, levV_push hY _ hwn htn, parV_push hY _ hwn htn,
          qV_push hY _ hwn htn]
        refine hIn.push' hp hjp' he rfl ?_ hdb hvb hnot
        rw [hI.lu, hI.u]
      · grind
      · intro i hi
        rwd [hm1, hm2, qV_push hY _ hwn htn, Function.update_of_ne]
      · omega
      · rw [hm1, hm2, levV_push hY _ hwn htn, Function.update_of_ne]
        grind [II.u]

/-- The frame of a configuration that differs from `c` only in the scratch registers `130126 …
130128`. -/
theorem fr_scratch {c c1 : Config} (hf : Fr Y c0 c) (hm : c1.nmem = c.nmem)
    (hr : keeps c1 c [130126, 130127, 130128])
    (hrr : c1.rreg = c.rreg) (hrm : c1.rmem = c.rmem) (ho : c1.output = c.output) :
    Fr Y c0 c1 := by
  grind [Fr]

/-- A skipped dart: nothing but scratch registers changed. -/
theorem dpost_skip (_hp : (Y.env c0.nmem).Pre s L lab0) {c c1 : Config}
    (hI : II Y W s L lab0 c0 c)
    (hjp : c.nreg 130130 < per (Y.env c0.nmem).rot Y.N (c.nreg 130123))
    (hw1 : WordsBounded W c1) (hf1 : Fr Y c0 c1) (hm : c1.nmem = c.nmem)
    (hr : keeps c1 c [130126, 130127, 130128])
    (hcase : (Y.env c0.nmem).db (c.nreg 130124) = 1 ∨
      (Y.env c0.nmem).vb ((Y.env c0.nmem).head (c.nreg 130124)) = 1) :
    DPost Y W s L lab0 c0 (c.nreg 130120) (c.nreg 130130) (c.nreg 130122) c.nreg c.nmem c1 := by
  have_he_2
  refine ⟨hw1, hf1, ?_, by grind⟩
  rwd [hm, hr]
  rcases hcase with h | h
  · exact hI.inv.skip' hjp' he (Or.inl h)
  · exact auto hI.inv.skip'

/-- An unblocked dart: read its head and its flag, visit the head unless it is blocked. -/
theorem allowB_exec (hY : Y.Good W) (hR0 : Regs Y s L c0) (hp : (Y.env c0.nmem).Pre s L lab0)
    {c c' : Config} (hI : II Y W s L lab0 c0 c) (hjp : c.nreg 130130 <
      per (Y.env c0.nmem).rot Y.N (c.nreg 130123))
    (hw' : WordsBounded W c') (hf' : Fr Y c0 c') (hm' : c'.nmem = c.nmem)
    (hr' : keeps c' c [130126, 130127, 130128])
    (hdb : (Y.env c0.nmem).db (c.nreg 130124) ≠ 1) :
    runs P W allowB c' 30 c1,
      DPost Y W s L lab0 c0 (c.nreg 130120) (c.nreg 130130) (c.nreg 130122) c.nreg c.nmem c1 := by
  have hR' := hR0.fr hf'
  have_heN
  have hoN : (Y.env c0.nmem).opp (c.nreg 130124) < Y.N := hp.ok.opp_lt _ heN
  have hwn : (Y.env c0.nmem).head (c.nreg 130124) < Y.nv := hp.ok.vert_lt _ hoN
  have r1 : c'.nmem (Y.bO + c.nreg 130124) = (Y.env c0.nmem).opp (c.nreg 130124) :=
    auto Fr.read
  have r2 : c'.nmem (Y.bV + (Y.env c0.nmem).opp (c.nreg 130124)) =
      (Y.env c0.nmem).head (c.nreg 130124) :=
    auto Fr.read
  have r3 : c'.nmem (Y.bVB + (Y.env c0.nmem).head (c.nreg 130124)) =
      (Y.env c0.nmem).vb ((Y.env c0.nmem).head (c.nreg 130124)) :=
    auto Fr.read
  have := hY.wO; have := hY.wV; have := hY.wVB
  refine seqX (K₂ := 24) (R₁ := fun c2 => WordsBounded W c2 ∧ c2.nmem = c.nmem ∧
      c2.nreg 130127 = (Y.env c0.nmem).vb ((Y.env c0.nmem).head (c.nreg 130124)) ∧
      c2.nreg 130128 = (Y.env c0.nmem).head (c.nreg 130124) ∧
      keeps c2 c [130126, 130127, 130128] ∧
      sameRest c2 c') ?_ ?_
  · exec_block
    all_goals grind [Regs.rVB, Regs.rO, Regs.rV]
  · rintro c2 ⟨hw2, hm2, hX2, hW2, hr2, hrr2⟩
    have hf2 : Fr Y c0 c2 := by grind [fr_scratch]
    refine weakenX (ifNe1_exec (K := 20) hw2 ((hR0.fr hf2).one) 130127 (fun hne => ?_) fun heq => ?_)
      (by omega) fun _ h => h
    · rw [hX2] at hne
      exact auto visitB_exec
    grind [dpost_skip]

/-- **One dart** of the inner loop (before the advance): cost `≤ 36`. -/
theorem dartB_exec (hY : Y.Good W) (hR0 : Regs Y s L c0) (hp : (Y.env c0.nmem).Pre s L lab0)
    {c : Config} (hI : II Y W s L lab0 c0 c) (hjp : c.nreg 130130 <
      per (Y.env c0.nmem).rot Y.N (c.nreg 130123)) :
    runs P W dartB c 36 c1,
      DPost Y W s L lab0 c0 (c.nreg 130120) (c.nreg 130130) (c.nreg 130122) c.nreg c.nmem c1 := by
  have hR := hR0.fr hI.fr
  have_heN
  have r1 : c.nmem (Y.bDB + c.nreg 130124) = (Y.env c0.nmem).db (c.nreg 130124) :=
    auto Fr.read hY hI.fr
  have := hY.wDB
  have hw := hI.wb
  refine seqX (K₂ := 34) (R₁ := fun c2 => WordsBounded W c2 ∧ c2.nmem = c.nmem ∧
      c2.nreg 130127 = (Y.env c0.nmem).db (c.nreg 130124) ∧
      keeps c2 c [130126, 130127, 130128] ∧
      sameRest c2 c) ?_ ?_
  · exec_block
    all_goals grind [Regs.rDB]
  · rintro c2 ⟨hw2, hm2, hX2, hr2, hrr2, hrm2, ho2⟩
    have hf2 := auto fr_scratch hI.fr
    refine weakenX (ifNe1_exec (K := 30) hw2 ((hR0.fr hf2).one) 130127 (fun hne => ?_) fun heq => ?_)
      (by omega) fun _ h => h
    · rw [hX2] at hne
      exact auto allowB_exec
    grind [dpost_skip]

/-- **One iteration of the inner loop**: handle the current dart, advance, test the end of the
orbit.  Cost `≤ 48`. -/
theorem innerBody_exec (hY : Y.Good W) (hR0 : Regs Y s L c0) (hp : (Y.env c0.nmem).Pre s L lab0)
    {c : Config} (hI : II Y W s L lab0 c0 c) (hdn : c.nreg 130125 = 0) :
    runs P W innerBody c 48 c', II Y W s L lab0 c0 c' ∧
      c'.nreg 130120 = c.nreg 130120 ∧ c'.nreg 130122 = c.nreg 130122 ∧
      c'.nreg 130123 = c.nreg 130123 ∧ c'.nreg 130129 = c.nreg 130129 ∧
      c'.nreg 130130 = c.nreg 130130 + 1 ∧
      (∀ i, i < c.nreg 130121 → qV Y c'.nmem i = qV Y c.nmem i) ∧
      c.nreg 130121 ≤ c'.nreg 130121 ∧
      (c'.nreg 130125 = 0 ∨ c'.nreg 130130 = per (Y.env c0.nmem).rot Y.N (c.nreg 130123)) := by
  have hjp : c.nreg 130130 < per (Y.env c0.nmem).rot Y.N (c.nreg 130123) := by
    grind [II.dn]
  have hht := hI.inv.hlt
  have hfirst : (Y.env c0.nmem).first (c.nreg 130122) < Y.N := hp.ok.first_lt _ (by rw [hI.u]; exact hI.inv.inv.qlt _ hht)
  have hd0N : c.nreg 130123 < Y.N := by grind [II.d0]
  have heN : c.nreg 130124 < Y.N := by
    rw [hI.d, hI.d0]; exact hp.ok.injOn.iterate_lt _ hfirst
  have hperN : per (Y.env c0.nmem).rot Y.N (c.nreg 130123) ≤ Y.N := per_le hp.ok.injOn hd0N
  have := hY.wR; have := hY.wN
  refine seqX (K₂ := 12) (auto dartB_exec) ?_
  rintro c1 ⟨hw1, hf1, hIn1⟩
  have hR1 := hR0.fr hf1
  have hD1 : c1.nreg 130124 = c.nreg 130124 := by grind
  have hJ1 : c1.nreg 130130 = c.nreg 130130 := by grind
  have rd : c1.nmem (Y.bR + c.nreg 130124) = (Y.env c0.nmem).rot (c.nreg 130124) :=
    auto Fr.read
  refine seqX (K₂ := 9) (R₁ := fun c2 => WordsBounded W c2 ∧ c2.nmem = c1.nmem ∧
      c2.nreg 130124 = (Y.env c0.nmem).rot (c.nreg 130124) ∧
      c2.nreg 130130 = c.nreg 130130 + 1 ∧
      keeps c2 c1 [130124, 130126, 130130] ∧
      sameRest c2 c1) ?_ ?_
  · exec_block
    all_goals grind [Regs.one, Regs.rR]
  · rintro c2 ⟨hw2, hm2, hD2, hJ2⟩
    have hd02 : c2.nreg 130123 = c.nreg 130123 := by
      grind
    -- the facts common to both outcomes of the test
    have hiter : (Y.env c0.nmem).rot (c.nreg 130124) =
        (Y.env c0.nmem).rot^[c.nreg 130130 + 1] (c.nreg 130123) := by
      rw [hI.d, Function.iterate_succ_apply']
    have key : ∀ c3 : Config, WordsBounded W c3 → c3.nmem = c2.nmem → c3.rreg = c2.rreg →
        c3.rmem = c2.rmem → c3.output = c2.output →
        (keeps c3 c2 [130125]) →
        ((c3.nreg 130125 = 0 ∧ c.nreg 130130 + 1 < per (Y.env c0.nmem).rot Y.N (c.nreg 130123)) ∨
          (c3.nreg 130125 = 1 ∧
            c.nreg 130130 + 1 = per (Y.env c0.nmem).rot Y.N (c.nreg 130123))) →
        II Y W s L lab0 c0 c3 ∧
        c3.nreg 130120 = c.nreg 130120 ∧ c3.nreg 130122 = c.nreg 130122 ∧
        c3.nreg 130123 = c.nreg 130123 ∧ c3.nreg 130129 = c.nreg 130129 ∧
        c3.nreg 130130 = c.nreg 130130 + 1 ∧
        (∀ i, i < c.nreg 130121 → qV Y c3.nmem i = qV Y c.nmem i) ∧
        c.nreg 130121 ≤ c3.nreg 130121 ∧
        (c3.nreg 130125 = 0 ∨ c3.nreg 130130 = per (Y.env c0.nmem).rot Y.N (c.nreg 130123)) := by
      intro c3 hw3 hm3 hrr3 hrm3 ho3 hr3 hdn3
      have g : keeps c3 c [130124, 130125, 130126, 130127, 130128, 130130, 130121] := by
        grind
      have e130 : c3.nreg 130130 = c.nreg 130130 + 1 := by grind
      refine ⟨⟨hw3, by
          grind [Fr], by grind, by grind [II.u], by grind [II.lu], ?_, ?_, ?_⟩, auto g 130120, auto g 130122, auto g 130123, auto g 130129, e130, ?_, ?_, ?_⟩
      all_goals grind [II.d0]
    have hdn2 : c2.nreg 130125 = 0 := by
      grind
    unfold testB
    by_cases hlt : c2.nreg 130124 < c2.nreg 130123
    · refine ⟨c2, 0 + 1, .ifLtN_true hlt (.skip hw2), by omega, key c2 hw2 rfl rfl rfl rfl
        (by omega) (Or.inl ⟨hdn2, ?_⟩)⟩
      rcases Nat.lt_or_ge (c.nreg 130130 + 1) (per (Y.env c0.nmem).rot Y.N (c.nreg 130123))
        with h | h
      · omega
      · exfalso
        have heq : c.nreg 130130 + 1 = per (Y.env c0.nmem).rot Y.N (c.nreg 130123) := by omega
        rw [hD2, hd02, hiter, heq, iterate_per (N := Y.N) hp.ok.injOn hd0N] at hlt
        omega
    · by_cases hgt : c2.nreg 130123 < c2.nreg 130124
      · refine ⟨c2, 0 + 1 + 2, .ifLtN_false hlt (.ifLtN_true hgt (.skip hw2)), by omega,
          key c2 hw2 rfl rfl rfl rfl (by omega) (Or.inl ⟨hdn2, ?_⟩)⟩
        rcases Nat.lt_or_ge (c.nreg 130130 + 1) (per (Y.env c0.nmem).rot Y.N (c.nreg 130123))
          with h | h
        · omega
        · exfalso
          have heq : c.nreg 130130 + 1 = per (Y.env c0.nmem).rot Y.N (c.nreg 130123) := by omega
          rw [hD2, hd02, hiter, heq, iterate_per (N := Y.N) hp.ok.injOn hd0N] at hgt
          omega
      · have heqd : c2.nreg 130124 = c2.nreg 130123 := by omega
        have hper : c.nreg 130130 + 1 = per (Y.env c0.nmem).rot Y.N (c.nreg 130123) := by
          rw [hD2, hd02, hiter] at heqd
          by_contra hne
          exact auto iterate_ne_of_lt_per (N := Y.N) hp.ok.injOn hd0N _ _ heqd
        have e3 := auto Exec.constN (P := P) hw2 130125 1
        refine ⟨_, 1 + 2 + 2, .ifLtN_false hlt (.ifLtN_false hgt (Exec.block_cons e3
          (Exec.block_nil e3.wb_right))), by omega, auto key _ e3.wb_right rfl rfl rfl rfl⟩

/-- **The inner loop** over the rotation orbit of `first u`: cost `≤ 50 (deg u + 1) + 2`; at
the end the whole orbit is processed. -/
theorem innerLoop_exec (hY : Y.Good W) (hR0 : Regs Y s L c0)
    (hp : (Y.env c0.nmem).Pre s L lab0) {c : Config} (hI : II Y W s L lab0 c0 c)
    (hdn : c.nreg 130125 = 0) (hj : c.nreg 130130 = 0) :
    runs P W innerLoop c (50 * (per (Y.env c0.nmem).rot Y.N (c.nreg 130123) + 1) + 2) c',
      II Y W s L lab0 c0 c' ∧ c'.nreg 130125 = 1 ∧
      c'.nreg 130130 = per (Y.env c0.nmem).rot Y.N (c.nreg 130123) ∧
      c'.nreg 130120 = c.nreg 130120 ∧ c'.nreg 130122 = c.nreg 130122 ∧
      c'.nreg 130123 = c.nreg 130123 ∧
      (∀ i, i < c.nreg 130121 → qV Y c'.nmem i = qV Y c.nmem i) ∧
      c.nreg 130121 ≤ c'.nreg 130121 := by
  set pr := per (Y.env c0.nmem).rot Y.N (c.nreg 130123) with hpr
  obtain ⟨c', k, e, ⟨hI', h120⟩, htest⟩ :=
    Exec.whileLtN_potential (P := P) (a := 130125) (b := 130001)
    (fun c' => II Y W s L lab0 c0 c' ∧ c'.nreg 130120 = c.nreg 130120 ∧
      c'.nreg 130122 = c.nreg 130122 ∧ c'.nreg 130123 = c.nreg 130123 ∧
      (∀ i, i < c.nreg 130121 → qV Y c'.nmem i = qV Y c.nmem i) ∧
      c.nreg 130121 ≤ c'.nreg 130121)
    (fun c' => 50 * (pr + 1 - c'.nreg 130130 - c'.nreg 130125)) (fun c' h => h.1.wb)
    (fun c1 ⟨hI1, g120, g122, g123, gq, gt⟩ htest => by
      have hone := (hR0.fr hI1.fr).one
      have hdn1 : c1.nreg 130125 = 0 := by omega
      obtain ⟨c2, k2, e2, hk2⟩ :=
        innerBody_exec hY hR0 hp hI1 hdn1
      refine ⟨c2, k2, e2, by grind, ?_⟩
      grind [II.dn]) ⟨hI, rfl, rfl, rfl,
      fun _ _ => rfl, le_rfl⟩
  have hone := (hR0.fr hI'.fr).one
  have hdn' : c'.nreg 130125 = 1 ∧ c'.nreg 130130 = pr := by
    grind [II.dn]
  refine (by grind [innerLoop])

end inner

/-! ## The outer loop -/

/-- **The configuration invariant of the outer loop.** -/
structure OI (Y : Lay) (W s L : ℕ) (lab0 : ℕ → ℕ) (c0 c : Config) : Prop where
  wb : WordsBounded W c
  fr : Fr Y c0 c
  inv : (Y.env c0.nmem).Inv s L lab0 (labV Y c.nmem) (levV Y c.nmem) (parV Y c.nmem)
    (qV Y c.nmem) (c.nreg 130120) (c.nreg 130121)

section outer

variable {P : Polygon} {W : ℕ} {Y : Lay} {s L : ℕ} {lab0 : ℕ → ℕ} {c0 : Config}

/-- The head entry: load `u = q h`, `lev u + 1`, `first u`; start the inner loop. -/
theorem headB_exec (hY : Y.Good W) (hR0 : Regs Y s L c0) (hp : (Y.env c0.nmem).Pre s L lab0)
    {c : Config} (hI : OI Y W s L lab0 c0 c) (hht : c.nreg 130120 < c.nreg 130121) :
    runsEq P W headB c 10 c1, II Y W s L lab0 c0 c1 ∧ c1.nreg 130125 = 0 ∧
      c1.nreg 130130 = 0 ∧ c1.nreg 130120 = c.nreg 130120 ∧ c1.nreg 130121 = c.nreg 130121 ∧
      c1.nmem = c.nmem ∧
      c1.nreg 130123 = (Y.env c0.nmem).first (qV Y c.nmem (c.nreg 130120)) := by
  have hR := hR0.fr hI.fr
  have hw := hI.wb
  have htn : c.nreg 130121 ≤ Y.nv := hI.inv.tn
  have hun : qV Y c.nmem (c.nreg 130120) < Y.nv := hI.inv.qlt _ hht
  have hlev := hI.inv.lev_le _ hht
  have rq : c.nmem (Y.bQ + c.nreg 130120) = qV Y c.nmem (c.nreg 130120) := by
    rwd [qV, view_lt]
  have rl : c.nmem (Y.bLev + qV Y c.nmem (c.nreg 130120)) =
      levV Y c.nmem (qV Y c.nmem (c.nreg 130120)) := by rw [levV, view_lt hun]
  have rf : c.nmem (Y.bF + qV Y c.nmem (c.nreg 130120)) =
      (Y.env c0.nmem).first (qV Y c.nmem (c.nreg 130120)) :=
    auto Fr.read hY hI.fr
  have := hY.wQ; have := hY.wLev; have := hY.wF; exec_block
  · simp only [hR.rQ]; omega
  · grind [Regs.rLev, Regs.rQ]
  · grind [Regs.rLev, Regs.one, Regs.rQ]
  · grind [Regs.rQ, Regs.rF]
  · omega
  · omega
  · refine ⟨rfl, ⟨‹_›, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by config_simp, by config_simp,
      by config_simp, by config_simp, rfl, by grind [Regs.rQ, Regs.rF]⟩
    · exact Fr.nreg hI.fr fun r hr => by
        simp only [Machine.upd_apply]; grind
    · exact hI.inv.start hht
    · config_simp; grind [Regs.rQ]
    · grind [Regs.rLev, Regs.one, Regs.rQ]
    · grind [Regs.rQ, Regs.rF]
    · config_simp; rfl
    · config_simp; left
      simp only [hR.rQ, hR.rF, rq, rf]
      exact per_pos hp.ok.injOn (hp.ok.first_lt _ hun)

/-- **One entry of the queue**: cost `≤ 50 deg u + 63`. -/
theorem outerBody_exec (hY : Y.Good W) (hR0 : Regs Y s L c0) (hp : (Y.env c0.nmem).Pre s L lab0)
    {c : Config} (hI : OI Y W s L lab0 c0 c) (hht : c.nreg 130120 < c.nreg 130121) :
    runs P W outerBody c (50 * (Y.env c0.nmem).deg (qV Y c.nmem (c.nreg 130120)) + 63) c',
      OI Y W s L lab0 c0 c' ∧ c'.nreg 130120 = c.nreg 130120 + 1 ∧
      (∀ i, i < c.nreg 130121 → qV Y c'.nmem i = qV Y c.nmem i) := by
  obtain ⟨c1, k1, e1, hk1, hII1, hdn1, hj1, h120, h121, hm1, h123⟩ :=
    auto headB_exec (P := P)
  obtain ⟨c2, k2, e2, hk2, hII2, hdn2⟩ :=
    auto innerLoop_exec (P := P)
  have hper : per (Y.env c0.nmem).rot Y.N (c1.nreg 130123) =
      (Y.env c0.nmem).deg (qV Y c.nmem (c.nreg 130120)) := by
    rw [h123]; exact hp.ok.per_first (hI.inv.qlt _ hht)
  -- the inner invariant at the end of the orbit
  have hfin : (Y.env c0.nmem).Inv s L lab0 (labV Y c2.nmem) (levV Y c2.nmem) (parV Y c2.nmem)
      (qV Y c2.nmem) (c2.nreg 130120 + 1) (c2.nreg 130121) := by
    refine hII2.inv.finish hp ?_
    grind [Lay.env]
  have hone := (hR0.fr hII2.fr).one
  have htn : c2.nreg 130121 ≤ Y.nv := hII2.inv.inv.tn
  have hht2 := hII2.inv.hlt
  have := hY.wn
  have e3 := auto Exec.addN (P := P) hII2.wb 130120 130120 130001
  refine ⟨_, k1 + (k2 + 1), e1 ;; e2 ;; e3, ?_, ⟨e3.wb_right, ?_, ?_⟩, ?_, ?_⟩
  all_goals grind [Fr.nreg, II.fr]

/-- **The outer loop**: from the invariant, the loop ends with `h = t`; the cost plus
`70 (nv - t) + 50 (N - Σ_{i<t} deg (q i))` at the end is at most the same quantity at the start
plus `2`. -/
theorem outerLoop_exec (hY : Y.Good W) (hR0 : Regs Y s L c0) (hp : (Y.env c0.nmem).Pre s L lab0)
    {c : Config} (hI : OI Y W s L lab0 c0 c) :
    ∃ c' k, Exec P W outerLoop c c' k ∧
      k + (70 * (Y.nv - c'.nreg 130120) + 50 * (Y.N - ∑ i ∈ Finset.range (c'.nreg 130120),
        (Y.env c0.nmem).deg (qV Y c'.nmem i))) ≤
      70 * (Y.nv - c.nreg 130120) + 50 * (Y.N - ∑ i ∈ Finset.range (c.nreg 130120),
        (Y.env c0.nmem).deg (qV Y c.nmem i)) + 2 ∧
      OI Y W s L lab0 c0 c' ∧ c'.nreg 130120 = c'.nreg 130121 := by
  obtain ⟨c', k, e, hI', htest, hk⟩ := whileLtN_pot (OI Y W s L lab0 c0)
    (fun c => 70 * (Y.nv - c.nreg 130120) + 50 * (Y.N - ∑ i ∈ Finset.range (c.nreg 130120),
      (Y.env c0.nmem).deg (qV Y c.nmem i))) (fun c h => h.wb)
    (fun c1 hI1 htest => by
      obtain ⟨c2, k2, e2, hk2, hI2, h120, hq⟩ := auto outerBody_exec (P := P)
      refine ⟨c2, k2, e2, hI2, ?_⟩
      have htn : c1.nreg 130121 ≤ Y.nv := hI1.inv.tn
      have hsum : ∑ i ∈ Finset.range (c2.nreg 130120), (Y.env c0.nmem).deg (qV Y c2.nmem i) =
          ∑ i ∈ Finset.range (c1.nreg 130120), (Y.env c0.nmem).deg (qV Y c1.nmem i) +
            (Y.env c0.nmem).deg (qV Y c1.nmem (c1.nreg 130120)) := by
        rw [h120, Finset.sum_range_succ, hq _ htest]
        congr 1
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [auto hq i]
      have hle := hI2.inv.sum_deg_le hp.ok hI2.inv.ht
      grind [Lay.env]) hI
  refine ⟨c', k, e, hk, hI', ?_⟩
  have := hI'.inv.ht
  omega

end outer

/-! ## The whole search -/

section main

variable {P : Polygon} {W : ℕ} {Y : Lay} {s L : ℕ} {c0 : Config}

/-- **Breadth-first search on the RAM.**  From a configuration whose registers hold a good
layout, the label `L` and the source `s` (`Regs`), with the precondition `Pre` (a well-formed
rotation system, `s` unblocked, `L < nv`, the sentinel `nv` in `lab` at every vertex reachable
from `s`), `bfsStmt` runs in at most `70 t + 50 Σ_{i<t} deg (q i) + 11` steps (`t` the
number of reached vertices), changes only the scratch
registers and the arrays `lab`, `lev`, `par`, `q` (`Fr`), and ends with the invariant `Inv` at
`h = t`: the queue holds exactly the vertices reachable from `s` (`Env.Inv.reach_iff`), they are
labelled `L`, the other labels are unchanged, and the levels and parents form a breadth-first
tree (`Env.Inv.par`, `Env.Inv.lev_head_le`). -/
theorem bfs_exec (hY : Y.Good W) (hR0 : Regs Y s L c0)
    (hp : (Y.env c0.nmem).Pre s L (labV Y c0.nmem)) (hw : WordsBounded W c0) :
    ∃ c' k, Exec P W bfsStmt c0 c' k ∧
      k ≤ 70 * c'.nreg 130121 + 50 * ∑ i ∈ Finset.range (c'.nreg 130121),
        (Y.env c0.nmem).deg (qV Y c'.nmem i) + 11 ∧
      OI Y W s L (labV Y c0.nmem) c0 c' ∧ c'.nreg 130120 = c'.nreg 130121 := by
  have hsn : s < Y.nv := hp.s_lt
  have := hY.wLab; have := hY.wLev; unfold bfsStmt
  have hinit : runs P W initB c0 9 c1,
    OI Y W s L (labV Y c0.nmem) c0 c1 ∧ c1.nreg 130120 = 0 := by
    exec_block
    · grind [Regs.rLab, Regs.rs]
    · grind [Regs.rs, Regs.rLev]
    · omega
    · omega
    · omega
    · refine ⟨by omega, ⟨‹_›, ⟨fun r hr => ?_, rfl, rfl, rfl, fun a ha => ?_⟩, ?_⟩, by config_simp⟩
      · unfold Scr at hr; simp only [Machine.upd_apply]; split_ifs <;> omega
      · simp only [Machine.upd_apply, hR0.rQ, hR0.rLab, hR0.rLev, hR0.rs]
        unfold Lay.Written at ha
        grind
      · simp only [Machine.upd_same, ne_eq, Nat.reduceEqDiff, not_false_eq_true,
          Machine.upd_other, hR0.rQ, hR0.rLab, hR0.rLev, hR0.rs, hR0.rL]
        refine Env.Inv.init hp (by rw [show qV Y (upd (upd (upd c0.nmem Y.bQ s) (Y.bLab + s) L) (Y.bLev + s) 0) =
            Function.update (qV Y c0.nmem) 0 s by
                                       unfold qV
                                       grind [view, Lay.Good.d2], Function.update_self]) (fun v hv' => ?_) (by
            unfold levV
            grind [view])
        rw [show labV Y (upd (upd (upd c0.nmem Y.bQ s) (Y.bLab + s) L) (Y.bLev + s) 0) =
            Function.update (labV Y c0.nmem) s L by
            unfold labV
            grind [view, Lay.Good.d2]]
        grind
  obtain ⟨c1, k1, e1, hk1, hI1, h0⟩ := hinit
  obtain ⟨c', k, e, hk, hI', ht⟩ := auto outerLoop_exec (P := P)
  refine ⟨c', k1 + k, e1 ;; e, ?_, hI', ht⟩
  grind
