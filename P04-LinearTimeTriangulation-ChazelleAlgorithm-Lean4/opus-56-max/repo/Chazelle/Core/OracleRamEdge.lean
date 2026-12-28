module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.OracleRamSig
public import Chazelle.Core.OracleScan

/-!
# Lemma 3.6 (WP-H), RAM part 2: testing one edge of the chain

`edgeT` tests the chain edge `ci` (register `120060`) against the query ray and keeps the best
hit so far (registers `120050` flag, `120051` its edge of `Q`, `120052` its chain edge):

1. `e := (s + ci) mod n`, `e₁ := (e + 1) mod n` (`120061`, `120062`);
2. the height of the ray (vertex `hz`, register `120023`) is in the range of edge `e`: `hz = e`,
   `hz = e₁`, or two height tests with the sign kernel (`120063`);
3. the point of the edge at that height is ahead of the origin (always for a box origin; one
   abscissa test otherwise) (`120066`);
4. it improves on the best hit (one abscissa test) (`120067`); then it becomes the best hit.

Registers read: `120010` `n`, `120011` the constant `1`, `120015` `s`, `120023` `hz`, `120024`
the direction bit (`1`: rightwards), `120025 … 120027` the origin (kind `0, 1`: a symbolic point;
`2`: a box point), `120048` the constant `2`.  Main result: `edgeT_exec`.
-/

namespace Chazelle.Core

namespace OracleR

open Machine Machine.Stmt Programs SignK WalkKey OracleQ

@[expose] public section

/-! ## Small statements -/

/-- `r := r mod n` for `r < 2 n`. -/
def modSub (r nr : ℕ) : Stmt := .ifLtN r nr .skip (.instr (.subN r r nr))

/-- Run `S` if registers `a` and `b` are equal, `T` otherwise. -/
def ifEq (a b : ℕ) (S T : Stmt) : Stmt := .ifLtN a b T (.ifLtN b a T S)

theorem modSub_exec {P : Polygon} {W : ℕ} {r nr : ℕ} (_hr : r ≠ nr) (c : Config)
    (hw : WordsBounded W c) (hv : c.nreg r < 2 * c.nreg nr) :
    runs P W (modSub r nr) c 3 c', c'.nreg r = c.nreg r % c.nreg nr ∧
      keeps c' c [r] ∧ c'.nmem = c.nmem ∧ sameRest c' c := by
  unfold modSub
  by_cases h : c.nreg r < c.nreg nr
  · refine spec_ifLtN_true h (spec_skip hw ⟨by omega, Nat.mod_eq_of_lt h |>.symm, by omega,
      rfl, rfl, rfl, rfl⟩)
  · refine spec_ifLtN_false h (spec_instr (Exec.subN hw r r nr) fun _ => ?_)
    refine ⟨by omega, ?_, fun r' h' => ?_, rfl, rfl, rfl, rfl⟩
    · config_simp
      rwd [Nat.mod_eq_sub_mod, Nat.mod_eq_of_lt]
    · config_simp; rw [auto Machine.upd_other]

/-! ## The semantics of one test -/

section Sem

variable (Q : Polygon) (s hz : ℕ) (σ : ℝ) (zo : Option Point)

/-- The edge of `Q` of chain edge `ci`. -/
def eIdx (n s ci : ℕ) : ℕ := (s + ci) % n

attribute [grind =] eIdx

/-- The point at abscissa `x` is ahead of the origin (`none`: a box origin, always ahead). -/
def Ahead (x : ℝ) : Prop :=
  match zo with
  | none => True
  | some z => (σ = 1 ∧ z.1 < x) ∨ (σ = -1 ∧ x < z.1)

/-- **The ray hits chain edge `ci`** (height in range, point ahead). -/
def HitC (ci : ℕ) : Prop :=
  Spans Q (eIdx Q.n s ci) hz ∧ Ahead σ zo (xe Q (eIdx Q.n s ci) hz)

/-- **The hit on chain edge `ci` comes before the hit on `cb`.** -/
def BetterC (ci cb : ℕ) : Prop :=
  (σ = 1 ∧ xe Q (eIdx Q.n s ci) hz < xe Q (eIdx Q.n s cb) hz) ∨
    (σ = -1 ∧ xe Q (eIdx Q.n s cb) hz < xe Q (eIdx Q.n s ci) hz)

open Classical in
/-- **One step of the scan**: the new best chain edge. -/
noncomputable def upd1 (best : Option ℕ) (ci : ℕ) : Option ℕ :=
  if HitC Q s hz σ zo ci ∧ (∀ cb, best = some cb → BetterC Q s hz σ ci cb) then some ci else best

end Sem

/-- The best chain edge held in the registers. -/
def bestOf (c : Config) : Option ℕ := if c.nreg 120050 = 1 then some (c.nreg 120052) else none

/-- The best-hit registers are consistent. -/
def BestOK (n s mb : ℕ) (c : Config) : Prop :=
  c.nreg 120050 ≤ 1 ∧ (c.nreg 120050 = 1 → c.nreg 120051 = eIdx n s (c.nreg 120052) ∧
    c.nreg 120052 < mb)

/-- The direction of a direction bit. -/
noncomputable def sgnOf (b : ℕ) : ℝ := if b = 1 then 1 else -1

/-- **The origin registers** `120025 …` describe the origin `zo` (`none`: a box origin). -/
def OriginOK (P : Polygon) (c : Config) (zo : Option Point) : Prop :=
  (c.nreg 120025 = 2 ∧ zo = none) ∨
    (c.nreg 120025 < 2 ∧ ∃ p, p.Lt P.n ∧ c.SymPtIn 120025 p ∧ zo = some (p.eval P.sheared))

/-- **The constants the edge test reads.** -/
structure EConst (P : Polygon) (s hz : ℕ) (σb : ℕ) (zo : Option Point) (c : Config) : Prop where
  n : c.nreg 120010 = P.n
  one : c.nreg 120011 = 1
  two : c.nreg 120048 = 2
  rs : c.nreg 120015 = s
  rhz : c.nreg 120023 = hz
  rσ : c.nreg 120024 = σb
  σle : σb ≤ 1
  org : OriginOK P c zo
  s_lt : s < P.n
  hz_lt : hz < P.n

/-- The registers written by the edge test. -/
def BE (r : ℕ) : Bool :=
  Bk r || decide (120050 ≤ r ∧ r ≤ 120052) || decide (120061 ≤ r ∧ r ≤ 120067)

attribute [grind =] BE

/-! ## The program -/

/-- The height range test (`120063 := 1` iff the height of `hz` is in the range of `e`). -/
def spansS : Stmt :=
  let gen : Stmt :=
    sgnS 1 (.vtx 120061) (.vtx 120023) (.vtx 120061) ;;
      .instr (.copyN 120064 10010) ;;
        sgnS 1 (.vtx 120023) (.vtx 120062) (.vtx 120061) ;;
          .instr (.copyN 120065 10010) ;;
            ifEq 120064 120065 (.instr (.constN 120063 1)) (.instr (.constN 120063 0))
  ifEq 120023 120061 (.instr (.constN 120063 1))
    (ifEq 120023 120062 (.instr (.constN 120063 1)) gen)

/-- The ahead test (`120066`). -/
def aheadS : Stmt :=
  .ifLtN 120025 120048
    (.ifLtN 120024 120011
      (sgnS 0 (.edge 120061 120023) (.regs 120025) (.vtx 120061) ;;
        .instr (.copyN 120066 10010))
      (sgnS 0 (.regs 120025) (.edge 120061 120023) (.vtx 120061) ;;
        .instr (.copyN 120066 10010)))
    (.instr (.constN 120066 1))

/-- Take the tested edge as the best hit. -/
def takeS : Stmt := block [.constN 120050 1, .copyN 120051 120061, .copyN 120052 120060]

/-- The comparison with the best hit (`120067`), then the update. -/
def betterS : Stmt :=
  .ifLtN 120050 120011 takeS
    (.ifLtN 120024 120011
        (sgnS 0 (.edge 120051 120023) (.edge 120061 120023) (.vtx 120061) ;;
          .instr (.copyN 120067 10010))
        (sgnS 0 (.edge 120061 120023) (.edge 120051 120023) (.vtx 120061) ;;
          .instr (.copyN 120067 10010)) ;;
      .ifLtN 120067 120011 .skip takeS)

/-- **The edge test.** -/
def edgeT : Stmt :=
  .instr (.addN 120061 120015 120060) ;; modSub 120061 120010 ;;
    .instr (.addN 120062 120061 120011) ;; modSub 120062 120010 ;;
      spansS ;; .ifLtN 120063 120011 .skip
        (aheadS ;; .ifLtN 120066 120011 .skip betterS)

theorem wr_edgeT : wr BE edgeT = true := by decide

end

end OracleR

end Chazelle.Core

namespace Chazelle.Core

namespace OracleR

open Machine Machine.Stmt Programs SignK WalkKey OracleQ

@[expose] public section

/-! ## Execution lemmas -/

section Exec
variable {P : Polygon} {W : ℕ}

theorem ifEq_eq_exec {a b : ℕ} {S T : Stmt} {c c' : Config} {k : ℕ} (h : c.nreg a = c.nreg b)
    (hS : Exec P W S c c' k) : Exec P W (ifEq a b S T) c c' (k + 2 + 2) :=
  auto .ifLtN_false _ (auto .ifLtN_false)

theorem ifEq_ne_exec {a b : ℕ} {S T : Stmt} {c c' : Config} {k : ℕ} (h : c.nreg a ≠ c.nreg b)
    (hT : Exec P W T c c' k) : ∃ k', Exec P W (ifEq a b S T) c c' k' ∧ k' ≤ k + 3 := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · exact ⟨_, .ifLtN_true hlt hT, by omega⟩
  · exact ⟨_, auto .ifLtN_false _ (.ifLtN_true hgt hT), by omega⟩

/-- The value of a `copyN` after a statement. -/
theorem copy_exec {c : Config} (hw : WordsBounded W c) (r a : ℕ) :
    ∃ c', Exec P W (.instr (.copyN r a)) c c' 1 ∧ c'.nreg r = c.nreg a ∧
      keeps c' c [r] :=
  ⟨_, Exec.copyN hw r a, by config_simp, by grind⟩

theorem const_exec {c : Config} (hw : WordsBounded W c) (r v : ℕ) (hv : v ≤ W) :
    ∃ c', Exec P W (.instr (.constN r v)) c c' 1 ∧ c'.nreg r = v ∧
      keeps c' c [r] :=
  ⟨_, Exec.constN hw r v hv, by config_simp, by grind⟩

set_option hygiene false

local macro "obtain_c_11" : tactic => `(tactic| (
    obtain ⟨c', k, ex, hk, hb1, hb⟩ := H
    exact ⟨c', k, ex, hk, exec_frameB ex (by decide), hb1, hb⟩))

/-- **The height range test.** -/
theorem spansS_exec (hG : P.GoodEnv) (hW : P.n + 3 ≤ W) (hD : P.sheared.DistinctHeights)
    (c : Config) (hw : WordsBounded W c) (he : c.nreg 120061 < P.n)
    (he1 : c.nreg 120062 = (c.nreg 120061 + 1) % P.n) (hhz : c.nreg 120023 < P.n) :
    runs P W spansS c 520 c', FrameB BE c c' ∧ c'.nreg 120063 ≤ 1 ∧
      (c'.nreg 120063 = 1 ↔ Spans P.sheared (c.nreg 120061) (c.nreg 120023)) := by
  have_hQn
  set e := c.nreg 120061 with he_def
  set e1 := c.nreg 120062 with he1_def
  set hz := c.nreg 120023 with hz_def
  have he1n : e1 < P.n := by rw [he1]; exact auto Nat.mod_lt
  have hsp := spans_iff P.sheared hD (show e < P.sheared.n by omega) (show hz < P.sheared.n by omega)
  suffices H : ∃ c' k, Exec P W spansS c c' k ∧ k ≤ 520 ∧ c'.nreg 120063 ≤ 1 ∧
      (c'.nreg 120063 = 1 ↔ Spans P.sheared e hz) by
    obtain_c_11
  by_cases h1 : hz = e
  · obtain ⟨c₁, e₁, v₁, -⟩ := auto const_exec (P := P) hw 120063 1
    refine ⟨c₁, _, ifEq_eq_exec h1 e₁,
      by omega, by omega, ?_⟩
    grind
  by_cases h2 : hz = e1
  · obtain ⟨c₁, e₁, v₁, -⟩ := auto const_exec (P := P) hw 120063 1
    obtain ⟨k', ex', hk'⟩ := ifEq_ne_exec (S := .instr (.constN 120063 1)) h1
      (ifEq_eq_exec (T := _) h2 e₁)
    refine ⟨c₁, k', ex', by omega, by omega, ?_⟩
    grind
  -- two height tests
  have hl : ∀ i, i < P.n → (SymPt.vtx i).Lt P.n := fun i hi => hi
  obtain ⟨c₁, k₁, e₁, hk₁, f₁, b₁, s₁⟩ := sgnS_exec hG hW 1 (by norm_num)
    (.vtx 120061) (.vtx 120023) (.vtx 120061) c hw (by decide) (by decide) (by decide)
    rfl rfl rfl (hl _ he) (hl _ hhz) (hl _ he)
  obtain ⟨c₂, e₂, v₂⟩ := copy_exec (P := P) e₁.wb_right 120064 10010
  obtain ⟨c₃, k₃, e₃, hk₃, f₃, b₃, s₃⟩ := sgnS_exec hG hW 1 (by norm_num)
    (.vtx 120023) (.vtx 120062) (.vtx 120061) c₂ e₂.wb_right (by decide) (by decide) (by decide)
    rfl rfl rfl (by grind) (by grind)
    (by grind)
  obtain ⟨c₄, e₄, v₄⟩ := copy_exec (P := P) e₃.wb_right 120065 10010
  rw [show c₂.nreg 120061 = e by grind, show c₂.nreg 120062 = e1 by grind, show c₂.nreg 120023 = hz by grind] at s₃
  simp only [SignTest, SymPt.eval] at s₁ s₃
  have ne1 := hD hz e (by omega) (by omega) h1
  have ne2 := hD hz e1 (by omega) (by omega) h2
  -- the final comparison of the two bits
  obtain ⟨c₅, k₅, e₅, hk₅, u₅, v₅⟩ : runs P W (ifEq 120064 120065
      (.instr (.constN 120063 1)) (.instr (.constN 120063 0))) c₄ 6 c₅,
    c₅.nreg 120063 ≤ 1 ∧ (c₅.nreg 120063 = 1 ↔ c₁.nreg 10010 = c₃.nreg 10010) := by
    by_cases hq : c₄.nreg 120064 = c₄.nreg 120065
    · obtain ⟨c₅, e₅, v₅, -⟩ := const_exec e₄.wb_right 120063 1 (by omega)
      refine ⟨c₅, _, ifEq_eq_exec hq e₅, by omega, by omega, ?_⟩
      grind
    · obtain ⟨c₅, e₅, v₅, -⟩ := auto const_exec (P := P) e₄.wb_right 120063 0
      obtain ⟨k'⟩ := ifEq_ne_exec (S := .instr (.constN 120063 1)) hq e₅
      grind
  obtain ⟨k₆, ex₆, hk₆⟩ := ifEq_ne_exec (S := .instr (.constN 120063 1)) h2 (e₁ ;; e₂ ;; e₃ ;; e₄ ;; e₅)
  obtain ⟨k₇, ex₇, hk₇⟩ := ifEq_ne_exec (S := .instr (.constN 120063 1)) h1 ex₆
  refine ⟨c₅, k₇, ex₇, by omega, u₅, ?_⟩
  grind

/-- **The ahead test.** -/
theorem aheadS_exec (hG : P.GoodEnv) (hW : P.n + 3 ≤ W) {σb : ℕ} {zo : Option Point}
    (c : Config) (hw : WordsBounded W c) (he : c.nreg 120061 < P.n) (hhz : c.nreg 120023 < P.n)
    (hone : c.nreg 120011 = 1) (htwo : c.nreg 120048 = 2) (hσ : c.nreg 120024 = σb) (hσ1 : σb ≤ 1)
    (horg : OriginOK P c zo) :
    runs P W aheadS c 250 c', FrameB BE c c' ∧ c'.nreg 120066 ≤ 1 ∧
      (c'.nreg 120066 = 1 ↔ Ahead (sgnOf σb) zo (xe P.sheared (c.nreg 120061) (c.nreg 120023))) := by
  suffices H : ∃ c' k, Exec P W aheadS c c' k ∧ k ≤ 250 ∧ c'.nreg 120066 ≤ 1 ∧
      (c'.nreg 120066 = 1 ↔ Ahead (sgnOf σb) zo (xe P.sheared (c.nreg 120061) (c.nreg 120023))) by
    obtain_c_11
  rcases horg with ⟨hk2, rfl⟩ | ⟨hk2, p, hp, hpin, rfl⟩
  · obtain ⟨c₁, e₁, v₁, -⟩ := auto const_exec (P := P) hw 120066 1
    exact ⟨c₁, _, auto .ifLtN_false, by omega, by omega, by grind [Ahead]⟩
  · by_cases hs : σb < 1
    · obtain ⟨c₁, k₁, e₁, hk₁⟩ := sgnS_exec hG hW 0 (by norm_num)
        (.edge 120061 120023) (.regs 120025) (.vtx 120061) c hw (by decide) (by decide)
        (by decide) rfl hpin rfl ⟨he, hhz⟩ hp he
      obtain ⟨c₂, e₂, v₂, -⟩ := copy_exec (P := P) e₁.wb_right 120066 10010
      refine ⟨c₂, _, auto .ifLtN_true _ (auto .ifLtN_true _ (e₁ ;; e₂)), by omega,
        by omega, ?_⟩
      grind [SignTest, SymPt.eval, Ahead, xe, sgnOf]
    · obtain ⟨c₁, k₁, e₁, hk₁⟩ := sgnS_exec hG hW 0 (by norm_num)
        (.regs 120025) (.edge 120061 120023) (.vtx 120061) c hw (by decide) (by decide)
        (by decide) hpin rfl rfl hp ⟨he, hhz⟩ he
      obtain ⟨c₂, e₂, v₂, -⟩ := copy_exec (P := P) e₁.wb_right 120066 10010
      refine ⟨c₂, _, auto .ifLtN_true _ (auto .ifLtN_false _ (e₁ ;; e₂)), by omega,
        by omega, ?_⟩
      grind [SignTest, SymPt.eval, Ahead, xe, sgnOf]

/-- **Taking the tested edge.** -/
theorem takeS_exec (c : Config) (hw : WordsBounded W c) (hW : 1 ≤ W) :
    runs P W takeS c 3 c', c'.nreg 120050 = 1 ∧
      c'.nreg 120051 = c.nreg 120061 ∧ c'.nreg 120052 = c.nreg 120060 := by
  exec_block
  all_goals grind

open Classical in
/-- **The comparison with the best hit, and the update.** -/
theorem betterS_exec (hG : P.GoodEnv) (hW : P.n + 3 ≤ W) {s hz σb : ℕ} (c : Config)
    (hw : WordsBounded W c) (he : c.nreg 120061 = eIdx P.n s (c.nreg 120060))
    (hn : 0 < P.n) (hhz : c.nreg 120023 = hz) (hhzn : hz < P.n) (hone : c.nreg 120011 = 1)
    (hσ : c.nreg 120024 = σb) (hσ1 : σb ≤ 1) {mb : ℕ} (hcim : c.nreg 120060 < mb)
    (hb : BestOK P.n s mb c) :
    runs P W betterS c 260 c', FrameB BE c c' ∧ BestOK P.n s mb c' ∧
      bestOf c' = if (∀ cb, bestOf c = some cb → BetterC P.sheared s hz (sgnOf σb)
        (c.nreg 120060) cb) then some (c.nreg 120060) else bestOf c := by
  have_hQn
  suffices H : ∃ c' k, Exec P W betterS c c' k ∧ k ≤ 260 ∧ BestOK P.n s mb c' ∧
      bestOf c' = if (∀ cb, bestOf c = some cb → BetterC P.sheared s hz (sgnOf σb)
        (c.nreg 120060) cb) then some (c.nreg 120060) else bestOf c by
    obtain ⟨c', k, ex, hk, hb', hv⟩ := H
    exact ⟨c', k, ex, hk, auto exec_frameB, hb', hv⟩
  set ci := c.nreg 120060 with hci
  have hen : c.nreg 120061 < P.n := by rw [he]; exact Nat.mod_lt _ hn
  -- taking the edge
  have take : ∀ d : Config, WordsBounded W d → d.nreg 120060 = ci →
      d.nreg 120061 = eIdx P.n s ci →
      runs P W takeS d 3 d', BestOK P.n s mb d' ∧ bestOf d' = some ci := by
    intro d hd h60 h61
    obtain ⟨d'⟩ := auto takeS_exec (P := P) d
    grind [BestOK, bestOf]
  by_cases hf : c.nreg 120050 < 1
  · obtain ⟨c', k, ex, hk, hb', hv⟩ := take c hw rfl he
    refine ⟨c', _, auto .ifLtN_true, by omega, hb', ?_⟩
    grind [bestOf]
  · have hf1 : c.nreg 120050 = 1 := by have := hb.1; omega
    have heb := (hb.2 hf1).1
    obtain ⟨c₂, k₂, e₂, hk₂⟩ : runs P W (.ifLtN 120024 120011
        (sgnS 0 (.edge 120051 120023) (.edge 120061 120023) (.vtx 120061) ;;
          .instr (.copyN 120067 10010))
        (sgnS 0 (.edge 120061 120023) (.edge 120051 120023) (.vtx 120061) ;;
          .instr (.copyN 120067 10010))) c 250 c₂,
      (agreesOn r c₂ c, Bk r = false → r ≠ 120067) ∧ c₂.nreg 120067 ≤ 1 ∧
        (c₂.nreg 120067 = 1 ↔ BetterC P.sheared s hz (sgnOf σb) ci (c.nreg 120052)) := by
      by_cases hs : σb < 1
      · obtain ⟨c₁, k₁, e₁, hk₁⟩ := sgnS_exec hG hW 0 (by norm_num)
          (.edge 120051 120023) (.edge 120061 120023) (.vtx 120061) c hw (by decide) (by decide)
          (by decide) rfl rfl rfl ⟨by rw [heb]; exact Nat.mod_lt _ hn, by omega⟩ ⟨hen, by omega⟩ hen
        obtain ⟨c₂, e₂, v₂⟩ := copy_exec e₁.wb_right 120067 10010
        refine ⟨c₂, _, auto .ifLtN_true _ (e₁ ;; e₂), by omega,
          by grind, by omega, ?_⟩
        grind [SignTest, SymPt.eval, xe, BetterC, sgnOf]
      · obtain ⟨c₁, k₁, e₁, hk₁⟩ := sgnS_exec hG hW 0 (by norm_num)
          (.edge 120061 120023) (.edge 120051 120023) (.vtx 120061) c hw (by decide) (by decide)
          (by decide) rfl rfl rfl ⟨hen, by omega⟩ ⟨by rw [heb]; exact Nat.mod_lt _ hn, by omega⟩ hen
        obtain ⟨c₂, e₂, v₂⟩ := copy_exec e₁.wb_right 120067 10010
        refine ⟨c₂, _, auto .ifLtN_false _ (e₁ ;; e₂), by omega,
          by grind, by omega, ?_⟩
        grind [SignTest, SymPt.eval, xe, BetterC, sgnOf]
    have c11 : c₂.nreg 120011 = 1 := by grind
    by_cases hbt : c₂.nreg 120067 < 1
    · refine ⟨c₂, _, auto .ifLtN_false _ (e₂ ;; auto .ifLtN_true _
        (.skip e₂.wb_right)), by omega, by
          grind [BestOK], ?_⟩
      grind [bestOf]
    · obtain ⟨c₃, k₃, e₃, hk₃, hb₃, hv₃⟩ := auto take c₂ e₂.wb_right
      refine ⟨c₃, _, auto .ifLtN_false _ (e₂ ;; auto .ifLtN_false), by omega, hb₃, ?_⟩
      grind [bestOf]

theorem add_exec {c : Config} (hw : WordsBounded W c) (r a b : ℕ) (h : c.nreg a + c.nreg b ≤ W) :
    ∃ c', Exec P W (.instr (.addN r a b)) c c' 1 ∧ c'.nreg r = c.nreg a + c.nreg b ∧
      keeps c' c [r] ∧ c'.nmem = c.nmem :=
  ⟨_, Exec.addN hw r a b h, by config_simp, by grind, rfl⟩

/-- The origin registers survive a statement that does not write them. -/
theorem originOK_congr {c c' : Config} {zo : Option Point}
    (h : agreesOn r c' c, 120025 ≤ r → r ≤ 120027) (ho : OriginOK P c zo) :
    OriginOK P c' zo := by
  rcases ho with ⟨h1, h2⟩ | ⟨h1, p, hp, hin, h2⟩
  · grind [OriginOK]
  · refine Or.inr ⟨by grind, p, hp, ?_, h2⟩
    cases p with
    | vtx i =>
      grind [Config.SymPtIn]
    | onEdge e h' =>
      grind [Config.SymPtIn]

/-- **The edge test** of chain edge `ci` (register `120060`). -/
theorem edgeT_exec (hG : P.GoodEnv) (hW : 2 * P.n + 3 ≤ W) (hD : P.sheared.DistinctHeights)
    {s hz σb : ℕ} {zo : Option Point} (c : Config) (hw : WordsBounded W c)
    (hc : EConst P s hz σb zo c) (hci : c.nreg 120060 < P.n) {mb : ℕ} (hcim : c.nreg 120060 < mb)
    (hb : BestOK P.n s mb c) :
    runs P W edgeT c 1100 c', FrameB BE c c' ∧ BestOK P.n s mb c' ∧
      bestOf c' = upd1 P.sheared s hz (sgnOf σb) zo (bestOf c) (c.nreg 120060) := by
  have_hQn
  have hn : 0 < P.n := by omega
  have hsn := hc.s_lt
  suffices H : ∃ c' k, Exec P W edgeT c c' k ∧ k ≤ 1100 ∧ BestOK P.n s mb c' ∧
      bestOf c' = upd1 P.sheared s hz (sgnOf σb) zo (bestOf c) (c.nreg 120060) by
    obtain ⟨c', k, ex, hk, hb', hv⟩ := H
    exact ⟨c', k, ex, hk, exec_frameB ex wr_edgeT, hb', hv⟩
  -- e := (s + ci) mod n
  obtain ⟨c₁, e₁, v₁, r₁, -⟩ := add_exec (P := P) hw 120061 120015 120060
    (by rw [hc.rs]; omega)
  rw [hc.rs] at v₁
  obtain ⟨c₂, k₂, e₂, hk₂, v₂, r₂, -⟩ := auto modSub_exec (P := P) (r := 120061) (nr := 120010)
    _ c₁ e₁.wb_right (by grind [EConst.n])
  rwd [v₁, r₁, hc.n] at v₂
  obtain ⟨c₃, e₃, v₃, r₃, -⟩ := add_exec (P := P) e₂.wb_right 120062 120061 120011 (by
    rwd [v₂, r₂, r₁, hc.one]
    have := Nat.mod_lt (s + c.nreg 120060) hn; omega)
  rwd [v₂, r₂, r₁, hc.one] at v₃
  obtain ⟨c₄, k₄, e₄, hk₄, v₄, r₄, -⟩ := auto modSub_exec (P := P) (r := 120062) (nr := 120010)
    _ c₃ e₃.wb_right (by
      rwd [v₃, r₃, r₂, r₁, hc.n]
      have := Nat.mod_lt (s + c.nreg 120060) hn; omega)
  rwd [v₃, r₃, r₂, r₁, hc.n] at v₄
  set ci := c.nreg 120060 with hci_def
  have R₄ : keeps c₄ c [120061, 120062] := by grind
  have x61 : c₄.nreg 120061 = eIdx P.n s ci := by grind
  have hen : eIdx P.n s ci < P.n := Nat.mod_lt _ hn
  have x23 := (R₄ _ (by decide) (by decide)).trans hc.rhz
  obtain ⟨c₅, k₅, e₅, hk₅, -, u₅, v₅⟩ := auto spansS_exec hG _ hD c₄ e₄.wb_right
    _ _ (by rw [x23]; exact hc.hz_lt)
  have f₅ := exec_frameB e₅ (B := fun r => Bk r || decide (120063 ≤ r ∧ r ≤ 120065)) (by decide)
  have R₅ : agreesOn r c₅ c₄, Bk r = false → (r < 120063 ∨ 120065 < r) :=
    by grind
  rw [x61, x23] at v₅
  have hQe : eIdx P.sheared.n s ci = eIdx P.n s ci := by grind
  have hbo₅ : bestOf c₅ = bestOf c := by
    grind [bestOf]
  have G₅ : agreesOn r c₅ c, Bk r = false → (r < 120061 ∨ 120065 < r) :=
    by grind
  have c11 := (G₅ _ (by decide) (by omega)).trans hc.one
  by_cases hsp : c₅.nreg 120063 < 1
  · -- not in range: nothing changes
    have hnsp : ¬ Spans P.sheared (eIdx P.n s ci) hz := by grind
    refine ⟨c₅, _, e₁ ;; e₂ ;; e₃ ;; e₄ ;; e₅ ;; auto .ifLtN_true
      _ (.skip e₅.wb_right), by omega, by
        grind [BestOK], ?_⟩
    unfold upd1 HitC
    grind
  have hsp1 : Spans P.sheared (eIdx P.n s ci) hz := by grind
  -- ahead
  have x61' : c₅.nreg 120061 = eIdx P.n s ci := by grind
  have x23' : c₅.nreg 120023 = hz := by grind
  obtain ⟨c₆, k₆, e₆, hk₆, -, u₆, v₆⟩ := auto aheadS_exec hG _
    c₅ e₅.wb_right _ (by rw [x23']; exact hc.hz_lt) c11
    ((G₅ _ (by decide) (by omega)).trans hc.two) ((G₅ _ (by decide) (by omega)).trans hc.rσ)
    hc.σle (auto originOK_congr _ hc.org)
  rw [x61', x23'] at v₆
  have f₆ := exec_frameB e₆ (B := fun r => Bk r || decide (r = 120066)) (by decide)
  have R₆ : agreesOn r c₆ c₅, Bk r = false → r ≠ 120066 :=
    by grind
  have c11' : c₆.nreg 120011 = 1 := by grind
  by_cases hah : c₆.nreg 120066 < 1
  · refine ⟨c₆, _, e₁ ;; e₂ ;; e₃ ;; e₄ ;; e₅ ;; auto .ifLtN_false
      _ (e₆ ;; auto .ifLtN_true _
        (.skip e₆.wb_right)),
      by omega, ?_, ?_⟩
    all_goals grind [upd1, BestOK, bestOf, HitC]
  have G₆ : agreesOn r c₆ c, Bk r = false → (r < 120061 ∨ 120066 < r) :=
    by grind
  obtain ⟨c₇, k₇, e₇, hk₇, -, hb₇, v₇⟩ := auto betterS_exec hG _ (s := s) c₆ e₆.wb_right _ hn
    ((R₆ _ (by decide) (by decide)).trans x23') hc.hz_lt c11'
    ((G₆ _ (by decide) (by omega)).trans hc.rσ) hc.σle (mb := mb)
      _ (by grind [BestOK])
  have hbo₆ : bestOf c₆ = bestOf c := by
    grind [bestOf]
  rw [show c₆.nreg 120060 = ci from G₆ _ (by decide) (by omega), hbo₆] at v₇
  refine ⟨c₇, _, e₁ ;; e₂ ;; e₃ ;; e₄ ;; e₅ ;; auto .ifLtN_false
    _ (e₆ ;; auto .ifLtN_false),
    by omega, hb₇, ?_⟩
  grind [upd1, HitC]
