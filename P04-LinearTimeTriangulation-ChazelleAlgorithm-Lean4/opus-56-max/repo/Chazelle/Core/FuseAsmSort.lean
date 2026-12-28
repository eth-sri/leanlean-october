module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SortRam
public import Chazelle.Core.FuseAsmColl

/-!
# WP-F fusion assembly, part 5: a comparator of stored triples

`cmp3` compares the items `a, b < K` by the stored triples `(m (T + 3a), m (T + 3a + 1),
m (T + 3a + 2))` lexicographically (base `T` in `70216`, bound `K` in `70217`); items `≥ K` come
after, in their natural order (`le3`).  `cmp3_ok`: its contract `SortR.CmpOK` (band `bFuse`,
registers `70210 … 70215`).
-/

namespace Chazelle.Core.FuseAsm

open Machine Machine.Stmt Programs SignK

@[expose] public section

variable {P : Polygon} {W T a b x0 x1 x2 y0 y1 A₀ K : ℕ} {m₀ g : ℕ → ℕ}

/-- The stored triple of item `a`. -/
def trip (m : ℕ → ℕ) (T a : ℕ) : ℕ × ℕ × ℕ := (m (T + 3 * a), m (T + 3 * a + 1), m (T + 3 * a + 2))

/-- The lexicographic order of triples. -/
def tle (x y : ℕ × ℕ × ℕ) : Prop :=
  x.1 < y.1 ∨ (x.1 = y.1 ∧ (x.2.1 < y.2.1 ∨ (x.2.1 = y.2.1 ∧ x.2.2 ≤ y.2.2)))

instance (x y : ℕ × ℕ × ℕ) : Decidable (tle x y) := by unfold tle; infer_instance

theorem tle_antisymm {x y : ℕ × ℕ × ℕ} (h1 : tle x y) (h2 : tle y x) : x = y := by
  grind [tle]

/-- The order of the items. -/
def le3 (m : ℕ → ℕ) (T K a b : ℕ) : Bool :=
  if a < K then (if b < K then decide (tle (trip m T a) (trip m T b)) else true)
  else (if b < K then false else decide (a ≤ b))

attribute [grind =] le3

section
variable (m : ℕ → ℕ)

theorem le3_total (T K a b : ℕ) : (le3 m T K a b || le3 m T K b a) = true := by
  grind [tle]

theorem le3_trans (T K a b c : ℕ) (h1 : le3 m T K a b = true)
    (h2 : le3 m T K b c = true) : le3 m T K a c = true := by
  grind [tle]

end

/-- Load the triples of the two items into `70210 … 70215`. -/
def ld3 : Stmt := block [.addN 70210 30000 30000, .addN 70210 70210 30000,
  .addN 70210 70210 70216, .loadN 70211 70210, .constN 70215 1, .addN 70210 70210 70215,
  .loadN 70212 70210, .addN 70210 70210 70215, .loadN 70213 70210,
  .addN 70210 30001 30001, .addN 70210 70210 30001, .addN 70210 70210 70216,
  .loadN 70214 70210, .addN 70210 70210 70215, .loadN 70215 70210]

/-- The comparison of two loaded triples: `(70211, 70212, 70213)` against `(70214, 70215, ·)`,
the third component of `b` loaded on demand. -/
def cmpT : Stmt :=
  .ifLtN 70211 70214 (.instr (.constN 30002 1))
    (.ifLtN 70214 70211 (.instr (.constN 30002 0))
      (.ifLtN 70212 70215 (.instr (.constN 30002 1))
        (.ifLtN 70215 70212 (.instr (.constN 30002 0))
          (block [.addN 70210 30001 30001, .addN 70210 70210 30001,
              .addN 70210 70210 70216, .constN 70214 2, .addN 70210 70210 70214,
              .loadN 70214 70210] ;;
            .ifLtN 70214 70213 (.instr (.constN 30002 0)) (.instr (.constN 30002 1))))))

/-- **The comparator.** -/
def cmp3 : Stmt :=
  .ifLtN 30000 70217
    (.ifLtN 30001 70217 (ld3 ;; cmpT) (.instr (.constN 30002 1)))
    (.ifLtN 30001 70217 (.instr (.constN 30002 0))
      (.ifLtN 30001 30000 (.instr (.constN 30002 0)) (.instr (.constN 30002 1))))

/-- The invariant of the comparator: the base, the bound and the memory below `A₀`. -/
def Cmp3J (m₀ : ℕ → ℕ) (A₀ T K : ℕ) (g : ℕ → ℕ) (c : Config) : Prop :=
  c.nreg 70216 = T ∧ c.nreg 70217 = K ∧ sameBelow A₀ c.nmem m₀ ∧
    ∀ r, 70000 ≤ r → r < 70105 → c.nreg r = g r

theorem cmp3J_stable (m₀ : ℕ → ℕ) (A₀ T K : ℕ) (g : ℕ → ℕ) :
    SortR.JStable (Cmp3J m₀ A₀ T K g) A₀ := by
  grind [SortR.JStable, Cmp3J]

theorem ld3_exec (c : Config) (hw : WordsBounded W c)
    (hT : c.nreg 70216 = T) (ha : c.nreg 30000 = a) (hb : c.nreg 30001 = b)
    (haW : T + 3 * a + 2 ≤ W) (hbW : T + 3 * b + 2 ≤ W) :
    runsEq P W ld3 c 15 c',
      c'.nreg 70211 = c.nmem (T + 3 * a) ∧ c'.nreg 70212 = c.nmem (T + 3 * a + 1) ∧
      c'.nreg 70213 = c.nmem (T + 3 * a + 2) ∧ c'.nreg 70214 = c.nmem (T + 3 * b) ∧
      c'.nreg 70215 = c.nmem (T + 3 * b + 1) ∧
      (agreesOn r c' c, (r < 70210 ∨ 70215 < r)) ∧ c'.nmem = c.nmem ∧
      sameRest c' c := by
  exec_block
  all_goals try omega
  all_goals try (simp (disch := omega) only [Machine.upd_same,
    Machine.upd_other, hT, ha, hb]; omega)
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, fun r hr => ?_, rfl, rfl, rfl, rfl⟩
  all_goals simp (disch := omega) only [Machine.upd_same,
    Machine.upd_other, hT, ha, hb]
  all_goals grind

set_option hygiene false

local macro "refine_spec_ifLtN_true_7" : tactic => `(tactic| (
    refine spec_ifLtN_true (by omega) (spec_instr (Exec.constN hw _ _
      (Nat.zero_le _)) fun _ => ⟨by omega, ?_, fun r hr _ => by simp [hr], rfl, rfl, rfl, rfl⟩)
    simp only [upd_same]; rw [ite_eq_right]; omega))

theorem cmpT_exec (c : Config) (hw : WordsBounded W c) (hW : 1 ≤ W)
 (hT : c.nreg 70216 = T) (hb : c.nreg 30001 = b)
    (hbW : T + 3 * b + 2 ≤ W) (h11 : c.nreg 70211 = x0) (h12 : c.nreg 70212 = x1)
    (h13 : c.nreg 70213 = x2) (h14 : c.nreg 70214 = y0) (h15 : c.nreg 70215 = y1) :
    runs P W cmpT c 18 c',
      c'.nreg 30002 = (if tle (x0, x1, x2) (y0, y1, c.nmem (T + 3 * b + 2)) then 1 else 0) ∧
      (agreesOn r c' c, r ≠ 30002 → (r < 70210 ∨ 70215 < r)) ∧ c'.nmem = c.nmem ∧
      sameRest c' c := by
  unfold cmpT tle
  by_cases c1 : x0 < y0
  · refine auto spec_ifLtN_true _ (auto spec_instr (auto Exec.constN))
  refine spec_ifLtN_false (by omega) ?_
  by_cases c2 : y0 < x0
  · refine_spec_ifLtN_true_7
  refine spec_ifLtN_false (by omega) ?_
  by_cases c3 : x1 < y1
  · refine spec_ifLtN_true (by omega) (spec_instr (auto Exec.constN)
      fun _ => ⟨by omega, ?_, fun r hr _ => by simp [hr], rfl, rfl, rfl, rfl⟩)
    simp only [upd_same]; rw [ite_eq_left]; omega
  refine spec_ifLtN_false (by omega) ?_
  by_cases c4 : y1 < x1
  · refine_spec_ifLtN_true_7
  refine spec_ifLtN_false (by omega) ?_
  obtain ⟨c₁, k₁, e₁, hk₁⟩ : runsEq P W (block [.addN 70210 30001 30001, .addN 70210 70210 30001, .addN 70210 70210 70216,
        .constN 70214 2, .addN 70210 70210 70214, .loadN 70214 70210]) c 6 c₁,
    c₁.nreg 70214 = c.nmem (T + 3 * b + 2) ∧ c₁.nreg 70213 = x2 ∧
      (agreesOn r c₁ c, (r < 70210 ∨ 70215 < r)) ∧ c₁.nmem = c.nmem ∧
      sameRest c₁ c := by
    exec_block
    all_goals grind
  refine_spec_seq_2
  by_cases c5 : c.nmem (T + 3 * b + 2) < x2
  · refine auto spec_ifLtN_true _ (auto spec_instr (Exec.constN e₁.wb_right _ _
      (Nat.zero_le _)))
    all_goals grind
  · refine auto spec_ifLtN_false _ (auto spec_instr (auto Exec.constN e₁.wb_right))
    all_goals grind

/-- **The contract of the comparator.** -/
theorem cmp3_ok (hTK : T + 3 * K ≤ A₀)
    (hW : 1 ≤ W) (hAW : A₀ ≤ W) :
    SortR.CmpOK P W cmp3 {bFuse} (Cmp3J m₀ A₀ T K g) (le3 m₀ T K) 40 := by
  intro c hw ⟨j1, j2, j3, j4⟩
  suffices H : ∃ c' k, Exec P W cmp3 c c' k ∧ k ≤ 40 ∧
      c'.nreg 30002 = (if le3 m₀ T K (c.nreg 30000) (c.nreg 30001) then 1 else 0) by
    obtain ⟨c', k, ex, hk⟩ := H
    have f := exec_frameB ex (show wr (fun r => decide (r = 30002) || decide (70210 ≤ r ∧ r ≤ 70215)) cmp3 = true by
        decide)
    have fr := WalkKey.exec_rframe ex (B := fun _ => false) (by decide)
    grind [Cmp3J]
  unfold cmp3 le3
  by_cases ha : c.nreg 30000 < K
  · refine spec_ifLtN_true (by omega) ?_
    by_cases hb : c.nreg 30001 < K
    · refine spec_ifLtN_true (by omega) ?_
      obtain ⟨a, ha'⟩ : ∃ a, c.nreg 30000 = a := by grind
      obtain ⟨b, hb'⟩ : ∃ b, c.nreg 30001 = b := by grind
      obtain ⟨c₁, k₁, e₁, hk₁, v11, v12, v13, v14, v15, r₁, m₁, -⟩ :=
        auto ld3_exec (P := P) c
      obtain ⟨c₂, k₂, e₂, hk₂, v2, -⟩ := auto cmpT_exec (P := P) (T := T) (b := b) c₁ e₁.wb_right
      refine ⟨c₂, _, e₁ ;; e₂, by omega, ?_⟩
      grind [trip]
    · refine spec_ifLtN_false (by omega) (spec_instr (auto Exec.constN)
        fun _ => ⟨by omega, ?_⟩)
      simp [ha, hb]
  · refine spec_ifLtN_false (by omega) ?_
    by_cases hb : c.nreg 30001 < K
    · refine_spec_ifLtN_true_4
      simp [ha, hb]
    · refine spec_ifLtN_false (by omega) ?_
      by_cases hc : c.nreg 30001 < c.nreg 30000
      · refine spec_ifLtN_true hc (spec_instr (auto Exec.constN) fun _ =>
          ⟨by omega, ?_⟩)
        simp [ha, hb]; omega
      · refine spec_ifLtN_false hc (spec_instr (auto Exec.constN) fun _ => ⟨by omega, ?_⟩)
        simp [ha, hb]; omega
