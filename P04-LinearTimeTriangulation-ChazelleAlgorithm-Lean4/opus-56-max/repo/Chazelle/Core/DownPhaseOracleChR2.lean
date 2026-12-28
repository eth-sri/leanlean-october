module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseOracleChR

/-!
# WP-M (E7-B, RAM part 6): the orientation bit of the chain of a stretch

`betaI` computes the orientation bit `sideBeta` of the chain of a stretch into `170075`: `0`
if the top is its first vertex, else, with `A`, `v`, `B` the vertices of `Q` before, at and after
the top (`nbrI`, indices modulo `n`), six sign tests (`testsI`) and a decision tree (`logI`)
following `BetaF` (`sideBeta_ch`).
-/

namespace Chazelle.Core.IOrc

open Machine Machine.Stmt Programs SignK WalkKey Brute SweepPrim

@[expose] public section

/-! ## The programs -/

variable {v op a b d dst A B : ℕ}

/-- The neighbours of the top: `170080 := (v + n - 1) mod n`, `170081 := (v + 1) mod n`. -/
def nbrI : Stmt :=
  block [.addN 170080 170079 170019, .addN 170081 170079 170011] ;;
    .ifLtN 170080 170010 .skip (block [.subN 170080 170080 170010]) ;;
      .ifLtN 170081 170010 .skip (block [.constN 170081 0])

/-- The six sign tests. -/
def testsI : Stmt :=
  testS 2 (.v 170080) (.v 170079) (.v 170081) 170082 ;;
  testS 3 (.v 170080) (.v 170079) (.v 170081) 170083 ;;
  testS 0 (.v 170079) (.v 170081) (.v 170079) 170085 ;;
  testS 0 (.v 170080) (.v 170079) (.v 170080) 170086 ;;
  testS 1 (.v 170079) (.v 170081) (.v 170079) 170087 ;;
  testS 1 (.v 170081) (.v 170079) (.v 170081) 170088

/-- `170075 := v`. -/
def setB (v : ℕ) : Stmt := block [.constN 170075 v]

/-- The decision tree of `BetaF`. -/
def logI : Stmt :=
  .ifLtN 170012 170083
    (.ifLtN 170012 170088 (setB 1)
      (.ifLtN 170012 170087 (.ifLtN 170012 170085 (setB 1) (setB 0)) (setB 0)))
    (.ifLtN 170012 170082
      (.ifLtN 170012 170085 (.ifLtN 170012 170086 (setB 1) (setB 0)) (setB 0))
      (.ifLtN 170012 170085 (setB 1) (.ifLtN 170012 170086 (setB 1) (setB 0))))

/-- **The orientation bit.** -/
def betaI : Stmt := .ifLtN 170012 170074 (nbrI ;; testsI ;; logI) (setB 0)

/-- The registers `betaI` writes. -/
def Bbeta (r : ℕ) : Bool := decide (r = 170075) || decide (170080 ≤ r ∧ r < 170089) || Bk r

attribute [grind =] Bbeta

theorem wr_betaI : wr Bbeta betaI = true := by
  have ht : ∀ op x y z d, 170080 ≤ d → d < 170089 → wr Bbeta (testS op x y z d) = true := by
    intro op x y z d h1 h2
    cases x <;> cases y <;> cases z <;>
      simp only [testS, Src.load, wr, block, wrOK, show wr Bbeta signProg = true from SweepPrim.wr_mono SweepPrim.wr_signProg (by grind), Bool.and_true, Bool.true_and] <;>
      grind <;> omega
  decide

/-! ## Execution -/

section exec

variable {P : Polygon} {W : ℕ} {O : OracleIface} {s : Stat}

theorem setB_exec (c : Config) (hw : WordsBounded W c) (v : ℕ) (hv : v ≤ 1) (hW : 1 ≤ W) :
    runsEq P W (setB v) c 1 c', c' = { c with nreg := upd c.nreg 170075 v } := by
  exec_block
  all_goals grind

set_option hygiene false

local macro "obtain_c_11" : tactic => `(tactic| (
    obtain ⟨c', k, e, hk, rfl⟩ := auto setB_exec (P := P) c hw 0
    refine ⟨_, _, e, by omega, 0, by norm_num, rfl, zero ?_⟩
    grind))

local macro "obtain_c_12" : tactic => `(tactic| (
    obtain ⟨c', k, e, hk, rfl⟩ := setB_exec (P := P) c hw 1 le_rfl hW
    exact ⟨_, _, e, by omega, 1, le_rfl, rfl, by grind⟩))

local macro "refine_spec_ifLtN_true_7" : tactic => `(tactic| (
    refine spec_ifLtN_true (by config_simp; rw [hv, hS.r11, hS.r10]; omega) ?_
    refine spec_skip ‹_› ⟨by omega, ?_, ?_, rfl, fun r h1 h2 => ?_⟩))

section
variable (c : Config) (hw : WordsBounded W c)
include hw

/-- **The decision tree** of `BetaF` on six bits. -/
theorem logI_exec (h12 : c.nreg 170012 = 0) (hW : 1 ≤ W)
    {pp p0 bx ax by' by'' : Prop} (hpp : BitIs c 170082 pp) (hp0 : BitIs c 170083 p0)
    (hbx : BitIs c 170085 bx) (hax : BitIs c 170086 ax) (hby : BitIs c 170087 by')
    (hby' : BitIs c 170088 by'') (hcons : p0 → ¬ pp) :
    runs P W logI c 12 c', ∃ b, b ≤ 1 ∧
      c' = { c with nreg := upd c.nreg 170075 b } ∧
      (b = 1 ↔ (pp ∧ bx ∧ ax) ∨ (¬ pp ∧ ¬ p0 ∧ (bx ∨ ax)) ∨ (p0 ∧ by' ∧ bx) ∨
        (p0 ∧ by'')) := by
  obtain ⟨hpp1⟩ := hpp
  obtain ⟨hp01⟩ := hp0
  obtain ⟨hbx1⟩ := hbx
  obtain ⟨hax1⟩ := hax
  obtain ⟨hby1⟩ := hby
  obtain ⟨hby'1⟩ := hby'
  have zero : ∀ {Φ : Prop}, ¬ Φ → (0 = 1 ↔ Φ) := by grind
  unfold logI
  by_cases g0 : c.nreg 170012 < c.nreg 170083
  · have q0 : p0 := by grind
    refine spec_ifLtN_true g0 ?_
    by_cases g1 : c.nreg 170012 < c.nreg 170088
    · have q1 : by'' := by grind
      refine spec_ifLtN_true g1 ?_
      obtain_c_12
    · refine spec_ifLtN_false g1 ?_
      by_cases g2 : c.nreg 170012 < c.nreg 170087
      · have q2 : by' := by grind
        refine spec_ifLtN_true g2 ?_
        by_cases g3 : c.nreg 170012 < c.nreg 170085
        · have q3 : bx := by grind
          refine spec_ifLtN_true g3 ?_
          obtain_c_12
        · refine spec_ifLtN_false g3 ?_
          obtain_c_11
      · refine spec_ifLtN_false g2 ?_
        obtain_c_11
  · have q0 : ¬ p0 := by grind
    refine spec_ifLtN_false g0 ?_
    by_cases g1 : c.nreg 170012 < c.nreg 170082
    · have q1 : pp := by grind
      refine spec_ifLtN_true g1 ?_
      by_cases g2 : c.nreg 170012 < c.nreg 170085
      · have q2 : bx := by grind
        refine spec_ifLtN_true g2 ?_
        by_cases g3 : c.nreg 170012 < c.nreg 170086
        · have q3 : ax := by grind
          refine spec_ifLtN_true g3 ?_
          obtain_c_12
        · refine spec_ifLtN_false g3 ?_
          obtain_c_11
      · refine spec_ifLtN_false g2 ?_
        obtain_c_11
    · have q1 : ¬ pp := by grind
      refine spec_ifLtN_false g1 ?_
      by_cases g2 : c.nreg 170012 < c.nreg 170085
      · have q2 : bx := by grind
        refine spec_ifLtN_true g2 ?_
        obtain_c_12
      · refine spec_ifLtN_false g2 ?_
        by_cases g3 : c.nreg 170012 < c.nreg 170086
        · have q3 : ax := by grind
          refine spec_ifLtN_true g3 ?_
          obtain_c_12
        · refine spec_ifLtN_false g3 ?_
          obtain_c_11

/-- **The neighbours of the top.** -/
theorem nbrI_exec (hS : SEnv P W O s c)
    (hv : c.nreg 170079 = v) (hvn : v < P.n) :
    runs P W nbrI c 8 c', c'.nreg 170080 = (v + P.n - 1) % P.n ∧
      c'.nreg 170081 = (v + 1) % P.n ∧ c'.nmem = c.nmem ∧
      keeps c' c [170080, 170081] := by
  have_hW
  have hn := hS.n3
  refine spec_seq ?_
  exec_block
  · rw [hv, hS.r19]; omega
  · config_simp; rw [hv, hS.r11]; omega
  refine spec_seq ?_
  have hA : (v + (P.n - 1)) % P.n = (v + P.n - 1) % P.n := by grind
  by_cases h1 : v + (P.n - 1) < P.n
  · refine spec_ifLtN_true (by config_simp; rw [hv, hS.r19, hS.r10]; omega) ?_
    refine spec_skip ‹_› ?_
    by_cases h2 : v + 1 < P.n
    · refine_spec_ifLtN_true_7
      · config_simp; rw [hv, hS.r19, ← hA, Nat.mod_eq_of_lt h1]
      · config_simp; rw [hv, hS.r11, Nat.mod_eq_of_lt h2]
      · simp_nreg_mk
    · refine spec_ifLtN_false (by config_simp; rwa [hv, hS.r11, hS.r10]) ?_
      exec_block
      all_goals omega
  · refine spec_ifLtN_false (by config_simp; rw [hv, hS.r19, hS.r10]; omega) ?_
    exec_block
    by_cases h2 : v + 1 < P.n
    · refine_spec_ifLtN_true_7
      · config_simp; rwd [hv, hS.r19, hS.r10, ← hA, Nat.mod_eq_sub_mod,
          Nat.mod_eq_of_lt]
      · config_simp; rw [hv, hS.r11, Nat.mod_eq_of_lt h2]
      · simp_nreg_mk
    · refine spec_ifLtN_false (by config_simp; rw [hv, hS.r11, hS.r10]; omega) ?_
      exec_block
      · omega
      refine ⟨by omega, ?_, ?_, rfl, fun r h1 h2 => ?_⟩
      · config_simp; rwd [hv, hS.r19, hS.r10, ← hA, Nat.mod_eq_sub_mod,
          Nat.mod_eq_of_lt]
      · config_simp; rw [show v + 1 = P.n by omega, Nat.mod_self]
      · simp_nreg_mk

end

/-- One test of `testsI`: the bit, and the other registers outside the kernel. -/
theorem test1 (hop : op ≤ 3) (hG : P.GoodEnv) (hW : P.n + 3 ≤ W)
    (ha : 10500 ≤ a) (hb : 10500 ≤ b) (hd : 10500 ≤ d) (hdst : 10500 ≤ dst) (c : Config)
    (hw : WordsBounded W c) (hla : c.nreg a < P.n) (hlb : c.nreg b < P.n) (hld : c.nreg d < P.n) :
    runs P W (testS op (.v a) (.v b) (.v d) dst) c 245 c',
      BitIs c' dst (SignTest op (P.sheared.vtx (c.nreg a)) (P.sheared.vtx (c.nreg b))
        (P.sheared.vtx (c.nreg d))) ∧
      (agreesOn r c' c, r ≠ dst → (r < 10000 ∨ 10500 ≤ r)) ∧ c'.nmem = c.nmem := by
  obtain ⟨c', k, e, hk, F, b1, b2⟩ := auto testS_exec hG hW hop (x := .v a) (y := .v b) (z := .v d)
    (d := dst) (by grind [Src.Out]) (by grind [Src.Out])
    (by grind [Src.Out]) c
  refine ⟨c', k, e, hk, ⟨b1, b2⟩, fun r h1 h2 => F.1 r ?_, F.2.2.1⟩
  unfold Bt Bk; simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega

section
variable (c : Config) (hw : WordsBounded W c)
include hw

/-- **The six sign tests.** -/
theorem testsI_exec (hG : P.GoodEnv) (hW : P.n + 3 ≤ W)
 (hA : c.nreg 170080 = A) (hv : c.nreg 170079 = v) (hB : c.nreg 170081 = B)
    (hAn : A < P.n) (hvn : v < P.n) (hBn : B < P.n) :
    runs P W testsI c 1470 c',
      BitIs c' 170082 (0 < det (P.sheared.vtx A) (P.sheared.vtx v) (P.sheared.vtx B)) ∧
      BitIs c' 170083 (det (P.sheared.vtx A) (P.sheared.vtx v) (P.sheared.vtx B) = 0) ∧
      BitIs c' 170085 ((P.sheared.vtx v).1 < (P.sheared.vtx B).1) ∧
      BitIs c' 170086 ((P.sheared.vtx A).1 < (P.sheared.vtx v).1) ∧
      BitIs c' 170087 ((P.sheared.vtx v).2 < (P.sheared.vtx B).2) ∧
      BitIs c' 170088 ((P.sheared.vtx B).2 < (P.sheared.vtx v).2) ∧
      (agreesOn r c' c, (r < 170082 ∨ 170089 ≤ r) → (r < 10000 ∨ 10500 ≤ r)) ∧
      c'.nmem = c.nmem := by
  obtain ⟨c₁, k₁, e₁, hk₁, b₁, r₁⟩ := auto test1 (op := 2) _ hG hW (a := 170080)
    (b := 170079) (d := 170081) (dst := 170082) _ _ _
    _ c
  rw [hA, hv, hB] at b₁
  have f₁ : agreesOn r c₁ c, (r < 170082 ∨ 170082 < r) → (r < 10000 ∨ 10500 ≤ r) :=
    by grind
  obtain ⟨c₂, k₂, e₂, hk₂, b₂, r₂, m₂⟩ := auto test1 (op := 3) _ hG hW (a := 170080)
    (b := 170079) (d := 170081) (dst := 170083) _ _ _
    _ c₁ e₁.wb_right
  rwd [f₁, f₁, f₁, hA, hv,
    hB] at b₂
  have f₂ : agreesOn r c₂ c, (r < 170082 ∨ 170083 < r) → (r < 10000 ∨ 10500 ≤ r) :=
    by grind
  obtain ⟨c₃, k₃, e₃, hk₃, b₃, r₃, m₃⟩ := auto test1 (op := 0) _ hG hW (a := 170079)
    (b := 170081) (d := 170079) (dst := 170085) _ _ _
    _ c₂ e₂.wb_right
  rwd [f₂, f₂, hv, hB] at b₃
  have f₃ : agreesOn r c₃ c, (r < 170082 ∨ 170085 < r) → (r < 10000 ∨ 10500 ≤ r) :=
    by grind
  obtain ⟨c₄, k₄, e₄, hk₄, b₄, r₄, m₄⟩ := auto test1 (op := 0) _ hG hW (a := 170080)
    (b := 170079) (d := 170080) (dst := 170086) _ _ _
    _ c₃ e₃.wb_right
  rwd [f₃, f₃, hv, hA] at b₄
  have f₄ : agreesOn r c₄ c, (r < 170082 ∨ 170086 < r) → (r < 10000 ∨ 10500 ≤ r) :=
    by grind
  obtain ⟨c₅, k₅, e₅, hk₅, b₅, r₅, m₅⟩ := auto test1 (op := 1) _ hG hW (a := 170079)
    (b := 170081) (d := 170079) (dst := 170087) _ _ _
    _ c₄ e₄.wb_right
  rwd [f₄, f₄, hv, hB] at b₅
  have f₅ : agreesOn r c₅ c, (r < 170082 ∨ 170087 < r) → (r < 10000 ∨ 10500 ≤ r) :=
    by grind
  obtain ⟨c₆, k₆, e₆, hk₆, b₆, r₆, m₆⟩ := auto test1 (op := 1) _ hG hW (a := 170081)
    (b := 170079) (d := 170081) (dst := 170088) _ _ _
    _ c₅ e₅.wb_right
  rwd [f₅, f₅, hv, hB] at b₆
  have pr : ∀ {c c' : Config} {r : ℕ}, (agreesOn q c' c, q ≠ r → (q < 10000 ∨ 10500 ≤ q)) → ∀ {r' : ℕ} {p : Prop}, BitIs c r' p → r' ≠ r → 10500 ≤ r' →
      BitIs c' r' p := fun h _ _ hb hne h2 => auto hb.of_eq
  refine ⟨c₆, _, e₁ ;; e₂ ;; e₃ ;; e₄ ;; e₅ ;; e₆, by omega, ?_, ?_, ?_, ?_, ?_, b₆, fun r h1 h2 => ?_, by
    grind⟩
  · exact auto pr r₆ (auto pr r₅ (auto pr r₄ (auto pr r₃ (auto pr))))
  · exact auto pr r₆ (auto pr r₅ (auto pr r₄ (auto pr)))
  · exact auto pr r₆ (auto pr r₅ (auto pr))
  · exact auto pr r₆ (auto pr)
  · exact auto pr
  · rwd [r₆, f₅]

/-- **The orientation bit of the chain of a stretch.** -/
theorem betaI_exec (hS : SEnv P W O s c) {C : Chain}
    (hC : C.P = P.sheared) (hT : c.nreg 170074 = C.topIdx) (hv : c.nreg 170079 = (C.s + C.topIdx) % P.sheared.n) :
    runs P W betaI c 1500 c', c'.nreg 170075 ≤ 1 ∧
      (c'.nreg 170075 = 1 ↔ C.sideBeta = true) ∧ c'.nmem = c.nmem ∧ FrameB Bbeta c c' := by
  have hW := hS.nW
  unfold betaI
  by_cases h0 : c.nreg 170012 < c.nreg 170074
  · set v := (C.s + C.topIdx) % P.sheared.n with hvd
    have hvn : v < P.n := by rw [← qn']; exact Nat.mod_lt _ (by rw [qn']; have := hS.n3; omega)
    obtain ⟨c₁, k₁, e₁, hk₁, a80, a81, m₁, r₁⟩ := auto nbrI_exec c
    obtain ⟨c₂, k₂, e₂, hk₂, b82, b83, b85, b86, b87, b88, r₂, m₂⟩ := auto testsI_exec c₁ e₁.wb_right
      hS.good hW a80 _ a81
      (auto Nat.mod_lt) hvn (auto Nat.mod_lt)
    have c12 : c₂.nreg 170012 = 0 := by
      rwd [r₂, r₁]; exact hS.r12
    have hcons : ∀ x : ℝ, x = 0 → ¬ 0 < x := by grind
    obtain ⟨c₃, k₃, e₃, hk₃, b, b75, rfl, i75⟩ := logI_exec c₂ e₂.wb_right c12 (by omega) b82 b83
      b85 b86 b87 b88 (hcons _)
    have ex := Exec.ifLtN_true (e := setB 0) h0 (e₁ ;; e₂ ;; e₃)
    refine ⟨_, _, ex, by omega, by grind, ?_, by grind, exec_frameB ex wr_betaI⟩
    simp only [upd_same]
    rw [i75, auto sideBeta_ch hC ((goodShear_epsOf hS.good.2).2.1)]
    unfold BetaF
    rw [qn']
  · obtain ⟨c₁, k₁, e₁, hk₁, rfl⟩ := auto setB_exec (P := P) c hw 0
    have ex := Exec.ifLtN_false (t := nbrI.seq (testsI.seq logI)) h0 e₁
    refine ⟨_, _, ex, by omega, by simp, ?_, rfl, exec_frameB ex wr_betaI⟩
    rw [sideBeta_of_top_zero (by rw [← hT]; rw [hS.r12] at h0; omega)]; simp
