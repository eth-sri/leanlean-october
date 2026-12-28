module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseOracleSubM

/-!
# WP-M (E7-B, RAM part 5): the chain of a stretch and its top

For a stretch of the interior walk (its start vertex `u` in `170033`, its number of edges `L` in
`170037`), `topCh` computes:

* `170038`: the start `cs = cStart Q u L` of its chain `ch Q u L` (`csI`);
* `170039 … 170041`: the vertex ranges `[cs, y₁]`, `[x₂, y₂]` of the chain (`rngI`);
* `170046`, `170079`: its highest vertex `v`, by two covers of the grade table (`top1`, `top2`);
* `170074`: its top index `T = (v + n - cs) mod n` (`tI`).

`topCh_exec`: within `1204 log₂ (2 L) + 900` steps, `T = (ch Q u L).topIdx` and
`(cs + T) mod n = v` (`topIdx_ch`).
-/

namespace Chazelle.Core.IOrc

open Machine Machine.Stmt Programs SignK WalkKey

@[expose] public section

/-! ## The programs -/

variable {u L cs x y v a b : ℕ} {G : ℕ → Prop}

/-- `170038 := cStart Q u L`. -/
def csI : Stmt :=
  .ifLtN 170014 170011
    (block [.subN 170038 170019 170033, .subN 170084 170010 170037,
        .addN 170038 170038 170084] ;;
      .ifLtN 170038 170010 .skip (block [.subN 170038 170038 170010]))
    (block [.copyN 170038 170033])

/-- The vertex ranges `[cs, y₁]` and `[x₂, y₂]` into `170039 … 170041`. -/
def rngI : Stmt :=
  block [.addN 170084 170038 170037] ;;
    .ifLtN 170084 170010
      (block [.copyN 170039 170084, .copyN 170040 170038, .copyN 170041 170038])
      (block [.copyN 170039 170019, .constN 170040 0, .subN 170041 170084 170010])

/-- The cover of the first range (the running maximum starts at its ends). -/
def top1 : Stmt :=
  block [.copyN 170046 170038, .copyN 170059 170039] ;; cmpUpd ;;
    block [.copyN 170050 170038, .copyN 170051 170039] ;; topLoop

/-- The cover of the second range (the running maximum first takes its ends). -/
def top2 : Stmt :=
  block [.copyN 170059 170040] ;; cmpUpd ;; block [.copyN 170059 170041] ;;
    cmpUpd ;; block [.copyN 170050 170040, .copyN 170051 170041] ;; topLoop

/-- `170079 := v`, `170074 := (v + n - cs) mod n`. -/
def tI : Stmt :=
  block [.copyN 170079 170046, .addN 170074 170046 170010, .subN 170074 170074 170038] ;;
    .ifLtN 170074 170010 .skip (block [.subN 170074 170074 170010])

/-- **The chain of a stretch and its top.** -/
def topCh : Stmt := csI ;; rngI ;; top1 ;; top2 ;; tI

/-- The registers `topCh` writes. -/
def Bch (r : ℕ) : Bool :=
  decide (170038 ≤ r ∧ r < 170042) || decide (170046 ≤ r ∧ r < 170070) ||
    decide (r = 170074 ∨ r = 170079 ∨ r = 170084) || Bk r

attribute [grind =] Bch

theorem wr_topCh : wr Bch topCh = true := by
  decide

/-! ## Execution -/

section exec

variable {P : Polygon} {W : ℕ} {O : OracleIface} {s : Stat}

theorem qn' : P.sheared.n = P.n := shear_n _ _

section
variable (c : Config) (hw : WordsBounded W c)
include hw

/-- **The start of the chain.** -/
theorem csI_exec (hS : SEnv P W O s c)
    (hu : c.nreg 170033 = u) (hL : c.nreg 170037 = L) (hun : u < P.n) (h1 : 1 ≤ L)
    (h2 : L + 1 ≤ P.n) :
    runs P W csI c 7 c', c'.nreg 170038 = cStart P.sheared u L ∧
      c'.nmem = c.nmem ∧ keeps c' c [170038, 170084] := by
  have_hW
  unfold csI
  by_cases hb : c.nreg 170014 < c.nreg 170011
  · have hL' : ¬ P.sheared.LeftInside := fun h => by
      have := hS.lb.2 h; rw [hS.r11] at hb; omega
    refine spec_ifLtN_true hb ?_
    refine spec_seq ?_
    exec_block
    · config_simp; rw [hS.r19, hS.r10, hu, hL]; omega
    by_cases hlt : P.n - 1 - u + (P.n - L) < P.n
    · refine spec_ifLtN_true (by config_simp; rw [hS.r19, hS.r10, hu, hL]; omega) ?_
      refine spec_skip ‹_› ⟨by omega, ?_, rfl, fun r h1 h2 => ?_⟩
      · config_simp; rw [hS.r19, hS.r10, hu, hL]
        unfold cStart; rw [ite_eq_right hL', qn', Nat.mod_eq_of_lt hlt]
      · simp_nreg_mk
    · refine spec_ifLtN_false (by config_simp; rw [hS.r19, hS.r10, hu, hL]; omega) ?_
      exec_block
      refine ⟨by omega, ?_, rfl, fun r h1 h2 => ?_⟩
      · config_simp; rw [hS.r19, hS.r10, hu, hL]
        unfold cStart; rwd [ite_eq_right hL', qn', Nat.mod_eq_sub_mod,
          Nat.mod_eq_of_lt]
      · simp_nreg_mk
  · have hL' := hS.lb.1 (by rw [hS.r11] at hb; have := hS.lb1; omega)
    refine spec_ifLtN_false hb ?_
    exec_block
    grind [cStart]

/-- **The vertex ranges of the chain.** -/
theorem rngI_exec (hS : SEnv P W O s c)
    (hcs : c.nreg 170038 = cs) (hL : c.nreg 170037 = L) (hcsn : cs < P.n) (h2 : L + 1 ≤ P.n) :
    runs P W rngI c 6 c', c'.nreg 170039 = rY1 P.n cs L ∧
      c'.nreg 170040 = rX2 P.n cs L ∧ c'.nreg 170041 = rY2 P.n cs L ∧ c'.nmem = c.nmem ∧
      keeps c' c [170039, 170040, 170041, 170084] := by
  have_hW
  refine spec_seq ?_
  exec_block
  · omega
  by_cases hlt : cs + L < P.n
  · refine spec_ifLtN_true (by config_simp; rw [hcs, hL, hS.r10]; omega) ?_
    exec_block
    grind
  · refine spec_ifLtN_false (by config_simp; rw [hcs, hL, hS.r10]; omega) ?_
    exec_block
    · omega
    refine ⟨by omega, ?_, ?_, ?_, rfl, fun r h1 h2 h3 h4 => ?_⟩
    · config_simp; rw [hS.r19]; grind
    · grind
    · config_simp; rw [hcs, hL, hS.r10]; grind
    · simp_nreg_mk

/-- Two copies. -/
theorem copy2_exec (a b a' b' : ℕ) (hab : a ≠ b)
    (hb : a ≠ b') :
    runsEq P W (block [.copyN a a', .copyN b b']) c 2 c',
      c'.nreg a = c.nreg a' ∧ c'.nreg b = c.nreg b' ∧
      keeps c' c [a, b] ∧ c'.nmem = c.nmem ∧ sameRest c' c := by
  exec_block
  grind

/-- **The cover of the first range.** -/
theorem top1_exec (hS : SEnv P W O s c)
 (hx : c.nreg 170038 = x) (hy : c.nreg 170039 = y) (hxy : x ≤ y) (hyn : y ≤ P.n - 1)
    (hcap : y - x ≤ 2 ^ (s.m₀ s.h - 1)) (hgood : ∀ v, x ≤ v → v ≤ y → G v) :
    runs P W top1 c (602 * Nat.log 2 (2 * (y - x)) + 262) c', SEnv P W O s c' ∧
      G (c'.nreg 170046) ∧ c'.nreg 170046 < P.n ∧
      (∀ v, x ≤ v → v ≤ y → Y P v ≤ Y P (c'.nreg 170046)) ∧
      (agreesOn r c' c, (r < 170046 ∨ 170070 ≤ r) → (r < 10000 ∨ 10500 ≤ r)) ∧
      c'.nmem = c.nmem := by
  have hn := hS.n3
  obtain ⟨c₁, k₁, e₁, hk₁, a46, a59, r₁, m₁, -⟩ := auto copy2_exec (P := P) c hw 170046 170059
    170038 170039
  have_S₁_2
  obtain ⟨c₂, k₂, e₂, hk₂, b46, r₂, m₂⟩ := auto cmpUpd_exec c₁ e₁.wb_right
  have S₂ : SEnv P W O s c₂ := auto S₁.keep
  obtain ⟨c₃, k₃, e₃, hk₃, d50, d51, r₃, m₃, -⟩ := auto copy2_exec (P := P) c₂ e₂.wb_right
    170050 170051 170038 170039
  obtain ⟨c₄, k₄, e₄, hk₄, S₄, g₄, n₄, cov₄, r₄, -, m₄⟩ := auto topLoop_exec c₃ e₃.wb_right (auto S₂.keep)
    _ _ hxy hyn hcap
    _
    _
    _ _ hgood
  refine ⟨c₄, _, e₁ ;; e₂ ;; e₃ ;; e₄, by omega, S₄, g₄, n₄, cov₄,
    fun r h1 h2 => ?_, by grind⟩
  rwd [r₄ r h1 h2, r₃, r₂,
    r₁]

/-- **The cover of the second range.** -/
theorem top2_exec (hS : SEnv P W O s c)
 (hx : c.nreg 170040 = x) (hy : c.nreg 170041 = y) (hxy : x ≤ y) (hyn : y ≤ P.n - 1)
    (hcap : y - x ≤ 2 ^ (s.m₀ s.h - 1)) (hgood : ∀ v, x ≤ v → v ≤ y → G v)
    (hvG : G (c.nreg 170046)) (hvn : c.nreg 170046 < P.n) :
    runs P W top2 c (602 * Nat.log 2 (2 * (y - x)) + 512) c', SEnv P W O s c' ∧
      G (c'.nreg 170046) ∧ c'.nreg 170046 < P.n ∧
      (∀ v, x ≤ v → v ≤ y → Y P v ≤ Y P (c'.nreg 170046)) ∧
      Y P (c.nreg 170046) ≤ Y P (c'.nreg 170046) ∧
      (agreesOn r c' c, (r < 170046 ∨ 170070 ≤ r) → (r < 10000 ∨ 10500 ≤ r)) ∧
      c'.nmem = c.nmem := by
  have hn := hS.n3
  obtain ⟨c₁, k₁, e₁, hk₁⟩ : runsEq P W (block [.copyN 170059 170040]) c 1 c₁,
    c₁.nreg 170059 = x ∧ keeps c₁ c [170059] ∧ c₁.nmem = c.nmem := by
    exec_block
    grind
  have_S₁_2
  obtain ⟨c₂, k₂, e₂, hk₂⟩ := auto cmpUpd_exec c₁ e₁.wb_right
  have S₂ : SEnv P W O s c₂ := auto S₁.keep
  have k41 : c₂.nreg 170041 = y := by
    grind
  obtain ⟨c₃, k₃, e₃, hk₃⟩ : runsEq P W (block [.copyN 170059 170041]) c₂ 1 c₃,
    c₃.nreg 170059 = y ∧ keeps c₃ c₂ [170059] ∧
      c₃.nmem = c₂.nmem := by
    have w₂ := e₂.wb_right
    exec_block
    grind
  have S₃ : SEnv P W O s c₃ := auto S₂.keep
  have hv2 : c₂.nreg 170046 < P.n ∧ G (c₂.nreg 170046) := by
    grind
  obtain ⟨c₄, k₄, e₄, hk₄⟩ := auto cmpUpd_exec c₃ e₃.wb_right
  have S₄ : SEnv P W O s c₄ := auto S₃.keep
  obtain ⟨c₅, k₅, e₅, hk₅, d50, d51, r₅, m₅, -⟩ := auto copy2_exec (P := P) c₄ e₄.wb_right
    170050 170051 170040 170041
  obtain ⟨c₆, k₆, e₆, hk₆, S₆, g₆, n₆, cov₆, r₆⟩ := auto topLoop_exec c₅ e₅.wb_right (auto S₄.keep)
    _ _ hxy hyn hcap _
    _ _
    _ hgood
  refine ⟨c₆, _, e₁ ;; e₂ ;; e₃ ;; e₄ ;; e₅ ;; e₆, by omega, S₆, g₆, n₆, cov₆,
    ?_, fun r h1 h2 => ?_, by grind⟩
  all_goals grind

/-- **The top index.** -/
theorem tI_exec (hS : SEnv P W O s c)
    (hv : c.nreg 170046 = v) (hcs : c.nreg 170038 = cs) (hvn : v < P.n) (hcsn : cs < P.n) :
    runs P W tI c 6 c', c'.nreg 170079 = v ∧
      c'.nreg 170074 = (v + P.n - cs) % P.n ∧ c'.nmem = c.nmem ∧
      keeps c' c [170079, 170074] := by
  have_hW
  refine spec_seq ?_
  exec_block
  · config_simp; rw [hv, hS.r10]; omega
  by_cases hlt : v + P.n - cs < P.n
  · refine spec_ifLtN_true (by config_simp; rw [hv, hS.r10, hcs]; omega) ?_
    refine spec_skip ‹_› ⟨by omega, by grind, ?_, rfl, fun r h1 h2 => ?_⟩
    · config_simp; rw [hv, hS.r10, hcs, Nat.mod_eq_of_lt hlt]
    · simp_nreg_mk
  · refine_spec_ifLtN_false
    refine ⟨by omega, by grind, ?_, rfl, fun r h1 h2 => ?_⟩
    · config_simp; rwd [hv, hS.r10, hcs, Nat.mod_eq_sub_mod, Nat.mod_eq_of_lt]
    · simp_nreg_mk

end

theorem log_two_mono (h : a ≤ b) : Nat.log 2 (2 * a) ≤ Nat.log 2 (2 * b) :=
  auto Nat.log_mono_right

/-- **The chain of a stretch and its top.** -/
theorem topCh_exec (c : Config) (hw : WordsBounded W c) (hS : SEnv P W O s c)
    (hu : c.nreg 170033 = u) (hL : c.nreg 170037 = L) (hun : u < P.n) (h1 : 1 ≤ L)
    (h2 : L + 1 ≤ P.sheared.n) (hcap : L ≤ 2 ^ (s.m₀ s.h - 1)) :
    runs P W topCh c (1204 * Nat.log 2 (2 * L) + 900) c', SEnv P W O s c' ∧
      c'.nreg 170038 = cStart P.sheared u L ∧ c'.nreg 170079 < P.n ∧
      c'.nreg 170074 = (ch P.sheared u L h1 h2).topIdx ∧
      (cStart P.sheared u L + (ch P.sheared u L h1 h2).topIdx) % P.sheared.n = c'.nreg 170079 ∧
      FrameB Bch c c' := by
  have_hQ_2
  have h2' : L + 1 ≤ P.n := by omega
  set cs := cStart P.sheared u L with hcsd
  have hcsn : cs < P.n := by rw [← hQ]; exact auto cStart_lt
  have hLn : L < P.n := by omega
  -- the start
  obtain ⟨c₁, k₁, e₁, hk₁, a38, m₁⟩ := auto csI_exec c
  rw [← hcsd] at a38
  have_S₁_2
  -- the ranges
  obtain ⟨c₂, k₂, e₂, hk₂, b39, b40⟩ := auto rngI_exec c₁ e₁.wb_right S₁ a38
    _ hcsn h2'
  let G : ℕ → Prop := fun v => InCh P.sheared.n cs L v
  obtain ⟨c₃, k₃, e₃, hk₃, S₃, g₃, n₃, cov₃⟩ := auto top1_exec (G := G) c₂ e₂.wb_right (auto S₁.keep) _ b39
    (cs_le_rY1 hcsn) _ (le_trans rY1_sub hcap)
    fun v hv1 hv2 => by
      show InCh P.sheared.n cs L v
      rw [hQ]; exact auto of_rng1
  obtain ⟨c₄, k₄, e₄, hk₄, S₄, g₄, n₄, cov₄⟩ := auto top2_exec c₃ e₃.wb_right S₃
    _ _ (rX2_le hcsn hLn) _ _
    fun v hv1 hv2 => by
      show InCh P.sheared.n cs L v
      rw [hQ]; exact auto of_rng2
  obtain ⟨c₅, k₅, e₅, hk₅, d79, d74, m₅, r₅⟩ := auto tI_exec c₄ e₄.wb_right S₄ rfl _ n₄ hcsn
  obtain ⟨hT⟩ := auto topIdx_ch (Q := P.sheared) (h1 := h1) (h2 := h2) ((goodShear_epsOf hS.good.2).2.1) g₄ (by
      intro k hk
      rw [hQ]
      rcases rng_of hcsn hLn hk with ⟨k1⟩ | ⟨k1⟩
      all_goals grind)
  have hlog1 : Nat.log 2 (2 * (rY1 P.n cs L - cs)) ≤ Nat.log 2 (2 * L) := log_two_mono rY1_sub
  have hlog2 : Nat.log 2 (2 * (rY2 P.n cs L - rX2 P.n cs L)) ≤ Nat.log 2 (2 * L) :=
    log_two_mono (rY2_sub hcsn)
  refine ⟨c₅, _, e₁ ;; e₂ ;; e₃ ;; e₄ ;; e₅, by omega, auto S₄.keep (fun r h1 h2 => auto r₅ r)
      _ (by rwd [r₅]), by grind,
    by omega, ?_, by grind, exec_frameB (e₁ ;; e₂ ;; e₃ ;; e₄ ;; e₅) wr_topCh⟩
  grind
