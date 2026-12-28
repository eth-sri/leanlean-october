module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.MergeAsmProg

/-!
# WP-F merge assembly, part 3: the descriptor copy and the maximum-degree loop

* `descS_exec`: a model descriptor at the allocator `A` (`0`, then the five words at `bw`), the
  allocator bumped by `6`, the memory below `A` unchanged;
* `mdInit_exec`, `mdLoop_exec`: the loop leaves in `100032` an upper bound of the values at
  `base + 5 r` (`r < R`) that is itself at most any common bound `Cap` of them.
-/

namespace Chazelle.Core.MergeAsm

open Machine Machine.Stmt Programs SignK

@[expose] public section

/-! ## The descriptor copy -/

variable {P : Polygon} {W A bw H : ℕ}

section
variable (c : Config) (hw : WordsBounded W c)
include hw

set_option maxHeartbeats 4000000 in
theorem descS_exec
    (hA : c.nreg ALLOC = A) (hbw : c.nreg 100002 = bw) (hbA : bw + 5 ≤ A) (hAW : A + 6 ≤ W) :
    runsEq P W descS c 27 c', c'.nreg 100010 = A ∧ c'.nreg ALLOC = A + 6 ∧
      c'.nreg 100020 = 1 ∧ c'.nreg 100021 = 5 ∧
      c'.nmem A = 0 ∧ (∀ j, j < 5 → c'.nmem (A + 1 + j) = c.nmem (bw + j)) ∧
      (∀ a, (a < A ∨ A + 6 ≤ a) → c'.nmem a = c.nmem a) ∧
      (agreesOn r c' c, (r < 100010 ∨ 100022 ≤ r) → r ≠ ALLOC) ∧
      sameRest c' c := by
  unfold descS
  have_hA_4
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, fun j hj => ?_, fun a ha => ?_, fun r h1 h2 => ?_, rfl, rfl,
    rfl⟩
  · simp_disch_3
  · simp_disch_3
  · simp (disch := omega) only [Machine.upd_same, Machine.upd_other, ALLOC]
  · simp (disch := omega) only [Machine.upd_same, Machine.upd_other, ALLOC]
  · simp (disch := omega) only [Machine.upd_same,
      Machine.upd_other, hA', hbw, ALLOC]
  · interval_cases j <;>
      simp (disch := omega) only [Machine.upd_same,
        Machine.upd_other, hA', hbw, ALLOC, add_zero]
  · simp (disch := omega) only [Machine.upd_other, hA', hbw, ALLOC]
  · simp_disch

/-! ## The maximum-degree loop -/

theorem mdInit_exec
    (hH : rd c bFuse 7 = H) (hHW : H + 5 ≤ W) (hbW : c.nmem (H + 5) + 2 ≤ W) :
    runsEq P W mdInit c 10 c', c'.nreg 100034 = c.nmem (H + 2) ∧
      c'.nreg 100031 = c.nmem (H + 5) + 2 ∧ c'.nreg 100030 = 0 ∧ c'.nreg 100032 = 0 ∧
      c'.nmem = c.nmem ∧ (agreesOn r c' c, r < 100030) ∧
      FrameB (inBand bMerge) c c' := by
  have hH' : c.nreg 70007 = H := hH
  obtain ⟨c', k, e, hk, q⟩ : runsEq P W mdInit c 10 c',
    (c'.nreg 100034 = c.nmem (H + 2) ∧ c'.nreg 100031 = c.nmem (H + 5) + 2 ∧
      c'.nreg 100030 = 0 ∧ c'.nreg 100032 = 0 ∧ c'.nmem = c.nmem ∧
      (agreesOn r c' c, r < 100030)) := by
    exec_block
    all_goals try omega
    all_goals try (simp (disch := omega) only [Machine.upd_same,
      Machine.upd_other, hH']; omega)
    refine ⟨rfl, ?_, ?_, ?_, ?_, rfl, fun r hr => ?_⟩
    · grind
    · grind
    · grind
    · grind
    · simp_disch
  exact ⟨c', k, e, hk, q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1, q.2.2.2.2.2,
    exec_frameB e wr_mdInit⟩

/-- One step of the maximum-degree loop. -/
theorem mdBody_exec
    (h20 : c.nreg 100020 = 1) (h21 : c.nreg 100021 = 5) (hp : c.nreg 100031 + 5 ≤ W)
    (hi : c.nreg 100030 + 1 ≤ W) :
    runs P W mdBody c 5 c', c'.nreg 100032 = max (c.nreg 100032) (c.nmem (c.nreg 100031)) ∧
      c'.nreg 100031 = c.nreg 100031 + 5 ∧ c'.nreg 100030 = c.nreg 100030 + 1 ∧
      c'.nmem = c.nmem ∧
      keeps c' c [100030, 100031, 100032, 100033] := by
  have e₁ := Exec.loadN (P := P) hw 100033 100031
  set c₁ := { c with nreg := upd c.nreg 100033 (c.nmem (c.nreg 100031)) } with hc₁
  have q₁ : keeps c₁ c [100033] := by grind
  obtain ⟨c₂, k₂, e₂, hk₂, v₂, q₂⟩ : runs P W (.ifLtN 100032 100033
      (block [.copyN 100032 100033]) .skip) c₁ 2 c₂,
    c₂.nreg 100032 = max (c.nreg 100032) (c.nmem (c.nreg 100031)) ∧
      keeps c₂ c₁ [100032] ∧ c₂.nmem = c₁.nmem := by
    by_cases hlt : c₁.nreg 100032 < c₁.nreg 100033
    · have e := Exec.copyN (P := P) e₁.wb_right 100032 100033
      refine ⟨_, _, .ifLtN_true hlt (e ;; .skip e.wb_right), by omega, ?_, by grind, rfl⟩
      all_goals grind
    · refine ⟨_, _, .ifLtN_false hlt (.skip e₁.wb_right), le_rfl, ?_, by omega, rfl⟩
      grind
  obtain ⟨q₂⟩ := q₂
  have e₃ := auto Exec.addN (P := P) e₂.wb_right 100031 100031 100021
  have e₄ := auto Exec.addN (P := P) e₃.wb_right 100030 100030 100020
  have ex : Exec P W mdBody c _ ((1 + 0) + (k₂ + (1 + (1 + 0)))) :=
    (e₁ ;; .skip e₁.wb_right) ;; e₂ ;; e₃ ;; e₄ ;; .skip e₄.wb_right
  grind

end

/-- **The maximum-degree loop.** -/
theorem mdLoop_exec {P : Polygon} {W : ℕ} {R base Cap : ℕ} {L : ℕ → ℕ}
    (hWb : base + 5 * R ≤ W) (hRW : R + 1 ≤ W) (hCap : ∀ r, r < R → L r ≤ Cap) :
    ∀ (n : ℕ) (c : Config), WordsBounded W c → c.nreg 100020 = 1 → c.nreg 100021 = 5 →
      c.nreg 100034 = R → (∀ r, r < R → c.nmem (base + 5 * r) = L r) →
      c.nreg 100030 + n = R → c.nreg 100031 = base + 5 * c.nreg 100030 →
      c.nreg 100032 ≤ Cap → (∀ r, r < c.nreg 100030 → L r ≤ c.nreg 100032) →
      runs P W mdLoop c (7 * n + 2) c', (∀ r, r < R → L r ≤ c'.nreg 100032) ∧
        c'.nreg 100032 ≤ Cap ∧ c'.nmem = c.nmem ∧
        (keeps c' c [100030, 100031, 100032, 100033])
  | 0, c, hw, _, _, h34, _, hn, _, hc, hle => by
    refine ⟨c, 2, auto .whileLtN_false, by omega,
      by grind, hc, rfl, by omega⟩
  | n + 1, c, hw, h20, h21, h34, hL, hn, hp, hc, hle => by
    obtain ⟨c₁, k₁, e₁, hk₁⟩ := auto mdBody_exec (P := P) c
    obtain ⟨c', k₂, e₂, hk₂, hall, hcap, m₂⟩ := mdLoop_exec hWb hRW hCap n c₁ e₁.wb_right
      (by grind)
      (by grind)
      (by grind)
      (by grind) (by omega)
      (by omega)
      (by grind)
      (by grind)
    refine ⟨c', _, auto .whileLtN_true, by omega, hall, hcap,
      by grind, by grind⟩
