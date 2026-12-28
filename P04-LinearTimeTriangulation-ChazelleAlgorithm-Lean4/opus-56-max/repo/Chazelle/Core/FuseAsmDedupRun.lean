module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.FuseAsmScan

/-!
# WP-F fusion assembly, part 10: the deduplication procedure

`ddRun` (inputs `70240`: base `T` of `K` stored triples, `70241`: `K`) writes the indices
`0 … K - 1`, sorts them by their triples (`cmp3`), and scans the sorted indices (`dsLoop`).
Output: at `70242` a fresh list `D` of triples (length in `70219`) with the same elements as the
input and no repetition (`ddRun_exec`).
-/

namespace Chazelle.Core.FuseAsm

open Machine Machine.Stmt Programs

@[expose] public section

variable {T K k W : ℕ}

/-- Initialisation. -/
def ddInit : Stmt := block [.constN 70105 1, .constN 70108 0, .copyN 70216 70240,
  .copyN 70217 70241, .copyN 70201 70241, .copyN 70230 70241, .constN 70200 0,
  .copyN 70202 ALLOC]

/-- The arguments of the sort. -/
def ddMid : Stmt := block [.copyN 30003 70202, .copyN 30004 70241]

/-- The start of the scan. -/
def ddPost : Stmt := block [.copyN 70242 ALLOC, .constN 70220 0, .copyN 70221 30005,
  .constN 70219 0, .constN 70105 1, .constN 70108 0, .copyN 70230 70217]

/-- **The deduplication.** -/
def ddRun : Stmt :=
  ddInit ;; ixLoop ;; ddMid ;; SortR.sortStmt cmp3 ;; ddPost ;; dsLoop

/-- The stored triples. -/
def tlist (m : ℕ → ℕ) (T K : ℕ) : List (ℕ × ℕ × ℕ) := (List.range K).map (trip m T)

/-- The scanned list of a sorted permutation of the indices: same elements, no repetition. -/
theorem dd_spec {m : ℕ → ℕ} {L' : List ℕ} (hp : L'.Perm (List.range K))
    (hs : L'.Pairwise fun a b => le3 m T K a b = true) :
    (∀ x, x ∈ dd (L'.map (trip m T)) (0, 0, 0) ↔ x ∈ tlist m T K) ∧
      (dd (L'.map (trip m T)) (0, 0, 0)).Nodup ∧
      (dd (L'.map (trip m T)) (0, 0, 0)).length ≤ K := by
  have hlt : ∀ a ∈ L', a < K := by grind
  refine ⟨fun x => ?_, ?_, ?_⟩
  · rw [mem_dd, tlist]
    grind
  · refine dd_nodup (fun x y h1 h2 => tle_antisymm h1 h2) ?_ _
    rw [List.pairwise_map]
    exact auto hs.imp_of_mem
  · refine (ddp_length_le _ _ _).trans ?_
    rw [List.length_map, hp.length_eq, List.length_range]

/-- The cost bound of `ddRun`. -/
def ddCost (K : ℕ) : ℕ := SortR.sortCost 40 K + 70 * K + 30

attribute [grind =] ddCost

theorem frameFS_of_regs {c c' : Config}
    (hr : agreesOn r c' c, (r < 30000 ∨ (40000 ≤ r ∧ r < 70000) ∨ 80000 ≤ r) → r ≠ ALLOC)
    (hrr : ∀ r, bandOf r ∉ ({bFuse, bSort} : Finset ℕ) → c'.rreg r = c.rreg r)
    (hm : sameBelow (c.nreg ALLOC) c'.nmem c.nmem)
    (hrm : sameBelow (c.nreg ALLOC) c'.rmem c.rmem) (ho : c'.output = c.output)
    (ha1 : c.nreg ALLOC ≤ c'.nreg ALLOC) (ha2 : c'.nreg ALLOC ≤ c.nreg ALLOC + k) :
    Frame {bFuse, bSort} c c' k := by
  grind

set_option maxHeartbeats 8000000 in
/-- **The deduplication procedure.** -/
theorem ddRun_exec {P : Polygon} (c : Config) (hw : WordsBounded W c)
    (h40 : c.nreg 70240 = T) (h41 : c.nreg 70241 = K) (hT : T + 3 * K ≤ c.nreg ALLOC)
    (hroom : c.nreg ALLOC + ddCost K ≤ W) :
    ∃ c' k, Exec P W ddRun c c' k ∧ k ≤ ddCost K ∧ Frame {bFuse, bSort} c c' k ∧
      (agreesOn r c' c, 70000 ≤ r → r < 70105) ∧
      c.nreg ALLOC ≤ c'.nreg 70242 ∧ c'.nreg 70242 + 3 * c'.nreg 70219 ≤ c'.nreg ALLOC ∧
      ∃ D, ChordListAt c'.nmem (c'.nreg 70242) D ∧
        c'.nreg 70219 = D.length ∧ D.length ≤ K ∧
        (∀ x, x ∈ D ↔ x ∈ tlist c.nmem T K) ∧ D.Nodup := by
  obtain_A₀
  have hA' : c.nreg 9999 = A₀ := hA₀
  have hsc := SortR.sortCost_room 40 K
  unfold ddCost at hroom
  -- initialisation
  obtain ⟨c₁, k₁, e₁, hk₁, q⟩ : runsEq P W ddInit c 8 c₁,
    (c₁.nreg 70105 = 1 ∧ c₁.nreg 70108 = 0 ∧ c₁.nreg 70216 = T ∧ c₁.nreg 70217 = K ∧
        c₁.nreg 70201 = K ∧ c₁.nreg 70230 = K ∧ c₁.nreg 70200 = 0 ∧ c₁.nreg 70202 = A₀ ∧
        c₁.nreg ALLOC = A₀ ∧
        (agreesOn r c₁ c, (r < 70105 ∨ 70230 < r) → r ≠ ALLOC) ∧ c₁.nmem = c.nmem ∧
        sameRest c₁ c) := by
    exec_block
    all_goals try omega
    refine ⟨rfl, ?_⟩
    simp only [Machine.upd_same, Machine.upd_other, h40, h41, hA', ALLOC]
    and_intros
    all_goals first | trivial | rfl |
      (intro r hr ha; simp (disch := omega) only [Machine.upd_other])
  obtain ⟨q05, q08, q16, q17, q01, q30, q00, q02, qA, qr, qm, qrr, qrm, qo⟩ := q
  -- the indices
  have I0 : IXI W K A₀ c₁ c₁ := ⟨e₁.wb_right, by omega, by omega, by omega,
    by omega, by omega, rfl, rfl, rfl⟩
  obtain ⟨c₂, k₂, e₂, hk₂, hk₂', I₂, h₂⟩ := auto ixLoop_exec (P := P) q05 q01 _ K c₁ I0
  have hseg : SortL.seg c₂.nmem A₀ K = List.range K := seg_range fun j hj => auto I₂.done j
  have a₂ : c₂.nreg ALLOC = A₀ + K := by rw [I₂.alloc, h₂]
  have g₂ := I₂.regs
  -- the sort
  obtain ⟨c₃, k₃, e₃, hk₃, q3⟩ : runsEq P W ddMid c₂ 2 c₃,
    (c₃.nreg 30003 = A₀ ∧ c₃.nreg 30004 = K ∧
        keeps c₃ c₂ [30003, 30004] ∧ c₃.nmem = c₂.nmem ∧
        sameRest c₃ c₂) := by
    have hw₂ := I₂.wb
    have r02 : c₂.nreg 70202 = A₀ := by grind
    have r41 : c₂.nreg 70241 = K := by
      grind
    exec_block
    grind
  obtain ⟨s03, s04, sr₃, sm₃, srr₃, srm₃, so₃⟩ := q3
  have a₃ : c₃.nreg ALLOC = A₀ + K := by grind
  obtain ⟨c₄, k₄, e₄, hk₄, hJ₄, fr₄, b₄, b₄', L', hL', hperm, hsorted⟩ :=
    auto SortR.sortStmt_exec (cmp3_ok (P := P) (A₀ := A₀ + K)
      (g := c₃.nreg)
      (by omega) (by omega) (by omega)) _ (le3_trans c₃.nmem T K)
      (le3_total c₃.nmem T K) e₃.wb_right ⟨by
        grind,
      by grind,
      by omega, by omega⟩ (by rw [a₃]; exact cmp3J_stable _ _ _ _ _)
      (List.range K)
  rw [List.length_range] at hk₄ b₄' hL'
  -- the scan
  obtain ⟨B', hB'⟩ : ∃ x, c₄.nreg 30005 = x := by grind
  obtain ⟨LB, hLB⟩ : ∃ x, c₄.nreg ALLOC = x := by grind
  have hw₄ := e₄.wb_right
  obtain ⟨j16, j17, j4, j5⟩ := hJ₄
  obtain ⟨c₅, k₅, e₅, hk₅, q5⟩ : runsEq P W ddPost c₄ 7 c₅,
    (c₅.nreg 70242 = LB ∧ c₅.nreg 70220 = 0 ∧ c₅.nreg 70221 = B' ∧ c₅.nreg 70219 = 0 ∧
        c₅.nreg 70105 = 1 ∧ c₅.nreg 70108 = 0 ∧ c₅.nreg 70230 = K ∧ c₅.nreg 70216 = T ∧
        (agreesOn r c₅ c₄, (r < 70105 ∨ 70242 < r)) ∧
        c₅.nmem = c₄.nmem ∧ sameRest c₅ c₄) := by
    exec_block
    all_goals try omega
    refine ⟨rfl, ?_⟩
    simp (disch := omega) only [Machine.upd_same, Machine.upd_other, show c₄.nreg 9999 = LB from hLB, hB', j16, j17, ALLOC]
    and_intros
    all_goals first | trivial | rfl | (intro r h1; simp (disch := omega) only [Machine.upd_other])
  obtain ⟨t42, t20, t21, t19, t05, t08, t30, t16, tr₅, tm₅, trr₅, trm₅, to₅⟩ := q5
  have hitems : ∀ j, j < K → c₅.nmem (B' + j) < K := by
    intro j hj
    have hmem : c₅.nmem (B' + j) ∈ L' := by
      rw [← hL', tm₅, ← hB']
      grind [SortL.seg]
    grind
  have a₅ : c₅.nreg ALLOC = LB := by grind
  have hLBb : LB ≤ A₀ + K + k₄ := by grind
  have D0 : DSI W K T B' LB c₅.nmem c₅ c₅ := by
    refine ⟨e₅.wb_right, by grind, by omega, by omega,
      by grind [ddp], by rw [t20]; intro i hi; grind [ddp],
      by grind [ddp], by omega, by omega, rfl, rfl, rfl⟩
  obtain ⟨c₆, k₆, e₆, hk₆, hk₆', D₆, h₆⟩ := auto dsLoop_exec (P := P) t05 t08 t16 t30
    hitems _ _ _ K c₅ D0
  -- assembling
  set D := ddp (stl c₅.nmem T B' K) (0, 0, 0) K with hD
  have hDdd : D = dd (L'.map (trip c.nmem T)) (0, 0, 0) := by
    have e1 : stl c₅.nmem T B' K = L'.map (trip c.nmem T) := by
      unfold stl
      rw [tm₅, ← hB', hL']
      apply List.map_congr_left
      intro a ha
      have haK : a < K := by grind
      unfold trip
      have hm : sameBelow A₀ c₄.nmem c.nmem := fun x hx => by
        rwd [fr₄.2.2.1, sm₃, I₂.low x hx, qm]
      rw [auto hm, auto hm, auto hm]
    rw [hD, e1]; unfold dd; rw [List.length_map, hperm.length_eq, List.length_range]
  have hsorted' : L'.Pairwise fun a b => le3 c.nmem T K a b = true := by
    refine hsorted.imp_of_mem fun {a b} ha hb h => ?_
    have haK : a < K := by grind
    have hbK : b < K := by grind
    have hm : sameBelow A₀ c₃.nmem c.nmem := fun x hx => by rw [sm₃, I₂.low x hx, qm]
    have ht : ∀ y, y < K → trip c₃.nmem T y = trip c.nmem T y := fun y hy => by
      unfold trip; rw [auto hm, auto hm, auto hm]
    grind
  obtain ⟨hmemD, hnodD, hlenD⟩ := dd_spec hperm hsorted'
  rw [← hDdd] at hmemD hnodD hlenD
  have hc6 := D₆.cnt
  rw [h₆] at hc6
  have hl6 := D₆.list
  rw [h₆] at hl6
  have ha6 := D₆.alloc
  rw [h₆] at ha6
  have r42 : c₆.nreg 70242 = LB := by rwd [D₆.regs, t42]
  refine ⟨c₆, _, e₁ ;; e₂ ;; e₃ ;; e₄ ;; e₅ ;; e₆, ?_, ?_, fun r h1 h2 => ?_, ?_, ?_, D, by grind, hc6, hlenD,
    hmemD, hnodD⟩
  · grind
  · have a4 : A₀ + K ≤ LB := by grind
    refine frameFS_of_regs (fun r hr ha => ?_) (fun r hr => ?_) (fun a ha => ?_) (fun a ha => ?_)
      ?_ (by omega) (by grind)
    · rwd [D₆.regs, tr₅,
        fr₄.1 r (by simp only [Finset.mem_insert, Finset.mem_singleton, bandOf, bSort, bFuse]; omega)
          ha, sr₃, g₂, qr]
    · rw [D₆.rr, trr₅, auto fr₄.2.1 r, srr₃, I₂.rr, qrr]
    · rw [hA₀] at ha
      rw [auto D₆.low a, tm₅, auto fr₄.2.2.1 a, sm₃, I₂.low a ha, qm]
    · rwd [D₆.rm, trm₅, fr₄.2.2.2.1, srm₃, I₂.rm, qrm]
    · rw [D₆.out, to₅, fr₄.2.2.2.2.1, so₃, I₂.out, qo]
  · have hA : r ≠ ALLOC := by grind
    rwd [D₆.regs, tr₅, j5 r h1 h2, sr₃,
      g₂, qr]
  all_goals grind
