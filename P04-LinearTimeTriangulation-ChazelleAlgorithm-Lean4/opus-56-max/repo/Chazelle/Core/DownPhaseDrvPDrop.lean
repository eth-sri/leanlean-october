module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseDrvPDesc
public import Chazelle.Core.DownPhaseDrvTFiltS
public import Chazelle.Core.DownPhaseWallChain

/-!
# Down-phase pieces (D4), part 6: dropping the wall-to-wall chords

`dropS` runs over the `K₀` chord records of the normal form at `218015` (chord area `CB`, five
words per record), reads `(h, lp, rp)` and appends the triple at the write cursor unless both
ends are on the side walls of the box (`BoxT.WallRec`: walk edges `1`, `3`).  The list
`BoxT.dropWalls (triples)` is written at the allocator `B'` (base into `218016`, length into
`218017`), and the allocator is raised past it (`dropS_exec`).

Registers: loop `218070` record index, `218071` read cursor, `218072 … 218074` the triple,
`218075` write cursor, `218076` kept count, `218077` the wall flag; `218078 = K₀`, constants
`218079 = 2`, `218080 = 4` (and `218020 = 0`, `218021 = 1`).
-/

namespace Chazelle.Core.DrvP

open Machine Machine.Stmt Programs BuildRam
open DownBase (rankF tw)

@[expose] public section

/-! ## The program -/

variable {m₀ m : ℕ → ℕ} {L₀ : List (ℕ × ℕ × ℕ)} {B' i p K a w j CB A B₀ K₀ : ℕ} {cI d : Config}

/-- Run `t` if register `p` holds `1` or `3`, else `e`. -/
def isOT (p : ℕ) (t e : Stmt) : Stmt :=
  .ifLtN p 218021 e (.ifLtN p 218079 t (.ifLtN 218079 p (.ifLtN p 218080 t e) e))

/-- Load the triple at the read cursor, advance it by `5`, clear the flag. -/
def dLoad : Stmt := block [.loadN 218072 218071, .addN 218071 218071 218021,
  .loadN 218073 218071, .addN 218071 218071 218021, .loadN 218074 218071,
  .addN 218071 218071 218021, .addN 218071 218071 218021, .addN 218071 218071 218021,
  .constN 218077 0]

/-- The wall flag. -/
def dTest : Stmt := isOT 218073 (isOT 218074 (.instr (.constN 218077 1)) .skip) .skip

/-- Append the triple. -/
def dKeep : Stmt := block [.storeN 218075 218072, .addN 218075 218075 218021,
  .storeN 218075 218073, .addN 218075 218075 218021, .storeN 218075 218074,
  .addN 218075 218075 218021, .addN 218076 218076 218021]

/-- One record. -/
def dBody : Stmt := dLoad ;; dTest ;; .ifLtN 218077 218021 dKeep .skip ;;
  block [.addN 218070 218070 218021]

/-- The pass. -/
def dLoop : Stmt := .whileLtN 218070 218078 dBody

/-- The setup: `K₀`, `CB`, the cursors and the base of the list at the allocator. -/
def dSetup : Stmt := block [.constN 218079 2, .constN 218080 4, .loadN 218078 218015,
  .addN 218071 218015 218079, .addN 218071 218071 218021, .loadN 218071 218071,
  .copyN 218075 ALLOC, .copyN 218016 ALLOC, .constN 218076 0, .constN 218070 0]

/-- The end: the length, and the allocator past the list. -/
def dFin : Stmt := block [.copyN 218017 218076, .copyN ALLOC 218075]

/-- **The wall filter.** -/
def dropS : Stmt := dSetup ;; dLoop ;; dFin

/-! ## The memory of the pass -/

/-- The kept records. -/
def keepW (x : ℕ × ℕ × ℕ) : Bool := !decide (BoxT.WallRec x)

attribute [grind =] keepW

/-- The memory after `i` records: the kept triples so far at `B'`. -/
def memD (m₀ : ℕ → ℕ) (L₀ : List (ℕ × ℕ × ℕ)) (B' i a : ℕ) : ℕ :=
  if B' ≤ a ∧ a < B' + 3 * rankF keepW L₀ i then tw (L₀.filter keepW) (a - B') else m₀ a

theorem memD_keep
    (hm : ∀ a, m a = memD m₀ L₀ B' i a) (hi : i < L₀.length)
    (hk : keepW (L₀.getD i (0, 0, 0)) = true) (a : ℕ) :
    (if a = B' + 3 * rankF keepW L₀ i + 2 then (L₀.getD i (0, 0, 0)).2.2
      else if a = B' + 3 * rankF keepW L₀ i + 1 then (L₀.getD i (0, 0, 0)).2.1
      else if a = B' + 3 * rankF keepW L₀ i then (L₀.getD i (0, 0, 0)).1
      else m a) = memD m₀ L₀ B' (i + 1) a := by
  have hr := DownBase.rankF_succ keepW (0, 0, 0) hi
  rw [ite_eq_left hk] at hr
  set j := rankF keepW L₀ i with hj
  have hg := DownBase.getD_filter_rank keepW (0, 0, 0) hi hk
  grind [tw, memD]

theorem memD_drop
    (hi : i < L₀.length) (hk : keepW (L₀.getD i (0, 0, 0)) = false) (a : ℕ) :
    memD m₀ L₀ B' i a = memD m₀ L₀ B' (i + 1) a := by
  have hr := DownBase.rankF_succ keepW (0, 0, 0) hi
  grind [memD]

/-! ## The pieces of one record -/

section exec

variable {P : Polygon} {W : ℕ}

set_option hygiene false

local macro "obtain_c_11" : tactic => `(tactic| (
    obtain ⟨c', k, ex, hk, hR⟩ := auto he))

section
variable (c : Config)

/-- **The test `p ∈ {1, 3}`.** -/
theorem isOT_exec {t e : Stmt} {R : Config → Prop}
    (h21 : c.nreg 218021 = 1) (h79 : c.nreg 218079 = 2) (h80 : c.nreg 218080 = 4)
    (ht : (c.nreg p = 1 ∨ c.nreg p = 3) → runs P W t c K c', R c')
    (he : ¬ (c.nreg p = 1 ∨ c.nreg p = 3) → runs P W e c K c', R c') :
    runs P W (isOT p t e) c (K + 7) c', R c' := by
  unfold isOT
  by_cases g1 : c.nreg p < c.nreg 218021
  · obtain_c_11
    exact ⟨c', _, .ifLtN_true g1 ex, by omega, hR⟩
  by_cases g2 : c.nreg p < c.nreg 218079
  · obtain ⟨c', k, ex, hk, hR⟩ := auto ht
    exact ⟨c', _, .ifLtN_false g1 (.ifLtN_true g2 ex), by omega, hR⟩
  by_cases g3 : c.nreg 218079 < c.nreg p
  · by_cases g4 : c.nreg p < c.nreg 218080
    · obtain ⟨c', k, ex, hk, hR⟩ := auto ht
      exact ⟨c', _, .ifLtN_false g1 (.ifLtN_false g2 (.ifLtN_true g3 (.ifLtN_true g4 ex))),
        by omega, hR⟩
    · obtain_c_11
      exact ⟨c', _, .ifLtN_false g1 (.ifLtN_false g2 (.ifLtN_true g3 (.ifLtN_false g4 ex))),
        by omega, hR⟩
  · obtain_c_11
    exact ⟨c', _, .ifLtN_false g1 (.ifLtN_false g2 (.ifLtN_false g3 ex)), by omega, hR⟩

/-- **The wall flag.** -/
theorem dTest_exec (hw : WordsBounded W c) (hW : 1 ≤ W) (h21 : c.nreg 218021 = 1)
    (h79 : c.nreg 218079 = 2) (h80 : c.nreg 218080 = 4) (h77 : c.nreg 218077 = 0) :
    runs P W dTest c 22 c',
      (c'.nreg 218077 = if BoxT.WallRec (c.nreg 218072, c.nreg 218073, c.nreg 218074) then 1
        else 0) ∧
      keeps c' c [218077] ∧ c'.nmem = c.nmem ∧ sameRest c' c := by
  have hset : runs P W (.instr (.constN 218077 1)) c 1 c',
    (c'.nreg 218077 = 1 ∧ keeps c' c [218077] ∧ c'.nmem = c.nmem ∧
      sameRest c' c) :=
    ⟨_, _, Exec.constN hw 218077 1 hW, le_rfl, by simp, by grind, rfl, rfl, rfl,
      rfl⟩
  have hskip : runs P W .skip c 8 c',
    (c'.nreg 218077 = 0 ∧ keeps c' c [218077] ∧ c'.nmem = c.nmem ∧
      sameRest c' c) :=
    ⟨c, 0, .skip hw, by omega, h77, by omega, rfl, rfl, rfl, rfl⟩
  unfold dTest BoxT.WallRec
  simp only
  by_cases hl : c.nreg 218073 = 1 ∨ c.nreg 218073 = 3
  · by_cases hr : c.nreg 218074 = 1 ∨ c.nreg 218074 = 3
    · rwd [ite_eq_left]
      obtain ⟨c₁⟩ := auto isOT_exec (P := P) (W := W) c (p := 218074)
        (t := .instr (.constN 218077 1)) (e := .skip) (K := 8)
        (R := fun c' => c'.nreg 218077 = 1 ∧ keeps c' c [218077] ∧
          c'.nmem = c.nmem ∧ sameRest c' c)
      obtain ⟨c'⟩ := auto isOT_exec (P := P) (W := W) c (p := 218073)
        (t := isOT 218074 (.instr (.constN 218077 1)) .skip) (e := .skip) (K := 15)
        (R := fun c' => c'.nreg 218077 = 1 ∧ keeps c' c [218077] ∧
          c'.nmem = c.nmem ∧ sameRest c' c)
        h21 h79 h80 _ ((by omega))
      grind
    · rwd [ite_eq_right]
      obtain ⟨c₁⟩ := auto isOT_exec c (p := 218074)
        (t := .instr (.constN 218077 1))
        h21 h79 h80 _ fun _ => hskip
      obtain ⟨c'⟩ := auto isOT_exec (P := P) (W := W) c (p := 218073)
        (t := isOT 218074 (.instr (.constN 218077 1)) .skip) (e := .skip) (K := 15)
        (R := fun c' => c'.nreg 218077 = 0 ∧ keeps c' c [218077] ∧
          c'.nmem = c.nmem ∧ sameRest c' c)
        h21 h79 h80 _ ((by omega))
      grind
  · rwd [ite_eq_right]
    obtain ⟨c'⟩ := auto isOT_exec c (p := 218073)
      (t := isOT 218074 (.instr (.constN 218077 1)) .skip)
      h21 h79 h80 _ fun _ => hskip
    grind

theorem dLoad_exec (hw : WordsBounded W c) (h71 : c.nreg 218071 = a)
    (h21 : c.nreg 218021 = 1) (haW : a + 5 ≤ W) :
    runsEq P W dLoad c 9 c', c'.nreg 218072 = c.nmem a ∧
      c'.nreg 218073 = c.nmem (a + 1) ∧ c'.nreg 218074 = c.nmem (a + 2) ∧
      c'.nreg 218071 = a + 5 ∧ c'.nreg 218077 = 0 ∧
      keeps c' c [218071, 218072, 218073, 218074, 218077] ∧ c'.nmem = c.nmem ∧ sameRest c' c := by
  exec_block <;> config_simp <;> grind

/-- **Append a triple.** -/
theorem dKeep_exec (hw : WordsBounded W c) (h75 : c.nreg 218075 = w)
    (h76 : c.nreg 218076 = j) (h21 : c.nreg 218021 = 1) (hwW : w + 3 ≤ W) (hjW : j + 1 ≤ W) :
    runsEq P W dKeep c 7 c', c'.nreg 218075 = w + 3 ∧ c'.nreg 218076 = j + 1 ∧
      keeps c' c [218075, 218076] ∧
      (∀ a, c'.nmem a = if a = w + 2 then c.nreg 218074 else if a = w + 1 then c.nreg 218073
        else if a = w then c.nreg 218072 else c.nmem a) ∧
      sameRest c' c := by
  exec_block
  all_goals grind

end

/-! ## The loop -/

/-- **The invariant of the wall filter.** -/
structure DInv (m₀ : ℕ → ℕ) (L₀ : List (ℕ × ℕ × ℕ)) (CB B' : ℕ) (cI d : Config) : Prop where
  i_le : d.nreg 218070 ≤ L₀.length
  rK : d.nreg 218078 = L₀.length
  r71 : d.nreg 218071 = CB + 5 * d.nreg 218070
  r75 : d.nreg 218075 = B' + 3 * rankF keepW L₀ (d.nreg 218070)
  r76 : d.nreg 218076 = rankF keepW L₀ (d.nreg 218070)
  r21 : d.nreg 218021 = 1
  r79 : d.nreg 218079 = 2
  r80 : d.nreg 218080 = 4
  fr : ∀ r, (r < 218070 ∨ 218077 < r) → d.nreg r = cI.nreg r
  rr : d.rreg = cI.rreg
  rm : d.rmem = cI.rmem
  out : d.output = cI.output
  mem : ∀ a, d.nmem a = memD m₀ L₀ B' (d.nreg 218070) a

section
variable (hR : DrvT.RecsT m₀ CB L₀) (hCB : L₀.length = 0 ∨ CB + 5 * L₀.length ≤ B')
  (hBW : B' + 3 * L₀.length + 3 ≤ W) (hw : WordsBounded W d) (hI : DInv m₀ L₀ CB B' cI d)
include hR hCB hBW hw hI

set_option maxHeartbeats 8000000 in
/-- **One record.** -/
theorem dBody_exec
    (ht : d.nreg 218070 < d.nreg 218078) :
    ∃ d' k, Exec P W dBody d d' k ∧ WordsBounded W d' ∧ DInv m₀ L₀ CB B' cI d' ∧
      d'.nreg 218070 = d.nreg 218070 + 1 ∧ 3 ≤ k ∧ k ≤ 41 := by
  rw [hI.rK] at ht
  have hCB' : CB + 5 * L₀.length ≤ B' := by omega
  set i := d.nreg 218070 with hi
  set x := L₀.getD i (0, 0, 0) with hx
  set j := rankF keepW L₀ i with hj
  have hle := DownBase.rankF_le keepW L₀ i
  obtain ⟨l1, l2, l3⟩ := hR i ht
  have hmL : ∀ q, q < 3 → d.nmem (CB + 5 * i + q) = m₀ (CB + 5 * i + q) := fun q hq => by
    rw [hI.mem]; grind [memD]
  clear hCB
  -- load
  obtain ⟨d₁, k₁, e₁, hk₁, v72, v73, v74, v71, v77, r₁⟩ :=
    auto dLoad_exec (P := P) d hw hI.r71 hI.r21
  rw [← hi] at v72 v73 v74 v71
  have hm0 := auto hmL 0
  rw [Nat.add_zero] at hm0
  rw [hm0, l1] at v72
  rwd [hmL, l2] at v73
  rwd [hmL, l3] at v74
  obtain ⟨d₂, k₂, e₂, hk₂, v₂, r₂⟩ := auto dTest_exec (P := P) d₁ e₁.wb_right _
    (by grind [DInv.r21]) (by grind [DInv.r79])
    (by grind [DInv.r80])
  rw [v72, v73, v74] at v₂
  rw [show ((x.1, x.2.1, x.2.2) : ℕ × ℕ × ℕ) = x from rfl] at v₂
  have g5 : keeps d₂ d [218071, 218072, 218073, 218074, 218077] := by grind
  have e72 : d₂.nreg 218072 = x.1 := by grind
  have e73 : d₂.nreg 218073 = x.2.1 := by grind
  have e74 : d₂.nreg 218074 = x.2.2 := by grind
  have hm5 : d₂.nmem = d.nmem := by grind
  -- the branch
  obtain ⟨d₆, k₆, e₆, hk₆⟩ : ∃ d₆ k₆,
      Exec P W (.ifLtN 218077 218021 dKeep .skip) d₂ d₆ k₆ ∧ 1 ≤ k₆ ∧ k₆ ≤ 8 ∧
      keeps d₆ d₂ [218075, 218076] ∧
      (∀ a, d₆.nmem a = memD m₀ L₀ B' (i + 1) a) ∧
      d₆.nreg 218075 = B' + 3 * rankF keepW L₀ (i + 1) ∧
      d₆.nreg 218076 = rankF keepW L₀ (i + 1) ∧
      sameRest d₆ d₂ := by
    have h21 : d₂.nreg 218021 = 1 := by
      grind [DInv.r21]
    have h75 : d₂.nreg 218075 = B' + 3 * j := by
      grind [DInv.r75]
    have h76 : d₂.nreg 218076 = j := by
      grind [DInv.r76]
    have hr := DownBase.rankF_succ keepW (0, 0, 0) ht
    cases hk : keepW x
    · rw [auto ite_eq_left] at v₂
      have hn : ¬ d₂.nreg 218077 < d₂.nreg 218021 := by omega
      rw [← hx, hk] at hr
      simp only [Bool.false_eq_true, ite_false, Nat.add_zero] at hr
      refine ⟨d₂, _, .ifLtN_false hn (.skip e₂.wb_right), by omega, by omega,
        by omega, fun a => ?_, by omega, by omega, rfl, rfl, rfl⟩
      rw [hm5, hI.mem a, ← hi]
      grind [memD_drop]
    · rw [auto ite_eq_right] at v₂
      have hp : d₂.nreg 218077 < d₂.nreg 218021 := by omega
      have hjK : j + 1 ≤ L₀.length := by
        omega
      obtain ⟨d₆, k₆, e₆', hk₆, w75, w76, r₆, mm₆, rr₆, rm₆, o₆⟩ :=
        dKeep_exec d₂ e₂.wb_right h75 h76 h21 (by omega) (by omega)
      rw_hx
      rw [mm₆, e72, e73, e74, hm5]
      have := auto memD_keep (hI.mem) ht
        _ a
      omega
  -- the increment
  have h70 : d₆.nreg 218070 = i := by
    grind
  have h21' : d₆.nreg 218021 = 1 := by
    grind [DInv.r21]
  have e₇ := auto Exec.addN (P := P) e₆.wb_right 218070 218070 218021
  set d₇ := { d₆ with nreg := upd d₆.nreg 218070 (d₆.nreg 218070 + d₆.nreg 218021) }
    with hd₇
  have v7 : d₇.nreg 218070 = i + 1 := by grind
  have g : agreesOn r d₇ d, (r < 218070 ∨ 218077 < r) := by grind
  refine ⟨d₇, _, e₁ ;; e₂ ;; e₆ ;; Exec.block_cons e₇ (Exec.block_nil e₇.wb_right), e₇.wb_right, ?_, v7, by grind⟩
  refine ⟨by omega, by grind [DInv.rK], by grind, ?_, ?_,
    by grind, by grind [DInv.r79],
    by grind [DInv.r80],
    fun r hr => by grind [DInv.fr], ?_, ?_, ?_, fun a => ?_⟩
  all_goals grind [DInv.rm, DInv.rr, DInv.out]

/-- **The pass.** -/
theorem dLoop_exec
    (h0 : d.nreg 218070 = 0) :
    ∃ d' k, Exec P W dLoop d d' k ∧ WordsBounded W d' ∧ DInv m₀ L₀ CB B' cI d' ∧
      d'.nreg 218070 = L₀.length ∧ 3 * L₀.length ≤ k ∧ k ≤ 43 * L₀.length + 2 := by
  obtain ⟨d', k, e, ⟨hw', hI'⟩, htest, hk⟩ := auto SortR.whileLtN_potential_lb (P := P) (W := W)
    (fun d => WordsBounded W d ∧ DInv m₀ L₀ CB B' cI d)
    (fun d => 43 * (L₀.length - d.nreg 218070)) (fun d => 3 * d.nreg 218070) _
    (fun d ⟨hwd, hId⟩ ht => by
      obtain ⟨d', k, e, hw'⟩ := dBody_exec hR hCB hBW hwd hId ht
      have := hId.rK
      refine_d
      all_goals omega)
    ⟨hw, hI⟩
  have_hi

end

end exec

/-- The list of a full pass, in memory. -/
theorem chordListAt_memD
    (hm : ∀ a, m a = memD m₀ L₀ B' L₀.length a) :
    ChordListAt m B' (BoxT.dropWalls L₀) := by
  intro j hj
  have hq : ∀ q, q < 3 → m (B' + 3 * j + q) = tw (BoxT.dropWalls L₀) (3 * j + q) := by
    intro q hq
    rw [hm]; unfold memD; rwd [show rankF keepW L₀ L₀.length = (BoxT.dropWalls L₀).length by
                              rw [DownBase.rankF_length]; rfl, ite_eq_left, show B' + 3 * j + q - B' = 3 * j + q by
      omega]; rfl
  refine_script
  · have := auto hq 0; grind [tw]
  all_goals grind [tw]

section exec2

variable {P : Polygon} {W : ℕ}

section
variable (c : Config) (hw : WordsBounded W c)
include hw

theorem dSetup_exec
    (hA : c.nreg 9999 = A) (hB : c.nreg 218015 = B₀) (hBA : B₀ + 11 < A)
    (hK : c.nmem B₀ = K₀) (hCB : c.nmem (B₀ + 3) = CB) (h21 : c.nreg 218021 = 1)
    (hAW : A + 4 ≤ W) :
    runsEq P W dSetup c 10 c', c'.nreg 218079 = 2 ∧ c'.nreg 218080 = 4 ∧
      c'.nreg 218078 = K₀ ∧ c'.nreg 218071 = CB ∧ c'.nreg 218075 = A ∧ c'.nreg 218016 = A ∧
      c'.nreg 218076 = 0 ∧ c'.nreg 218070 = 0 ∧
      (agreesOn r c' c, r ≠ 218016 → (r < 218070 ∨ 218080 < r)) ∧
      c'.nmem = c.nmem ∧ sameRest c' c := by
  unfold dSetup
  rw [show ALLOC = 9999 from rfl]
  exec_block <;> config_simp <;> grind

/-- **The wall filter.** -/
theorem dropS_exec {N : NF}
    (hN : Robust (c.nreg ALLOC) c.nmem fun m => NFAt m (c.nreg 218015) N)
    (h21 : c.nreg 218021 = 1) (hroom : c.nreg ALLOC + 3 * N.chords.length + 20 ≤ W) :
    ∃ c' k, Exec P W dropS c c' k ∧
      3 * (BoxT.dropWalls N.triplesOf).length ≤ k ∧ k ≤ 43 * N.chords.length + 20 ∧
      c'.nreg 218016 = c.nreg ALLOC ∧
      c'.nreg 218017 = (BoxT.dropWalls N.triplesOf).length ∧
      c'.nreg ALLOC = c.nreg ALLOC + 3 * (BoxT.dropWalls N.triplesOf).length ∧
      ChordListAt c'.nmem (c.nreg ALLOC) (BoxT.dropWalls N.triplesOf) ∧
      sameBelow (c.nreg ALLOC) c'.nmem c.nmem ∧
      (agreesOn r c' c, r ≠ 218016 → r ≠ 218017 → (r < 218070 ∨ 218080 < r) → r ≠ ALLOC) ∧
      sameRest c' c := by
  set A := c.nreg ALLOC with hA
  set B₀ := c.nreg 218015 with hB₀
  obtain ⟨hBA, -⟩ := DrvT.nfAt_robust_bound hN
  set K₀ := N.chords.length with hK₀
  have hlen₀ : N.triplesOf.length = K₀ := by grind [Core.NF.triplesOf]
  obtain ⟨c₁, k₁, e₁, hk₁, v79, v80, v78, v71, v75, v16, v76, v70, g₁, mm₁⟩ :=
    auto dSetup_exec (P := P) c hw (A := A) (K₀ := K₀) (CB := c.nmem (B₀ + 3)) rfl rfl
      hBA hN.holds.1 rfl
  have hI₁ : DInv c₁.nmem N.triplesOf (c.nmem (B₀ + 3)) A c₁ c₁ :=
    { i_le := by omega
      rK := by omega
      r71 := by omega
      r75 := by grind [rankF]
      r76 := by grind [rankF]
      r21 := by grind
      r79 := v79
      r80 := v80
      fr := by omega
      rr := rfl
      rm := rfl
      out := rfl
      mem := fun a => by grind [rankF, memD] }
  obtain ⟨c₂, k₂, e₂, hw₂, hI₂, h70, hk₂, hk₂'⟩ := auto dLoop_exec (P := P) (DrvT.recsT_of_nfAt hN (m' := c₁.nmem) (by grind)) (by
      rcases Nat.eq_zero_or_pos N.triplesOf.length with h0 | hpos
      · omega
      · right
        have := auto (DrvT.nfAt_robust_bound hN).2 (K₀ - 1)
        omega)
    _ e₁.wb_right hI₁ v70
  rw [hlen₀] at hk₂ hk₂' h70
  have g₂ := hI₂.fr
  have hcnt : c₂.nreg 218076 = (BoxT.dropWalls N.triplesOf).length := by
    rw [hI₂.r76, h70, ← hlen₀, DownBase.rankF_length]; rfl
  have hcur : c₂.nreg 218075 = A + 3 * (BoxT.dropWalls N.triplesOf).length := by
    rw [hI₂.r75, h70, ← hlen₀, DownBase.rankF_length]; rfl
  have hKle : (BoxT.dropWalls N.triplesOf).length ≤ K₀ := by
    grind [BoxT.dropWalls]
  -- the end
  obtain ⟨c₃, k₃, e₃, hk₃, v17, v99, r₃, m₃⟩ : runsEq P W dFin c₂ 2 c₃,
    c₃.nreg 218017 = (BoxT.dropWalls N.triplesOf).length ∧
      c₃.nreg ALLOC = A + 3 * (BoxT.dropWalls N.triplesOf).length ∧
      keeps c₃ c₂ [218017, ALLOC] ∧ c₃.nmem = c₂.nmem ∧
      sameRest c₃ c₂ := by
    unfold dFin
    rw [show ALLOC = 9999 from rfl]
    exec_block
    grind
  obtain ⟨m₃, hr₃⟩ := m₃
  refine ⟨c₃, _, e₁ ;; e₂ ;; e₃, by omega, by omega, ?_, v17, v99, ?_, fun a ha => ?_, fun r h1 h2 h3 h4 => ?_,
    by grind [DInv.rr], by grind [DInv.rm], by grind [DInv.out]⟩
  · grind
  · rw [m₃]
    refine chordListAt_memD (m₀ := c₁.nmem) fun a => ?_
    grind [DInv.mem]
  · rw [m₃, hI₂.mem, h70]; grind [memD]
  · rwd [r₃ r h2 h4, g₂, g₁]
