module

public import Chazelle.Auto
public import Chazelle.Core.BruteRam6

/-!
# WP-K on the RAM, part 7: the main loop over the tour

`loopS` runs over the tour positions `i = 0 … 2m` (`180030`), keeping the tour position
`j = (S + i) mod 2m` (`180031`) and the previous tour vertex (`180033`); at each position it decides
the emissions (`cornerS`) and emits the chords (`emitS 0`, `emitS 1`).  The chord list written
so far is `pre C i` (`loopS_exec`), and `pre C (2m + 1) = bruteList C` (`pre_full`).
-/

namespace Chazelle.Core.Brute

open Machine Machine.Stmt Programs SignK

@[expose] public section

open Classical

/-! ## The list written so far -/

variable {m m' M : ℕ → ℕ} {L i d W kp : ℕ} {l : List (ℕ × ℕ × ℕ)} {C : Chain} {P : Polygon}

/-- The entries of the tour positions `< i`. -/
noncomputable def pre (C : Chain) (i : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range i).flatMap fun i' =>
    (if Emit C i' 0 then [trip C i' 0] else []) ++ (if Emit C i' 1 then [trip C i' 1] else [])

theorem pre_succ (C : Chain) (i : ℕ) :
    pre C (i + 1) = pre C i ++ ((if Emit C i 0 then [trip C i 0] else []) ++
      (if Emit C i 1 then [trip C i 1] else [])) := by
  classical
  unfold pre; rw [List.range_succ, List.flatMap_append]; simp

theorem pre_length_le (C : Chain) (i : ℕ) : (pre C i).length ≤ 2 * i := by
  induction i with
  | zero => simp [pre]
  | succ i ih =>
    grind [pre_succ]

theorem pre_full (C : Chain) : pre C (2 * C.m + 1) = C.bruteList := by
  classical
  unfold pre Chain.bruteList entries
  rw [List.filter_flatMap, List.map_flatMap]
  grind

/-- Appending a triple to a chord list in memory. -/
theorem chordList_snoc (h : ChordListAt m L l)
    (x : ℕ × ℕ × ℕ)
    (hm : m' = upd (upd (upd m (L + 3 * l.length) x.1) (L + 3 * l.length + 1) x.2.1)
      (L + 3 * l.length + 2) x.2.2) : ChordListAt m' L (l ++ [x]) := by
  intro i hi
  rw [List.length_append, List.length_singleton] at hi
  rw [hm]
  rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
  · rw [show (l ++ [x]).getD i (0, 0, 0) = l.getD i (0, 0, 0) by
        grind]
    obtain ⟨h1⟩ := h i hi
    grind
  grind

/-- The value of `trip`. -/
theorem trip_eq (hsn : C.s + C.m + 1 ≤ C.P.n) :
    trip C i d = (C.s + C.sideIdx C.sideBeta i,
      if d = 0 then i + 6 else farEdge C (C.sideIdx C.sideBeta i) (sig d),
      if d = 0 then farEdge C (C.sideIdx C.sideBeta i) (sig d) else i + 6) := by
  have hk := C.sideIdx_le C.sideBeta i
  unfold trip
  rwd [edgeIdx_eq]
  grind [sig]

/-! ## Emitting in one direction -/

/-- Emit the chord of direction `d` if its bit (`180041 + d`) is set. -/
def emitB (d : ℕ) : Stmt := .ifLtN (180041 + d) 180011 .skip (emitS d)

theorem emitB_exec (hG : P.GoodEnv) (hW : P.n + 8 ≤ W) (hW4 : 4 * P.n ≤ W)
 (hC : C.P = P.sheared) (hsn : C.s + C.m + 1 ≤ P.n) (hd : d ≤ 1)
    (c : Config) (hw : WordsBounded W c)
    (hS : SI C (C.s + C.sideIdx C.sideBeta i) c) (hF : FI C c)
    (hb : c.nreg (180041 + d) ≤ 1) (he : c.nreg (180041 + d) = 1 ↔ Emit C i d)
    (h44 : c.nreg 180044 = i + 6)
    (h24 : c.nreg 180024 = L + 3 * l.length) (h19 : c.nreg 180019 = l.length)
    (hl : ChordListAt c.nmem L l) (hM : sameBelow L c.nmem M)
    (hroom : L + 3 * l.length + 3 ≤ W) :
    ∃ c' k, Exec P W (emitB d) c c' k ∧ k ≤ 1602 * C.m + 290 ∧
      3 * (l ++ (if Emit C i d then [trip C i d] else [])).length ≤ 3 * l.length + k ∧
      c'.nreg 180024 = L + 3 * (l ++ (if Emit C i d then [trip C i d] else [])).length ∧
      c'.nreg 180019 = (l ++ (if Emit C i d then [trip C i d] else [])).length ∧
      ChordListAt c'.nmem L (l ++ (if Emit C i d then [trip C i d] else [])) ∧
      sameBelow L c'.nmem M ∧
      (agreesOn r c' c, Bem r = false) ∧ (∀ r, Bsc r = false → c'.rreg r = c.rreg r) ∧
      c'.rmem = c.rmem ∧ c'.output = c.output := by
  by_cases hE : Emit C i d
  · simp only [hE, ite_true]
    obtain ⟨c', k, e, hk', hk7, p24, p19, pm, R, rr, rm, o⟩ := auto emitS_exec hG hW hW4 hC
      hsn hd (C.sideIdx_le C.sideBeta i) c
    refine ⟨c', _, .ifLtN_false (by rw [he.2 hE, hS.2.2.1]; omega) e, by omega,
      by grind, ?_, ?_, ?_, ?_, R, rr, rm, o⟩
    · grind
    · grind
    · refine chordList_snoc hl _ ?_
      rw [pm, trip_eq (by rw [hC, show P.sheared.n = P.n from shear_n _ _]; omega)]
    · intro x hx; rw [pm]; grind
  · simp only [hE, ite_false, List.append_nil]
    exact ⟨c, _, .ifLtN_true (by rw [show c.nreg (180041 + d) = 0 by grind, hS.2.2.1]; omega) (.skip hw), by omega, by omega, h24, h19,
      hl, hM,
      by omega, by grind, rfl, rfl⟩

/-! ## Indices and advancing -/

/-- `d := sideE m x`. -/
def sideES (d x : ℕ) : Stmt :=
  .ifLtN 180001 x (.instr (.subN d 180012 x)) (.instr (.copyN d x))

theorem sideES_exec (c : Config) (hw : WordsBounded W c) {x m : ℕ}
    (h1 : c.nreg 180001 = m) (h12 : c.nreg 180012 = 2 * m) :
    runs P W (sideES d x) c 3 c', c'.nreg d = Chain.sideE m (c.nreg x) ∧
      FrameB (fun r => decide (r = d)) c c' := by
  have fr : ∀ v, FrameB (fun r => decide (r = d)) c { c with nreg := upd c.nreg d v } := by grind
  rw [show Chain.sideE m (c.nreg x) = if m < c.nreg x then 2 * m - c.nreg x else c.nreg x by
      grind]
  by_cases h : m < c.nreg x
  · exact ⟨_, _, auto .ifLtN_true _ (Exec.subN hw d 180012 x), by omega,
      by grind, fr _⟩
  · exact ⟨_, _, auto .ifLtN_false _ (Exec.copyN hw d x), by omega,
      by grind, fr _⟩

/-- The indices of tour position `i`. -/
def idxS : Stmt :=
  sideES 180032 180031 ;; .instr (.addN 180043 180031 180011) ;;
    sideES 180034 180043 ;; block [.addN 180035 180000 180032, .addN 180036 180000 180033,
      .addN 180037 180000 180034, .addN 180044 180030 180027]

/-- The write set of the loop body's own registers: `180030 … 180049`. -/
def Blp (r : ℕ) : Bool := decide (180030 ≤ r ∧ r < 180050)

attribute [grind =] Blp

theorem lp_one (hd : 180030 ≤ d ∧ d < 180050) {c c' : Config}
    (F : FrameB (fun r => decide (r = d)) c c') : FrameB Blp c c' :=
  by grind

section
variable (c : Config) (hw : WordsBounded W c)
include hw

theorem idxS_exec
    (hsn : C.s + C.m + 1 ≤ P.n) (hW : P.n + 2 * C.m + 8 ≤ W) (hi : i ≤ 2 * C.m)
    (h0 : c.nreg 180000 = C.s) (h1 : c.nreg 180001 = C.m) (h11 : c.nreg 180011 = 1)
    (h12 : c.nreg 180012 = 2 * C.m) (h27 : c.nreg 180027 = 6) (h30 : c.nreg 180030 = i)
    (h31 : c.nreg 180031 = (tS C + i) % (2 * C.m)) (h33 : c.nreg 180033 = kp) (hkp : kp ≤ C.m) :
    runs P W idxS c 12 c', FrameB Blp c c' ∧
      c'.nreg 180032 = C.sideIdx C.sideBeta i ∧ c'.nreg 180033 = kp ∧
      c'.nreg 180035 = C.s + C.sideIdx C.sideBeta i ∧ c'.nreg 180036 = C.s + kp ∧
      c'.nreg 180037 = C.s + C.sideIdx C.sideBeta (i + 1) ∧ c'.nreg 180044 = i + 6 ∧
      c'.nreg 180030 = i ∧ c'.nreg 180031 = c.nreg 180031 := by
  have hm := C.two_m_pos
  have hl := (C.sideIdx_le C.sideBeta)
  obtain ⟨c₁, k₁, e₁, hk₁, q32, F₁⟩ := auto sideES_exec (P := P) (d := 180032) (x := 180031) c
  rw [h31] at q32
  have e32 : c₁.nreg 180032 = C.sideIdx C.sideBeta i := by grind [Chain.sideIdx, tS]
  have r : keeps c₁ c [180032] := by grind
  have e₂ := Exec.addN (P := P) e₁.wb_right 180043 180031 180011 (by rwd [r, r, h31, h11]; have := Nat.mod_lt (tS C + i) hm; omega)
  set c₂ := { c₁ with nreg := upd c₁.nreg 180043 (c₁.nreg 180031 + c₁.nreg 180011) }
    with hc₂
  have r₂ : keeps c₂ c₁ [180043] := by grind
  obtain ⟨c₃, k₃, e₃, hk₃, q34, F₃⟩ := auto sideES_exec (P := P) (d := 180034) (x := 180043) c₂
    e₂.wb_right (m := C.m)
  rw [show c₂.nreg 180043 = (tS C + i) % (2 * C.m) + 1 by
      grind] at q34
  have e34 : c₃.nreg 180034 = C.sideIdx C.sideBeta (i + 1) := by
    rw [q34, Chain.sideIdx_succ]; rfl
  obtain ⟨c₄, k₄, e₄, hk₄, q35, q36, q37, q44, R₄⟩ : runsEq P W (block [.addN 180035 180000 180032, .addN 180036 180000 180033,
        .addN 180037 180000 180034, .addN 180044 180030 180027]) c₃ 4 c₄,
    c₄.nreg 180035 = C.s + C.sideIdx C.sideBeta i ∧ c₄.nreg 180036 = C.s + kp ∧
      c₄.nreg 180037 = C.s + C.sideIdx C.sideBeta (i + 1) ∧ c₄.nreg 180044 = i + 6 ∧
      FrameB (fun r => decide (r = 180035 ∨ r = 180036 ∨ r = 180037 ∨ r = 180044)) c₃ c₄ := by
    have w := e₃.wb_right
    exec_block
    all_goals grind
  refine ⟨c₄, _, e₁ ;; e₂ ;; e₃ ;; e₄, by omega,
    (((auto lp_one _ F₁).trans (by grind)).trans (auto lp_one _ F₃)).trans (auto frameB_mono), ?_, ?_, q35, q36,
    q37, q44, ?_, ?_⟩
  all_goals grind

/-- Advance to the next tour position. -/
def advS : Stmt :=
  block [.copyN 180033 180032, .addN 180030 180030 180011, .addN 180031 180031 180011] ;;
    .ifLtN 180031 180012 .skip (.instr (.constN 180031 0))

theorem advS_exec
    (hW : 2 * C.m + 2 ≤ W) (hi : i ≤ 2 * C.m) (h11 : c.nreg 180011 = 1)
    (h12 : c.nreg 180012 = 2 * C.m) (h30 : c.nreg 180030 = i)
    (h31 : c.nreg 180031 = (tS C + i) % (2 * C.m)) :
    runs P W advS c 6 c', FrameB Blp c c' ∧
      c'.nreg 180033 = c.nreg 180032 ∧ c'.nreg 180030 = i + 1 ∧
      (i + 1 ≤ 2 * C.m → c'.nreg 180031 = (tS C + (i + 1)) % (2 * C.m)) := by
  have hj := Nat.mod_lt (tS C + i) C.two_m_pos
  obtain ⟨c₁, k₁, e₁, hk₁, q33, q30, q31⟩ : runsEq P W (block [.copyN 180033 180032, .addN 180030 180030 180011, .addN 180031 180031 180011]) c 3 c₁,
    c₁.nreg 180033 = c.nreg 180032 ∧ c₁.nreg 180030 = i + 1 ∧
      c₁.nreg 180031 = (tS C + i) % (2 * C.m) + 1 ∧
      FrameB (fun r => decide (r = 180033 ∨ r = 180030 ∨ r = 180031)) c c₁ := by
    exec_block
    all_goals grind
  have k12 : c₁.nreg 180012 = 2 * C.m := by grind
  have hnext : (tS C + (i + 1)) % (2 * C.m) =
      if (tS C + i) % (2 * C.m) + 1 < 2 * C.m then (tS C + i) % (2 * C.m) + 1 else 0 := by
    rw [← Nat.add_assoc, Nat.add_mod (tS C + i) 1, show 1 % (2 * C.m) = 1 from auto Nat.mod_eq_of_lt]
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [show (tS C + i) % (2 * C.m) + 1 = 2 * C.m by omega, Nat.mod_self]
  by_cases hlt : (tS C + i) % (2 * C.m) + 1 < 2 * C.m
  · refine ⟨c₁, _, e₁ ;; auto .ifLtN_true _ (.skip e₁.wb_right), by omega, by grind,
      q33, q30, by grind⟩
  · refine ⟨_, _, e₁ ;; auto .ifLtN_false _ (auto Exec.constN e₁.wb_right 180031 0), by grind⟩
