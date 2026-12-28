module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Final.Assemble
public import Chazelle.Final.Transfer
public import Chazelle.Final.RamPieceTri
public import Chazelle.Final.RamSplit

/-!
# The output pass on the RAM

After the splitting (`Chazelle.Final.splitStmt`) the work area holds the final linked structure
`S` (vertex band `VB`, successor band `NB`, nodes `0 … NN - 1`), whose cycles are the pieces of
the subdivision (`runState_spec`).  `outStmt` visits the nodes `z = 0, 1, …, NN - 1` with a mark
array `MB`: when `z` is unmarked, it walks its cycle marking every node and counting its length
`m`, then runs the piece triangulator `pieceTriStmt` (`Chazelle.Final.RamPieceTri`) on the cycle
from `z`.  Every cycle is thus triangulated exactly once (from its smallest node); the total
cost is linear in `NN` since the lengths of the cycles sum to `NN`.

## Layout

Inputs (natural registers): `nreg 240 = NN`, `241 = MB` (mark array, `NN` cells),
`249 = NB`, `250 = VB`, `251 = WB` (work band of the piece triangulator, `4 NN` cells).
Registers written: natural `242 … 248`, `60 … 94` (the piece triangulator), real `61 … 83`.
Memory written: `[MB, MB + NN)` and `[WB, WB + 4 NN)`.
-/

namespace Chazelle.Final

open Machine Machine.Stmt Programs
open Chazelle.EarClip (relabelList n_subPoly)
open Chazelle.Existence (WeakTriangulates)
open Chazelle.Mountain (IsPiece)

@[expose] public section

/-! ### Cycles of a representation -/

variable {cs : List (List ℕ)} {c d : List ℕ} {y NB i s NN MB s' VB WB : ℕ} {S : LState}
  {mem f g : ℕ → ℕ} {c₀ : Config} {Q : Polygon}

theorem disj_of_nodup_flatten (h : cs.flatten.Nodup)
    (hc : c ∈ cs) (hd : d ∈ cs) (hne : c ≠ d) (hy : y ∈ c) : y ∉ d := by
  induction cs with
  | nil => grind
  | cons a rest ih =>
    rw [List.flatten_cons, List.nodup_append] at h
    obtain ⟨-, h2, h3⟩ := h
    rcases List.mem_cons.1 hc with rfl | hc' <;> rcases List.mem_cons.1 hd with rfl | hd'
    · grind
    · intro hyd
      exact h3 y hy y (auto List.mem_flatten.2) rfl
    · intro hyd
      exact h3 y hyd y (auto List.mem_flatten.2) rfl
    grind

/-- Nonempty lists with a duplicate-free concatenation are pairwise distinct. -/
theorem nodup_of_nodup_flatten (h : cs.flatten.Nodup)
    (hne : ∀ c ∈ cs, c ≠ []) : cs.Nodup := by
  induction cs with
  | nil => grind
  | cons a rest ih =>
    have h' := h
    rw [List.flatten_cons, List.nodup_append] at h'
    obtain ⟨-, h2, h3⟩ := h'
    refine List.nodup_cons.2 ⟨fun ha => ?_, by grind⟩
    obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil a (hne a List.mem_cons_self)
    exact h3 y hy y (auto List.mem_flatten.2) rfl

section
variable (hR : Repr S cs)
include hR

/-- The cycles of a representation are pairwise distinct. -/
theorem Repr.nodup_cs : cs.Nodup :=
  nodup_of_nodup_flatten hR.nodup fun c hc => (hR.cyc c hc).1

/-- Distinct cycles of a representation are disjoint. -/
theorem Repr.disj
    (hc : c ∈ cs) (hd : d ∈ cs) (hne : c ≠ d) (hy : y ∈ c) : y ∉ d :=
  disj_of_nodup_flatten hR.nodup hc hd hne hy

/-- Every node lies on a cycle of the representation. -/
theorem Repr.exists_cyc
    (hy : y < S.cnt) : ∃ c ∈ cs, y ∈ c := by
  obtain ⟨c⟩ := List.mem_flatten.1 ((hR.mem y).2 hy)
  grind

/-- The members of the cycles are nodes. -/
theorem Repr.lt_cnt
    (hc : c ∈ cs) (hy : y ∈ c) : y < S.cnt :=
  (hR.mem y).1 (auto List.mem_flatten.2)

/-- A cycle of a representation has no repeated node. -/
theorem Repr.nodup_cyc
    (hc : c ∈ cs) : c.Nodup :=
  (List.nodup_flatten.1 hR.nodup).1 c hc

end

section
variable (hc : IsCyc S c)
include hc

/-- The node sequence read in memory is the successor iteration. -/
theorem nodeSeq_eq_iterate
    (hmem : ∀ y ∈ c, mem (NB + y) = S.nxt y) (hi : i < c.length) :
    ∀ s, nodeSeq mem NB (c.getD i 0) s = c.getD ((i + s) % c.length) 0 := by
  intro s
  induction s with
  | zero => rw [nodeSeq_zero, Nat.add_zero, Nat.mod_eq_of_lt hi]
  | succ s ih =>
    rw [nodeSeq_succ, ih, hmem _ (getD_mem_of_lt (auto Nat.mod_lt)),
      (hc.2 _ (auto Nat.mod_lt)).1, Nat.mod_add_mod, Nat.add_assoc]

/-- The walk from position `i` of a cycle, read as vertices. -/
theorem walk_map_getD (hi : i < c.length)
 (hs : s < c.length) :
    ((walk S (c.getD i 0) c.length).map S.vtx).getD s 0 = S.vtx (c.getD ((i + s) % c.length) 0) := by
  rw [walk_eq_rotate hc hi, List.map_rotate, auto getD_rotate_of_lt i,
    List.length_map, getD_map_of_lt S.vtx (auto Nat.mod_lt), Nat.add_comm s i]

end

/-! ### Counting marks -/

/-- Marking the (distinct, previously unmarked) positions of `c` lowers the number of unmarked
positions by `c.length`. -/
theorem countP_mark (hc : c.Nodup) (hlt : ∀ y ∈ c, y < NN)
    (hf : ∀ y ∈ c, f y = 0) (hg1 : ∀ y ∈ c, g y = 1) (hg2 : ∀ y < NN, y ∉ c → g y = f y) :
    (List.range NN).countP (fun y => decide (g y = 0)) + c.length =
      (List.range NN).countP (fun y => decide (f y = 0)) := by
  classical
  rw [List.countP_eq_countP_filter_add (List.range NN) (fun y => decide (g y = 0))
      fun y => decide (y ∈ c),
    List.countP_eq_countP_filter_add (List.range NN) (fun y => decide (f y = 0))
      fun y => decide (y ∈ c)]
  have h1 : ((List.range NN).filter fun y => decide (y ∈ c)).countP
      (fun y => decide (g y = 0)) = 0 := by
    grind
  have h2 : ((List.range NN).filter fun y => decide (y ∈ c)).countP
      (fun y => decide (f y = 0)) = c.length := by
    rw [← show ((List.range NN).filter fun y => decide (y ∈ c)).length = c.length by
        exact (show ((List.range NN).filter fun y => decide (y ∈ c)).Perm c by
            rw [List.perm_ext_iff_of_nodup ((List.nodup_range).filter _) hc]
            grind).length_eq, List.countP_eq_length]
    grind
  have h3 : ((List.range NN).filter fun y => !decide (y ∈ c)).countP
      (fun y => decide (g y = 0)) =
      ((List.range NN).filter fun y => !decide (y ∈ c)).countP (fun y => decide (f y = 0)) := by
    apply List.countP_congr
    grind
  omega

/-! ### The programs -/

/-- Clear one mark: `mark[z] := 0; z := z + 1`. -/
def clearBody : Stmt := block [.addN 248 241 242, .storeN 248 243, .addN 242 242 244]

/-- Clear the mark array. -/
def clearLoop : Stmt := .whileLtN 242 240 clearBody

/-- One step around a cycle: `mark[x] := 1; m := m + 1; x := nxt[x]; t := mark[x]`. -/
def ringBody : Stmt :=
  block [.addN 248 241 246, .storeN 248 244, .addN 247 247 244, .addN 248 249 246, .loadN 246 248,
    .addN 248 241 246, .loadN 245 248]

/-- Walk around the cycle until a marked node. -/
def ringLoop : Stmt := .whileLtN 245 244 ringBody

/-- Mark the cycle of `z`, count its length `m`, and triangulate it. -/
def pieceOut : Stmt :=
  block [.addN 248 241 242, .storeN 248 244, .constN 247 1, .addN 248 249 242, .loadN 246 248,
      .addN 248 241 246, .loadN 245 248] ;;
    ringLoop ;; block [.copyN 80 249, .copyN 81 250, .copyN 82 242, .copyN 83 247,
      .copyN 84 251] ;; pieceTriStmt

/-- One node of the output pass: if unmarked, triangulate its cycle. -/
def outBody : Stmt :=
  block [.addN 248 241 242, .loadN 245 248] ;;
    .ifLtN 245 244 pieceOut .skip ;; block [.addN 242 242 244]

/-- The loop over the nodes. -/
def outLoop : Stmt := .whileLtN 242 240 outBody

/-- **The output pass.** -/
def outStmt : Stmt :=
  block [.constN 243 0, .constN 244 1, .constN 242 0] ;;
    clearLoop ;; block [.constN 242 0] ;; outLoop

section Ram

variable {P : Polygon} {W : ℕ}

/-- The invariant of the clearing loop. -/
def ClearInv (W MB NN : ℕ) (c₀ c : Config) : Prop :=
  WordsBounded W c ∧ c.nreg 242 ≤ NN ∧ (∀ y < c.nreg 242, c.nmem (MB + y) = 0) ∧
    keeps c c₀ [242, 248] ∧ c.rreg = c₀.rreg ∧
    (∀ t, (t < MB ∨ MB + NN ≤ t) → c.nmem t = c₀.nmem t) ∧ c.rmem = c₀.rmem ∧
    c.output = c₀.output

/-- One iteration of the mark-clearing loop. -/
theorem clearBody_inv (h240 : c₀.nreg 240 = NN)
    (h241 : c₀.nreg 241 = MB) (h243 : c₀.nreg 243 = 0) (h244 : c₀.nreg 244 = 1)
    (hW : MB + NN ≤ W) (c : Config) (hI : ClearInv W MB NN c₀ c) (ht : c.nreg 242 < c.nreg 240) :
    ∃ c' k, Exec P W clearBody c c' k ∧ ClearInv W MB NN c₀ c' ∧ k ≤ 3 ∧
      NN - c'.nreg 242 < NN - c.nreg 242 := by
  obtain ⟨hw⟩ := hI
  have e241 : c.nreg 241 = MB := by grind
  have e243 : c.nreg 243 = 0 := by grind
  have e244 : c.nreg 244 = 1 := by grind
  rw [show c.nreg 240 = NN by grind] at ht
  exec_block
  all_goals grind [ClearInv]

/-- The invariant of the walk around the cycle `d` from position `i` (`z = d[i]`), relative to
the configuration `c₀` before the cycle is marked. -/
def RingInv (W MB NN : ℕ) (d : List ℕ) (i : ℕ) (c₀ c : Config) : Prop :=
  WordsBounded W c ∧ 1 ≤ c.nreg 247 ∧ c.nreg 247 ≤ d.length ∧
    c.nreg 246 = d.getD ((i + c.nreg 247) % d.length) 0 ∧ c.nreg 245 = c.nmem (MB + c.nreg 246) ∧
    (∀ y < NN, c.nmem (MB + y) =
      if ∃ s < c.nreg 247, y = d.getD ((i + s) % d.length) 0 then 1 else c₀.nmem (MB + y)) ∧
    keeps c c₀ [245, 246, 247, 248] ∧ c.rreg = c₀.rreg ∧
    (∀ t, (t < MB ∨ MB + NN ≤ t) → c.nmem t = c₀.nmem t) ∧ c.rmem = c₀.rmem ∧
    c.output = c₀.output

/-- The node at position `(i + s) % len` of a duplicate-free cycle determines `s < len`. -/
theorem getD_cyc_inj (hd : d.Nodup) (hs : s < d.length)
    (hs' : s' < d.length) (h : d.getD ((i + s) % d.length) 0 = d.getD ((i + s') % d.length) 0) :
    s = s' := by
  exact Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_left_cancel' i (getD_inj_of_nodup hd (auto Nat.mod_lt) (auto Nat.mod_lt) h)) hs hs'

/-- One step of the walk around a cycle preserves `RingInv`. -/
theorem ringBody_inv
    (hcyc : IsCyc S d) (hdlt : ∀ y ∈ d, y < NN)
    (hlen : d.length ≤ NN) (hnxt : ∀ y < NN, c₀.nmem (NB + y) = S.nxt y)
    (hNB : NB + NN ≤ MB) (hW : MB + NN ≤ W)
    (h241 : c₀.nreg 241 = MB) (h244 : c₀.nreg 244 = 1) (h249 : c₀.nreg 249 = NB)
    (c : Config) (hI : RingInv W MB NN d i c₀ c) (ht : c.nreg 245 < c.nreg 244) :
    ∃ c' k, Exec P W ringBody c c' k ∧ RingInv W MB NN d i c₀ c' ∧ k ≤ 7 ∧
      d.length - c'.nreg 247 < d.length - c.nreg 247 := by
  obtain ⟨hw, hm1, hml, h246, h245, hmark, hfn, hfr, hnm, hrm, hout⟩ := hI
  have hl : 0 < d.length := by omega
  have e241 : c.nreg 241 = MB := by
    grind
  have e244 : c.nreg 244 = 1 := by
    grind
  have e249 : c.nreg 249 = NB := by
    grind
  set m := c.nreg 247 with hmdef
  set x := d.getD ((i + m) % d.length) 0 with hx
  have hxN := hdlt x (getD_mem_of_lt (Nat.mod_lt _ hl))
  -- the test: `x` is unmarked, so `m < len`
  have hmlt : m < d.length := by
    by_contra hge
    have : c.nmem (MB + x) = 1 := by
      rw [hmark x hxN, ite_eq_left ⟨0, by omega, by rw [hx, show m = d.length by omega, Nat.add_zero, Nat.add_mod_right]⟩]
    grind
  have hnx : c.nmem (NB + x) = S.nxt x := by grind
  have hx' : S.nxt x = d.getD ((i + (m + 1)) % d.length) 0 := by
    rw [hx, (hcyc.2 _ (Nat.mod_lt _ hl)).1, Nat.mod_add_mod, Nat.add_assoc]
  exec_block
  · omega
  · grind
  · grind
  · config_simp
    rwd [e249, e241, h246, Machine.upd_other, hnx, hx']
    have := hdlt _ (getD_mem_of_lt (Nat.mod_lt (i + (m + 1)) hl))
    omega
  refine ⟨⟨‹_›, ?_, ?_, ?_, ?_, fun y hy => ?_, by grind, hfr, by grind,
    hrm, hout⟩, by omega, ?_⟩
  · grind
  · grind
  · config_simp
    rwd [e249, e241, h246, e244, Machine.upd_other, hnx, hx']
  · grind
  · config_simp
    rw [e241, h246, e244]
    by_cases hyx : y = x
    · rw [hyx, Machine.upd_same, auto ite_eq_left]
    · rwd [Machine.upd_other, hmark y hy]
      by_cases hex : ∃ s < m, y = d.getD ((i + s) % d.length) 0
      · rw [auto ite_eq_left, auto ite_eq_left]
      grind
  all_goals grind

/-- The positions `(i + s) % len`, `s < len`, enumerate the cycle. -/
theorem exists_pos_iff (hi : i < d.length) (y : ℕ) :
    (∃ s < d.length, y = d.getD ((i + s) % d.length) 0) ↔ y ∈ d := by
  constructor
  · rintro ⟨s, -, rfl⟩; exact getD_mem_of_lt (auto Nat.mod_lt)
  · intro hy
    obtain ⟨j, hj, rfl⟩ := exists_getD_of_mem hy
    refine ⟨(j + d.length - i) % d.length, auto Nat.mod_lt, ?_⟩
    rw [Nat.add_mod_mod, show i + (j + d.length - i) = j + d.length by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hj]

/-- The standing hypotheses of the output pass. -/
structure OutCtx (P Q : Polygon) (W : ℕ) (S : LState) (cs : List (List ℕ))
    (NN MB NB VB WB : ℕ) : Prop where
  simple : Q.Simple
  shear : ∃ ε, Q = Core.shear ε P ∧ Core.YlexAgree P Q
  enum : ∃ D, Split.EnumDiags Q D ∧
    List.Perm (cs.map (List.map S.vtx)) (Split.splitAll (List.range Q.n) D)
  repr : Repr S cs
  cnt : S.cnt = NN
  lay1 : VB + NN ≤ MB
  lay2 : NB + NN ≤ MB
  lay3 : MB + NN ≤ WB
  lay4 : WB + 4 * NN ≤ W

/-- The node bands in memory. -/
def Bands (mem : ℕ → ℕ) (S : LState) (NN NB VB : ℕ) : Prop :=
  ∀ y < NN, mem (VB + y) = S.vtx y ∧ mem (NB + y) = S.nxt y

section
variable (hX : OutCtx P Q W S cs NN MB NB VB WB)
include hX

set_option maxHeartbeats 1000000 in
/-- **Spec of one piece**: mark the cycle `d` of `z = d[i]` (unmarked), and triangulate it. -/
theorem pieceOut_exec
    (hd : d ∈ cs)
    (hi : i < d.length) (c : Config) (hc : WordsBounded W c) (hB : Bands c.nmem S NN NB VB)
    (h241 : c.nreg 241 = MB) (h242 : c.nreg 242 = d.getD i 0)
    (h244 : c.nreg 244 = 1) (h249 : c.nreg 249 = NB)
    (h250 : c.nreg 250 = VB) (h251 : c.nreg 251 = WB) (hd0 : ∀ y ∈ d, c.nmem (MB + y) = 0) :
    runs P W pieceOut c (121 * d.length + 44) c',
      (∀ y < NN, c'.nmem (MB + y) = if y ∈ d then 1 else c.nmem (MB + y)) ∧
      (∃ T, WeakTriangulates (Q.subPoly ((walk S (d.getD i 0) d.length).map S.vtx)) T ∧
        c'.output = c.output ++ T.map (relabelList ((walk S (d.getD i 0) d.length).map S.vtx))) ∧
      (agreesOn r c' c, (r < 60 ∨ (94 < r ∧ r < 245) ∨ 248 < r)) ∧
      (∀ t, (t < MB ∨ MB + NN ≤ t) → (t < WB ∨ WB + 4 * NN ≤ t) → c'.nmem t = c.nmem t) := by
  classical
  obtain ⟨hQ, ⟨ε, hQe, hag⟩, ⟨D, hD, hp⟩, hR, hcnt, hl1, hl2, hl3⟩ := hX
  have hcyc := hR.cyc d hd
  have hnd := hR.nodup_cyc hd
  have hl : 0 < d.length := by omega
  have hdlt : ∀ y ∈ d, y < NN := fun y hy => hcnt ▸ hR.lt_cnt hd hy
  have hlen : d.length ≤ NN := by
    have := (List.subperm_of_subset hnd fun y hy => List.mem_range.2 (hdlt y hy)).length_le
    grind
  set z := d.getD i 0 with hz
  have hzd : z ∈ d := getD_mem_of_lt hi
  have hzN := hdlt z hzd
  have hx1 : S.nxt z = d.getD ((i + 1) % d.length) 0 := by
    rw [hz, (hcyc.2 i hi).1]
  refine spec_seq ?_
  exec_block
  · omega
  · omega
  · grind
  · config_simp
    rwd [h249, h242, h241, Machine.upd_other, (hB z hzN).2, hx1]
    have := hdlt _ (getD_mem_of_lt (Nat.mod_lt (i + 1) hl))
    omega
  refine_spec_name
  have hI₁ : RingInv W MB NN d i c c₁ := by
    refine ⟨hw₁, ?_, ?_, ?_, ?_, fun y hy => ?_, fun r h1 h2 h3 h4 => ?_, ?_, fun t ht => ?_, ?_,
      ?_⟩
    · rw [hc₁]; simp
    · rw [hc₁]; grind
    · rw [hc₁]; config_simp
      rwd [h249, h242, h241, Machine.upd_other, (hB z hzN).2, hx1]
    · rw [hc₁]; grind
    · rw [hc₁]; config_simp
      rw [h241, h242, h244]
      by_cases hyz : y = z
      · rw [hyz, Machine.upd_same, ite_eq_left ⟨0, by omega, by rw [Nat.add_zero, Nat.mod_eq_of_lt hi]⟩]
      · rwd [Machine.upd_other, ite_eq_right]
        rintro ⟨s, hs, hys⟩
        have : s = 0 := by omega
        subst this
        rw [Nat.add_zero, Nat.mod_eq_of_lt hi] at hys
        omega
    · rw [hc₁]; grind
    · grind
    · rw [hc₁]; grind
    all_goals grind
  obtain ⟨c₂, k₂, ex₂, ⟨hw₂, hm1, hml, h246, h245, hmark, hfn₂, hfr₂, hnm₂, hrm₂⟩, hexit₂⟩ := Exec.whileLtN_bounded (P := P) (RingInv W MB NN d i c) (fun d' => d.length - d'.nreg 247)
      7 (fun _ h => h.1) (ringBody_inv hcyc hdlt hlen (fun y hy => (hB y hy).2) hl2
        (by omega) h241 h244 h249) hI₁
  refine_spec_seq_5
  have hmeq : c₂.nreg 247 = d.length := by
    by_contra hne
    set x := d.getD ((i + c₂.nreg 247) % d.length) 0 with hx
    have hxd : x ∈ d := getD_mem_of_lt (Nat.mod_lt _ hl)
    have hmx : c₂.nmem (MB + x) = 0 := by
      rw [hmark x (hdlt x hxd), ite_eq_right, hd0 x hxd]
      rintro ⟨s, hs, hxs⟩
      have := getD_cyc_inj hnd (by omega) (by omega) hxs
      omega
    grind
  have hmark₂ : ∀ y < NN, c₂.nmem (MB + y) = if y ∈ d then 1 else c.nmem (MB + y) := by
    intro y hy
    rw [hmark y hy, hmeq]
    grind [exists_pos_iff]
  refine spec_seq ?_
  exec_block
  refine spec_name fun c₃ hc₃ => ?_
  set l := (walk S z d.length).map S.vtx with hldef
  have hll : l.length = d.length := by rw [hldef, List.length_map, walk_eq_rotate hcyc hi,
    List.length_rotate]
  have e80 : c₃.nreg 80 = NB := by
    rw [hc₃]; grind
  have e81 : c₃.nreg 81 = VB := by
    rw [hc₃]; grind
  have e82 : c₃.nreg 82 = z := by rw [hc₃]; grind
  have e83 : c₃.nreg 83 = d.length := by rw [hc₃]; grind
  have e84 : c₃.nreg 84 = WB := by
    rw [hc₃]; grind
  have hband₃ : ∀ y < NN, c₃.nmem (VB + y) = S.vtx y ∧ c₃.nmem (NB + y) = S.nxt y := by
    intro y hy
    rwd [show c₃.nmem = c₂.nmem by grind, hnm₂, hnm₂]
    exact hB y hy
  have hseq : ∀ s, nodeSeq c₃.nmem NB z s = d.getD ((i + s) % d.length) 0 :=
    nodeSeq_eq_iterate hcyc (by grind) hi
  have hseqN : ∀ s, nodeSeq c₃.nmem NB z s < NN := fun s => by
    rw [hseq]; exact hdlt _ (getD_mem_of_lt (Nat.mod_lt _ hl))
  have hpiece : IsPiece Q l := auto isPiece_walk
  obtain ⟨c₄, k₄, ex₄, hk₄, ⟨T, hT, hout₄⟩, hfn₄, -, hnm₄, -⟩ :=
    auto pieceTri_exec (W := W) (auto mountain_transfer (ε := ε) _
      (fun x hx => (show Q.n = P.n by grind [Core.shear, Polygon.n]) ▸ hpiece.lt x hx) (by rw [← hQe]; exact Chazelle.Mountain.piece_isMountain hQ hpiece)) c₃ _ (by
      refine ⟨by omega, ?_, fun s hs => ?_, by grind, by grind, by grind,
        by grind, ?_⟩ <;> (try simp only [e80, e81, e82, e84])
      · rw [hll, hseq, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
      all_goals grind [walk_map_getD])
  refine ⟨c₄, k₄, ex₄, ?_, fun y hy => ?_, ⟨T, ?_, ?_⟩, fun r hr => ?_, fun t ht1 ht2 => ?_⟩
  · have e : c₁.nreg 247 = 1 := by rw [hc₁]; config_simp
    omega
  · grind
  · rw [hQe, subPoly_shear]; exact weakTriangulates_shear ε hT
  · grind
  · rwd [hfn₄, hc₃]; simp only [Machine.upd_apply, show r ≠ 80 by omega, show r ≠ 81 by omega,
      show r ≠ 82 by omega, show r ≠ 83 by omega, show r ≠ 84 by omega, ite_false]
    rwd [hfn₂]
  grind

open Classical in
/-- The invariant of the output loop, relative to its entry configuration `c₀`: the cycles
`done` containing a node `< z` have been marked and triangulated, in the order of `acc`. -/
def OutInv (Q : Polygon) (W : ℕ) (S : LState) (cs : List (List ℕ)) (NN MB NB VB WB : ℕ)
    (c₀ c : Config) : Prop :=
  WordsBounded W c ∧ c.nreg 242 ≤ NN ∧ c.nreg 240 = NN ∧ c.nreg 241 = MB ∧ c.nreg 243 = 0 ∧
    c.nreg 244 = 1 ∧ c.nreg 249 = NB ∧ c.nreg 250 = VB ∧ c.nreg 251 = WB ∧
    Bands c.nmem S NN NB VB ∧
    ∃ done, done.Nodup ∧ (∀ d ∈ done, d ∈ cs) ∧
      (∀ d ∈ cs, d ∈ done ↔ ∃ y ∈ d, y < c.nreg 242) ∧
      (∀ y < NN, c.nmem (MB + y) = if ∃ d ∈ done, y ∈ d then 1 else 0) ∧
      ∃ acc : List (List ℕ × List Polygon.Triangle),
        List.Forall₂ (fun d p => ∃ r, p.1 = (d.map S.vtx).rotate r) done acc ∧
        (∀ p ∈ acc, WeakTriangulates (Q.subPoly p.1) p.2) ∧
        c.output = c₀.output ++ acc.flatMap fun p => p.2.map (relabelList p.1)

/-- The potential of the output loop. -/
def outPot (NN MB : ℕ) (c : Config) : ℕ :=
  70 * (NN - c.nreg 242) + 130 * (List.range NN).countP fun y => decide (c.nmem (MB + y) = 0)

set_option maxHeartbeats 1000000 in
theorem outBody_inv
    (c : Config)
    (hI : OutInv Q W S cs NN MB NB VB WB c₀ c) (ht : c.nreg 242 < c.nreg 240) :
    ∃ c' k, Exec P W outBody c c' k ∧ OutInv Q W S cs NN MB NB VB WB c₀ c' ∧
      outPot NN MB c' + k + 2 ≤ outPot NN MB c := by
  classical
  obtain ⟨hw, hz, h240, h241, h243, h244, h249, h250, h251, hB, done, hdn, hdcs, hdiff, hmark, acc,
    hF, hT⟩ := hI
  have hR := hX.repr
  have hcnt := hX.cnt
  rw [h240] at ht
  set z := c.nreg 242 with hzdef
  have hl3 := hX.lay3
  have hl4 := hX.lay4
  refine spec_seq ?_
  exec_block
  · omega
  refine_spec_name
  have r1 : keeps c₁ c [245, 248] := by
    intro r a b; rw [hc₁]; grind
  have e245 : c₁.nreg 245 = c.nmem (MB + z) := by rw [hc₁]; grind
  have hmem₁ : c₁.nmem = c.nmem := by grind
  by_cases hmz : ∃ d ∈ done, z ∈ d
  · -- already marked: skip
    have hm1 : c.nmem (MB + z) = 1 := by grind
    have e244 := auto r1 244
    refine spec_seq (spec_ifLtN_false (by omega) (spec_skip hw₁ ?_))
    exec_block
    all_goals grind [outPot, Repr.disj, OutInv]
  · -- a new cycle
    obtain ⟨d, hd, hzd⟩ := auto hR.exists_cyc (y := z)
    obtain ⟨i, hi, hdi⟩ := exists_getD_of_mem hzd
    have hd0 : ∀ y ∈ d, c.nmem (MB + y) = 0 := by
      grind [Repr.lt_cnt, Repr.disj]
    have e244 := auto r1 244
    refine spec_seq (spec_ifLtN_true (by rw [e245, show c.nmem (MB + z) = 0 by grind]; omega) ?_)
    refine spec_use (auto pieceOut_exec hX hd hi c₁ hw₁ _
      _
      _
      (by rwd [r1, h244])) ?_
    rintro c₂ k₂ hk₂ hw₂ ⟨hmark₂, ⟨T, hT₂⟩, hfn₂, hnm₂⟩
    have R2 : agreesOn r c₂ c, (r < 60 ∨ (94 < r ∧ r < 245) ∨ 248 < r) := by
      grind
    exec_block
    · grind
    have hcntm := auto countP_mark
      (g := fun y => c₂.nmem (MB + y)) (hR.nodup_cyc hd)
      (fun y hy => hcnt ▸ hR.lt_cnt hd hy) hd0
      fun y hy => by grind [Repr.lt_cnt]
    refine ⟨⟨‹_›, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, done ++ [d], ?_, ?_, fun d' hd' => ?_,
      fun y hy => ?_, acc ++ [((walk S (d.getD i 0) d.length).map S.vtx, T)], ?_, ?_, ?_⟩, ?_⟩
    · grind
    · grind
    · grind
    · grind
    · grind
    · grind
    · grind
    · grind
    · config_simp
      intro y hy
      rw [hnm₂ _ (Or.inl (by have := hX.lay1; omega)) (Or.inl (by have := hX.lay1; omega)),
        hnm₂ _ (Or.inl (by have := hX.lay2; omega)) (Or.inl (by have := hX.lay2; omega)), hmem₁]
      exact hB y hy
    · grind
    · grind
    · config_simp
      rwd [R2, R2, h244, List.mem_append, List.mem_singleton,
        hdiff d' hd']
      grind [Repr.disj]
    · rw [hmark₂ y hy, hmem₁, hmark y hy]
      by_cases hyd : y ∈ d
      · rw [ite_eq_left hyd, auto ite_eq_left]
      · rw [ite_eq_right hyd]
        congr 1
        grind
    · refine List.rel_append hF (List.Forall₂.cons ⟨i, ?_⟩ List.Forall₂.nil)
      rw [walk_eq_rotate (hR.cyc d hd) hi, List.map_rotate]
    all_goals grind [outPot]

/-- **Spec of the output pass**: from a configuration holding the final structure (`Bands`) with
the output-pass registers set, `outStmt` appends a triangulation `X` of `Q` to the output, at cost
`≤ 205 NN + 10`. -/
theorem outStmt_exec
    (c : Config) (hc : WordsBounded W c)
    (hB : Bands c.nmem S NN NB VB) (h240 : c.nreg 240 = NN) (h241 : c.nreg 241 = MB)
    (h249 : c.nreg 249 = NB) (h250 : c.nreg 250 = VB) (h251 : c.nreg 251 = WB) (hW1 : 1 ≤ W) :
    runs P W outStmt c (205 * NN + 10) c', ∃ X, Q.Triangulates X ∧ c'.output = c.output ++ X := by
  classical
  have hR := hX.repr
  have hcnt := hX.cnt
  have hl1 := hX.lay1
  have hl2 := hX.lay2
  have hl3 := hX.lay3
  have hl4 := hX.lay4
  refine spec_seq ?_
  exec_block
  · omega
  · omega
  · omega
  refine spec_name fun c₁ hc₁ => ?_
  have r1 : keeps c₁ c [242, 243, 244] := by
    intro r a b d; rw [hc₁]; grind
  have c243 : c₁.nreg 243 = 0 := by rw [hc₁]; config_simp
  have c244 : c₁.nreg 244 = 1 := by rw [hc₁]; config_simp
  obtain ⟨c₂, k₂, ex₂, ⟨hw₂, hz₂, hzero, hfn₂, hfr₂, hnm₂, hrm₂⟩, hexit₂⟩ :=
    Exec.whileLtN_bounded (ClearInv W MB NN c₁) (fun d => NN - d.nreg 242) 3
      (fun _ h => h.1) (clearBody_inv (by grind) (by grind) c243 c244
        (by omega)) ⟨by grind, by rw [hc₁]; grind,
      fun y hy => by rw [hc₁] at hy; grind, by omega, rfl,
      by omega, rfl, rfl⟩
  refine_spec_seq_5
  have e242₂ : c₂.nreg 242 = NN := by
    grind
  refine spec_seq ?_
  exec_block
  · omega
  refine spec_name fun c₃ hc₃ => ?_
  have hw₃ : WordsBounded W c₃ := by grind
  have r3 : keeps c₃ c₁ [242, 248] := by
    intro r a b; rw [hc₃]; grind
  have hI₀ : OutInv Q W S cs NN MB NB VB WB c₃ c₃ := by
    refine ⟨hw₃, by rw [hc₃]; grind, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, [],
      List.nodup_nil, by grind, fun d hd => ?_, fun y hy => ?_, [],
      List.Forall₂.nil, by grind, by simp⟩
    · grind
    · grind
    · grind
    · grind
    · grind
    · grind
    · grind
    · intro y hy
      rwd [show c₃.nmem = c₂.nmem by grind, hnm₂, hnm₂, show c₁.nmem = c.nmem by grind]; exact hB y hy
    · have e : c₃.nreg 242 = 0 := by rw [hc₃]; config_simp
      grind
    · have e : c₃.nmem = c₂.nmem := by grind
      grind
  obtain ⟨c₄, k₄, ex₄, ⟨hw₄, hz₄, h240₄, -, -, -, -, -, -, -, done, hdn, hdcs, hdiff, -, acc, hF,
    hT, hout₄⟩, hexit₄⟩ := Exec.whileLtN_potential
      (OutInv Q W S cs NN MB NB VB WB c₃) (outPot NN MB) (fun _ h => h.1)
      (outBody_inv hX) hI₀
  refine ⟨c₄, k₄, ex₄, ?_, ?_⟩
  · have hpot : outPot NN MB c₃ ≤ 200 * NN := by
      unfold outPot
      have := List.countP_le_length (p := fun y => decide (c₃.nmem (MB + y) = 0))
        (l := List.range NN)
      rw [List.length_range] at this
      omega
    omega
  · -- all cycles are done
    have hall : ∀ d ∈ cs, d ∈ done := by
      intro d hd
      rw [hdiff d hd, show c₄.nreg 242 = NN by omega]
      obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil d (hR.cyc d hd).1
      exact ⟨y, hy, hcnt ▸ hR.lt_cnt hd hy⟩
    have hperm : done.Perm cs := by
      grind [Repr.nodup_cs]
    obtain ⟨D, hD, hp⟩ := hX.enum
    refine ⟨_, auto triangulates_of_pairs hX.simple hD _ (show List.Forall₂ (fun m' p => ∃ r, p.1 = m'.rotate r) (done.map (List.map S.vtx))
        acc by
        rw [List.forall₂_map_left_iff]
        omega), ?_⟩
    grind
