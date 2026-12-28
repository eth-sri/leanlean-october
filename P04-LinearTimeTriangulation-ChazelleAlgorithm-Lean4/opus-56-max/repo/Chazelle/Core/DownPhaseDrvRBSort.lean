module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseDrvRBkt
public import Chazelle.Core.NFBuildEvCmp

/-!
# Down-phase driver (RAM side): sorting a segment of event codes in place

`sortBack` sorts the `len` event codes at `X` (registers `210055`, `210054` of `bDownDrv`) by the
event comparator `evCmp` of `BuildNF` (the order `codeLe` of the chord list whose records are at
`T`, register `42000`): `SortR.sortStmt evCmp` writes a sorted copy above the allocator, which is
copied back to `X` (`sortBack_exec`).
-/

namespace Chazelle.Core.DrvR

open Machine Machine.Stmt Programs SortL BuildRam

@[expose] public section

variable {i X src len D T : ℕ}

/-- Copy the sorted codes back. -/
def copyBack : Stmt :=
  .whileLtN 210056 210054
    (block [.addN 210058 30005 210056, .loadN 210059 210058, .addN 210058 210055 210056,
      .storeN 210058 210059, .addN 210056 210056 210034])

/-- **Sort the segment at `X = r210055` of length `r210054` in place.** -/
def sortBack : Stmt :=
  block [.copyN 30003 210055, .copyN 30004 210054] ;;
    SortR.sortStmt evCmp ;; .instr (.constN 210056 0) ;; copyBack

/-- The registers of band `bDownDrv` the copy-back loop writes. -/
def Bcb (r : ℕ) : Bool := decide (210056 ≤ r ∧ r ≤ 210059)

attribute [grind =] Bcb

theorem wrM_cb : wrM Bcb
    (block [.addN 210058 30005 210056, .loadN 210059 210058, .addN 210058 210055 210056,
      .storeN 210058 210059, .addN 210056 210056 210034]) = true := by decide

section exec

variable {P : Polygon} {W : ℕ}

theorem cbBody_exec (d : Config) (hw : WordsBounded W d)
    (h56 : d.nreg 210056 = i) (h55 : d.nreg 210055 = X) (h05 : d.nreg 30005 = src)
    (h34 : d.nreg 210034 = 1) (hW1 : src + i ≤ W) (hW2 : X + i ≤ W) (hW3 : i + 1 ≤ W) :
    runsEq P W (block [.addN 210058 30005 210056, .loadN 210059 210058,
      .addN 210058 210055 210056, .storeN 210058 210059, .addN 210056 210056 210034]) d 5 d',
      d'.nreg 210056 = i + 1 ∧ d'.nmem = upd d.nmem (X + i) (d.nmem (src + i)) ∧
      FrameM Bcb d d' := by
  obtain ⟨d', k, ex, hk, h1, h2⟩ : runsEq P W (block [.addN 210058 30005 210056,
      .loadN 210059 210058, .addN 210058 210055 210056, .storeN 210058 210059,
      .addN 210056 210056 210034]) d 5 d',
    d'.nreg 210056 = i + 1 ∧
      d'.nmem = upd d.nmem (X + i) (d.nmem (src + i)) := by
    exec_block
    all_goals grind
  exact ⟨d', k, ex, hk, h1, h2, exec_frameM ex wrM_cb⟩

/-- **The copy-back loop.** -/
theorem copyBack_exec {d : Config} (hw : WordsBounded W d)
    (h56 : d.nreg 210056 = 0) (h54 : d.nreg 210054 = len) (h55 : d.nreg 210055 = X)
    (h05 : d.nreg 30005 = src) (h34 : d.nreg 210034 = 1) (hsep : X + len ≤ src)
    (hW : src + len + 1 ≤ W) :
    runs P W copyBack d (7 * len + 2) d', WordsBounded W d' ∧
      seg d'.nmem X len = seg d.nmem src len ∧
      (∀ a, (a < X ∨ X + len ≤ a) → d'.nmem a = d.nmem a) ∧ FrameM Bcb d d' := by
  let Inv : ℕ → Config → Prop := fun i e => WordsBounded W e ∧ e.nreg 210056 = i ∧
    e.nreg 210054 = len ∧ e.nreg 210055 = X ∧ e.nreg 30005 = src ∧ e.nreg 210034 = 1 ∧
    FrameM Bcb d e ∧
    ∀ a, e.nmem a = if X ≤ a ∧ a < X + i then d.nmem (src + (a - X)) else d.nmem a
  obtain ⟨d', k, ex, ⟨w', _, _, _, _, _, hf', hm'⟩, hk⟩ := auto forLoop (W := W)
    (ir := 210056) (nr := 210054) Inv 5 len
    _
    (fun i e hi ⟨hw, h1, h2, h3, h4, h5, hf, hm⟩ => by
      obtain ⟨e', k, ex, hk, h1', hm', hf'⟩ := auto cbBody_exec (P := P) e
      have_g
      grind) ⟨hw, h56, h54, h55, h05, h34, FrameM.refl _ _, fun a => by rwd [ite_eq_right]⟩
    (Nat.zero_le _)
  refine ⟨d', k, ex, by omega, w', ?_, fun a ha => ?_, hf'⟩
  · apply List.map_congr_left; grind
  · rwd [hm', ite_eq_right]

set_option maxHeartbeats 2000000 in
/-- **Sorting a segment of event codes in place.** -/
theorem sortBack_exec (hG : P.GoodEnv) (hWn : hostWords P.n ≤ W) (c : Config)
    (hw : WordsBounded W c) {M : Model} {L : List (ℕ × ℕ × ℕ)}
    (h55 : c.nreg 210055 = X) (h54 : c.nreg 210054 = len) (h34 : c.nreg 210034 = 1)
    (h40 : c.nreg 40000 = D) (h42 : c.nreg 42000 = T) (h42' : c.nreg 42001 = 2 * L.length)
    (hwf : ModelDescWF P (c.nreg ALLOC) c.nmem D) (hM : ModelDescAt c.nmem D P.sheared M)
    (hL : M.ChordTriplesOK P.sheared L) (hR : RecsAt c.nmem T L)
    (hTA : T + 8 * L.length ≤ c.nreg ALLOC) (hX : X + len ≤ c.nreg ALLOC)
    (hcodes : ∀ x ∈ seg c.nmem X len, x < 2 * L.length)
    (hroom : c.nreg ALLOC + SortR.sortCost 11010 len + 1 ≤ W) :
    runs P W sortBack c (SortR.sortCost 11010 len + 7 * len + 5) c', WordsBounded W c' ∧
      (seg c'.nmem X len).Perm (seg c.nmem X len) ∧
      (seg c'.nmem X len).Pairwise (M.codeLe P.sheared L) ∧
      (∀ a, a < c.nreg ALLOC → (a < X ∨ X + len ≤ a) → c'.nmem a = c.nmem a) ∧
      c.nreg ALLOC ≤ c'.nreg ALLOC ∧ c'.nreg ALLOC ≤ c.nreg ALLOC + SortR.sortCost 11010 len ∧
      (agreesOn r c' c, bandOf r ∉ ({bSort, bSign, bBuild} : Finset ℕ) → Bcb r = false → r ≠ ALLOC) ∧
      (∀ r, bandOf r ∉ ({bSort, bSign, bBuild} : Finset ℕ) → Bcb r = false →
        c'.rreg r = c.rreg r) ∧
      sameBelow (c.nreg ALLOC) c'.rmem c.rmem ∧ c'.output = c.output ∧
      c'.nreg 40000 = D ∧ c'.nreg 42000 = T ∧ c'.nreg 42001 = 2 * L.length ∧
      (agreesOn r c' c, 43000 ≤ r → r < 44000) := by
  obtain ⟨c₁, k₁, e₁, hk₁⟩ : runsEq P W (block [.copyN 30003 210055, .copyN 30004 210054]) c 2 c₁,
    c₁.nreg 30003 = X ∧ c₁.nreg 30004 = len ∧
      keeps c₁ c [30003, 30004] ∧ c₁.nmem = c.nmem ∧
      sameRest c₁ c := by
    exec_block
    grind
  have_hA₁
  -- the sort
  obtain ⟨c₂, k₂, e₂, hk₂, J₂, F₂, s₁, s₂, Ls, hLs, hperm, hsort⟩ := auto SortR.sortStmt_exec (evCmp_ok hG hWn (m₀ := c₁.nmem)
      (D := D) (T := T) (by omega) (by grind)
      (by grind) hL (by grind) (by omega) c₁.nreg) _
    (evLeB_trans M P.sheared L _)
    (evLeB_total M P.sheared L _) e₁.wb_right ⟨by grind, by grind,
        by grind, by omega, by omega⟩ (evJ_stable _ _ _ _ _ _)
    (seg c.nmem X len) (by grind [seg]) (by grind [seg]) (by grind [seg])
    (by grind [seg])
  rw [seg_length] at hk₂ s₂ hLs
  obtain ⟨j1⟩ := J₂
  have e₃ := Exec.constN (P := P) e₂.wb_right 210056 0 (Nat.zero_le _)
  set c₃ := { c₂ with nreg := upd c₂.nreg 210056 0 } with hc₃
  have hb2 : agreesOn r c₂ c₁, bandOf r ∉ ({bSort, bSign, bBuild} : Finset ℕ) → r ≠ ALLOC := by grind
  have b21 : ∀ r, 210000 ≤ r → r < 220000 → bandOf r ∉ ({bSort, bSign, bBuild} : Finset ℕ) :=
    by grind
  obtain ⟨c₄, k₄, e₄, hk₄, w₄, hs₄, hm₄⟩ := auto copyBack_exec (P := P) e₃.wb_right
    (X := X) (src := c₂.nreg 30005) (len := len)
  refine ⟨c₄, k₁ + (k₂ + (1 + k₄)), e₁ ;; e₂ ;; e₃ ;; e₄, by omega, w₄, ?_, ?_,
    fun a ha hX' => ?_, ?_, ?_, fun r hr hcb hra => ?_, fun r hr hcb => ?_, fun a ha => ?_, ?_,
    ?_, ?_, ?_, fun r h1 h2 => ?_⟩
  · grind
  · rw [hs₄, show c₃.nmem = c₂.nmem from rfl, hLs]
    refine hsort.imp_of_mem fun {a b} ha hb hab => ?_
    have hb' := hcodes b (hperm.mem_iff.1 hb)
    unfold evLeB at hab; rw [ite_eq_left (hcodes a (hperm.mem_iff.1 ha)), ite_eq_left hb'] at hab
    simpa using hab
  · grind
  · grind
  · grind
  · grind
  · grind
  all_goals grind
