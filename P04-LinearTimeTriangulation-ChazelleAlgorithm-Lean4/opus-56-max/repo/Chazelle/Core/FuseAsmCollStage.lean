module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.FuseAsmSweep

/-!
# WP-F fusion assembly, part 24: collecting the answers of both sweeps

`collectS` runs `clqLoop` on the query and result lists of side `0` (bases in `70150`, `70153`,
count in `70152`) and then of side `1` (`70151`, `70155`, `70154`): the list
`collectQ L₀ R₀ ++ collectQ L₁ R₁` at the allocator (base saved in `70156`, length in `70110`)
(`collectS_exec`).
-/

namespace Chazelle.Core.FuseAsm

open Machine Machine.Stmt Programs

@[expose] public section

variable {m m' : ℕ → ℕ} {B E W : ℕ} {L L₀ L₁ : List (ℕ × ℕ × ℕ)} {R R₀ R₁ : List (ℕ × ℕ × ℕ × ℕ)}

theorem chordList_agree
    (h : ChordListAt m B L) (hE : B + 3 * L.length ≤ E) (he : sameBelow E m' m) :
    ChordListAt m' B L := fun i hi => by
  obtain ⟨h0⟩ := h i hi
  grind

theorem resultList_agree
    (h : ResultListAt m B R) (hE : B + 4 * R.length ≤ E) (he : sameBelow E m' m) :
    ResultListAt m' B R := fun i hi => by
  obtain ⟨h0⟩ := h i hi
  grind

/-- The arguments of the first collection loop. -/
def clSet : Stmt := block [.constN 70110 0, .constN 70116 3, .constN 70117 4, .constN 70118 2,
  .copyN 70156 ALLOC, .copyN 70111 70152, .constN 70112 0, .copyN 70113 70153,
  .copyN 70115 70150]

/-- The arguments of the second collection loop. -/
def clSet2 : Stmt := block [.copyN 70111 70154, .constN 70112 0, .copyN 70113 70155,
  .copyN 70115 70151]

/-- **The collection.** -/
def collectS : Stmt := clSet ;; clqLoop ;; clSet2 ;; clqLoop

set_option maxHeartbeats 16000000 in
theorem collectS_exec {P : Polygon} (c : Config) (hw : WordsBounded W c)
    (h05 : c.nreg 70105 = 1) (h08 : c.nreg 70108 = 0)
    (hL₀ : ChordListAt c.nmem (c.nreg 70150) L₀) (hn₀ : c.nreg 70152 = L₀.length)
    (hR₀ : ResultListAt c.nmem (c.nreg 70153) R₀) (hl₀ : R₀.length = L₀.length)
    (hb₀ : c.nreg 70150 + 3 * L₀.length ≤ c.nreg ALLOC)
    (hb₀' : c.nreg 70153 + 4 * R₀.length ≤ c.nreg ALLOC)
    (hL₁ : ChordListAt c.nmem (c.nreg 70151) L₁) (hn₁ : c.nreg 70154 = L₁.length)
    (hR₁ : ResultListAt c.nmem (c.nreg 70155) R₁) (hl₁ : R₁.length = L₁.length)
    (hb₁ : c.nreg 70151 + 3 * L₁.length ≤ c.nreg ALLOC)
    (hb₁' : c.nreg 70155 + 4 * R₁.length ≤ c.nreg ALLOC)
    (hroom : c.nreg ALLOC + 30 * (L₀.length + L₁.length) + 40 ≤ W) :
    ∃ c' k, Exec P W collectS c c' k ∧ k ≤ 24 * (L₀.length + L₁.length) + 20 ∧
      c'.nreg 70156 = c.nreg ALLOC ∧
      c'.nreg 70110 = (collectQ L₀ R₀ ++ collectQ L₁ R₁).length ∧
      c'.nreg ALLOC = c.nreg ALLOC + 3 * (collectQ L₀ R₀ ++ collectQ L₁ R₁).length ∧
      ChordListAt c'.nmem (c.nreg ALLOC) (collectQ L₀ R₀ ++ collectQ L₁ R₁) ∧
      Frame FB c c' k ∧
      (agreesOn r c' c, (r < 70110 ∨ 70119 < r) → r ≠ 70156 → r ≠ ALLOC) := by
  obtain_A
  have hA' : c.nreg 9999 = A := hA
  obtain ⟨c₁, k₁, e₁, hk₁, q⟩ : runsEq P W clSet c 9 c₁,
    (c₁.nreg 70110 = 0 ∧ c₁.nreg 70116 = 3 ∧ c₁.nreg 70117 = 4 ∧ c₁.nreg 70118 = 2 ∧
        c₁.nreg 70156 = A ∧ c₁.nreg 70111 = L₀.length ∧ c₁.nreg 70112 = 0 ∧
        c₁.nreg 70113 = c.nreg 70153 ∧ c₁.nreg 70115 = c.nreg 70150 ∧
        (agreesOn r c₁ c, (r < 70110 ∨ 70119 < r) → r ≠ 70156) ∧
        c₁.nmem = c.nmem ∧ sameRest c₁ c) := by
    exec_block
    all_goals try omega
    refine ⟨rfl, ?_⟩
    simp only [Machine.upd_same, Machine.upd_other, hA', hn₀, ALLOC]
    and_intros
    all_goals first | trivial | rfl |
      (intro r h1 h2; simp (disch := omega) only [Machine.upd_other])
  obtain ⟨t10, t16, t17, t18, t56, t11, t12, t13, t15, tr, tm, trr, trm, tou⟩ := q
  have a₁ : c₁.nreg ALLOC = A := by grind
  have I0 : CLQI W L₀ R₀ (c.nreg 70150) (c.nreg 70153) A [] c₁ c₁ :=
    ⟨e₁.wb_right, by omega, by omega, by omega,
      by grind [collectQ], by grind [collectQ],
      by omega, by omega, by grind [ChordListAt, collectQ],
      rfl, rfl, rfl⟩
  obtain ⟨c₂, k₂, e₂, hk₂, hk₂', I₂, h₂⟩ := auto clqLoop_exec (P := P) _ _ t16 t17 t18 _ hl₀.symm
    _ _ _ _
    _ _
    R₀.length c₁ I0
  have i2a := I₂.alloc
  have i2c := I₂.cnt
  have i2l := I₂.list
  rw [show L₀.take (c₂.nreg 70112) = L₀ by grind, show R₀.take (c₂.nreg 70112) = R₀ by grind] at i2a i2c i2l
  have w₂ := I₂.wb
  set C₀ := collectQ L₀ R₀ with hC₀
  have hC₀l : C₀.length ≤ L₀.length := collectQ_length_le _ _
  have g₂ := I₂.regs
  -- the second loop
  obtain ⟨c₃, k₃, e₃, hk₃, q⟩ : runsEq P W clSet2 c₂ 4 c₃,
    (c₃.nreg 70111 = L₁.length ∧ c₃.nreg 70112 = 0 ∧
        c₃.nreg 70113 = c.nreg 70155 ∧ c₃.nreg 70115 = c.nreg 70151 ∧
        keeps c₃ c₂ [70111, 70112, 70113, 70115] ∧
        c₃.nmem = c₂.nmem ∧ sameRest c₃ c₂) := by
    exec_block
    all_goals grind
  obtain ⟨u11, u12, u13, u15, ur, um, urr, urm, uou⟩ := q
  have mA : sameBelow A c₃.nmem c.nmem := fun a ha => by
    rwd [um, I₂.low, tm]
  have a₂ : c₂.nreg ALLOC = A + 3 * C₀.length := by grind
  have a₃ : c₃.nreg ALLOC = A + 3 * C₀.length := by
    grind
  have n₃ : c₃.nreg 70110 = C₀.length := by
    grind
  have J0 : CLQI W L₁ R₁ (c.nreg 70151) (c.nreg 70155) A C₀ c₃ c₃ :=
    ⟨e₃.wb_right, by omega, by omega, by omega,
      by grind [collectQ], by grind [collectQ],
      by omega, by omega,
      by grind [collectQ], rfl, rfl, rfl⟩
  obtain ⟨c₄, k₄, e₄, hk₄, hk₄', I₄, h₄⟩ := auto clqLoop_exec (P := P) _ _ _ _
    _ _ hl₁.symm
    (resultList_agree hR₁ (by omega) mA) (chordList_agree hL₁ (by omega) mA) _
    _ _ _ R₁.length c₃ J0
  have i4a := I₄.alloc
  have i4c := I₄.cnt
  have i4l := I₄.list
  rw [show L₁.take (c₄.nreg 70112) = L₁ by grind, show R₁.take (c₄.nreg 70112) = R₁ by grind] at i4a i4c i4l
  set C₁ := collectQ L₁ R₁ with hC₁
  have hC₁l : C₁.length ≤ L₁.length := collectQ_length_le _ _
  have g₄ := I₄.regs
  have regs : agreesOn r c₄ c, (r < 70110 ∨ 70119 < r) → r ≠ 70156 → r ≠ ALLOC :=
    by grind
  have hlen : (C₀ ++ C₁).length ≤ L₀.length + L₁.length := by
    grind
  refine ⟨c₄, _, e₁ ;; e₂ ;; e₃ ;; e₄, by omega, ?_, i4c, by omega, by grind,
    ⟨fun r hr ha => ?_, fun r _ => by rw [I₄.rr, urr, I₂.rr, trr], fun a ha => ?_,
      fun a _ => by rw [I₄.rm, urm, I₂.rm, trm], by rw [I₄.out, uou, I₂.out, tou],
      by grind⟩, regs⟩
  · grind
  · grind
  · rwd [I₄.low, um, I₂.low,
      tm]
