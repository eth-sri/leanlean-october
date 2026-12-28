module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseOracleCuR5
public import Chazelle.Core.DownPhaseOracleShH

/-!
# WP-M (E7-B, RAM part 20): the set-up and the query of the interior cutter

* `frontC = saveS ; initI ; bitI ; clrC`: the inputs of band `bCut` saved in band `17`, the
  constants, the host record `Host.whole n`, the orientation bit, a dummy origin and the four slots
  free (`frontC_exec`: the static environment `SEnv` for `statC`).
* `queryC cu = normI ; branchC cu ; asmC`: the normalized query, one sub-query (`L ≤ n - 1`) or
  two (`L ≥ n`) of the chain cutter `cu` (`sqC`), recorded as slots, and the assembly of the
  answer (`queryC_exec`: the answer is a list of valid pieces of the interior walk forming a path of
  unwrapped keys from the start of the query to its end).
-/

namespace Chazelle.Core.IOrc

open Machine Machine.Stmt Programs
open ShootCut (Pc KPath)

@[expose] public section

/-! ## The programs -/

variable {m : ℕ → ℕ} {n A j : ℕ} {pc : Pc}

/-- A dummy origin and the four slots free. -/
def clrC : Stmt :=
  block [.constN 170020 0, .constN 170021 0, .constN 170200 0, .constN 170205 0,
    .constN 170210 0, .constN 170215 0]

/-- **The set-up of the interior cutter.** -/
def frontC : Stmt := saveS 150000 ;; (initI ;; bitI) ;; clrC

/-- The static data of a query of the interior cutter. -/
noncomputable def statC (c : Config) : Stat :=
  ⟨c.nreg ALLOC, c.nmem, c.nreg 150013, c.nreg 150009, c.nreg 150001, c.nreg 150002,
    c.nreg 150003, c.nreg 150004, c.nreg 150008, .vtx 0⟩

/-- One or two sub-queries of the cutter. -/
def branchC (cu : Stmt) : Stmt :=
  .ifLtN 170032 170010 (setOne ;; sqC cu 0)
    (setTwoA ;; sqC cu 0 ;; setTwoB ;; sqC cu 2)

/-- **The query of the interior cutter.** -/
def queryC (cu : Stmt) : Stmt := normI ;; branchC cu ;; asmC

/-! ## Lemmas -/

theorem flat_len_le {m : ℕ → ℕ} {n Gγ : ℕ} :
    ∀ {sls : List Slot}, (∀ sl ∈ sls, sl.q ≤ Gγ) →
      (sls.flatMap (slotPcs m n)).length ≤ sls.length * Gγ
  | [], _ => by simp
  | sl :: sls, h => by
    have ih := flat_len_le (m := m) (n := n) (sls := sls) fun s hs => h s (by simp [hs])
    rw [List.flatMap_cons, List.length_append, slotPcs_length, List.length_cons]
    grind

theorem slotPcs_fields {sls : List Slot}
    (h : pc ∈ sls.flatMap (slotPcs m n)) : pc.dir = 0 ∧ pc.pw = 0 := by
  grind [trPcR, slotPcs, rdPc]

/-- A piece record read back. -/
theorem rdPc_of_words
    (h : ∀ f, f < 7 → m (A + 1 + 7 * j + f) = pcW pc f) (hd : pc.dir = 0) (hp : pc.pw = 0) :
    rdPc m A j = pc := by
  obtain ⟨⟨a, b⟩, ⟨d, e⟩, k, en, x, dir, pw⟩ := pc
  subst hd hp
  have h0 := auto h 0
  have h1 := auto h 1
  have h2 := auto h 2
  have h3 := auto h 3
  have h4 := auto h 4
  have h5 := auto h 5
  have h6 := auto h 6
  simp only [Nat.add_zero, pcW] at h0 h1 h2 h3 h4 h5 h6
  unfold rdPc
  rw [h0, h1, h2, h3, h4, h5, h6]

theorem slotsOf_nil {c : Config} (h : ∀ j, j < 4 → c.nreg (170200 + 5 * j) = 0) :
    slotsOf c 4 = [] := by
  rw [auto slotsOf_free (k := 0)]; rfl

/-! ## Execution -/

section exec

variable {P : Polygon} {W : ℕ} {O : OracleIface}

/-- **The set-up of the interior cutter.** -/
theorem frontC_exec (c : Config) (hw : WordsBounded W c) (hG : P.GoodEnv)
    (hHW : hostWords P.n ≤ W) (hX : O.gradeCtx.holds P c.nmem (c.nreg 150013) (c.nreg ALLOC))
    (hcap : c.nreg 150009 ≤ O.gradeCtx.cap P c.nmem (c.nreg 150013))
    (hwf : c.nreg 150000 + 6 ≤ c.nreg ALLOC)
    (hbit : c.nmem (c.nreg 150000 + 1) = 1 ↔ P.sheared.LeftInside)
    (hroom : c.nreg ALLOC + 8 ≤ W) :
    ∃ c' k, Exec P W frontC c c' k ∧ k ≤ 50 ∧ SEnv P W O (statC c) c' ∧
      (∀ j, j < 4 → c'.nreg (170200 + 5 * j) = 0) ∧ c'.nreg ALLOC = c.nreg ALLOC + 8 ∧
      Frame ioBands c c' k := by
  have hn3 := Chazelle.Jordan.simple_three_le hG.1
  obtain ⟨c₁, e₁, a10, a13, ar⟩ := auto saveS_exec (P := P) 150000 _ c
  have aA : c₁.nreg ALLOC = c.nreg ALLOC := by grind
  have F₁ : Frame ioBands c c₁ 11 := by grind
  have hlow := ShootCut.grade_low hX
  have a0 : c₁.nreg 170000 = c.nreg 150000 := by grind
  have a13' : c₁.nreg 170013 = c.nreg 150013 := a13
  -- the constants and the host record
  obtain ⟨c₂, k₂, e₂, hk₂, hk₂', b10, b11, b12, b18, b19, b16, b17, b14, b14', b15, bA, b70, bm0,
      bm1, bm2, bm3, bmlo, br, brr, brm, bo⟩ := auto initI_exec (P := P) c₁ e₁.wb_right
  have w₂ := e₂.wb_right
  have F₂ : Frame ioBands c₁ c₂ k₂ := by
    refine ⟨fun r hr ha => br r ?_, by grind, by omega,
      by grind, bo, by grind⟩
    intro hb
    apply_hr
  -- the dummy origin and the free slots
  obtain ⟨c₃, k₃, e₃, hk₃, d20, d21, d200, d205, d210, d215, dr, drr, dm, drm, dout⟩ :
      runsEq P W clrC c₂ 6 c₃, c₃.nreg 170020 = 0 ∧ c₃.nreg 170021 = 0 ∧
      c₃.nreg 170200 = 0 ∧ c₃.nreg 170205 = 0 ∧ c₃.nreg 170210 = 0 ∧ c₃.nreg 170215 = 0 ∧
      keeps c₃ c₂ [170020, 170021, 170200, 170205, 170210, 170215] ∧ c₃.rreg = c₂.rreg ∧ c₃.nmem = c₂.nmem ∧ c₃.rmem = c₂.rmem ∧
      c₃.output = c₂.output := by
    exec_block
    all_goals first | omega | skip
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, fun r h1 h2 h3 h4 h5 h6 => ?_, rfl, rfl, rfl, rfl⟩ <;>
      config_simp
    simp [upd, h1, h2, h3, h4, h5, h6]
  have F₃ := frameIO_of_frameB
    (B := fun r => decide (r = 170020 ∨ r = 170021 ∨ r = 170200 ∨ r = 170205 ∨ r = 170210 ∨
      r = 170215))
    (fun r hr => io_of_band (Or.inl (by simp at hr; omega)))
    ⟨by grind,
      by grind, dm, drm, dout⟩ k₃
  have q : agreesOn r c₃ c₂, r < 170020 ∨ (170021 < r ∧ r < 170200) := fun r hr =>
    auto dr r
  have g : agreesOn r c₃ c₁, r < 170020 ∨ (170021 < r ∧ r < 170200) → ¬ BinitR r :=
    by grind
  have gs : ∀ i, i < 10 → c₃.nreg (170000 + i) = c.nreg (150000 + i) := fun i hi => by
    rw [auto g _ _ (by unfold BinitR; omega)]; grind
  have ex : Exec P W frontC c c₃ (11 + (k₂ + k₃)) := e₁ ;; e₂ ;; e₃
  have cA : c₃.nreg ALLOC = c.nreg ALLOC + 8 := by
    grind
  refine ⟨c₃, _, ex, by omega, ⟨hG, hHW, auto gs 1, auto gs 2,
    auto gs 3, auto gs 4, auto gs 8, auto gs 9,
    by rwa [auto g],
    by grind, by grind,
    by grind, by grind,
    by grind,
    by grind,
    by grind,
    by grind [statC],
    by grind [statC],
    by grind [statC], ⟨d20, d21⟩,
    by grind [statC],
    by grind [statC],
    by grind [statC],
    by grind [statC],
    by grind [statC],
    by grind [statC], hX, hcap⟩,
    fun j hj => ?_, cA, auto ((F₁.trans F₂).trans F₃).mono (by simp)⟩
  interval_cases j
  all_goals omega
