module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepEvStopTasks
public import Chazelle.Core.SweepEvInit2
public import Chazelle.Core.SortRam

/-!
# The sweep (WP-D), stage 2: sorting the raw stop records, part 1 (the comparator)

Task `SortTask` (`SweepEvStopTasks.lean`) sorts the indices `0 … S - 1` of the raw stop records
with `SortR.sortStmt` and the comparator `ssCmp` defined here: the order `ssLe` compares the keys
`(offK e h, dc)` of two records (lexicographically, `KLe`) and puts every index `≥ S` after the
records.  The comparator reads the positions of the records, runs the primitive `offCmp` (with the
allocator temporarily set to the entry allocator `srA0`, so that the primitive's room condition holds
whatever the sort has allocated) and decides with the direction codes.

The comparator writes only the bands `bSign`, `bLocate` (the primitive and its inputs) and
`bOQuery` (`120900 … 120906`): `ssBc`.  Main lemma: `ssCmp_ok` (`SortR.CmpOK`).
-/

namespace Chazelle.Core.SweepEv

open Set Machine Machine.Stmt Programs SweepIo SweepPrim WalkEmbed SweepRam Sweep SweepStop SortR

@[expose] public section

/-! ## The order -/

variable {P : Polygon} {J : Merge.Junction} {m m₀ : ℕ → ℕ} {RB S a b d2 A₀ A₁ W A : ℕ}

/-- The key of the raw record `i`. -/
noncomputable def ssKey (P : Polygon) (J : Merge.Junction) (m : ℕ → ℕ) (RB i : ℕ) : ℝ × ℕ :=
  rKey P J (rawRec m RB i) (rawDc m RB i)

/-- **The order of the sort**: the records by key, then the indices `≥ S`. -/
noncomputable def ssLe (P : Polygon) (J : Merge.Junction) (m : ℕ → ℕ) (RB S : ℕ) (a b : ℕ) :
    Bool := by
  classical
  exact decide (if a < S then (b < S → KLe (ssKey P J m RB a) (ssKey P J m RB b)) else S ≤ b)

attribute [grind =] ssLe

theorem ssLe_in (ha : a < S)
    (hb : b < S) : ssLe P J m RB S a b = true ↔ KLe (ssKey P J m RB a) (ssKey P J m RB b) := by
  grind

theorem ssLe_trans (a b d : ℕ)
    (h1 : ssLe P J m RB S a b) (h2 : ssLe P J m RB S b d) : ssLe P J m RB S a d := by
  grind [KLe]

theorem ssLe_total (a b : ℕ) :
    (ssLe P J m RB S a b || ssLe P J m RB S b a) = true := by
  grind [KLe]

/-! ## Registers -/

/-- The entry allocator of the sort task (a scratch register of stage 2). -/
def srA0 : ℕ := sw 3000

/-- The bands the comparator writes. -/
def ssBc : Finset ℕ := {bSign, bLocate, bOQuery}

attribute [grind =] srA0 ssBc

theorem bSort_not_ssBc : bSort ∉ ssBc := by decide

theorem ssBc_oracle : insert bSort ssBc ⊆ oracleBands := by decide

/-! ## The comparator -/

/-- Load the position `(e, h)` (into `pe`, `ph`) and the direction code (into `pd`) of the raw
record whose index is in `s`: address `gRB + 11 s`. -/
def ssLdA (s pe ph pd : ℕ) : List Instr :=
  [.addN 120903 s s, .addN 120904 120903 120903, .addN 120905 120904 120904,
    .addN 120906 120905 120903, .addN 120906 120906 s, .addN 120906 120906 gRB,
    .loadN pe 120906, .addN 120906 120906 K1, .loadN ph 120906, .addN 120906 120906 K1,
    .loadN pd 120906]

/-- The inputs of `offCmp` (descriptor of `C`, the two positions, the base `gW`), the direction
codes, and the allocator set to the entry allocator (saved in `120900`). -/
def ssLd : List Instr :=
  [.copyN 50200 (sw 2), .copyN 50205 cGW] ++ ssLdA 30000 50201 50202 120901 ++
    ssLdA 30001 50203 50204 120902 ++ [.copyN 120900 ALLOC, .copyN ALLOC srA0]

/-- The decision from the two offset bits and the direction codes. -/
def ssDec : Stmt :=
  .ifLtN K0 50210 (.instr (.constN 30002 1))
    (.ifLtN K0 50211 (.instr (.constN 30002 0))
      (.ifLtN 120902 120901 (.instr (.constN 30002 0)) (.instr (.constN 30002 1))))

/-- Two records. -/
def ssMain : Stmt := block ssLd ;; offCmp ;; .instr (.copyN ALLOC 120900) ;; ssDec

/-- **The comparator.** -/
def ssCmp : Stmt :=
  .ifLtN 30000 gRC (.ifLtN 30001 gRC ssMain (.instr (.constN 30002 1)))
    (.ifLtN 30001 gRC (.instr (.constN 30002 0)) (.instr (.constN 30002 1)))

/-! ## The invariant of the comparator -/

/-- **The invariant of the comparator** (fixed data: the descriptor of `C`, the record array, the
entry allocator `A₀` and the memory below it). -/
def SsCtx (J : Merge.Junction) (d2 RB S A₀ : ℕ) (m₀ : ℕ → ℕ) (d : Config) : Prop :=
  d.nreg (sw 2) = d2 ∧ d.nreg cGW = gW J ∧ d.nreg gRB = RB ∧ d.nreg gRC = S ∧
    d.nreg K0 = 0 ∧ d.nreg K1 = 1 ∧ d.nreg srA0 = A₀ ∧ ∀ a, a < A₀ → d.nmem a = m₀ a

theorem ssCtx_stable
    (hA : A₀ ≤ A₁) : JStable (SsCtx J d2 RB S A₀ m₀) A₁ := by
  grind [JStable, SsCtx]

set_option maxRecDepth 20000 in
theorem ssLd_val (m f : ℕ → ℕ) (h1 : f K1 = 1) :
    regB m ssLd f 50200 = f (sw 2) ∧ regB m ssLd f 50205 = f cGW ∧
    regB m ssLd f 50201 = m (f gRB + 11 * f 30000) ∧
    regB m ssLd f 50202 = m (f gRB + 11 * f 30000 + 1) ∧
    regB m ssLd f 120901 = m (f gRB + 11 * f 30000 + 2) ∧
    regB m ssLd f 50203 = m (f gRB + 11 * f 30001) ∧
    regB m ssLd f 50204 = m (f gRB + 11 * f 30001 + 1) ∧
    regB m ssLd f 120902 = m (f gRB + 11 * f 30001 + 2) ∧
    regB m ssLd f 120900 = f ALLOC ∧ regB m ssLd f ALLOC = f srA0 ∧
    ∀ r, r ≠ 50200 → r ≠ 50205 → r ≠ 50201 → r ≠ 50202 → r ≠ 50203 → r ≠ 50204 →
      r ≠ ALLOC → (r < 120900 ∨ 120906 < r) → regB m ssLd f r = f r := by
  simp only [K1, sw, Nat.reduceAdd] at h1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun r a b d e g i j k => ?_⟩
  all_goals simp only [ssLd, ssLdA, List.cons_append, List.nil_append, regB, regI, K1, gRB, cGW,
    srA0, ALLOC, sw, Nat.reduceAdd, upd_same, ne_eq, upd_other, Nat.reduceEqDiff, not_false_eq_true]
  all_goals try rw [h1]
  all_goals try (congr 1; ring)
  simp only [upd_apply]
  grind

set_option maxRecDepth 20000 in
theorem ssLd_ok (m f : ℕ → ℕ) (h1 : f K1 = 1) (ha : f 30000 < S)
    (hb : f 30001 < S) (hRB : f gRB + 11 * S ≤ A) (hAW : A ≤ W) : okW W m ssLd f := by
  simp only [K1, gRB, sw, Nat.reduceAdd] at h1 hRB
  simp only [ssLd, ssLdA, List.cons_append, List.nil_append, okW, okWI, regI, K1, gRB, cGW,
    srA0, ALLOC, sw, Nat.reduceAdd, upd_same, ne_eq, upd_other, Nat.reduceEqDiff,
    not_false_eq_true, true_and, and_true]
  omega

/-- A comparator branch setting the bit. -/
theorem ssBit_exec {d : Config} (hw : WordsBounded W d) (v : ℕ)
    (hv : v ≤ 1) (h1 : 1 ≤ W) :
    Exec P W (.instr (.constN 30002 v)) d { d with nreg := upd d.nreg 30002 v } 1 :=
  auto Exec.constN

set_option maxRecDepth 20000 in
/-- **The comparator meets the contract of the sort.** -/
theorem ssCmp_ok
    {H : Host} (hG : P.GoodEnv) (hWh : hostWords P.n ≤ W) (hwf : ChainWF P A₀ m₀ d2)
    (hC : ChainDescAt m₀ d2 P.sheared H J.whole) (hWm : 2 * J.whole.m + 7 ≤ W)
    (hroom : A₀ + 11000 ≤ W) (hRB : RB + 11 * S ≤ A₀)
    (hrec : ∀ i, i < S → P.PosW J (m₀ (RB + 11 * i)) (m₀ (RB + 11 * i + 1)))
    (hgn : gW J < J.whole.model.W.n) :
    CmpOK P W ssCmp ssBc (SsCtx J d2 RB S A₀ m₀) (ssLe P J m₀ RB S) 12000 := by
  intro d hw hJ
  obtain ⟨j2, jg, jRB, jS, j0, j1, jA, jm⟩ := hJ
  have_hW1
  -- the frame of a one-bit branch
  have bit : ∀ v, v ≤ 1 → (v = 1 ↔ ssLe P J m₀ RB S (d.nreg 30000) (d.nreg 30001) = true) →
      runs P W (.instr (.constN 30002 v)) d 1 c', SsCtx J d2 RB S A₀ m₀ c' ∧
        c'.nreg 30002 = (if ssLe P J m₀ RB S (d.nreg 30000) (d.nreg 30001) then 1 else 0) ∧
        (agreesOn r c' d, r ≠ 30000 → r ≠ 30001 → r ≠ 30002 → (bandOf r ∉ ssBc ∨ r = ALLOC)) ∧
        (∀ r, bandOf r ∉ ssBc → c'.rreg r = d.rreg r) ∧
        c'.nmem = d.nmem ∧ c'.rmem = d.rmem ∧ c'.output = d.output := by
    intro v hv hiff
    refine ⟨_, 1, ssBit_exec hw v hv hW1, le_rfl, ?_, ?_, by grind,
      by grind, rfl, rfl, rfl⟩
    all_goals grind [SsCtx]
  unfold ssCmp
  by_cases ha : d.nreg 30000 < d.nreg gRC
  · by_cases hb : d.nreg 30001 < d.nreg gRC
    · -- the main case
      rw [jS] at ha hb
      obtain ⟨a, had⟩ : ∃ a, d.nreg 30000 = a := by grind
      obtain ⟨b, hbd⟩ : ∃ b, d.nreg 30001 = b := by grind
      rw [had] at ha
      rw [hbd] at hb
      have e₁ := exec_regB (P := P) ssLd hw (auto ssLd_ok d.nmem d.nreg j1 (by rw [had]; omega)
        _
        (A := A₀))
      set d₁ := { d with nreg := regB d.nmem ssLd d.nreg } with hd₁
      obtain ⟨v00, v05, v01, v02, vda, v03, v04, vdb, vsv, vA, vo⟩ :=
        ssLd_val d.nmem d.nreg j1
      rw [jRB, had] at v01 v02 vda
      rw [jRB, hbd] at v03 v04 vdb
      rw [jA] at vA
      have mA : ∀ i, i < S → ∀ t, t < 11 → d.nmem (RB + 11 * i + t) = m₀ (RB + 11 * i + t) :=
        by grind
      obtain ⟨d₂, k₂, e₂, hk₂, hpost, -⟩ := auto offCmp_meets P W d₁ e₁.wb_right (by
          refine ⟨hG, hWh, ?_, H, J.whole, ?_, ?_⟩
          · rw [show d₁.nreg ALLOC = A₀ from vA, show d₁.nreg 50200 = d2 from v00.trans j2]
            exact (auto chainDesc_keep hwf hC _ le_rfl).2
          · rw [show d₁.nreg 50200 = d2 from v00.trans j2]
            exact (auto chainDesc_keep hwf hC _ le_rfl).1
          grind [OffIn, Polygon.PosW])
      have fB := SignK.exec_frameB e₂ wr_offCmp
      obtain ⟨blt, bgt⟩ := hpost H J.whole (by
          rw [show d₁.nreg 50200 = d2 from v00.trans j2]
          exact (auto chainDesc_keep hwf hC _ le_rfl).1)
      -- the keys
      set ka := ssKey P J m₀ RB a with hka
      set kb := ssKey P J m₀ RB b with hkb
      have hob : off (J.whole.model.W.n) ((d₁.nreg 50205 : ℕ))
          (J.whole.model.key P.sheared ⟨d₁.nreg 50203, d₁.nreg 50204⟩) = kb.1 := by
        show off _ ((regB d.nmem ssLd d.nreg 50205 : ℕ)) (J.whole.model.key P.sheared
          ⟨regB d.nmem ssLd d.nreg 50203, regB d.nmem ssLd d.nreg 50204⟩) = _
        have q0 := auto mA b hb 0
        simp only [Nat.add_zero] at q0
        rwd [v05, jg, v03, v04, q0, mA]
        rfl
      rw [show off (J.whole.model.W.n) ((d₁.nreg 50205 : ℕ))
          (J.whole.model.key P.sheared ⟨d₁.nreg 50201, d₁.nreg 50202⟩) = ka.1 by
          show off _ ((regB d.nmem ssLd d.nreg 50205 : ℕ)) (J.whole.model.key P.sheared
            ⟨regB d.nmem ssLd d.nreg 50201, regB d.nmem ssLd d.nreg 50202⟩) = _
          have q0 := auto mA a ha 0
          simp only [Nat.add_zero] at q0
          rw [v05, jg, v01, v02, q0, auto mA a ha 1]
          rfl, hob] at blt bgt
      have hda : d₂.nreg 120901 = ka.2 := by
        rwd [fB.1]
        show regB d.nmem ssLd d.nreg 120901 = _
        rwd [vda, mA]; rfl
      have hdb : d₂.nreg 120902 = kb.2 := by
        rwd [fB.1]
        show regB d.nmem ssLd d.nreg 120902 = _
        rwd [vdb, mA]; rfl
      -- restore the allocator
      have e₃ := Exec.copyN (P := P) e₂.wb_right ALLOC 120900
      set d₃ := { d₂ with nreg := upd d₂.nreg ALLOC (d₂.nreg 120900) } with hd₃
      have k₃ : keeps d₃ d₂ [ALLOC] := by grind
      have hK0 : d₃.nreg K0 = 0 := by
        grind
      -- the decision
      have hiff : ssLe P J m₀ RB S a b = true ↔ KLe ka kb := ssLe_in ha hb
      have hw₃ := e₃.wb_right
      have bl1 := blt.1
      have bg1 := bgt.1
      have dec : ∃ v k₄, v ≤ 1 ∧ (v = 1 ↔ KLe ka kb) ∧ k₄ ≤ 7 ∧
          Exec P W ssDec d₃ { d₃ with nreg := upd d₃.nreg 30002 v } k₄ := by
        unfold ssDec
        have b10 : d₃.nreg 50210 = d₂.nreg 50210 := by grind
        have b11 : d₃.nreg 50211 = d₂.nreg 50211 := by grind
        have da : d₃.nreg 120901 = ka.2 := by grind
        have db : d₃.nreg 120902 = kb.2 := by grind
        by_cases t1 : d₃.nreg K0 < d₃.nreg 50210
        · exact ⟨1, 2, le_rfl, ⟨fun _ => Or.inl (auto blt.2.1), fun _ => rfl⟩, by norm_num,
            .ifLtN_true t1 (ssBit_exec hw₃ 1 le_rfl hW1)⟩
        · have hnlt : ¬ ka.1 < kb.1 := fun h => by
            have := blt.2.2 h; omega
          by_cases t2 : d₃.nreg K0 < d₃.nreg 50211
          · have hgt := auto bgt.2.1
            refine ⟨0, 4, by omega, ⟨by omega, fun h => ?_⟩, by norm_num,
              .ifLtN_false t1 (.ifLtN_true t2 (auto ssBit_exec hw₃ 0))⟩
            grind [KLe]
          · have hngt : ¬ kb.1 < ka.1 := fun h => by
              have := bgt.2.2 h; omega
            by_cases t3 : d₃.nreg 120902 < d₃.nreg 120901
            · rw [da, db] at t3
              refine ⟨0, 6, by omega, ⟨by omega, fun h => ?_⟩, by norm_num,
                .ifLtN_false t1 (.ifLtN_false t2 (auto .ifLtN_true _
                  (auto ssBit_exec hw₃ 0)))⟩
              grind [KLe]
            · exact ⟨1, 7, le_rfl, ⟨fun _ => auto Or.inr, fun _ => rfl⟩, by norm_num,
                .ifLtN_false t1 (.ifLtN_false t2 (auto .ifLtN_false _
                  (ssBit_exec hw₃ 1 le_rfl hW1)))⟩
      obtain ⟨v, k₄, hv, hvi, hk₄, e₄⟩ := dec
      -- the frame
      have keep : ∀ r, r ≠ 30002 → (bandOf r ∉ ssBc ∨ r = ALLOC) →
          ({ d₃ with nreg := upd d₃.nreg 30002 v } : Config).nreg r = d.nreg r := by
        intro r h2 h3
        simp only
        rw [auto upd_other]
        by_cases hrA : r = ALLOC
        · grind
        rcases h3 with h3 | h3
        swap
        · omega
        · rw [k₃ _ hrA, fB.1 r (by
            simp only [Bprim, Bool.or_eq_false_iff, decide_eq_false_iff_not]
            simp only [ssBc, bSign, bLocate, bOQuery, Finset.mem_insert, Finset.mem_singleton,
              bandOf] at h3
            omega)]
          show regB d.nmem ssLd d.nreg r = _
          rw [auto vo r _ _
            _ _
            _ _
            hrA (by
              by_contra hc
              grind)]
      refine ⟨_, _, auto .ifLtN_true _ (auto .ifLtN_true _
        (e₁ ;; e₂ ;; e₃ ;; e₄)), by simp only [ssLd, ssLdA] at *; simp; omega,
        ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, by grind, fun r hr => ?_,
        ?_, ?_, ?_⟩
      all_goals first
        | (rw [keep _ (by simp [sw, cGW, gRB, gRC, K0, K1, srA0]) (Or.inl (by decide))]; assumption)
        | skip
      · grind
      · grind
      · rw [fB.2.1 r (by
          simp only [Bprim, Bool.or_eq_false_iff, decide_eq_false_iff_not]
          simp only [ssBc, bSign, bLocate, bOQuery, Finset.mem_insert, Finset.mem_singleton,
            bandOf] at hr
          omega)]
      all_goals grind
    · obtain ⟨c', k, ex, hk, rest⟩ := auto bit 1
      exact ⟨c', _, .ifLtN_true ha (.ifLtN_false hb ex), by omega, rest⟩
  · by_cases hb : d.nreg 30001 < d.nreg gRC
    · obtain ⟨c', k, ex, hk, rest⟩ := auto bit 0
      exact ⟨c', _, .ifLtN_false ha (.ifLtN_true hb ex), by omega, rest⟩
    · obtain ⟨c', k, ex, hk, rest⟩ := auto bit 1
      exact ⟨c', _, .ifLtN_false ha (.ifLtN_false hb ex), by omega, rest⟩
