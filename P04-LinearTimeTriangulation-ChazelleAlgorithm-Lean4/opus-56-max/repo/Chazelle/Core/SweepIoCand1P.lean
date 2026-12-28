module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepIoCand1ShrSpec
public import Chazelle.Core.SweepIoCand1TabSpec

/-!
# The sweep RAM (WP-D), answers: the candidate step of side `1`, the program and its frame

* the scratch registers `sw 4800 … 4813`, `ifEq`, the blocks `prepL`, `midB`, the program
  `cand1P tabB shrB bruteS sh`;
* `Mid`: the state after the local hit in the model of `C₂` (accumulator, good candidates, the
  first hit of `C₂` a candidate, frame); `fin1`, `fin2`: from `Mid` to the output;
* `midB_irs`: the edge `6 + midT C₂` of the top of `C₂` (third tour position).
-/

namespace Chazelle.Core.SweepIo

open Machine Machine.Stmt Programs SweepRam
open Chazelle.Visibility (rayPt)

@[expose] public section

namespace Cand1

/-! ## Registers and programs -/

variable {a b K r : ℕ} {c' c₂ c₃ : Config} {z : Point} {L L' : Set ℝ}

def tE : ℕ := sw 4800
def tH : ℕ := sw 4801
def nO : ℕ := sw 4802
def y34 : ℕ := sw 4804
def k2 : ℕ := sw 4805
def jx : ℕ := sw 4806
def tgt : ℕ := sw 4807
def m2 : ℕ := sw 4808
def ti : ℕ := sw 4809
def bt : ℕ := sw 4810
def tmp : ℕ := sw 4811
def dd : ℕ := sw 4812
def m2x : ℕ := sw 4813

attribute [grind =] tE tH nO y34 k2 jx tgt m2 ti bt tmp dd m2x

/-- `t` if the registers `a`, `b` are equal, else `e`. -/
def ifEq (a b : ℕ) (t e : Stmt) : Stmt := .ifLtN a b e (.ifLtN b a e t)

/-- Copies of the position, `2 m₂ + 6`, `K₂`, `qJ - K₂`. -/
def prepL : List Instr :=
  [.copyN tE qE, .copyN tH qH, .subN y34 (sw 34) K1, .loadN k2 (sw 4), .subN jx qJ k2]

/-- The fields of the chain descriptor of `C₂`. -/
def midL : List Instr :=
  [.addN tmp (sw 21) K2, .loadN m2 tmp, .addN tmp (sw 21) K3, .loadN ti tmp,
    .addN tmp (sw 21) K4, .loadN bt tmp, .addN dd ti ti, .addN m2x m2 m2]

/-- `tgt := 6 + midT C₂`. -/
def midB : Stmt :=
  block midL ;;
    ifEq bt K1 (block [.subN tgt m2x dd, .addN tgt tgt K6])
      (.ifLtN ti m2 (block [.addN tgt dd K6]) (block [.copyN tgt K6]))

/-- The box class: the local hit at the box twin in the model of `C₁` if `bL = 1`. -/
def boxB (sh : Stmt) : Stmt := .ifLtN K0 bL (lhs (sw 30) (sw 3) (sw 33) qE 0 sh) .skip

/-- The brute-force class: if `bL = 1`, the symbolic point and the brute-force shot. -/
def bruteB (bruteS : Stmt → Stmt) (sh : Stmt) : Stmt :=
  .ifLtN K0 bL (callSym (sw 21) qE qH (sw 3230) ;; bruteS sh) .skip

/-- A vertex position other than the shared vertex: top test for an endpoint query. -/
def topT (tabB : Stmt) (bruteS : Stmt → Stmt) (sh : Stmt) : Stmt :=
  .ifLtN jx k2
    (ifEq qE K6 (bruteB bruteS sh) (ifEq qE y34 (bruteB bruteS sh)
      (ifEq qE tgt (bruteB bruteS sh) tabB)))
    (bruteB bruteS sh)

/-- A position inside an edge. -/
def genT (tabB : Stmt) (bruteS : Stmt → Stmt) (sh : Stmt) : Stmt :=
  .ifLtN jx k2 tabB (bruteB bruteS sh)

/-- A vertex position: shared test. -/
def zeroT (tabB : Stmt) (shrB bruteS : Stmt → Stmt) (sh : Stmt) : Stmt :=
  ifEq qE (sw 41) (shrB sh)
    (ifEq qE y34 (ifEq (sw 41) K6 (shrB sh) (topT tabB bruteS sh)) (topT tabB bruteS sh))

/-- A tour position. -/
def tourB (tabB : Stmt) (shrB bruteS : Stmt → Stmt) (sh : Stmt) : Stmt :=
  block prepL ;; normS (sw 21) tE tH nO ;; midB ;;
    .ifLtN K0 tH (genT tabB bruteS sh) (zeroT tabB shrB bruteS sh)

/-- **The candidate step of side `1`.** -/
def cand1P (tabB : Stmt) (shrB bruteS : Stmt → Stmt) (sh : Stmt) : Stmt :=
  lhs (sw 31) (sw 4) (sw 34) qE 1 sh ;;
    ifEq qE K1 (boxB sh) (ifEq qE K3 (boxB sh) (tourB tabB shrB bruteS sh))

/-! ## Run-step helpers -/

variable {P : Polygon} {W : ℕ} {c₀ c : Config}

theorem irs_ifEq {t e : Stmt} {Q : Config → Prop}
    (ht : c.nreg a = c.nreg b → IRS P W c₀ t c K Q)
    (he : c.nreg a ≠ c.nreg b → IRS P W c₀ e c K Q) :
    IRS P W c₀ (ifEq a b t e) c (K + 4) Q := by
  unfold ifEq
  by_cases_h1
  · exact auto (IRS.ifT h1 (auto he)).mono
  · refine (IRS.ifF h1 ?_).mono (K := K + 2 + 2) (by omega) fun _ h => h
    by_cases_h2
    · exact auto IRS.ifT
    · exact auto IRS.ifF

/-! ## Frames -/

/-- The registers a candidate step may write (besides the oracle bands and the allocator). -/
def Alw (r : ℕ) : Prop :=
  (sw 1000 ≤ r ∧ r < sw 3200) ∨ (sw 3230 ≤ r ∧ r < sw 3400) ∨ (sw 4000 ≤ r ∧ r < sw 5000)

attribute [grind =] Alw

theorem candFr_of {c : Config}
    (h : agreesOn r c' c, bandOf r ∉ oracleBands → ¬ Alw r → r ≠ ALLOC)
    (ha : c.nreg ALLOC ≤ c'.nreg ALLOC) (hm : sameBelow (c.nreg ALLOC) c'.nmem c.nmem) :
    CandFr c c' :=
  ⟨by grind, ha, hm⟩

theorem candFr_alw {c : Config} (h : CandFr c c') :
    agreesOn r c' c, bandOf r ∉ oracleBands → ¬ Alw r → r ≠ ALLOC :=
  fun r h1 h2 h3 => auto h.1 r

theorem candFr_trans {c c₁ : Config} (h₁ : CandFr c c₁) (h₂ : CandFr c₁ c₂) : CandFr c c₂ :=
  candFr_of (fun r a b d => (auto candFr_alw h₂ r).trans (auto candFr_alw h₁ r))
    (h₁.2.1.trans h₂.2.1) fun a ha => (h₂.2.2 a (by have := h₁.2.1; omega)).trans (h₁.2.2 a ha)

/-- The frame of a local hit. -/
theorem candFr_lhw {c : Config}
    (h : agreesOn r c' c, bandOf r ∉ oracleBands → ¬ LHW r → r ≠ ALLOC)
    (ha : c.nreg ALLOC ≤ c'.nreg ALLOC) (hm : sameBelow (c.nreg ALLOC) c'.nmem c.nmem) :
    CandFr c c' :=
  auto candFr_of

/-- The frame of a part. -/
theorem candFr_part {c : Config} (h : PartFr c c') : CandFr c c' :=
  candFr_of (fun r a b d => auto h.1 r)
    h.2.1 h.2.2

/-- A frame that writes only allowed registers. -/
theorem candFr_regs {c : Config} {S : ℕ → Prop} (hS : ∀ r, S r → Alw r)
    (h : agreesOn r c' c, bandOf r ∉ oracleBands → ¬ S r → r ≠ ALLOC)
    (ha : c.nreg ALLOC ≤ c'.nreg ALLOC) (hm : sameBelow (c.nreg ALLOC) c'.nmem c.nmem) :
    CandFr c c' :=
  by grind [candFr_of]

/-- The pipeline registers are kept. -/
theorem candFr_pipe {c : Config} (h : CandFr c c') (hr : sw 3200 ≤ r ∧ r < sw 3230) :
    c'.nreg r = c.nreg r :=
  auto candFr_alw h r (not_oracle_sw (by grind) (by grind))

theorem candFr_qE {c : Config} (h : CandFr c c') : c'.nreg qE = c.nreg qE :=
  auto candFr_pipe
theorem candFr_qH {c : Config} (h : CandFr c c') : c'.nreg qH = c.nreg qH :=
  auto candFr_pipe
theorem candFr_qD {c : Config} (h : CandFr c c') : c'.nreg qD = c.nreg qD :=
  auto candFr_pipe
theorem candFr_bL {c : Config} (h : CandFr c c') : c'.nreg bL = c.nreg bL :=
  auto candFr_pipe
theorem candFr_bR {c : Config} (h : CandFr c c') : c'.nreg bR = c.nreg bR :=
  auto candFr_pipe
theorem candFr_qJ {c : Config} (h : CandFr c c') : c'.nreg qJ = c.nreg qJ :=
  auto candFr_pipe

/-! ## The state after the local hit in the model of `C₂` -/

variable {J : Merge.Junction}

/-- **The state after the local hit in the model of `C₂`.** -/
def Mid (P : Polygon) (J : Merge.Junction) (z : Point) (c c' : Config) (L : Set ℝ) : Prop :=
  AccOK P accA (J.ModB (c.nreg bL) (c.nreg bR)) J.whole.radius z (dirOf (c.nreg qD)) L c' ∧
    (∀ τ ∈ L, 0 < τ ∧ J.whole.OnCB (rayPt z (dirOf (c.nreg qD)) τ)) ∧
    J.right.hitParam z (dirOf (c.nreg qD)) ∈ L ∧ CandFr c c'

/-- **A step that adds good candidates** keeps `Mid`. -/
theorem mid_step (hM : Mid P J z c c₂ L)
    (hacc : AccOK P accA (J.ModB (c.nreg bL) (c.nreg bR)) J.whole.radius z (dirOf (c.nreg qD))
      L' c₃) (hsub : L ⊆ L')
    (hg : ∀ τ ∈ L', τ ∈ L ∨ (0 < τ ∧ J.whole.OnCB (rayPt z (dirOf (c.nreg qD)) τ)))
    (hF : CandFr c₂ c₃) : Mid P J z c c₃ L' :=
  ⟨hacc, fun τ hτ => (hg τ hτ).elim (fun h => hM.2.1 τ h) id, hsub hM.2.2.1,
    candFr_trans hM.2.2.2 hF⟩

/-- **The output**, from the first hit of `C₁` below its top. -/
theorem fin1 (hq : QState P J 1 z c)
    (hM : Mid P J z c c' L)
    (h1 : z.2 ≤ J.left.top.2 → J.left.hitParam z (dirOf (c.nreg qD)) ∈ L) :
    CandOut P J z c c' ∧ CandFr c c' := by
  obtain ⟨-, -, -, -, hz₂, -, -, hσ, -⟩ := q1_facts hq
  exact ⟨⟨L, hM.1, hM.2.1, whole_mem hσ hz₂ hq.hfree hM.2.2.1 h1⟩, hM.2.2.2⟩

/-- **The output**, from the table step. -/
theorem fin2 (hM : Mid P J z c c' L)
    (h : J.whole.hitParam z (dirOf (c.nreg qD)) ∈ L ∨
      J.whole.hitParam z (dirOf (c.nreg qD)) = J.right.hitParam z (dirOf (c.nreg qD))) :
    CandOut P J z c c' ∧ CandFr c c' := by
  refine ⟨⟨L, hM.1, hM.2.1, ?_⟩, hM.2.2.2⟩
  rcases h with h | h
  · omega
  · rw [h]; exact hM.2.2.1

/-! ## The top edge of `C₂` -/

/-- A register outside `sw 4807 … 4813`. -/
def OutM (r : ℕ) : Prop := r < sw 4807 ∨ sw 4813 < r

attribute [grind =] OutM

set_option maxHeartbeats 1000000 in
theorem midB_irs (hI : IInv W c₀ c) (hK : Consts c) (hctx : ChainCtx P W c (sw 21) J.right) :
    IRS P W c₀ midB c 20 (fun c' => c'.nreg tgt = 6 + midT J.right ∧
      (agreesOn r c' c, OutM r) ∧ c'.nmem = c.nmem) := by
  obtain ⟨-, -, hwf, ⟨H, hC, -⟩, -, hWm⟩ := hctx
  obtain ⟨-, -, -, hm2, hti, hbt⟩ := hC
  have hB : c.nreg 240021 + 5 ≤ c.nreg ALLOC := hwf.1
  have hAW := hI.hw.1 ALLOC
  have hT := J.right.topIdx_le
  obtain ⟨k0, k1, k6, k4, k5, k2', k3⟩ := hK
  have a4 : c.nmem (c.nreg 240021 + 4) = 1 ↔ J.right.sideBeta = true := hbt
  have v : regB c.nmem midL c.nreg m2 = J.right.m ∧
      regB c.nmem midL c.nreg ti = J.right.topIdx ∧
      (regB c.nmem midL c.nreg bt = 1 ↔ J.right.sideBeta = true) ∧
      regB c.nmem midL c.nreg dd = 2 * J.right.topIdx ∧
      regB c.nmem midL c.nreg m2x = 2 * J.right.m ∧
      (∀ r, OutM r → regB c.nmem midL c.nreg r = c.nreg r) := by
    simp only [midL, regB, regI, upd, tmp, m2, ti, bt, dd, m2x, sw, K2, K3, K4]
    grind
  obtain ⟨vm, vi, vb⟩ := v
  refine IRS.seq (K₂ := 12) ((IRS.block midL hI (by
      simp only [midL, okB, okI, regI]
      refine ⟨by grind, by grind,
        ⟨by grind, ?_⟩, by grind,
        ⟨by grind, ?_⟩, by grind,
        ⟨by grind, ?_⟩, ⟨by grind, ?_⟩, trivial⟩
      all_goals simp [upd, tmp, m2, ti, bt, dd, sw, K2, K3, K4, k2', show c.nreg 240616 = 3 from k3, k4, hm2, hti]
      all_goals grind [Merge.Junction.right])).mono (by simp [midL])
    fun _ h => h) ?_
  rintro c₁ hI₁ - - rfl
  have e6 : regB c.nmem midL c.nreg K6 = 6 := by
    grind
  have e1 : regB c.nmem midL c.nreg K1 = 1 := by
    grind
  have fin : ∀ l c₂, c₂ = { c with nreg := regB c.nmem midL c.nreg } →
      IInv W c₀ c₂ → l.length ≤ 2 → okB W c₂.nmem l c₂.nreg →
      (∀ i ∈ l, dstI i = tgt) →
      regB c₂.nmem l c₂.nreg tgt = 6 + midT J.right →
      IRS P W c₀ (block l) c₂ 2 (fun c' => c'.nreg tgt = 6 + midT J.right ∧
        (agreesOn r c' c, OutM r) ∧ c'.nmem = c.nmem) := by
    intro l c₂ hc₂ hI₂ hlen hok hd hv
    refine (IRS.block l hI₂ hok).mono hlen ?_
    rintro c' rfl
    refine ⟨hv, fun r hr => ?_, by grind⟩
    simp only
    rw [auto regB_other _ l, hc₂]; grind
  refine irs_ifEq (fun hb => ?_) fun hb => ?_
  · have hmid : midT J.right = 2 * J.right.m - 2 * J.right.topIdx := by grind [midT]
    refine (fin [.subN tgt m2x dd, .addN tgt tgt K6] _ rfl hI₁ (by simp) ?_ ?_ ?_).mono
      (by norm_num) (by grind)
    · simp only [okB, okI, regI]
      refine ⟨by grind, ⟨by grind, ?_⟩, trivial⟩
      grind
    · simp [dstI]
    · simp_regB
  · refine IRS.ite (fun hl => ?_) fun hl => ?_
    · simp only at hl
      rw [vi, vm] at hl
      have hmid : midT J.right = 2 * J.right.topIdx := by
        grind [midT]
      refine (fin [.addN tgt dd K6] _ rfl hI₁ (by simp) ?_ ?_ ?_).mono
        (by norm_num) (by grind)
      · simp only [okB, okI]
        grind
      · simp [dstI]
      · simp_regB
    · simp only at hl
      rw [vi, vm] at hl
      have hmid : midT J.right = 0 := by
        grind [midT]
      refine (fin [.copyN tgt K6] _ rfl hI₁ (by simp) ?_ ?_ ?_).mono
        (by norm_num) (by grind)
      · simp only [okB, okI]
        grind
      · simp [dstI]
      · simp_regB
