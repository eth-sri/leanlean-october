module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.OraclePrepCh
public import Chazelle.Core.ShearInv

/-!
# Lemma 3.6 (WP-H), preprocessing part 28: phase A (constants, descriptor, tables)

`phA := pLoad; setA; mdS; tbS; posTS; posInit`: the constants of the query in band `12`
(`PLoaded`), a neutral origin and direction (`120023 … 120025`), the model descriptor (`MD`), the
table of powers (`TB`, `L`), the inverse of the arc-sequence table (`POS`) and the constants of the
walk positions (`PosK`).  Main result: `phA_exec`.
-/

namespace Chazelle.Core.OracleR

open Machine Machine.Stmt Programs SignK WalkKey

@[expose] public section

variable {P Q : Polygon} {W k D i j A₀ : ℕ} {c c' : Config} {m : ℕ → ℕ} {H : Host} {C : Chain}
  {N : NF}

/-- `wrROK` that also accepts natural stores. -/
def wrRSOK (B : ℕ → Bool) : Instr → Bool
  | .storeN _ _ => true
  | i => wrROK B i

/-- Every instruction of the statement satisfies `wrRSOK B`. -/
def wrRS (B : ℕ → Bool) : Stmt → Bool
  | .skip => true
  | .instr i => wrRSOK B i
  | .seq s t => wrRS B s && wrRS B t
  | .ifLtN _ _ t e => wrRS B t && wrRS B e
  | .ifLtR _ _ t e => wrRS B t && wrRS B e
  | .whileLtN _ _ b => wrRS B b
  | .whileLtR _ _ b => wrRS B b

/-- **Real-register frame** with natural stores allowed. -/
theorem exec_rframeS {B : ℕ → Bool} {s : Stmt}
    (h : Exec P W s c c' k) (hs : wrRS B s = true) : ∀ r, B r = false → c'.rreg r = c.rreg r := by
  induction h with
  | skip _ => grind
  | @instr ins c c' _ he _ _ =>
    simp only [wrRS] at hs
    cases ins <;> simp only [wrRSOK, wrROK, Bool.false_eq_true] at hs <;>
      simp only [Instr.effect, Option.some.injEq] at he <;>
      (try split at he) <;> (try simp only [Option.some.injEq, reduceCtorEq] at he) <;> subst he <;>
      intro j hj <;>
      first_rfl
  | seq _ _ ih₁ ih₂ =>
    grind [wrRS]
  | ifLtN_true _ _ ih =>
    grind [wrRS]
  | ifLtN_false _ _ ih =>
    grind [wrRS]
  | ifLtR_true _ _ ih =>
    grind [wrRS]
  | ifLtR_false _ _ ih =>
    grind [wrRS]
  | whileLtN_false _ _ => grind
  | whileLtN_true _ _ _ ih₁ ih₂ =>
    exact fun r hr => (ih₂ hs r hr).trans (ih₁ (by grind [wrRS]) r hr)
  | whileLtR_false _ _ => grind
  | whileLtR_true _ _ _ ih₁ ih₂ =>
    exact fun r hr => (ih₂ hs r hr).trans (ih₁ (by grind [wrRS]) r hr)

/-- The registers of `PLoaded`. -/
def PLReg (r : ℕ) : Prop :=
  (120010 ≤ r ∧ r ≤ 120022) ∨ r = 120028 ∨ r = 120029 ∨ r = 120030 ∨ r = 120039 ∨
    (120043 ≤ r ∧ r ≤ 120048)

attribute [grind =] PLReg

theorem PLoaded.congr {NB s mm ti bb A K CB AB RB SB LB : ℕ}
    (h : PLoaded P D NB s mm ti bb A K CB AB RB SB LB c)
    (hr : agreesOn r c' c, PLReg r) : PLoaded P D NB s mm ti bb A K CB AB RB SB LB c' := by
  have g : ∀ r, PLReg r → ∀ v, c.nreg r = v → c'.nreg r = v := by grind
  exact ⟨auto g _ _ _ h.n, auto g _ _ _ h.one,
    auto g _ _ _ h.zero, auto g _ _ _ h.two,
    auto g _ _ _ h.six, auto g _ _ _ h.rD,
    auto g _ _ _ h.rNB, auto g _ _ _ h.rs,
    auto g _ _ _ h.rm, auto g _ _ _ h.rti,
    auto g _ _ _ h.rbb, auto g _ _ _ h.twoM,
    auto g _ _ _ h.nW, auto g _ _ _ h.tEnd,
    auto g _ _ _ h.sS, auto g _ _ _ h.tv,
    auto g _ _ _ h.rA, auto g _ _ _ h.rK,
    auto g _ _ _ h.rCB, auto g _ _ _ h.rAB,
    auto g _ _ _ h.rRB, auto g _ _ _ h.rSB,
    auto g _ _ _ h.rLB⟩

/-- A neutral origin and direction, and the granularity saved in `120049`. -/
def setA : Stmt :=
  block [.constN 120025 2, .constN 120023 0, .constN 120024 0, .copyN 120049 110002,
    .copyN 120026 9999]

/-- The constant `3` of the zipper; the chord table into `120038`. -/
def setZ : Stmt := block [.constN 110205 3, .copyN 120038 60120]

/-- **Phase A.** -/
def phA : Stmt :=
  pLoad ;; setA ;; chSortS ;; setZ ;; mdS ;; tbS ;; posTS ;; posInit

/-- The side of the top from the descriptor. -/
theorem sS_of_desc
    (hD : ChainDescAt m D Q H C) :
    (if m (D + 4) = 1 then C.topIdx else 2 * C.m - C.topIdx) = C.sideS C.sideBeta := by
  grind [ChainDescAt, Chain.sideS]

/-- The chord order only reads the chord area, the chain and the top vertex of the values. -/
theorem chLe_V_congr {V V' : QV}
    (hCB : V.CB = V'.CB) (hm : V.m = V'.m) (hs : V.s = V'.s) (htv : V.tv = V'.tv) :
    ChLe P C V m i j ↔ ChLe P C V' m i j := by
  unfold ChLe xpX' xpSym chH chL
  grind

theorem arcs_pos (hs : C.P.Simple)
    (hN : C.model.IsNF Q N) : 0 < N.arcs.length := by
  obtain ⟨⟨U, hU, a, b, hab⟩, -⟩ := arcCover C.model Q (N.F C.model Q)
    (auto Or.inl) hN.1
  obtain ⟨j, hj, -⟩ := auto NFLoc.listed_of_isArc
  omega

/-- The bands of phase A. -/
def aBands : Finset ℕ := {bSort, bSign, bDecomp, bOPrep, bOQuery}

attribute [grind =] aBands

set_option maxHeartbeats 8000000 in
theorem phA_exec (hw : WordsBounded W c) (hG : P.GoodEnv)
    (hW : 8 * P.n + 32 ≤ W)
    (hD : ChainDescAt c.nmem (c.nreg 110000) P.sheared H C) (hCQ : C.P = P.sheared)
    (hsl : C.s < C.P.n) (hNFw : NFWithin c.nmem (c.nreg 110001) A₀ N)
    (hN : C.model.IsNF P.sheared N) (hAl : c.nreg 9999 = A₀)
    (hDA : c.nreg 110000 + 5 ≤ A₀)
    (hroom : A₀ + 3 * (N.arcs.length + N.chords.length) +
      SortR.sortCost 500 N.chords.length + 20 ≤ W) :
    runs P W phA c (8 * Nat.clog 2 (N.arcs.length + N.chords.length + 1) + 8 * N.arcs.length +
        7 * N.chords.length + SortR.sortCost 500 N.chords.length + 230) cA,
      FrameN aBands c cA ∧
      A₀ + N.chords.length ≤ cA.nreg 120038 ∧ cA.nreg 120038 + N.chords.length ≤ cA.nreg 120040 ∧
      cA.nreg 120040 ≤ A₀ + N.chords.length + SortR.sortCost 500 N.chords.length ∧
      cA.nreg 9999 = cA.nreg 120040 + 6 + Nat.clog 2 (N.arcs.length + N.chords.length + 1) +
        N.arcs.length ∧
      PLoaded P (c.nreg 110000) (c.nreg 110001) C.s C.m C.topIdx (c.nmem (c.nreg 110000 + 4))
        N.arcs.length N.chords.length (c.nmem (c.nreg 110001 + 3)) (c.nmem (c.nreg 110001 + 4))
        (c.nmem (c.nreg 110001 + 5)) (c.nmem (c.nreg 110001 + 6)) (c.nmem (c.nreg 110001 + 7)) cA ∧
      cA.nreg 120025 = 2 ∧ cA.nreg 120023 = 0 ∧ cA.nreg 120024 = 0 ∧
      cA.nreg 120049 = c.nreg 110002 ∧ cA.nreg 110205 = 3 ∧ cA.nreg 120026 = A₀ ∧
      cA.nmem (cA.nreg 120040) = 0 ∧
      (∀ i, i < 5 → cA.nmem (cA.nreg 120040 + 1 + i) = c.nmem (c.nreg 110000 + i)) ∧
      cA.nreg 120041 = cA.nreg 120040 + 6 ∧
      cA.nreg 120042 = Nat.clog 2 (N.arcs.length + N.chords.length + 1) ∧
      (∀ j, j < Nat.clog 2 (N.arcs.length + N.chords.length + 1) →
        cA.nmem (cA.nreg 120041 + j) = 2 ^ j) ∧
      N.arcs.length < 2 ^ Nat.clog 2 (N.arcs.length + N.chords.length + 1) ∧
      N.chords.length < 2 ^ Nat.clog 2 (N.arcs.length + N.chords.length + 1) ∧
      cA.nreg 120031 = cA.nreg 120041 + Nat.clog 2 (N.arcs.length + N.chords.length + 1) ∧
      (∀ j, j < N.arcs.length → cA.nmem (cA.nreg 120031 + j) < N.arcs.length ∧
        N.seq.getD (cA.nmem (cA.nreg 120031 + j)) 0 = j) ∧
      PosK P.n C.s C.m (C.sideS C.sideBeta) (OracleQ.rT C) cA ∧
      (∀ q, q < N.chords.length → cA.nmem (cA.nreg 120038 + q) < N.chords.length) ∧
      (∀ q q', q < N.chords.length → q' < N.chords.length →
        cA.nmem (cA.nreg 120038 + q) = cA.nmem (cA.nreg 120038 + q') → q = q') ∧
      (∀ q q', q ≤ q' → q' < N.chords.length →
        ChLe P C cA.qvOf c.nmem (cA.nmem (cA.nreg 120038 + q)) (cA.nmem (cA.nreg 120038 + q'))) := by
  have_hAL
  have_hQn
  have hA0 := arcs_pos (by rw [hCQ]; exact (shearInvariance P.epsOf P).1 hG.1) hN
  obtain ⟨hNB7⟩ := auto NFLoc.nfWithin_bounds
  have hLle : Nat.clog 2 (N.arcs.length + N.chords.length + 1) ≤
      N.arcs.length + N.chords.length + 1 := by
    rwd [Nat.clog_le_iff_le_pow]; exact (Nat.lt_two_pow_self).le
  have hmn : C.m < P.n := by have := C.m_lt; grind
  obtain ⟨c₁, k₁, e₁, hk₁, F₁, PL₁⟩ := auto pLoad_exec c hw hD hCQ hsl hNFw.nfAt
  -- 2. the neutral registers
  obtain ⟨c₂, k₂, e₂, hk₂, F₂, s25, s23, s24, s49, s26⟩ : runsEq P W setA c₁ 5 c₂,
    FrameB (fun r => decide (r = 120025 ∨ r = 120023 ∨ r = 120024 ∨ r = 120049 ∨
        r = 120026)) c₁ c₂ ∧
      c₂.nreg 120025 = 2 ∧ c₂.nreg 120023 = 0 ∧ c₂.nreg 120024 = 0 ∧
      c₂.nreg 120049 = c.nreg 110002 ∧ c₂.nreg 120026 = A₀ := by
    suffices H : ∃ c₂ k₂, Exec P W setA c₁ c₂ k₂ ∧ k₂ = 5 ∧
        c₂.nreg 120025 = 2 ∧ c₂.nreg 120023 = 0 ∧ c₂.nreg 120024 = 0 ∧
        c₂.nreg 120049 = c.nreg 110002 ∧ c₂.nreg 120026 = A₀ by
      obtain ⟨c₂, k₂, ex, hk, a, b, d, e, f⟩ := H
      exact ⟨c₂, k₂, ex, hk, auto exec_frameB, a, b, d, e, f⟩
    have w₁ := e₁.wb_right
    have hW3 : 3 ≤ W := by omega
    exec_block
    all_goals grind
  have PL₂ := PL₁.congr fun r hr => auto F₂.1 r
  have a9₂ : c₂.nreg 9999 = A₀ := by grind
  have hm₂ : c₂.nmem = c.nmem := F₂.2.2.1.trans F₁.2.2.1
  -- 3. the chord table
  have hK₂ : c₂.qvOf.K = N.chords.length := PL₂.rK
  have hCB₂ : c₂.qvOf.CB = c.nmem (c.nreg 110001 + 3) := PL₂.rCB
  obtain ⟨c₃, k₃, e₃, hk₃, F₃, al3a, al3b, R6₃, R12₃, ch1, ch2, chlt, chinj, chsort⟩ :=
    chSort_exec (P := P) hG hW e₂.wb_right ⟨hCQ, PL₂.rs, PL₂.rm, by show c₂.nreg 120021 = _; rw [PL₂.sS]; exact sS_of_desc hD,
        by grind [Config.qvOf], by grind [Config.qvOf],
        by show c₂.nreg 120015 < P.n; rw [PL₂.rs]; grind⟩ (qconst_qvOf PL₂.n PL₂.one PL₂.zero PL₂.two PL₂.six
      (by rw [PL₂.twoM, PL₂.rm]) (by rw [PL₂.nW, PL₂.rm]) (by rw [PL₂.tEnd, PL₂.rm]) s25) a9₂ (fun i hi => by
      rw [hK₂] at hi
      have h1 : Robust A₀ c.nmem fun m' => m' (m' (c.nreg 110001 + 3) + (5 * i + 4)) =
          (N.chord i).dn := fun m' hm' => by
        have := ((hNFw m' hm').2.2.2.2.2.1 i hi).2.2.2.2
        omega
      have := (NFLoc.robust_addr2 h1).2
      omega) (fun i hi => by
      rw [hK₂] at hi
      rw [hm₂, hCB₂, (hNFw.nfAt.2.2.2.2.2.1 i hi).1]
      obtain ⟨-, -, -, -, -, -, -, -, -, hhh, -⟩ := hN
      have := hhh i hi; omega) (by show c₂.nreg 120022 < P.n; rw [PL₂.tv]; exact auto Nat.mod_lt) (by omega)
      (by grind)
  rw [hK₂] at hk₃ al3a al3b ch1 ch2 chlt chinj chsort
  rw [hAL] at al3a al3b ch2
  set A₁ := c₃.nreg 9999 with hA₁
  obtain ⟨c₄, k₄, e₄, hk₄, F₄, z205, z38⟩ : runsEq P W setZ c₃ 2 c₄,
    FrameB (fun r => decide (r = 110205 ∨ r = 120038)) c₃ c₄ ∧ c₄.nreg 110205 = 3 ∧
      c₄.nreg 120038 = c₃.nreg 60120 := by
    suffices H : ∃ c₄ k₄, Exec P W setZ c₃ c₄ k₄ ∧ k₄ = 2 ∧ c₄.nreg 110205 = 3 ∧
        c₄.nreg 120038 = c₃.nreg 60120 by
      obtain ⟨c₄, k₄, ex, hk, a, b⟩ := H
      exact ⟨c₄, k₄, ex, hk, auto exec_frameB, a, b⟩
    have w₃ := e₃.wb_right
    unfold setZ
    exec_block <;> grind
  have PL₄ := (PL₂.congr fun r hr => R12₃ r (by unfold PLReg at hr; omega)
      (by unfold PLReg at hr; omega)).congr fun r hr => F₄.1 r (by unfold PLReg at hr; simp only [decide_eq_false_iff_not]; omega)
  have a9₄ : c₄.nreg 9999 = A₁ := by rw [F₄.1 _ (by decide)]
  -- 5. the model descriptor
  obtain ⟨c₅, k₅, e₅, hk₅, F₅, a9₅, md₅, m0₅, mi₅⟩ := auto mdS_exec (P := P) e₄.wb_right PL₄.rD
    PL₄.one
  have PL₅ := PL₄.congr fun r hr => F₅.1 r (by
    unfold PLReg at hr; simp only [BMD, Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega)
  -- 6. the table of powers
  obtain ⟨c₆, k₆, e₆, hk₆, F₆, a9₆, tb₆, l₆, tab₆, Alt, Klt⟩ := auto tbS_exec (P := P) e₅.wb_right
    PL₅.rA PL₅.rK PL₅.one
  have PL₆ := PL₅.congr fun r hr => F₆.1 r (by
    unfold PLReg at hr; simp only [BTB, Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega)
  -- 7. the inverse table
  have mem₆ : sameBelow A₀ c₆.nmem c.nmem := fun a ha => by
    rw [auto F₆.2.2.1, auto F₅.2.2.1, F₄.2.2.1,
      auto F₃.2.2.1 a, hm₂]
  obtain ⟨c₇, k₇, e₇, hk₇, F₇, a9₇, pos₇, pf₇⟩ := auto posTS_exec (P := P) e₆.wb_right PL₆.rSB PL₆.rA
    PL₆.one a9₆ (fun p hp => by
      rw [auto mem₆]
      exact hNFw.nfAt.2.2.2.2.2.2.2.2.1 p (by rw [NFLoc.seq_length hN]; omega)) _ _ (fun p hp => NFLoc.seq_lt hN hp)
    (fun p q hp hq e => by
      have hnd := OracleQ.seq_nodup hN
      have hl := NFLoc.seq_length hN
      rw [auto NFLoc.getD_of_lt 0, auto NFLoc.getD_of_lt 0] at e
      grind)
    fun j hj => NFLoc.seq_surj hN hj
  have PL₇ := PL₆.congr fun r hr => F₇.1 r (by
    unfold PLReg at hr; simp only [BPT, Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega)
  -- 8. the position constants
  have hSs : c₇.nreg 120021 = C.sideS C.sideBeta := by rw [PL₇.sS]; exact sS_of_desc hD
  obtain ⟨c₈, k₈, e₈, hk₈, F₈, q0, q1, q2, q3, q4⟩ := auto posInit_exec (P := P) e₇.wb_right
    PL₇.twoM hSs (C.sideS_lt _) C.one_le
  have PL₈ := PL₇.congr fun r hr => F₈.1 r (by unfold PLReg at hr; simp only [BPI, decide_eq_false_iff_not]; omega)
  have K58 : agreesOn r c₈ c₄, BPI r = false → BPT r = false → BTB r = false → BMD r = false := fun r a b d e => by
    rw [F₈.1 r a, F₇.1 r b, F₆.1 r d, F₅.1 r e]
  have M48 : sameBelow A₁ c₈.nmem c₄.nmem := fun a ha => by
    rw [F₈.2.2.1, auto F₇.2.2.1 a, auto F₆.2.2.1 a, F₅.2.2.1 a ha]
  have hMD : c₈.nreg 120040 = A₁ := by
    rw [F₈.1 _ (by decide), F₇.1 _ (by decide), F₆.1 _ (by decide), md₅]
  have hCH : c₈.nreg 120038 = c₃.nreg 60120 := by
    rw [K58 _ (by decide) (by decide) (by decide) (by decide), z38]
  have hV : ∀ q q', ChLe P C c₂.qvOf c₂.nmem q q' ↔ ChLe P C c₈.qvOf c.nmem q q' := by
    intro q q'
    rw [hm₂]
    exact chLe_V_congr (by show c₂.nreg 120043 = c₈.nreg 120043; rw [PL₂.rCB, PL₈.rCB])
      (by show c₂.nreg 120016 = c₈.nreg 120016; rw [PL₂.rm, PL₈.rm])
      (by show c₂.nreg 120015 = c₈.nreg 120015; rw [PL₂.rs, PL₈.rs])
      (by show c₂.nreg 120022 = c₈.nreg 120022; rw [PL₂.tv, PL₈.tv])
  refine ⟨c₈, _, e₁ ;; e₂ ;; e₃ ;; e₄ ;; e₅ ;; e₆ ;; e₇ ;; e₈, by omega, ?_, by omega, by omega,
    by omega, ?_, PL₈, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, Alt, Klt, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · -- the frame
    have hband : ∀ r, (110000 ≤ r ∧ r < 130000) → bandOf r ∈ aBands := by
      intro r h; simp only [aBands, Finset.mem_insert, Finset.mem_singleton, bOPrep, bOQuery,
        bandOf]; omega
    have hrr₁ : ∀ r, c₂.rreg r = c.rreg r := fun r =>
      auto exec_rframeS (e₁ ;; e₂) (B := fun _ => false) _ r rfl
    have hrr₂ : ∀ r, c₈.rreg r = c₃.rreg r := fun r =>
      auto exec_rframeS (e₄ ;; e₅ ;; e₆ ;; e₇ ;; e₈) (B := fun _ => false) _ r rfl
    exact ((PF.frameN (B := fun r => BPL r ||
          decide (r = 120025 ∨ r = 120023 ∨ r = 120024 ∨ r = 120049 ∨ r = 120026))
        ⟨fun r hr => by
          simp only [Bool.or_eq_false_iff] at hr; rw [F₂.1 r hr.2, F₁.1 r hr.1],
          fun r _ => hrr₁ r, by grind, fun a _ => by grind,
          by grind⟩
        (fun r hr => by
          simp only [BPL, Bool.or_eq_true, decide_eq_true_eq] at hr
          left; exact auto hband r) (hrr₁ _)).trans (auto FrameN.mono) (by grind)).trans (PF.frameN (B := fun r => decide (r = 110205 ∨ r = 120038) || BMD r ||
          BTB r || BPT r || BPI r)
        ⟨fun r hr => by
          simp only [Bool.or_eq_false_iff] at hr
          rw [K58 r hr.2 hr.1.2 hr.1.1.2 hr.1.1.1.2, F₄.1 r hr.1.1.1.1],
          fun r _ => hrr₂ r, fun a ha => by rw [hAL] at ha; rw [M48 a ha, F₄.2.2.1],
          fun a ha => by
            rw [hAL] at ha
            rw [F₈.2.2.2.1, auto F₇.2.2.2.1 a, auto F₆.2.2.2.1 a, F₅.2.2.2.1 a ha,
              F₄.2.2.2.1],
          by rw [F₈.2.2.2.2, F₇.2.2.2.2, F₆.2.2.2.2, F₅.2.2.2.2, F₄.2.2.2.2]⟩
        (fun r hr => by
          simp only [BMD, BTB, BPT, BPI, Bool.or_eq_true, decide_eq_true_eq] at hr
          by_cases h9 : r = 9999
          · omega
          · left; exact auto hband r) (hrr₂ _)) (by grind)
  · rw [auto F₈.1, a9₇, hMD]
  · rw [K58 _ (by decide) (by decide) (by decide) (by decide), F₄.1 _ (by decide),
      R12₃ _ (by omega) (by omega), s25]
  · rw [K58 _ (by decide) (by decide) (by decide) (by decide), F₄.1 _ (by decide),
      R12₃ _ (by omega) (by omega), s23]
  · rw [K58 _ (by decide) (by decide) (by decide) (by decide), F₄.1 _ (by decide),
      R12₃ _ (by omega) (by omega), s24]
  · rw [K58 _ (by decide) (by decide) (by decide) (by decide), F₄.1 _ (by decide),
      R12₃ _ (by omega) (by omega), s49]
  · rw [K58 _ (by decide) (by decide) (by decide) (by decide)]; omega
  · rw [K58 _ (by decide) (by decide) (by decide) (by decide), F₄.1 _ (by decide),
      R12₃ _ (by omega) (by omega), s26]
  · rw [hMD, F₈.2.2.1, auto F₇.2.2.1, auto F₆.2.2.1, m0₅]
  · intro i hi
    rw [hMD, F₈.2.2.1, auto F₇.2.2.1, auto F₆.2.2.1, mi₅ i hi, F₄.2.2.1,
      auto F₃.2.2.1, hm₂]
  · rw [F₈.1 _ (by decide), F₇.1 _ (by decide), tb₆, hMD]
  · rw [F₈.1 _ (by decide), F₇.1 _ (by decide), l₆]
  · intro j hj
    rw [F₈.1 _ (by decide), F₇.1 _ (by decide), tb₆, F₈.2.2.1, auto F₇.2.2.1]
    grind
  · rw [F₈.1 _ (by decide), pos₇, F₈.1 _ (by decide), F₇.1 _ (by decide), tb₆]
  · intro j hj
    rw [F₈.1 _ (by decide), pos₇, F₈.2.2.1]; grind
  · exact ⟨PL₈.n, PL₈.one, PL₈.zero, PL₈.rs, PL₈.rm, PL₈.twoM, by rw [F₈.1 _ (by decide), hSs],
      PL₈.six, PL₈.tEnd, q0, q1, q2, q3, q4⟩
  · intro q hq
    rw [hCH, auto M48, F₄.2.2.1]; grind
  · intro q q' hq hq' e
    rw [hCH, auto M48, auto M48, F₄.2.2.1] at e
    grind
  · intro q q' hqq hq'
    rw [hCH, auto M48, auto M48, F₄.2.2.1]
    exact (hV _ _).1 (chsort q q' hqq hq')
