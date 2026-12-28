module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepIoMin
public import Chazelle.Core.SweepIoLocal
public import Chazelle.Core.SweepIoShot
public import Chazelle.Core.SweepIoHoles

/-!
# The sweep RAM (WP-D), answers: the local hit, part 1 (locate and the three regions)

The local hit in the model `M = chainModel C` (normal form `N`) at the walk position `x = (e, h)`
(registers `lE`, `lH`) for the direction code `lD`:

1. double identification (`locJ`): the spine position `j` (register `lJ`);
2. the regions of the arcs at the spine positions `j - 1`, `j`, `j + 1` (`nbrRegs N j`), in the
   registers `lR0, lR1, lR2` and stored as a list of three words at the allocator (`lL`);
3. (part 2) the gather of their arcs, the holes at `x`, the shot, the chord ends.
-/

namespace Chazelle.Core.SweepIo

open Machine Machine.Stmt Programs SweepRam
open Chazelle.Visibility (rayPt)
open Chazelle.Chain (sideLeft sideInArc)
open OracleQ (sj sk ek succP predP)

@[expose] public section

variable {q A j E : ℕ} {C : Chain} {N : NF}

variable {P : Polygon} {W : ℕ} {c₀ c : Config}

/-! ## Registers -/

def lMD : ℕ := sw 1100
def lCD : ℕ := sw 1101
def lNF : ℕ := sw 1102
def lE : ℕ := sw 1103
def lH : ℕ := sw 1104
def lD : ℕ := sw 1105
def lN : ℕ := sw 1106
def lT : ℕ := sw 1107
def lJ : ℕ := sw 1108
def lR0 : ℕ := sw 1109
def lR1 : ℕ := sw 1110
def lR2 : ℕ := sw 1111
def lX : ℕ := sw 1112
def lY : ℕ := sw 1113
def lA : ℕ := sw 1114
def lSB : ℕ := sw 1115
def lAB : ℕ := sw 1116
def lJP : ℕ := sw 1117
def lJN : ℕ := sw 1118
def lL : ℕ := sw 1119

/-- The accumulator of the answers. -/
def accA : ℕ := sw 2000

attribute [grind =] lMD lCD lNF lE lH lD lN lT lJ lR0 lR1 lR2 lX lY lA lSB lAB lJP lJN lL accA

/-! ## The three regions -/

/-- Header reads: the number of arcs, the sequence table, the arc records. -/
def nbrHead : List Instr :=
  [.addN lX lNF K1, .loadN lA lX, .addN lX lNF K6, .loadN lSB lX, .addN lX lNF K4,
    .loadN lAB lX]

/-- The neighbouring spine positions. -/
def nbrJ : Stmt :=
  .ifLtN lJ K1 (.instr (.subN lJP lA K1)) (.instr (.subN lJP lJ K1)) ;;
    .instr (.addN lJN lJ K1) ;; .ifLtN lJN lA .skip (.instr (.constN lJN 0))

/-- The region of the arc at the spine position in `p`, into `dst`. -/
def regOfL (p dst : ℕ) : List Instr :=
  [.addN lX lSB p, .loadN lX lX, .addN lY lX lX, .addN lY lY lY, .addN lY lY lX,
    .addN lY lAB lY, .loadN dst lY]

/-- The three regions. -/
def nbrRegsL : List Instr := regOfL lJP lR0 ++ regOfL lJ lR1 ++ regOfL lJN lR2

/-- Store the three regions at the allocator (list address in `lL`). -/
def put3 : Stmt :=
  block [.copyN lL ALLOC, .storeN ALLOC lR0, .addN ALLOC ALLOC K1, .storeN ALLOC lR1,
    .addN ALLOC ALLOC K1, .storeN ALLOC lR2, .addN ALLOC ALLOC K1]

section
variable (m f : ℕ → ℕ)

theorem nbrRegsL_val :
    regB m nbrRegsL f lR0 = m (f lAB + 5 * m (f lSB + f lJP)) ∧
    regB m nbrRegsL f lR1 = m (f lAB + 5 * m (f lSB + f lJ)) ∧
    regB m nbrRegsL f lR2 = m (f lAB + 5 * m (f lSB + f lJN)) := by
  simp only [nbrRegsL, regOfL, List.cons_append, List.nil_append, regB, regI, upd, lX, lY, lSB,
    lAB, lJP, lJ, lJN, lR0, lR1, lR2, sw]
  grind

theorem nbrRegsL_other (h1 : q ≠ lX) (h2 : q ≠ lY) (h3 : q ≠ lR0)
    (h4 : q ≠ lR1) (h5 : q ≠ lR2) : regB m nbrRegsL f q = f q :=
  regB_other m nbrRegsL f fun i hi => by
    simp only [nbrRegsL, regOfL, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [dstI] <;> intro h <;> subst h <;>
      simp_all

theorem nbrHead_val (hk1 : f K1 = 1) (hk4 : f K4 = 4) (hk6 : f K6 = 6) :
    regB m nbrHead f lA = m (f lNF + 1) ∧ regB m nbrHead f lSB = m (f lNF + 6) ∧
    regB m nbrHead f lAB = m (f lNF + 4) := by
  simp only [nbrHead, regB, regI, upd, lX, lA, lSB, lAB, lNF, K1, K4, K6, sw]
  grind

theorem nbrHead_other (h1 : q ≠ lX) (h2 : q ≠ lA) (h3 : q ≠ lSB)
    (h4 : q ≠ lAB) : regB m nbrHead f q = f q :=
  regB_other m nbrHead f (by grind [nbrHead, dstI])

theorem nbrHead_ok (hk1 : f K1 = 1) (hk4 : f K4 = 4) (hk6 : f K6 = 6)
    (hb : f lNF + 6 ≤ W) : okB W m nbrHead f := by
  simp only [nbrHead, okB, okI, regI, upd, lX, lA, lSB, lAB, lNF, K1, K4, K6, sw]
  grind

theorem nbrRegsL_ok (hb : ∀ p, p = lJP ∨ p = lJ ∨ p = lJN →
      f lSB + f p ≤ W ∧ f lAB + 5 * m (f lSB + f p) ≤ W) : okB W m nbrRegsL f := by
  obtain ⟨a1, a2⟩ := hb lJP (Or.inl rfl)
  obtain ⟨b1, b2⟩ := auto hb lJ
  have a2' : f 241116 + 5 * m (f 241115 + f 241117) ≤ W := a2
  have b2' : f 241116 + 5 * m (f 241115 + f 241108) ≤ W := b2
  simp only [nbrRegsL, regOfL, List.cons_append, List.nil_append, okB, okI, regI, upd, lX, lY,
    lSB, lAB, lJP, lJ, lJN, lR0, lR1, lR2, sw]
  grind

end

/-- The memory after `put3`. -/
def mem3 (m : ℕ → ℕ) (A v0 v1 v2 : ℕ) : ℕ → ℕ := upd (upd (upd m A v0) (A + 1) v1) (A + 2) v2

section
variable (hI : IInv W c₀ c) (hK : Consts c)
include hI hK

theorem put3_irs (hroom : c.nreg ALLOC + 3 ≤ W) :
    IRS P W c₀ put3 c 7 (fun c' => c'.nreg ALLOC = c.nreg ALLOC + 3 ∧ c'.nreg lL = c.nreg ALLOC ∧
      keeps c' c [ALLOC, lL] ∧
      c'.nmem = mem3 c.nmem (c.nreg ALLOC) (c.nreg lR0) (c.nreg lR1) (c.nreg lR2)) := by
  have_k1_2
  have hw := hI.hw
  have ex : runsEq P W (block [.copyN 241119 9999, .storeN 9999 241109,
      .addN 9999 9999 240611, .storeN 9999 241110, .addN 9999 9999 240611, .storeN 9999 241111,
      .addN 9999 9999 240611]) c 7 c',
    c'.nreg 9999 = c.nreg 9999 + 3 ∧ c'.nreg 241119 = c.nreg 9999 ∧
      keeps c' c [9999, 241119] ∧
      c'.nmem = mem3 c.nmem (c.nreg 9999) (c.nreg 241109) (c.nreg 241110) (c.nreg 241111) ∧
      sameRest c' c := by
    exec_block
    all_goals grind [mem3]
  obtain ⟨c', k, ex, hk, h1, h2, h3, h4, h5, h6, h7⟩ := ex
  refine IRS.ofExec hI ex (by omega) (by grind) h5 (fun a ha => ?_) h6 h7
    (by grind) (by grind)
    (by grind)
  rw [h4]
  have h0 : c₀.nreg 9999 ≤ c.nreg 9999 := hI.hA
  unfold mem3
  grind

/-- The neighbouring spine positions. -/
theorem nbrJ_irs (hA : c.nreg lA = A)
    (hj : c.nreg lJ = j) (hjA : j < A) :
    IRS P W c₀ nbrJ c 7 (fun c' => c'.nreg lJP = predP A j ∧ c'.nreg lJN = succP A j ∧
      keeps c' c [lJP, lJN] ∧ c'.nmem = c.nmem) := by
  have k1 := hK.2.1
  have hAW : A ≤ W := by rw [← hA]; exact hI.hw.1 _
  refine IRS.seq (show IRS P W c₀ (.ifLtN lJ K1 (.instr (.subN lJP lA K1)) (.instr (.subN lJP lJ K1))) c 3
      (fun c' => c' = { c with nreg := upd c.nreg lJP (predP A j) }) by
      by_cases h0 : c.nreg lJ < c.nreg K1
      · refine (IRS.ifT h0 (auto IRS.reg hI _
          (Exec.subN hI.hw lJP lA K1))).mono (by omega) ?_
        grind
      · refine (IRS.ifF h0 (auto IRS.reg hI _
          (Exec.subN hI.hw lJP lJ K1))).mono le_rfl ?_
        grind) ?_ |>.mono (K := 3 + (1 + 3)) (by omega) fun _ h => h
  rintro c₁ hI₁ - - hc1
  have c1P : c₁.nreg lJP = predP A j := by
    rw [hc1]; grind
  have c1r : keeps c₁ c [lJP] := by
    intro r hr; rw [hc1]; grind
  refine IRS.seq (IRS.reg hI₁ ((by grind))
    (auto Exec.addN hI₁.hw lJN lJ K1)) ?_
  rintro c₂ hI₂ - - hc2
  have v2N : c₂.nreg lJN = j + 1 := by
    rw [hc2]; grind
  have v2P : c₂.nreg lJP = predP A j := by
    rw [hc2]; grind
  have v2r : keeps c₂ c [lJP, lJN] := by
    intro r h1 h2
    rw [hc2]; grind
  by_cases hn : j + 1 < A
  · refine (IRS.ifT (by grind) (IRS.skip (K := 1) hI₂ ?_)).mono (by omega) fun _ h => h
    grind
  · refine (IRS.ifF (by grind) (IRS.reg hI₂ ((by grind))
        (Exec.constN hI₂.hw lJN 0 (Nat.zero_le _)))).mono le_rfl ?_
    rintro c' rfl
    grind

end

/-! ## The context -/

/-- A valid normal form of a chain model has an arc. -/
theorem arcs_pos (hP : C.P.Simple) (hNF : C.model.IsNF P.sheared N) :
    0 < N.arcs.length := by
  obtain ⟨hcov1, -⟩ := arcCover C.model P.sheared (N.F C.model P.sheared)
    (auto Or.inl) hNF.1
  obtain ⟨U, hU, a, b, hab⟩ := hcov1
  obtain ⟨j, hj, -⟩ := auto NFLoc.listed_of_isArc
  omega

/-- **The context of a local hit** in the chain model of `C` with the normal form `N` (bound
`E`), at a run configuration `c`: the descriptors in `lMD`, `lCD`, the normal form in `lNF`, the
table of powers above the normal form. -/
structure LCtx (P : Polygon) (W : ℕ) (C : Chain) (N : NF) (E : ℕ) (c : Config) : Prop where
  hG : P.GoodEnv
  hWh : hostWords P.n ≤ W
  hctx : ChainCtx P W c lCD C
  hcd : c.nreg lCD = c.nreg lMD + 1
  hmd : ModelDescAt c.nmem (c.nreg lMD) P.sheared C.model
  hmwf : ModelDescWF P (c.nreg ALLOC) c.nmem (c.nreg lMD)
  hm0 : c.nmem (c.nreg lMD) = 0
  hP : C.P.Simple
  hNW : NFWithin c.nmem (c.nreg lNF) E N
  hE : E ≤ c.nreg ALLOC
  hNF : C.model.IsNF P.sheared N
  htab : ∀ j, j < c.nreg TLR → c.nmem (c.nreg TBR + j) = 2 ^ j
  hbig : N.arcs.length < 2 ^ c.nreg TLR
  hTB : E ≤ c.nreg TBR
  hTW : c.nreg TBR + c.nreg TLR ≤ c.nreg ALLOC

/-- The registers of part 1 (`lJ … lL`). -/
def LSet (r : ℕ) : Prop := sw 1108 ≤ r ∧ r ≤ sw 1119

/-- **Part 1** of the local hit. -/
def lh1 : Stmt :=
  locJ lMD lNF lE lH lJ ;; block nbrHead ;; nbrJ ;; block nbrRegsL ;; put3

/-- The cost of part 1. -/
def lh1K (L : ℕ) : ℕ := 5500 * (L + 1) + 9 + 60

attribute [grind =] LSet lh1K

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- **Part 1 of the local hit**: the spine position of `x` and the list of its three regions. -/
theorem lh1_irs (hI : IInv W c₀ c) (hK : Consts c₀)
    (hL : LCtx P W C N E c) (he : c.nreg lE < C.model.W.n)
    (hpp : C.model.ProperPos P.sheared P.n ⟨c.nreg lE, c.nreg lH⟩)
    (hroom : c.nreg ALLOC + lh1K (c.nreg TLR) ≤ W) :
    IRS P W c₀ lh1 c (lh1K (c.nreg TLR)) (fun c' =>
      c'.nreg lJ < N.arcs.length ∧
      (¬ C.model.IsCut (N.F C.model P.sheared)
          (C.model.key P.sheared ⟨c.nreg lE, c.nreg lH⟩) →
        N.F C.model P.sheared = ∅ ∨
          sideInArc (sk C.model P.sheared N (c'.nreg lJ))
            (ek C.model P.sheared N (c'.nreg lJ))
            (C.model.key P.sheared ⟨c.nreg lE, c.nreg lH⟩)) ∧
      (C.model.IsCut (N.F C.model P.sheared)
          (C.model.key P.sheared ⟨c.nreg lE, c.nreg lH⟩) →
        sk C.model P.sheared N (c'.nreg lJ) =
            C.model.key P.sheared ⟨c.nreg lE, c.nreg lH⟩ ∨
          ek C.model P.sheared N (c'.nreg lJ) =
            C.model.key P.sheared ⟨c.nreg lE, c.nreg lH⟩) ∧
      c'.nreg lL = c.nreg ALLOC ∧ c'.nreg ALLOC = c.nreg ALLOC + 3 ∧
      (∀ i, i < 3 → c'.nmem (c.nreg ALLOC + i) = (Sweep.nbrRegs N (c'.nreg lJ)).getD i 0) ∧
      sameBelow (c.nreg ALLOC) c'.nmem c.nmem ∧
      (agreesOn r c' c, bandOf r ∉ oracleBands → ¬ LSet r → r ≠ ALLOC) ∧
      c'.nreg lR0 = (N.arc (sj N (predP N.arcs.length (c'.nreg lJ)))).reg ∧
      c'.nreg lR1 = (N.arc (sj N (c'.nreg lJ))).reg ∧
      c'.nreg lR2 = (N.arc (sj N (succP N.arcs.length (c'.nreg lJ)))).reg) := by
  have hNA := hL.hNW.holds
  obtain ⟨b7, b4A, b6A⟩ := NFLoc.nfWithin_bounds hL.hNW hL.hNF (arcs_pos hL.hP hL.hNF)
  have hAW : c.nreg ALLOC ≤ W := hI.hw.1 _
  have hTB := hL.hTB
  have hTW := hL.hTW
  have hE := hL.hE
  -- 1. locate
  refine IRS.mono (K := (5500 * (c.nreg TLR + 1) + 9) + (6 + (7 + (21 + 7))))
    (IRS.seq (auto locJ_irs hI hL.hG hL.hWh
      _
      _ hL.hmd hL.hmwf hL.hP hNA hL.hNF
      he hpp hL.htab hL.hbig) ?_) (by grind) fun _ h => h
  rintro c₁ hI₁ - - ⟨hj1, hl1, hl2, k1, hA1, hm1⟩
  set j := c₁.nreg lJ with hjd
  have keep1 : agreesOn r c₁ c, 240000 ≤ r → r < 250000 → r ≠ lJ := fun r h1 h2 h3 =>
    auto k1 r (not_oracle_sw h1 h2)
  have hNF1 : c₁.nreg lNF = c.nreg lNF := by grind
  -- 2. the header
  have hK₁ := hK.fix hI₁
  refine IRS.seq (IRS.block nbrHead hI₁ (auto nbrHead_ok _ _ hK₁.2.1 hK₁.2.2.2.1 hK₁.2.2.1)) ?_
  rintro c₂ hI₂ - - hc2
  obtain ⟨v2A, v2SB, v2AB⟩ := nbrHead_val c₁.nmem c₁.nreg hK₁.2.1 hK₁.2.2.2.1 hK₁.2.2.1
  have c2r : keeps c₂ c₁ [lX, lA, lSB, lAB] := by
    intro r h1 h2 h3 h4; rw [hc2]; grind [nbrHead_other]
  have c2J : c₂.nreg lJ = j := auto c2r
  -- 3. the neighbouring positions
  refine IRS.seq (nbrJ_irs hI₂ (hK.fix hI₂) (by
      rw [hc2]; show regB c₁.nmem nbrHead c₁.nreg lA = _
      rw [v2A, hNF1, hm1]; exact hNA.2.1) c2J hj1) ?_
  rintro c₃ hI₃ - - ⟨v3P, v3N, k3, hm3'⟩
  have hjP := OracleQ.predP_lt hj1
  have hjN := OracleQ.succP_lt hj1
  have c3SB : c₃.nreg lSB = c.nmem (c.nreg lNF + 6) := by
    rwd [k3, show c₂.nreg lSB = c.nmem (c.nreg lNF + 6) by
        rw [hc2]; grind]
  have c3AB : c₃.nreg lAB = c.nmem (c.nreg lNF + 4) := by
    rwd [k3, show c₂.nreg lAB = c.nmem (c.nreg lNF + 4) by
        rw [hc2]; grind]
  have c3J : c₃.nreg lJ = j := by
    rwd [k3, c2J]
  have hm3 : c₃.nmem = c.nmem := by grind
  -- the regions
  have hseqv : ∀ p, p < N.arcs.length → c.nmem (c.nmem (c.nreg lNF + 6) + p) = sj N p := fun p hp =>
    hNA.2.2.2.2.2.2.2.2.1 p (by rw [NFLoc.seq_length hL.hNF]; omega)
  have hsjl : ∀ p, p < N.arcs.length → sj N p < N.arcs.length := fun p hp => NFLoc.seq_lt hL.hNF hp
  have hregv : ∀ p, p < N.arcs.length →
      c.nmem (c.nmem (c.nreg lNF + 4) + 5 * c.nmem (c.nmem (c.nreg lNF + 6) + p)) = (N.arc (sj N p)).reg := by
    intro p hp
    rw [hseqv p hp]; exact (hNA.2.2.2.2.2.2.1 _ (hsjl p hp)).1
  refine IRS.seq (IRS.block nbrRegsL hI₃ (nbrRegsL_ok _ _ (by
      intro p hp
      rw [c3SB, c3AB, hm3]
      rcases hp with h | h | h <;> grind
      all_goals grind))) ?_
  rintro c₄ hI₄ - - hc4
  obtain ⟨v40, v41, v42⟩ := nbrRegsL_val c₃.nmem c₃.nreg
  have c4R0 : c₄.nreg lR0 = (N.arc (sj N (predP N.arcs.length j))).reg := by
    rw [hc4]; show regB c₃.nmem nbrRegsL c₃.nreg lR0 = _
    rw [v40, c3SB, c3AB, v3P, hm3, hregv _ hjP]
  have c4R1 : c₄.nreg lR1 = (N.arc (sj N j)).reg := by
    rw [hc4]; show regB c₃.nmem nbrRegsL c₃.nreg lR1 = _
    rw [v41, c3SB, c3AB, c3J, hm3, hregv _ hj1]
  have c4R2 : c₄.nreg lR2 = (N.arc (sj N (succP N.arcs.length j))).reg := by
    rw [hc4]; show regB c₃.nmem nbrRegsL c₃.nreg lR2 = _
    rw [v42, c3SB, c3AB, v3N, hm3, hregv _ hjN]
  have c4r : keeps c₄ c₃ [lX, lY, lR0, lR1, lR2] := by
    intro r h1 h2 h3 h4 h5; rw [hc4]; grind [nbrRegsL_other]
  have hA4 : c₄.nreg ALLOC = c.nreg ALLOC := by
    rwd [c4r,
      k3,
      c2r, hA1]
  refine (put3_irs hI₄ (hK.fix hI₄) (by grind)).mono le_rfl ?_
  rintro c₅ ⟨hA5, hL5, k5, hm5⟩
  have nl : ∀ q g, LSet g → ¬ LSet q → q ≠ g := by grind
  have c5J : c₅.nreg lJ = j := by
    rwd [k5, show c₄.nreg lJ = j by
        rwd [c4r,
          c3J]]
  have hlist : c₅.nmem = mem3 c.nmem (c.nreg ALLOC) (N.arc (sj N (predP N.arcs.length j))).reg
      (N.arc (sj N j)).reg (N.arc (sj N (succP N.arcs.length j))).reg := by
    grind
  refine ⟨by omega, by grind, by grind,
    by omega, by omega, fun i hi => ?_, fun a ha => ?_, fun r hr hrl hra => ?_,
    by rwd [c5J, k5, c4R0],
    by rwd [c5J, k5, c4R1],
    by rwd [c5J, k5, c4R2]⟩
  · rw [hlist, c5J]
    unfold mem3 Sweep.nbrRegs
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · simp (disch := omega) only [upd, Nat.add_zero, ite_eq_right, ite_true]; rfl
    · simp (disch := omega) only [upd, ite_eq_right, ite_true]; rfl
    · simp only [upd, ite_eq_right, ite_true]; rfl
  · rw [hlist]; unfold mem3; simp only [upd]
    rwd [ite_eq_right, ite_eq_right, ite_eq_right]
  · rw [k5 r hra (nl r lL (by unfold LSet lL sw; omega) hrl),
      c4r r (nl r lX (by unfold LSet lX sw; omega) hrl) (nl r lY (by unfold LSet lY sw; omega) hrl)
        (nl r lR0 (by unfold LSet lR0 sw; omega) hrl) (nl r lR1 (by unfold LSet lR1 sw; omega) hrl)
        (nl r lR2 (by unfold LSet lR2 sw; omega) hrl),
      k3 r (nl r lJP (by unfold LSet lJP sw; omega) hrl) (nl r lJN (by unfold LSet lJN sw; omega) hrl),
      c2r r (nl r lX (by unfold LSet lX sw; omega) hrl) (fun h => by grind)
        (fun h => by grind)
        fun h => by grind]
    exact k1 r hr (nl r lJ (by unfold LSet lJ sw; omega) hrl) hra
