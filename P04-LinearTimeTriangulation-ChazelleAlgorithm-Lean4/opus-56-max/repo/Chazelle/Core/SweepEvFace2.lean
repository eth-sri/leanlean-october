module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepEvFace
public import Chazelle.Core.SweepEvTasks
public import Chazelle.Core.SweepIoLHit
public import Chazelle.Core.SweepIoGather

/-!
# The sweep (WP-D), stages 2–3: the region faced at a walk vertex of `C₂` (task D1, RAM part 1)

`faceLoc`: double identification of the walk vertex `(fE, 0)` of the model of `C₂` in `N₂`
(`locJ` with the model descriptor at `sw 31`, the normal form at `sw 4`), the spine positions
`j - 1`, `j`, `j + 1` and the regions of their arcs (the answer stage's (`SweepIo`) blocks `nbrHead`, `nbrJ`,
`nbrRegsL`, registers `sw 1102 … 1118`), and the two ends of the arc at `j` (registers
`fSE, fSH, fEE, fEH = sw 1200 … 1203`).  Post `LocOut`, run step `faceLoc_irs`.
-/

namespace Chazelle.Core.SweepEv

open Set Machine Machine.Stmt Programs SweepIo SweepRam Sweep
open Chazelle.Chain (sideInArc)
open OracleQ (sj sk ek succP predP)

@[expose] public section

/-! ## Registers and program -/

variable {q D E E' r : ℕ}

def fSE : ℕ := sw 1200
def fSH : ℕ := sw 1201
def fEE : ℕ := sw 1202
def fEH : ℕ := sw 1203
def fO : ℕ := sw 1204

/-- Read the ends of the arc at the spine position `lJ`. -/
def faceRead : List Instr :=
  [.addN lX lSB lJ, .loadN lX lX, .addN lY lX lX, .addN lY lY lY, .addN lY lY lX,
    .addN lY lAB lY, .addN lY lY K1, .loadN fSE lY, .addN lY lY K1, .loadN fSH lY,
    .addN lY lY K1, .loadN fEE lY, .addN lY lY K1, .loadN fEH lY]

/-- **The prefix of `face`**: locate, header, neighbours, regions, the arc at `j`. -/
def faceLoc : Stmt :=
  locJ (sw 31) (sw 4) fE K0 lJ ;;
    block [.copyN lNF (sw 4)] ;;
      block nbrHead ;; nbrJ ;; block nbrRegsL ;; block faceRead

/-- The cost of the prefix. -/
def faceLocK (L : ℕ) : ℕ := 5500 * (L + 1) + 9 + 60

attribute [grind =] fSE fSH fEE fEH fO faceLocK

variable {P : Polygon} {W : ℕ} {c₀ c : Config}

/-! ## The arc read -/

section
variable (m f : ℕ → ℕ)

theorem faceRead_val (hk1 : f K1 = 1) :
    regB m faceRead f fSE = m (f lAB + 5 * m (f lSB + f lJ) + 1) ∧
    regB m faceRead f fSH = m (f lAB + 5 * m (f lSB + f lJ) + 2) ∧
    regB m faceRead f fEE = m (f lAB + 5 * m (f lSB + f lJ) + 3) ∧
    regB m faceRead f fEH = m (f lAB + 5 * m (f lSB + f lJ) + 4) := by
  simp only [faceRead, regB, regI, upd, lX, lY, lSB, lAB, lJ, fSE, fSH, fEE, fEH, K1, sw]
  grind

theorem faceRead_ok (hk1 : f K1 = 1) (hb1 : f lSB + f lJ ≤ W)
    (hb2 : f lAB + 5 * m (f lSB + f lJ) + 4 ≤ W) : okB W m faceRead f := by
  simp only [faceRead, okB, okI, regI, upd, lX, lY, lSB, lAB, lJ, fSE, fSH, fEE, fEH, K1, sw]
  grind

theorem faceRead_other (h1 : q ≠ lX) (h2 : q ≠ lY) (h3 : q ≠ fSE)
    (h4 : q ≠ fSH) (h5 : q ≠ fEE) (h6 : q ≠ fEH) : regB m faceRead f q = f q :=
  regB_other m faceRead f fun i hi => by
    simp only [faceRead, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl <;> simp only [dstI] <;> intro h <;> subst h <;> simp_all

/-- A block writing only registers of `sw 1102 … 1203` keeps the others. -/
theorem regB_out (l : List Instr)
    (hl : ∀ i ∈ l, sw 1102 ≤ dstI i ∧ dstI i ≤ sw 1203) (hq : q < sw 1102 ∨ sw 1203 < q) :
    regB m l f q = f q :=
  auto regB_other m l f

end

theorem faceRead_dst : ∀ i ∈ faceRead, sw 1102 ≤ dstI i ∧ dstI i ≤ sw 1203 := by
  intro i hi
  simp only [faceRead, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [dstI, lX, lY, fSE, fSH, fEE, fEH, sw]

/-! ## The environment at a run configuration -/

/-- A model descriptor survives a change of the memory above its bound. -/
theorem modelDesc_transport {m m' : ℕ → ℕ} {M : Model}
    (hd : ModelDescAt m D P.sheared M) (hwf : ModelDescWF P E m D)
    (he : sameBelow E m' m) (hE : E ≤ E') :
    ModelDescAt m' D P.sheared M ∧ ModelDescWF P E' m' D := by
  rcases_hd

variable {sh : Stmt} {Bs : Finset ℕ} {F : ℕ → ℕ} {X : MemCtx} {Ok : Polygon → Model → Prop}
  {J : Merge.Junction} {N₁ N₂ : NF}

/-- The model descriptor of `C₂` (`sw 31`, stage 0) at a run configuration. -/
theorem EvEnv.md₂ (E : EvEnv sh Bs F X Ok P W c₀ J N₁ N₂) (hI : IInv W c₀ c) :
    ModelDescAt c.nmem (c.nreg (sw 31)) P.sheared J.right.model ∧
      ModelDescWF P (c.nreg ALLOC) c.nmem (c.nreg (sw 31)) := by
  obtain ⟨H, -, hst⟩ := E.hst
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, d31, w31⟩ := hst
  rw [auto hI.hin]
  exact modelDesc_transport d31 w31 (hI.hm) hI.hA

/-- The normal form `N₂` is protected below the power table. -/
theorem EvEnv.nt₂ (E : EvEnv sh Bs F X Ok P W c₀ J N₁ N₂) (hI : IInv W c₀ c) :
    NFWithin c.nmem (c.nreg (sw 4)) (c.nreg TBR) N₂ := by
  rw [auto hI.hin,
    auto hI.hin]
  have h := E.hTBR
  exact Robust.transport E.hNT₂ fun a ha => auto hI.hm a

/-- The power table at a run configuration. -/
theorem EvEnv.tab (E : EvEnv sh Bs F X Ok P W c₀ J N₁ N₂) (hI : IInv W c₀ c) :
    (∀ j, j < c.nreg TLR → c.nmem (c.nreg TBR + j) = 2 ^ j) ∧ N₂.arcs.length < 2 ^ c.nreg TLR ∧
      c.nreg TBR + c.nreg TLR ≤ c₀.nreg ALLOC ∧ c.nreg TLR = c₀.nreg TLR := by
  have eB : c.nreg TBR = c₀.nreg TBR := auto hI.hin
  have eL : c.nreg TLR = c₀.nreg TLR := auto hI.hin
  have h := E.hTBR
  refine ⟨fun j hj => ?_, by rw [eL]; exact E.hbig₂, by omega, eL⟩
  rw [eL] at hj
  rwd [eB, hI.hm]
  exact E.htab j hj

/-! ## The prefix -/

/-- **The post of the prefix**: the spine answer `j` of double identification for the vertex
`(fE, 0)`, the regions of the arcs at `j - 1`, `j`, `j + 1`, the ends of the arc at `j`. -/
def LocOut (P : Polygon) (J : Merge.Junction) (N₂ : NF) (c c' : Config) : Prop :=
  ∃ j, j < N₂.arcs.length ∧
    (¬ J.right.model.IsCut (N₂.F J.right.model P.sheared) (c.nreg fE) →
      N₂.F J.right.model P.sheared = ∅ ∨
        sideInArc (sk J.right.model P.sheared N₂ j) (ek J.right.model P.sheared N₂ j)
          (c.nreg fE)) ∧
    (J.right.model.IsCut (N₂.F J.right.model P.sheared) (c.nreg fE) →
      sk J.right.model P.sheared N₂ j = c.nreg fE ∨
        ek J.right.model P.sheared N₂ j = c.nreg fE) ∧
    c'.nreg lR0 = (N₂.arc (sj N₂ (predP N₂.arcs.length j))).reg ∧
    c'.nreg lR1 = (N₂.arc (sj N₂ j)).reg ∧
    c'.nreg lR2 = (N₂.arc (sj N₂ (succP N₂.arcs.length j))).reg ∧
    c'.nreg fSE = (N₂.arc (sj N₂ j)).s.edge ∧ c'.nreg fSH = (N₂.arc (sj N₂ j)).s.hgt ∧
    c'.nreg fEE = (N₂.arc (sj N₂ j)).e.edge ∧ c'.nreg fEH = (N₂.arc (sj N₂ j)).e.hgt ∧
    c'.nmem = c.nmem ∧ c'.nreg ALLOC = c.nreg ALLOC ∧
    ∀ r, bandOf r ∉ oracleBands → (r < sw 1102 ∨ sw 1203 < r) → c'.nreg r = c.nreg r

theorem out_ne (hr : r < sw 1102 ∨ sw 1203 < r) (h1 : sw 1102 ≤ q) (h2 : q ≤ sw 1203) :
    r ≠ q := by
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- **The prefix of `face`.** -/
theorem faceLoc_irs (E : EvEnv sh Bs F X Ok P W c₀ J N₁ N₂) (hI : IInv W c₀ c)
    (hfe : c.nreg fE < J.right.model.W.n)
    (hroom : c.nreg ALLOC + faceLocK (c₀.nreg TLR) ≤ W) :
    IRS P W c₀ faceLoc c (faceLocK (c₀.nreg TLR)) (LocOut P J N₂ c) := by
  have hK := E.hK.fix hI
  obtain ⟨k0, -⟩ := hK
  have hNF := E.hNF₂
  obtain ⟨hmd, hmwf⟩ := E.md₂ hI
  have hNT := E.nt₂ hI
  have hNA := hNT.nfAt
  obtain_htab
  have hAc := hI.hA
  refine IRS.mono (K := (5500 * (c.nreg TLR + 1) + 9) + (1 + (6 + (7 + (21 + 14)))))
    (IRS.seq (auto locJ_irs hI E.hG E.hWh
      _
      _ hmd hmwf E.hP hNA hNF
      hfe (by
      grind [Core.Model.ProperPos, Model.param])) ?_)
    (by grind) fun _ h => h
  rintro c₁ hI₁ - - ⟨hj1, hl1, hl2, k1'⟩
  set j := c₁.nreg lJ with hjd
  rw [k0, key_vertex] at hl1 hl2
  have_keep1
  have hm2 : c₂.nmem = c.nmem := by grind
  have_c2NF
  rintro c₃ hI₃ - - hc3
  obtain ⟨v3A, v3SB⟩ := nbrHead_val c₂.nmem c₂.nreg hK₂.2.1 hK₂.2.2.2.1 hK₂.2.2.1
  have_c3r
  have_hjP
  have_c4AB
  have hsjl : ∀ p, p < N₂.arcs.length → sj N₂ p < N₂.arcs.length := fun p hp =>
    NFLoc.seq_lt hNF hp
  have_harcv
  rintro_c₅
  have_hm5
  have_hK₅
  obtain_v6SE
  refine_j
  · rw_hc6_3
  · rw_hc6_4
  · rw_hc6
  · rw_hc6_2
