module

public import Chazelle.Auto
public import Chazelle.Core.SweepIoS0CandQMath

/-!
# The sweep RAM (WP-D), answers: the side-0 stop and table candidates of a query, part 1

* `compl_of`: the completeness clauses of `S0CandSpec` (stop records and regular table entries
  at the query position) follow from the completeness of the slot read: for the log record of
  the query position with a flagged slot, the parameter of every candidate origin is offered.
* The program `candQ ls` (with the binary search `ls` of `LSearchSpec`): search the query
  position in the log, check that the record found has that position (`callOff`, both bits `0`),
  read the slot of the query direction and offer its origin (`offerF`, tag `1`).
-/

namespace Chazelle.Core.SweepIo

namespace S0C

open Set Machine Machine.Stmt Programs SweepRam Sweep
open Chazelle.Visibility (rayPt rayPt_fst rayPt_snd)

@[expose] public section

variable {P : Polygon} {W : ℕ} {X : MemCtx} {Ok : Polygon → Model → Prop} {J : Merge.Junction}
  {H : Host} {N₁ N₂ : NF} {E : ℕ} {c₀ : Config}

/-- **The completeness clauses** from the completeness of the slot read. -/
theorem compl_of (hA : AEnv P W X Ok J H N₁ N₂ E c₀) (hX : AuxCore P J N₂ c₀) {z : Point}
    {zp zh d : ℕ} {L' : Set ℝ}
    (harr : Arrival J.whole.model.W z (-dirOf d) zp
      (J.whole.model.param P.sheared ⟨zp, zh⟩))
    (H : ∀ i, i < rd c₀ bSweep 301 → c₀.nmem (rd c₀ bSweep 300 + 7 * i) = zp →
      J.whole.model.param P.sheared (logPos c₀.nmem (rd c₀ bSweep 300) i) =
        J.whole.model.param P.sheared ⟨zp, zh⟩ →
      c₀.nmem (slotA (c₀.nreg sB) i (qS d)) = 1 →
      ∀ o τ, CandAt J o (dS (qS d)) z → 0 < τ → o = rayPt z (dirOf d) τ →
        τ ∈ L') :
    (∀ rs, rs.length = rd c₀ bSweep 201 →
      StopRecsAt c₀.nmem (rd c₀ bSweep 200) rs →
      ∀ r ∈ rs, r.1 = zp →
        J.whole.model.param P.sheared ⟨r.1, r.2.1⟩ =
          J.whole.model.param P.sheared ⟨zp, zh⟩ →
        dirOf r.2.2.2.2 = -dirOf d →
        ∀ τ, 0 < τ → stopOrig J P.sheared N₂ r.2.2.1 r.2.2.2.1 r.2.2.2.2 =
          rayPt z (dirOf d) τ → τ ∈ L') ∧
    (∀ j, j < 2 * N₂.nChords →
      tabOf J P.sheared c₀.nmem (rd c₀ bSweep 302) j =
        some (zp, J.whole.model.param P.sheared ⟨zp, zh⟩) →
      endDir j = -dirOf d → J.endOrigin P.sheared N₂ j ∈ J.right.set →
      J.endOrigin P.sheared N₂ j ≠ J.shared → J.endOrigin P.sheared N₂ j ≠ J.right.top →
      ∀ τ, 0 < τ → J.endOrigin P.sheared N₂ j = rayPt z (dirOf d) τ → τ ∈ L') := by
  refine ⟨fun rs hrsl hrs r hr hr1 hr2 hdir τ hτ ho => ?_,
    fun j hj hT hdir hv1 hv2 hv3 τ hτ ho => ?_⟩
  · obtain ⟨i⟩ := auto stop_match
    grind [dirOf, dS, logPos]
  · obtain ⟨i⟩ := tab_match hA hX harr hj hT ⟨hv1, hv2, hv3⟩
    grind [endDir, dirOf, dS, logPos]

/-! ## Registers and program -/

def kA : ℕ := sw 4100
def kE : ℕ := sw 4101
def kH : ℕ := sw 4102
def kO : ℕ := sw 4104
def kS : ℕ := sw 4106
def kF : ℕ := sw 4107
def kPe : ℕ := sw 4108
def kPh : ℕ := sw 4109
def kPo : ℕ := sw 4110

attribute [grind =] kA kE kH kO kS kF kPe kPh kPo

/-- Copy the query position to the target registers of the search. -/
def cIn : List Instr := [.copyN lsxE zP, .copyN lsxH zPh]

/-- The key of the log record found. -/
def cAddr : List Instr :=
  [.copyN kA (sw 300), .addN kA kA lsI, .addN kA kA lsI, .addN kA kA lsI, .addN kA kA lsI,
    .addN kA kA lsI, .addN kA kA lsI, .addN kA kA lsI, .loadN kE kA, .addN kA kA K1, .loadN kH kA]

/-- The address of the slot of the log record found (east). -/
def cSlot : List Instr :=
  [.copyN kS sB, .addN kS kS lsI, .addN kS kS lsI, .addN kS kS lsI, .addN kS kS lsI,
    .addN kS kS lsI, .addN kS kS lsI]

/-- The slot of the query direction: west (`+ 3`) for the direction code `1`. -/
def cDir : Stmt := .ifLtN qD K1 .skip (.ifLtN K1 qD .skip (.instr (.addN kS kS K3)))

/-- Read the slot. -/
def cRead : List Instr :=
  [.loadN kF kS, .addN kS kS K1, .loadN kPe kS, .addN kS kS K1, .loadN kPh kS]

/-- Offer the origin of a flagged slot. -/
def cOffer : Stmt := .ifLtN K0 kF (offerF accA (sw 21) kPe kPh K1 qD (sw 34) kPo) .skip

/-- The slot part. -/
def cHit : Stmt := block cSlot ;; cDir ;; block cRead ;; cOffer

/-- The check of the record found and the slot part. -/
def cCheck : Stmt :=
  block cAddr ;; callOff (sw 2) kE kH lsxE lsxH (sw 40) kO ;;
    .ifLtN K0 kO .skip (.ifLtN K0 (kO + 1) .skip cHit)

/-- **The per-query procedure** (with the binary search `ls`). -/
def candQ (ls : Stmt) : Stmt :=
  block cIn ;; ls ;; .ifLtN lsI (sw 301) cCheck .skip
