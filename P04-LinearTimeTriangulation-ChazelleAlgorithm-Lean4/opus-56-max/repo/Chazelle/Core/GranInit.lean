module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.GranInitB

/-!
# WP-F, init part 15: the initial machine state

`initStmt = initA; initB` reaches a machine state `MS` of the initial state `initSt` of the
worklist, which satisfies the invariant (`init_exec`), for the environment `envOf` of the run and
the layout `dmOf K A R D b0` at the entry allocator `b0`.
-/

namespace Chazelle.Core.Gran

open Machine Programs

@[expose] public section

variable {W MD NFH D γ : ℕ}

/-- **The initialisation.** -/
def initStmt : Stmt := .seq initA initB

/-- The cost of the initialisation. -/
def costInit (K A R D : ℕ) : ℕ :=
  costA K A R D + (6052 * A + K * (2 * NFLoc.locCost 5100 A + 32) + 12)

attribute [grind =] costInit

/-- The initial state read from the memory after the initialisation. -/
noncomputable def st0 (E : Env) (d : Dm) (m : ℕ → ℕ) : St :=
  initSt E (rdArr m (d.b0 + d.oNd0)) (rdArr m (d.b0 + d.oNd1)) (rdArr m (d.b0 + d.oEg))
    (rdArr m (d.b0 + d.oPz))

theorem init_exec {P : Polygon} {c : Config} (hw : WordsBounded W c)
 {M : Model} {N : NF} {reg : ℕ → Set Point}
    (h0 : c.nreg 90000 = MD) (h1 : c.nreg 90001 = NFH) (h2 : c.nreg 90002 = D)
    (h3 : c.nreg 90003 = γ) (hG : P.GoodEnv) (hWh : hostWords P.n ≤ W)
    (hwf : ModelDescWF P (c.nreg ALLOC) c.nmem MD) (hMD : ModelDescAt c.nmem MD P.sheared M)
    (hGM : M.GoodModel) (hNW : NFWithin c.nmem NFH (c.nreg ALLOC) N) (hNF : M.IsNF P.sheared N)
    (hRC : RegionCorr M P.sheared N reg) (hCS : ChordSidesOK M P.sheared N reg)
    (hRO : RegionsOK M P.sheared N reg) (hne : (N.F M P.sheared).Nonempty)
    (hdeg : M.DegLe (N.F M P.sheared) D) (hsemi : M.Semigranular (N.F M P.sheared) γ)
    (hroom : c.nreg ALLOC + (dmOf N.nChords N.arcs.length N.nRegions D 0).oEnd +
      N.nChords * (2 * NFLoc.locCost 5100 N.arcs.length + 30) ≤ W) :
    ∃ c' k, Exec P W initStmt c c' k ∧ k ≤ costInit N.nChords N.arcs.length N.nRegions D ∧
      MS W (envOf M P N reg γ D (c.nmem MD) (c.nmem (MD + 3)))
        (dmOf N.nChords N.arcs.length N.nRegions D (c.nreg ALLOC)) (c.nreg ALLOC) c.nmem c'
        (st0 (envOf M P N reg γ D (c.nmem MD) (c.nmem (MD + 3)))
          (dmOf N.nChords N.arcs.length N.nRegions D (c.nreg ALLOC)) c'.nmem) ∧
      Inv (envOf M P N reg γ D (c.nmem MD) (c.nmem (MD + 3)))
        (st0 (envOf M P N reg γ D (c.nmem MD) (c.nmem (MD + 3)))
          (dmOf N.nChords N.arcs.length N.nRegions D (c.nreg ALLOC)) c'.nmem) ∧
      (envOf M P N reg γ D (c.nmem MD) (c.nmem (MD + 3))).Good ∧
      DimOK (envOf M P N reg γ D (c.nmem MD) (c.nmem (MD + 3)))
        (dmOf N.nChords N.arcs.length N.nRegions D (c.nreg ALLOC)) W ∧
      c'.nreg 90052 = 0 ∧ c'.nreg 90000 = MD ∧ c'.nreg 90001 = NFH ∧ c'.nreg 90002 = D ∧
      c'.nreg 90003 = γ ∧ c'.nreg 90010 = N.nChords ∧ c'.nreg 90013 = c.nmem (NFH + 3) ∧
      c'.nreg 90028 =
        c.nreg ALLOC + (dmOf N.nChords N.arcs.length N.nRegions D (c.nreg ALLOC)).oList ∧
      c.nreg ALLOC + (dmOf N.nChords N.arcs.length N.nRegions D (c.nreg ALLOC)).oEnd ≤
        c'.nreg ALLOC ∧
      GF (c.nreg ALLOC) c c' k := by
  obtain ⟨c₅, k₅, e₅, hk₅, I₅, G₅⟩ := auto initA_exec hw h0 h1 h2 h3 hWh hwf hMD hNW hNF hRC
    hRO hdeg _ (by
      obtain_x
      omega) (by rw [nRegions_eq hNF (walkAx_of_goodModel hGM)]; omega)
  obtain ⟨c₈, k₈, e₈, hk₈, I₈, G₈⟩ := initB_exec I₅ hG hWh hwf hMD hGM hNW hNF hne
    (by rw [I₅.alloc]; show c.nreg ALLOC + (dmOf N.nChords N.arcs.length N.nRegions D 0).oEnd + _ ≤ W
        omega)
  set_E
  set st := st0 E d c₈.nmem with hst
  have hE : E.Good := auto envOf_good
  have hEnd : d.oEnd = (dmOf N.nChords N.arcs.length N.nRegions D 0).oEnd := rfl
  refine ⟨c₈, _, .seq e₅ e₈, ?_, ⟨I₈.wb, Cst.of_bases I₈.bases I₈.r14 (by rw [I₈.r18, envOf_sz hMD]) I₈.r19
      I₈.r20 I₈.r21, by
      refine ⟨fun i hi => (I₈.live i hi).1, fun i hi => (I₈.live i hi).2.1,
        fun i hi => (I₈.live i hi).2.2, fun i _ => rfl, fun i _ => rfl,
        fun x hx => (I₈.cls x hx).1, fun x hx => (I₈.cls x hx).2.1,
        fun x hx => (I₈.cls x hx).2.2.1, fun x t hx ht => (I₈.cls x hx).2.2.2 t ht,
        I₈.cnt, fun j hj => (I₈.ring j hj).1, fun j hj => (I₈.ring j hj).2.1,
        fun j _ => rfl, fun j _ => rfl, I₈.stk⟩, I₈.r50, I₈.r51, I₈.mem⟩, Inv.init hE ⟨I₈.nd0, I₈.nd1, fun j hj => (I₈.ring j hj).2.2.1,
          fun j hj => ⟨(I₈.ring j hj).2.2.2.1, (I₈.ring j hj).2.2.2.2⟩⟩ hdeg hsemi, hE, ⟨rfl, rfl, rfl, rfl, by show c.nreg ALLOC + d.oEnd ≤ W; omega, by rw [envOf_sz hMD]; exact auto szOf_le,
      by grind⟩,
    I₈.r52, I₈.r00, I₈.r01, I₈.r02, I₈.r03, I₈.r10, I₈.r13, I₈.r28, I₈.alloc,
    (G₅.trans G₈).mono le_rfl⟩
  grind
