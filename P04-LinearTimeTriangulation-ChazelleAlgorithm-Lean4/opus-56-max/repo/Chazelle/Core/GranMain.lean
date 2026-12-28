module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.GranCost
public import Chazelle.Core.GranRamLoop

/-!
# WP-F, part 19: the main path

`mainStmt = initStmt; loopStmt; outStmt` (`main_exec`): from a nonempty γ-semigranular submap
with degrees `≤ D`, the chord list of a γ-granular submap with degrees `≤ D` is written below the
allocator, ready for the construction of its normal form.
-/

namespace Chazelle.Core.Gran

open Machine Programs

@[expose] public section

variable {W MD NFH D γ : ℕ}

/-- Initialisation, worklist, output. -/
def mainStmt : Stmt := initStmt ;; loopStmt ;; outStmt

theorem wrS_loop : wrS Bbody loopStmt = true := by
  exact wrS_body

theorem natOnly_loop : natOnly loopStmt = true := by decide

theorem natOnly_out : natOnly outStmt = true := by decide

set_option maxHeartbeats 2000000 in
/-- **The main path.** -/
theorem main_exec {P : Polygon} {c : Config} (hw : WordsBounded W c)
 {M : Model} {N : NF}
    (h0 : c.nreg 90000 = MD) (h1 : c.nreg 90001 = NFH) (h2 : c.nreg 90002 = D)
    (h3 : c.nreg 90003 = γ) (hG : P.GoodEnv) (hWh : hostWords P.n ≤ W)
    (hwf : ModelDescWF P (c.nreg ALLOC) c.nmem MD) (hMD : ModelDescAt c.nmem MD P.sheared M)
    (hGM : M.GoodModel) (hNW : NFWithin c.nmem NFH (c.nreg ALLOC) N) (hNF : M.IsNF P.sheared N)
    (hne : (N.F M P.sheared).Nonempty)
    (hdeg : M.DegLe (N.F M P.sheared) D) (hsemi : M.Semigranular (N.F M P.sheared) γ)
    (hroom : c.nreg ALLOC + costMain N.nChords N.arcs.length N.nRegions D ≤ W) :
    ∃ c' k L, Exec P W mainStmt c c' k ∧ k ≤ costMain N.nChords N.arcs.length N.nRegions D ∧
      c'.nreg 90000 = MD ∧ c'.nreg 90002 = D ∧ c'.nreg 90095 = L.length ∧
      L.length ≤ N.nChords ∧
      ChordListAt c'.nmem (c'.nreg 90028) L ∧ c'.nreg 90028 + 3 * L.length ≤ c'.nreg ALLOC ∧
      M.ChordTriplesOK P.sheared L ∧ lset M P.sheared L ⊆ N.F M P.sheared ∧
      M.DegLe (lset M P.sheared L) D ∧ M.Granular (lset M P.sheared L) γ ∧
      GF (c.nreg ALLOC) c c' k := by
  obtain ⟨reg, hRC, hCS, -, hRO, -⟩ := hNF.2.2.2
  have hK1 : 1 ≤ N.nChords := by
    obtain_x
    omega
  have hroomI := room_le N.nChords N.arcs.length N.nRegions D
  obtain ⟨c₈, k₈, e₈, hk₈, hMS, hI, hE, hDim, r52, r00, -, r02, -, r10, r13, r28, hal, G₈⟩ :=
    auto init_exec
  set_E
  set K := N.nChords with hKd
  -- the worklist
  obtain ⟨c₉, k₉, st', e₉, hk₉, hMS', hI', htop, hR₉⟩ := loop_exec (P := P) hE hMS hI hDim
    le_rfl r52
  have FS₉ := exec_frameS e₉ wrS_loop
  have hNA := nf_areas hNW
  set CB := c.nmem (NFH + 3) with hCBd
  have hCB : CB + 5 * K ≤ c.nreg ALLOC := by
    have := auto hNA.2.1 (K - 1)
    omega
  have hd0 : d.b0 = c.nreg ALLOC := rfl
  have hdK : d.K = K := rfl
  have hLB : d.oList + 3 * K = d.oEnd := rfl
  have hoL : K ≤ d.oList := by
    simp only [hd, dmOf, Dm.oList, Dm.oTmp, Dm.oStk, Dm.oPz, Dm.oEg, Dm.oPrv, Dm.oNxt, Dm.oCnt,
      Dm.oEx]
    omega
  have hbase := hDim.base
  have hOE : OutEnv W K CB (c.nreg ALLOC + d.oList) (c.nreg ALLOC) N st'.live c₉ :=
    { r30 := hMS'.cst.bLive
      r19 := hMS'.cst.one
      r21 := hMS'.cst.two
      r10 := by grind
      hlive := fun u hu => hMS'.enc.live u hu
      hl01 := fun u hu => hI'.live01 u hu
      hrec := fun u hu => by
        have hr := (hNW.nfAt.2.2.2.2.2.1 u hu)
        refine_script
        · rwd [hMS'.low]; grind
        · rwd [hMS'.low]; grind
        · rwd [hMS'.low]; grind
      hCB := by omega
      hb0 := by omega
      hW := by omega }
  obtain ⟨c₁₀, k₁₀, e₁₀, hk₁₀, r95, hlist, hmem, FS₁₀⟩ := auto out_exec (P := P) hMS'.wb
  have q28 : c₁₀.nreg 90028 = c.nreg ALLOC + d.oList := by
    rwd [FS₁₀.1, hR₉, r28]
  have qA : c₁₀.nreg ALLOC = c₈.nreg ALLOC := by
    rwd [FS₁₀.1, hR₉]
  obtain ⟨hFeq, hok⟩ := outList_ok (st := st') hE
  obtain ⟨hgran, hdg⟩ := hI'.final hE htop
  have hlset : lset M P.sheared (outList N st'.live K) = st'.F E := hFeq
  have hlen := outList_length_le N st'.live K
  refine ⟨c₁₀, _, outList N st'.live K, e₈ ;; e₉ ;; e₁₀, ?_, ?_, ?_, r95, hlen,
    by grind, by omega, hok, ?_, ?_, ?_,
    (G₈.trans ((auto GF.of_nat e₉ natOnly_loop wrS_loop
      _
      fun a ha => by rw [hMS'.low a ha, hMS.low a ha]).trans (auto GF.of_nat e₁₀ natOnly_out wrS_outStmt))).mono le_rfl⟩
  · have hm : st0 E d c₈.nmem = initSt E _ _ _ _ := rfl
    have hED : E.D = D := rfl
    rw [show (st0 E d c₈.nmem).meas E = K + (D + 1) * K by
        rfl, hED] at hk₉
    grind
  · rwd [FS₁₀.1, hR₉, r00]
  · rwd [FS₁₀.1, hR₉, r02]
  · rw [hlset]; exact St.F_sub
  · rwa [hlset]
  · rwa [hlset]
