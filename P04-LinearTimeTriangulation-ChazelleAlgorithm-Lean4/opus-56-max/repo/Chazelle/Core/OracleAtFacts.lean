module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.OracleAt
public import Chazelle.Core.OracleNodeSem

/-!
# Lemma 3.6 (WP-H), part 15: the memory facts of the query from the structure

From `QAt` (and the word bound `E ≤ W`, which holds since `E` is a word of memory): the facts
the RAM lemmas of the query use (`QMem`, `OrdOK`, `ChordMemOK`, `ChordTabOK`, `LocMemOK`,
`NodeMemOK`).
-/

namespace Chazelle.Core.OracleR

open OracleQ
open NFLoc (seq_lt seq_length)

@[expose] public section

variable {j W : ℕ}

variable {P : Polygon} {m : ℕ → ℕ} {O E : ℕ} {V : QV} {H : Host} {C : Chain} {N : NF}
  {B : OracleBook.BookData} {k : ℕ}

section
variable (h : QAt P m O E V H C N B k)
include h

theorem QAt.isNF : C.model.IsNF P.sheared N := h.canon.1

theorem QAt.nodeMem : NodeMemOK m V N :=
  ⟨h.nf, h.nAB, h.nRB, h.nSB, h.nLB, h.hA, h.pos⟩

/-- The ends of the arc records lie on walk edges. -/
theorem QAt.edges_lt (hj : j < N.arcs.length) :
    (N.arc j).s.edge < 2 * V.m + 7 ∧ (N.arc j).e.edge < 2 * V.m + 7 := by
  obtain_reg_2
  have hkey : ∀ w, C.model.ProperPos P.sheared P.sheared.n w →
      C.model.key P.sheared w < C.model.W.n → w.edge < 2 * V.m + 7 := by
    intro_w
    rw [show C.model.W.n = 2 * V.m + 7 by
        rw [walk_n, ← h.dm, h.desc.2.2.2.1]] at this
    exact_mod_cast this
  exact ⟨hkey _ hs harc.2.1, hkey _ he harc.2.2.2.1⟩

/-- **The memory facts of the scans** from the structure. -/
theorem QAt.qmem (hEW : E ≤ W) : QMem V m W := by
  have hm := h.nodeMem
  obtain ⟨reg, -, hA, -⟩ := NFLoc.isNF_arcs h.isNF
  have hAB := h.AB_TB
  have hTB := h.TB_le
  have hSB := h.SB_TB
  have hPOS := h.POS_le
  refine ⟨?_, fun j hj => ?_, fun v hv => ?_⟩
  · omega
  · obtain ⟨e1⟩ := h.edges_lt (by rw [← h.hA]; omega)
    refine ⟨by rw [arcSe_eq hm hj]; omega, by rw [arcEe_eq hm hj]; omega,
      (h.pos j hj).1, by grind⟩
  · have hvA : v < N.arcs.length := by rw [← h.hA]; omega
    have hj0 : nodeArc0 m V v = sj N v := by
      have := hm.nf.2.2.2.2.2.2.2.2.1 v (by rw [NFLoc.seq_length h.isNF]; omega)
      unfold nodeArc0 sj; rw [← hm.SB]; omega
    have hj0A : sj N v < N.arcs.length := NFLoc.seq_lt h.isNF hvA
    have hr : nodeReg m V v = N.rgi v := by
      have := (hm.nf.2.2.2.2.2.2.1 _ hj0A).1
      unfold nodeReg Core.NF.rgi; rw [hj0, ← hm.AB]; omega
    have hrR : N.rgi v < N.regions.length := (hA.1 _ hj0A).1
    obtain_hna
    have hna' : nodeNa m V v = (N.region (N.rgi v)).arcs.length := by
      unfold nodeNa; rw [hr, ← hm.RB]; omega
    obtain ⟨hr1, hr2⟩ := h.regs _ hrR
    have hls : nodeLs m V v = m (V.RB + 5 * N.rgi v + 1) := by grind [nodeLs]
    have h0 := hr2 0 (by
        have hmem := ((hA.2.2.2 _ hrR _).2 ⟨hj0A, rfl⟩)
        grind)
    refine ⟨by omega, by rw [hj0, ← h.hA] at *; omega, by omega, by omega,
      fun t ht => ⟨?_, by grind⟩⟩
    rw [show nodeArc m V v t = (N.region (N.rgi v)).arcs.getD t 0 by
        unfold nodeArc nodeLs; rw [hr, ← hm.RB, ← hm.LB]; grind, h.hA]
    exact ((hA.2.2.2 _ hrR _).1 (by grind)).1

theorem QAt.ordOK (hEW : E ≤ W) : OrdOK m V W := by
  have := h.ORD_le; have := h.RK_le; have := h.LAB_le
  exact ⟨by omega, h.ord_lt, h.ord_inj, h.ord_rk, h.ord_sorted, by omega, by omega, by omega⟩

theorem QAt.chordMem (hEW : E ≤ W) :
    ChordMemOK V m W := by
  have := h.TB_le
  exact ⟨h.tab, h.K_lt, h.CH_le, by omega, fun i hi => by have := h.CB_TB i hi; omega⟩

theorem QAt.chordTab (hEW : E ≤ W) :
    ChordTabOK V m W := by
  have := h.TB_le; have := h.CH_le
  exact ⟨h.ch_lt, by omega, fun i hi => by have := h.CB_TB i hi; omega⟩

/-- The chain descriptor copied into the model descriptor. -/
theorem QAt.mdDesc : ChainDescAt m (V.MD + 1) P.sheared H C := by
  obtain ⟨hH, hP, h1⟩ := h.desc
  have e := h.md
  have e0 := auto e 0; have e1 := auto e 1; have e2 := auto e 2
  have e3 := auto e 3; have e4 := auto e 4
  refine ⟨by grind, hP, by omega, ?_, ?_, ?_⟩
  all_goals grind

theorem QAt.modelDesc :
    ModelDescAt m V.MD P.sheared C.model :=
  Or.inl ⟨h.md0, H, C, h.mdDesc, rfl⟩

theorem QAt.modelDescWF : ModelDescWF P E m V.MD := by
  refine ⟨h.MD_le, fun _ => ⟨by have := h.MD_le; omega, fun H' C' hC' => ?_⟩⟩
  have hH := NFLoc.hostAt_unique hC'.1 h.mdDesc.1
  have hC := NFLoc.chain_eq_of_desc hC' h.mdDesc
  subst hH hC
  exact ⟨h.hostLen, h.hostWF, by rw [show m (V.MD + 1) = m V.D by have := auto h.md 0; omega]; exact h.host_le, h.s_lt⟩

/-- **The memory facts of double identification** from the structure. -/
theorem QAt.locMem (hEW : E ≤ W)
    (hW : hostWords P.n ≤ W) : LocMemOK P V m W C.model N := by
  obtain ⟨hMD, hwf⟩ := NFLoc.locChainWF_of h.modelDescWF hEW hW
  have hN := h.isNF
  have := h.TB_le; have := h.NB_TB; have := h.AB_TB; have := h.SB_TB
  refine ⟨h.modelDesc, Or.inl ⟨C, h.simple, rfl⟩, hMD, hwf, h.nf, hN, h.hA, fun j hj => ?_,
    h.tab, h.A_lt, by omega, by rw [h.nAB]; omega, by rw [h.nSB]; omega, by omega, by rw [h.hA, ← h.μ]; exact h.gOK.arcs_le⟩
  obtain ⟨-, -, -, reg, -, -, -, -, -, -, hpp⟩ := hN
  have := (hpp j hj).1
  rwa_n
