module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.OracleRamNode

/-!
# Lemma 3.6 (WP-H), part 13: the points scanned for a node are its `nodeScan`

`nodePts_eq`: with the normal form in memory (`NodeMemOK`: the layout `NFAt`, the bases of its
areas, and the inverse `POS` of the arc-sequence table), the points the program scans for node
`v` (`OracleR.nodePts`) are the scanned points of the node in the sense of the correctness proof
(`OracleQ.nodeScan`).
-/

namespace Chazelle.Core

@[expose] public section

open Set OracleQ OracleR

namespace OracleQ

variable {j : ℕ}

/-- **The normal form in memory, as the scans read it.** -/
structure NodeMemOK (m : ℕ → ℕ) (V : QV) (N : NF) : Prop where
  nf : NFAt m V.NB N
  AB : m (V.NB + 4) = V.AB
  RB : m (V.NB + 5) = V.RB
  SB : m (V.NB + 6) = V.SB
  LB : m (V.NB + 7) = V.LB
  A : V.A = N.arcs.length
  pos : ∀ j, j < V.A → m (V.POS + j) < V.A ∧ N.seq.getD (m (V.POS + j)) 0 = j

variable {C : Chain} {Q : Polygon} {N : NF} {m : ℕ → ℕ} {V : QV}

section
variable (hm : NodeMemOK m V N) (hj : j < V.A)
include hm hj

theorem arcSe_eq :
    arcSe m V j = (N.arc j).s.edge := by
  have := (hm.nf.2.2.2.2.2.2.1 j (by grind [NodeMemOK.A])).2.1
  grind [NodeMemOK.AB, arcSe]

theorem arcEe_eq :
    arcEe m V j = (N.arc j).e.edge := by
  have := (hm.nf.2.2.2.2.2.2.1 j (by grind [NodeMemOK.A])).2.2.2.1
  grind [NodeMemOK.AB, arcEe]

end

section
variable (hN : C.model.IsNF Q N) (hP : C.P.Simple) (hm : NodeMemOK m V N) (hVm : V.m = C.m)
include hN hP hm hVm

/-- **The points scanned for an arc record** are the scanned points of its spine position. -/
theorem arcPts_eq
    (hj : j < V.A) :
    arcPts m V C j = scanSet C Q N (arcPos m V j) := by
  obtain ⟨hpA, hpj⟩ := hm.pos j hj
  have hnW : C.model.W.n = 2 * V.m + 7 := by rw [walk_n, hVm]
  have hsj : sj N (arcPos m V j) = j := hpj
  ext x
  rw [mem_scanSet_iff, scanLen_eq C Q N hN hP (by grind [arcPos, NodeMemOK.A])]
  unfold arcPts scanned
  simp only [mem_ofPred_eq]
  have hlen : scanLenR N C.model.W.n N.arcs.length (arcPos m V j) = arcLenM m V j := by
    unfold scanLenR arcLenM lenOf
    rw [hsj, hnW, ← hm.A, arcSe_eq hm hj, arcEe_eq hm hj]
  have hidx : ∀ k, scanIdx C.model.W.n N (arcPos m V j) k =
      scanW (2 * V.m + 7) (arcSe m V j) k := by
    intro k; unfold scanIdx scanW; grind [arcSe_eq]
  grind

/-- **The points scanned for a node are its `nodeScan`.** -/
theorem nodePts_eq
    (v : ℕ) : nodePts m V C v = nodeScan C Q N v := by
  obtain_reg_3
  have hsl := NFLoc.seq_length hN
  ext x
  simp only [nodePts, nodeScan, mem_ofPred_eq]
  rw [← hm.A]
  by_cases hv : v < V.A
  swap
  · omega
  have hvA : v < N.arcs.length := by grind [NodeMemOK.A]
  -- the region of the node
  have hj0 : nodeArc0 m V v = sj N v := by
    have := auto hm.nf.2.2.2.2.2.2.2.2.1 v
    grind [sj, nodeArc0, NodeMemOK.SB]
  have hj0A : sj N v < N.arcs.length := NFLoc.seq_lt hN hvA
  have hr : nodeReg m V v = N.rgi v := by
    have := (hm.nf.2.2.2.2.2.2.1 _ hj0A).1
    grind [Core.NF.rgi, NodeMemOK.AB, nodeReg]
  have hrR : N.rgi v < N.regions.length := (hA.1 _ hj0A).1
  obtain_hna
  have hna' : nodeNa m V v = (N.region (N.rgi v)).arcs.length := by
    grind [NodeMemOK.RB, nodeNa]
  have hls : ∀ t, t < (N.region (N.rgi v)).arcs.length →
      nodeArc m V v t = (N.region (N.rgi v)).arcs.getD t 0 := by
    grind [NodeMemOK.RB, nodeArc, NodeMemOK.LB, nodeLs]
  have hmemR := hA.2.2.2 _ hrR
  constructor
  · rintro ⟨-, t, ht, hx⟩
    refine ⟨hv, ?_⟩
    rw [hna'] at ht
    rw [hls t ht] at hx
    set j := (N.region (N.rgi v)).arcs.getD t 0 with hj
    have hjmem : j ∈ (N.region (N.rgi v)).arcs := by
      grind
    have hjA' : j < V.A := by grind [NodeMemOK.A]
    obtain ⟨hpA, hpj⟩ := hm.pos j hjA'
    refine ⟨arcPos m V j, hpA, ?_, ?_⟩
    · show (N.arc (N.seq.getD (m (V.POS + j)) 0)).reg = N.rgi v
      grind
    grind [arcPts_eq]
  · rintro ⟨-, p, hp, hrp, hx⟩
    refine ⟨hv, ?_⟩
    have hpN : p < N.arcs.length := by grind [NodeMemOK.A]
    set j := sj N p with hj
    have hjA : j < N.arcs.length := NFLoc.seq_lt hN hpN
    have hjA' : j < V.A := by grind [NodeMemOK.A]
    obtain ⟨t⟩ := List.getElem_of_mem ((hmemR j).2 ⟨hjA, hrp⟩)
    obtain ⟨hpA, hpj⟩ := hm.pos j hjA'
    have hpp : arcPos m V j = p := sj_inj hN (by grind [arcPos, NodeMemOK.A]) hpN hpj
    grind [arcPts_eq]
