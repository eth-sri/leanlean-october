module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.OracleCostQ

/-!
# Lemma 3.6 (WP-H), part 26: the cost bounds of the query from the structure

From `QAt`: the scan of one node costs at most `NCof w` with `w = min(γ, 2 m + 7)`
(`nodeCost_le`: at most five arcs of at most `w + 11` walk edges); a cluster has at most `8 k²`
nodes (`clusSize_le`); the scan of `D*` costs at most `7 k² (NCof w + 6)` (`dstarCost_le`).
-/

namespace Chazelle.Core.OracleR

open OracleQ OracleBook

@[expose] public section

variable {u j : ℕ}

/-- The cost bound of the scan of one node. -/
def NCof (w : ℕ) : ℕ := 5 * (1132 * (w + 11) + 40) + 40

attribute [grind =] NCof

variable {P : Polygon} {m : ℕ → ℕ} {O E : ℕ} {V : QV} {H : Host} {C : Chain} {N : NF}
  {B : BookData} {k : ℕ}

section
variable (h : QAt P m O E V H C N B k)
include h

/-- The number of arcs of the region of a node, and its arcs. -/
theorem QAt.nodeNa_eq (hu : u < V.A) :
    nodeNa m V u = (N.region (N.rgi u)).arcs.length ∧ N.rgi u < N.regions.length ∧
      ∀ t, t < nodeNa m V u → nodeArc m V u t = (N.region (N.rgi u)).arcs.getD t 0 := by
  have hm := h.nodeMem
  obtain ⟨reg, -, hA, -⟩ := NFLoc.isNF_arcs h.isNF
  have huA : u < N.arcs.length := by rw [← h.hA]; omega
  have hj0A : sj N u < N.arcs.length := NFLoc.seq_lt h.isNF huA
  have hr : nodeReg m V u = N.rgi u := by
    have := (hm.nf.2.2.2.2.2.2.1 _ hj0A).1
    unfold nodeReg Core.NF.rgi; rw [show nodeArc0 m V u = sj N u by
                            have := hm.nf.2.2.2.2.2.2.2.2.1 u (by rw [NFLoc.seq_length h.isNF]; omega)
                            unfold nodeArc0 sj; rw [← hm.SB]; omega, ← hm.AB]; omega
  have hrR : N.rgi u < N.regions.length := (hA.1 _ hj0A).1
  obtain_hna
  have hna' : nodeNa m V u = (N.region (N.rgi u)).arcs.length := by
    unfold nodeNa; rw [hr, ← hm.RB]; omega
  refine ⟨hna', hrR, fun t ht => ?_⟩
  unfold nodeArc nodeLs; rw [hr, ← hm.RB, ← hm.LB]; grind

/-- The walk edges scanned for an arc record, from the normal form. -/
theorem QAt.arcLen_eq (hj : j < V.A) :
    arcLenM m V j = scanLenR N (2 * V.m + 7) N.arcs.length (arcPos m V j) ∧
      arcPos m V j < N.arcs.length := by
  obtain ⟨hpA, hpj⟩ := h.nodeMem.pos j hj
  refine ⟨?_, by rwa [← h.hA]⟩
  unfold scanLenR arcLenM lenOf
  rw [show sj N (arcPos m V j) = j from hpj, ← h.hA, arcSe_eq h.nodeMem hj, arcEe_eq h.nodeMem hj]

/-- **The cost of the scan of a node.** -/
theorem QAt.nodeCost_le (hP : C.P.Simple) :
    nodeCost m V u ≤ NCof (min (m (O + 2)) (2 * V.m + 7)) := by
  have_hC_4
  unfold nodeCost NCof
  split_ifs with hu
  swap
  · omega
  obtain ⟨hna, hrR, -⟩ := h.nodeNa_eq hu
  have h5 := auto region_arcs_le
  have hterm : ∀ i ∈ Finset.Ico 0 (nodeNa m V u),
      1132 * (arcLenM m V (nodeArc m V u i) + 1) + 40 ≤
        1132 * (min (m (O + 2)) (2 * V.m + 7) + 11) + 40 := by
    intro i hi
    rw [Finset.mem_Ico] at hi
    obtain ⟨e1, e2⟩ := h.arcLen_eq (((h.qmem le_rfl).node u hu).2.2.2.2 i hi.2).1
    obtain ⟨b1⟩ := auto scanLen_le
    grind
  unfold nodeCostFrom
  have := auto Finset.sum_le_card_nsmul
  rw [Nat.card_Ico, Nat.sub_zero, smul_eq_mul] at this
  have h5' : nodeNa m V u ≤ 5 := by omega
  have := Nat.mul_le_mul_right (1132 * (min (m (O + 2)) (2 * V.m + 7) + 11) + 40) h5'
  omega

/-- The flagged nodes are at most the length of the list of `D*`. -/
theorem QAt.flagged_le :
    ((Finset.range V.μ).filter fun v => m (V.FL + v) = 1).card ≤ V.nD := by
  classical
  calc ((Finset.range V.μ).filter fun v => m (V.FL + v) = 1).card
      ≤ ((Finset.range V.nD).image fun i => m (V.DL + i)).card := by
        apply Finset.card_le_card
        intro v hv
        rw [Finset.mem_filter, Finset.mem_range] at hv
        obtain ⟨i⟩ := h.dl_all v hv.1 hv.2
        grind
    _ ≤ (Finset.range V.nD).card := Finset.card_image_le
    _ = V.nD := Finset.card_range _

/-- **A cluster has at most `8 k²` nodes.** -/
theorem QAt.clusSize_le (l : ℕ) : clusSize m V l ≤ 8 * k ^ 2 := by
  classical
  unfold clusSize
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.range V.μ).filter fun u => lab m V u = l) fun v => m (V.FL + v) = 1
  have h1 : (((Finset.range V.μ).filter fun u => lab m V u = l).filter
      fun v => m (V.FL + v) = 1).card ≤ V.nD := by
    refine le_trans (Finset.card_le_card ?_) h.flagged_le
    grind
  have h2 : (((Finset.range V.μ).filter fun u => lab m V u = l).filter
      fun v => ¬ m (V.FL + v) = 1).card ≤ k ^ 2 := by
    refine le_trans (Finset.card_le_card ?_) (h.clus l)
    grind [lab]
  have := h.nD_le
  omega

/-- **The cost of the scan of `D*`.** -/
theorem QAt.dstarCost_le (hP : C.P.Simple) :
    dstarCost m V ≤ 7 * k ^ 2 * (NCof (min (m (O + 2)) (2 * V.m + 7)) + 6) + 4 := by
  unfold dstarCost dstarCostFrom
  have := Finset.sum_le_card_nsmul (Finset.Ico 0 V.nD) (fun t => nodeCost m V (m (V.DL + t)) + 6)
    (NCof (min (m (O + 2)) (2 * V.m + 7)) + 6) fun t _ => by
      grind [nodeCost_le]
  rw [Nat.card_Ico, Nat.sub_zero, smul_eq_mul] at this
  have := Nat.mul_le_mul_right (NCof (min (m (O + 2)) (2 * V.m + 7)) + 6) h.nD_le
  omega
