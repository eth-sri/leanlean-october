module

public import PottsDiscontinuity.TorusTopology.ClusterVerticalValues

/-! U counts positive winding with multiplicity. Positive-winding loops belong
to different original primal clusters, by the degree-two conservation law. -/

@[expose] public section

open Finset PottsDiscontinuity.SixVertex
namespace PottsDiscontinuity.TorusTopology
open Torus TorusLoops
open scoped Classical
variable {N M : ℕ}
noncomputable section

/-- The loops with strictly positive signed vertical winding. -/
def positiveVerticalLoops (hN : Even N) (hM : Even M) (j : Fin M) (A : RCConfig N M) :
    Finset (Loop hN hM (rcSmoothing A)) :=
  univ.filter fun q => 0 < loopVertical _ _ (checkerArrows_compatible hN hM _) j q

/-- The phase slots of all positive loops, with their actual winding multiplicity. -/
abbrev VerticalPhaseIndex (hN : Even N) (hM : Even M) (j : Fin M) (A : RCConfig N M) :=
  Σ q : (positiveVerticalLoops hN hM j A),
    Fin (loopVertical _ _ (by grind) j q.val).toNat

lemma sum_vertical_winding_zero (hN : Even N) (hM : Even M) (j : Fin M) (A : RCConfig N M) :
    (∑ q : Loop hN hM (rcSmoothing A),
      loopVertical _ _ (checkerArrows_compatible hN hM (rcSmoothing A)) j q) = 0 := by
  let : Fintype (diamondOpenGraph hN hM true A).ConnectedComponent := Fintype.ofFinite _
  rw [← univ.sum_fiberwise (loopPrimalCluster hN hM A)
    _]
  simp_all [sum_vertical_winding_at_cluster_zero]

/-- Positive winding, summed with multiplicity, is exactly U. -/
theorem sum_positive_vertical_winding_eq_U
    (hN : Even N) (hM : Even M) (j : Fin M) (A : RCConfig N M) :
    (∑ q ∈ positiveVerticalLoops hN hM j A,
      (loopVertical _ _ (checkerArrows_compatible hN hM (rcSmoothing A)) j q).toNat) =
        rcVerticalWinding hN hM j A := by
  have hid (z : ℤ) : z.natAbs+z = 2*z.toNat := by
    omega
  have hs := Finset.sum_congr (s₁ := (univ : Finset (Loop hN hM _))) rfl
    fun q _ => hid (loopVertical _ _ (checkerArrows_compatible hN hM (rcSmoothing A)) j q)
  rw [Finset.sum_add_distrib,sum_vertical_winding_zero,add_zero,← Finset.mul_sum] at hs
  have hnat : verticalMass _ _ (checkerArrows_compatible hN hM (rcSmoothing A)) j =
      2 * ∑ q : Loop hN hM (rcSmoothing A),
        (loopVertical _ _ (by grind) j q).toNat := by
    exact_mod_cast hs
  grind [two_mul_verticalWindingCount, rcVerticalWinding, positiveVerticalLoops, Finset.sum_filter]

/-- The number of phase slots is U, including all multiple windings. -/
theorem card_verticalPhaseIndex (hN : Even N) (hM : Even M) (j : Fin M) (A : RCConfig N M) :
    Fintype.card (VerticalPhaseIndex hN hM j A) = rcVerticalWinding hN hM j A := by
  grind [Fintype.card_sigma, Fintype.card_fin, Finset.sum_coe_sort, sum_positive_vertical_winding_eq_U]

lemma width_pos_of_loop (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (q : Loop hN hM (rcSmoothing A)) : 0 < N := by
  induction q using Quotient.inductionOn with
  | h d => grind

/-- Distinct positive-winding loops are incident to distinct primal clusters. -/
theorem positive_vertical_loops_primalCluster_injective
    (hN : Even N) (hM : Even M) (j : Fin M) (A : RCConfig N M) :
    Function.Injective fun q : positiveVerticalLoops hN hM j A => loopPrimalCluster hN hM A q.val := by
  intro q r hqr
  by_contra hne
  have hq := (Finset.mem_filter.1 q.property).2
  have hr := (Finset.mem_filter.1 r.property).2
  let c := loopPrimalCluster hN hM A q.val
  let S := univ.filter fun t =>
    loopPrimalCluster hN hM A t=c ∧
      loopVertical _ _ (by grind) j t ≠ 0
  have hsub : S ⊆ (windingLoopSet hN hM ⟨0,width_pos_of_loop hN hM A q.val⟩ j A).filter
      fun t => loopPrimalCluster hN hM A t=c := by
    grind [windingLoopSet]
  have hcard : S.card ≤ 2 := (Finset.card_le_card hsub).trans
    (by simp_all [windingLoops_per_primalCluster_le_two])
  have hpair : ({q.val,r.val}) ⊆ S := by
    grind
  have hc : ({q.val,r.val} : Finset _).card=2 := by grind
  have he : S={q.val,r.val} := by grind [Finset.eq_of_subset_of_card_le]
  have hsum : ∑ t ∈ S,
      loopVertical _ _ (by grind) j t = 0 := by
    have hS : S = (univ.filter fun t => loopPrimalCluster hN hM A t=c).filter
        fun t => loopVertical _ _ (by grind) j t ≠ 0 := by
      grind
    rw [hS,Finset.sum_filter_ne_zero]
    simp_all [sum_vertical_winding_at_cluster_zero]
  grind

end
end PottsDiscontinuity.TorusTopology
