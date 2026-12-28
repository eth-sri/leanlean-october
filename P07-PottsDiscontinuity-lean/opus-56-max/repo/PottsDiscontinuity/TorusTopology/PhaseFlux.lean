module

public import PottsDiscontinuity.Torus.DiamondIntersectionLocality
public import PottsDiscontinuity.Torus.DiamondSeamWinding

/-! Conserved seam flux splits equally among the modular phases. Each phase
of a chain winding b times has nonzero flux; this retains integer multiplicity. -/

@[expose] public section

open Finset PottsDiscontinuity.SixVertex
namespace PottsDiscontinuity.TorusTopology
open Torus
open scoped Classical
variable {N M b : ℕ}
noncomputable section

/-- Signed chain flux across the horizontal seam from a specified vertex phase. -/
def phaseFlux (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (g : FaceVertex N M true → ZMod b) (k : ZMod b) (f : OpenDiamondEdge A → ℚ) : ℚ :=
  ∑ e with e.val.2.val=0 ∧ g (faceEndpoint hN hM true e.val false)=k, f e

/-- Conservation gives the same seam flux at adjacent phases. -/
theorem phaseFlux_successor_eq
    (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (c : (diamondOpenGraph hN hM true A).ConnectedComponent)
    (g : FaceVertex N M true → ZMod b)
    (hg : ∀ e : OpenDiamondEdge A, diamondEdgeCluster hN hM A e=c →
      g (faceEndpoint hN hM true e.val true)-g (faceEndpoint hN hM true e.val false) =
        if e.val.2.val=0 then -1 else 0)
    (f : diamondCycleSpace hN hM A) (hs : SupportedOnDiamondCluster hN hM A c f)
    (k : ZMod b) : phaseFlux hN hM A g (k+1) f.val = phaseFlux hN hM A g k f.val := by
  let P : FaceVertex N M true → ℚ := fun u => if g u=k then 1 else 0
  have hp := diamondBoundary_pairing hN hM A P f.val
  rw [f.property] at hp
  simp only [Pi.zero_apply,mul_zero,Finset.sum_const_zero] at hp
  have hterm (e : OpenDiamondEdge A) :
      diamondCoboundary hN hM A P e * f.val e =
        (if e.val.2.val=0 ∧ g (faceEndpoint hN hM true e.val false)=k+1 then f.val e else 0) -
        (if e.val.2.val=0 ∧ g (faceEndpoint hN hM true e.val false)=k then f.val e else 0) := by
    by_cases hc : diamondEdgeCluster hN hM A e=c
    · grind [diamondCoboundary_apply]
    rw [hs e hc]
    simp
  apply sub_eq_zero.1
  unfold phaseFlux
  simp  [Finset.sum_filter]
  rw [← Finset.sum_sub_distrib]
  grind

/-- There are b equal phase fluxes; a total winding b makes each equal -1. -/
theorem phaseFlux_eq_neg_one
    (hN : Even N) (hM : Even M) (A : RCConfig N M) (hb : 0 < b)
    (c : (diamondOpenGraph hN hM true A).ConnectedComponent)
    (g : FaceVertex N M true → ZMod b)
    (hg : ∀ e : OpenDiamondEdge A, diamondEdgeCluster hN hM A e=c →
      g (faceEndpoint hN hM true e.val true)-g (faceEndpoint hN hM true e.val false) =
        if e.val.2.val=0 then -1 else 0)
    (f : diamondCycleSpace hN hM A) (hs : SupportedOnDiamondCluster hN hM A c f)
    (hw : diamondWindingY A f.val = b) (k : ZMod b) :
    phaseFlux hN hM A g k f.val = -1 := by
  let : NeZero b := ⟨hb.ne'⟩
  have hn (n : ℕ) : phaseFlux hN hM A g n f.val = phaseFlux hN hM A g 0 f.val := by
    induction n with
    | zero => simp
    | succ n ih =>
      grind [phaseFlux_successor_eq]
  have hall (t : ZMod b) : phaseFlux hN hM A g t f.val = phaseFlux hN hM A g 0 f.val := by
    rw [← t.natCast_zmod_val]
    grind
  have htotal : (∑ t : ZMod b, phaseFlux hN hM A g t f.val) = -diamondWindingY A f.val := by
    unfold phaseFlux
    simp  [Finset.sum_filter]
    rw [Finset.sum_comm]
    calc
      _ = ∑ e : OpenDiamondEdge A, if e.val.2.val=0 then f.val e else 0 := by
        apply Finset.sum_congr rfl
        intro e _
        by_cases hy : e.val.2.val=0
        all_goals simp_all
      _ = -diamondWindingY A f.val := by
        grind [diamondWindingY, Finset.sum_neg_distrib, diamondSeamCrossY]
  simp_rw [hall] at htotal
  rw [Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul] at htotal
  have h0 : phaseFlux hN hM A g 0 f.val = -1 := by
    have hbq : (b : ℚ) ≠ 0 := by positivity
    grind
  grind

end
end PottsDiscontinuity.TorusTopology
