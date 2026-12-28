module

public import PottsDiscontinuity.TorusExploration.CylinderIntersection

/-! A seam-band return has zero algebraic intersection with every cycle
avoiding the explored crossing cluster in the cylinder interior. -/

@[expose] public section

namespace PottsDiscontinuity.TorusExploration
open Torus Finset
open PottsDiscontinuity.SixVertex
variable {N M : ℕ}

/-- The explicit vertex correction supported on the cylinder's bottom row. -/
def bottomSeamPotential (f : OpenDiamondEdge (openRCConfig N M) → ℚ)
    (v : FaceVertex N M true) : ℚ :=
  if v.val.2.val=0 then fullFlowAt f v.val else 0

lemma full_eastFlow_eq_bottomPotential
    (f : OpenDiamondEdge (openRCConfig N M) → ℚ) (v : FaceVertex N M true)
    (hf : ∀ p : Port, (faceCorner v.val p).1.2.val ≠ 0 →
      fullFlowAt f (faceCorner v.val p).1=0) :
    fullFlowAt f v.val=bottomSeamPotential f v := by
  by_cases hy : v.val.2.val=0
  · grind [bottomSeamPotential]
  have hh := hf .east hy
  grind [bottomSeamPotential, faceCorner]

lemma full_northFlow_eq_neg_bottomPotential (hN : Even N) (hM : Even M)
    (f : diamondCycleSpace hN hM (openRCConfig N M)) (v : FaceVertex N M true)
    (hf : ∀ p : Port, (faceCorner v.val p).1.2.val ≠ 0 →
      fullFlowAt f.val (faceCorner v.val p).1=0)
    (hnxt : (nxt v.val.2).val ≠ 0) :
    -fullFlowAt f.val (nxt v.val.1,v.val.2)=bottomSeamPotential f.val v := by
  by_cases hy : v.val.2.val=0
  · have hw := hf .west hnxt
    have hs := hf .south hnxt
    have hc := sum_ribbonHalfFlow_corners hN hM _ f v
    rw [sum_port] at hc
    simp only [full_halfFlow_corner] at hc
    change fullFlowAt f.val (nxt v.val.1,nxt v.val.2)=0 at hw
    change fullFlowAt f.val (v.val.1,nxt v.val.2)=0 at hs
    grind [bottomSeamPotential]
  have hh := hf .north hy
  grind [faceCorner, bottomSeamPotential]

lemma full_intersectionCoefficient_eq_bottomCoboundary
    (hN : Even N) (hM : Even M)
    (f : diamondCycleSpace hN hM (openRCConfig N M))
    (e : OpenDiamondEdge (openRCConfig N M)) (he : e.val.2.val ≠ 0)
    (hf : ∀ b : Bool, ∀ p : Port,
      (faceCorner (faceEndpoint hN hM true e.val b).val p).1.2.val ≠ 0 →
      fullFlowAt f.val (faceCorner (faceEndpoint hN hM true e.val b).val p).1=0) :
    ribbonIntersectionCoefficient hN hM (openRCConfig N M) f e =
      diamondCoboundary hN hM (openRCConfig N M) (bottomSeamPotential f.val) e := by
  have hyf : (faceEndpoint hN hM true e.val false).val.2.val ≠ 0 := by
    grind [faceEndpoint, faceEndpointRaw]
  have hyt : nxt (faceEndpoint hN hM true e.val true).val.2=e.val.2 := by
    grind [faceEndpoint, faceEndpointRaw]
  have hn := full_northFlow_eq_neg_bottomPotential hN hM f
    _ (hf true) (by simpa  [hyt] using he)
  grind [full_eastFlow_eq_bottomPotential, full_intersectionCoefficient_eq_below, diamondCoboundary_apply, bottomSeamPotential, faceEndpoint, faceEndpointRaw]

/-- A conserved cylinder cycle outside the nonseam support of f has zero
intersection with f, even if the seam return touches boundary vertices. -/
theorem cylinder_exterior_intersection_zero
    (hN : Even N) (hM : Even M)
    (f g : diamondCycleSpace hN hM (openRCConfig N M))
    (hg : ∀ e : OpenDiamondEdge (openRCConfig N M), g.val e ≠ 0 →
      e.val.2.val ≠ 0 ∧ ∀ b : Bool, ∀ p : Port,
        (faceCorner (faceEndpoint hN hM true e.val b).val p).1.2.val ≠ 0 →
        fullFlowAt f.val (faceCorner (faceEndpoint hN hM true e.val b).val p).1=0) :
    ribbonIntersection hN hM (openRCConfig N M) f g=0 := by
  have heq : ribbonIntersection hN hM _ f g =
      ∑ e, diamondCoboundary hN hM _ (bottomSeamPotential f.val) e*g.val e := by
    apply Finset.sum_congr rfl
    intro e he
    grind [full_intersectionCoefficient_eq_bottomCoboundary]
  rw [heq]
  have hp := diamondBoundary_pairing hN hM _ (bottomSeamPotential f.val) g.val
  rw [g.property] at hp
  simpa  using hp.symm

end PottsDiscontinuity.TorusExploration
