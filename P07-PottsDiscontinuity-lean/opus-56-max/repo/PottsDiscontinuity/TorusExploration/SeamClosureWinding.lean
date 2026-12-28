module

public import PottsDiscontinuity.TorusExploration.WalkClosure
public import PottsDiscontinuity.TorusRC.CylinderEvents

/-! The closure of a bottom-to-top cylinder path winds once vertically. -/

@[expose] public section

namespace PottsDiscontinuity.TorusExploration
open Torus TorusTopology Finset
variable {N M : ℕ}

lemma windingY_fullChainExtension (A : RCConfig N M) (f : OpenDiamondEdge A → ℚ) :
    diamondWindingY (openRCConfig N M) (fullDiamondChainExtension A f) =
      diamondWindingY A f := sum_fullDiamondChainExtension A f diamondSeamCrossY

lemma windingY_seamClosed (A : RCConfig N M)
    (f : OpenDiamondEdge (TorusRC.torusRCSeamClosed A) → ℚ) :
    diamondWindingY (TorusRC.torusRCSeamClosed A) f = 0 := by
  apply sum_eq_zero
  grind [TorusRC.torusRCSeamClosed, diamondSeamCrossY]

lemma seamOnly_row (e : OpenDiamondEdge (seamOnlyConfig N M)) : e.val.2.val=0 := by
  grind [seamOnlyConfig]

/-- A seam-only return from the top to the bottom has signed winding one. -/
theorem seamReturn_windingY (hN : Even N) (hM : Even M) (hMlarge : 1 < M)
    {u v : FaceVertex N M true} (hu : u.val.2.val=0) (hv : v.val.2.val+1=M)
    (s : IndexedWalk hN hM (seamOnlyConfig N M) v u) :
    diamondWindingY (seamOnlyConfig N M) s.chain = 1 := by
  classical
  have hb := diamondBoundary_pairing hN hM _
    (fun w => w.val.2.val) s.chain
  rw [IndexedWalk.boundary_chain] at hb
  simp only [Pi.sub_apply,mul_sub,sum_sub_distrib,Pi.single_apply,mul_ite,mul_one,
    mul_zero,sum_ite_eq'] at hb
  have hc (e : OpenDiamondEdge _) :
      diamondCoboundary hN hM (seamOnlyConfig N M) (fun w => w.val.2.val) e =
        M-1 := by
    grind [diamondCoordinateY_coboundary, diamondSeamCrossY, seamOnly_row]
  simp_rw [hc] at hb
  rw [← mul_sum] at hb
  have hyv : (v.val.2.val : ℚ)+1=M := by exact_mod_cast hv
  have hMu : (M : ℚ)-1 ≠ 0 := by exact_mod_cast (show (M : ℤ)-1 ≠ 0 by omega)
  have hs : (∑ e, s.chain e) = -1 := by
    rw [hu,Nat.cast_zero] at hb
    grind
  simp_all [diamondWindingY, diamondSeamCrossY, seamOnly_row]

/-- The closed chain winds once, independently of the horizontal meander of
both the cylinder path and the seam return. -/
theorem closedWalkPair_windingY (hN : Even N) (hM : Even M) (hMlarge : 1 < M)
    {A : RCConfig N M} {u v : FaceVertex N M true}
    (hu : u.val.2.val=0) (hv : v.val.2.val+1=M)
    (p : IndexedWalk hN hM (TorusRC.torusRCSeamClosed A) u v)
    (s : IndexedWalk hN hM (seamOnlyConfig N M) v u) :
    diamondWindingY (openRCConfig N M) (closedWalkPair hN hM p s).val = 1 := by
  change (∑ e : OpenDiamondEdge _, diamondSeamCrossY e.val *
    (fullDiamondChainExtension _ p.chain e + fullDiamondChainExtension _ s.chain e)) = 1
  simp_rw [mul_add]
  rw [sum_add_distrib]
  change diamondWindingY _ _ +
    diamondWindingY _ _ = 1
  grind [windingY_fullChainExtension, windingY_seamClosed, seamReturn_windingY]

end PottsDiscontinuity.TorusExploration
