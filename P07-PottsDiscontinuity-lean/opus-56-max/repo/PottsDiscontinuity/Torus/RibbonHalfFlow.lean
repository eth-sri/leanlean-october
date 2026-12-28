module

public import PottsDiscontinuity.Torus.RibbonChainComplex

/-!
# Conserved flows on ribbon ends

Extend an open-edge chain by zero on the closed indexed edges and assign opposite
outward flows to its two ends. Vertex conservation becomes a zero sum at the four
corners of each primal face.
-/

@[expose] public section

open Finset PottsDiscontinuity.SixVertex

namespace PottsDiscontinuity.Torus

variable {N M : ℕ}

/-- Extension of an indexed open-edge chain by zero on precisely the closed edges. -/
def extendDiamondChain (A : RCConfig N M) (f : OpenDiamondEdge A → ℚ)
    (v : Fin N × Fin M) : ℚ := if h : A v = true then f ⟨v, h⟩ else 0

@[simp] theorem extendDiamondChain_open (A : RCConfig N M) (f : OpenDiamondEdge A → ℚ)
    (v : Fin N × Fin M) (hv : A v = true) : extendDiamondChain A f v = f ⟨v, hv⟩ := by
  grind [extendDiamondChain]

@[simp] theorem extendDiamondChain_closed (A : RCConfig N M) (f : OpenDiamondEdge A → ℚ)
    (v : Fin N × Fin M) (hv : A v = false) : extendDiamondChain A f v = 0 := by
  grind [extendDiamondChain]

/-- Outward half-edge flow at a canonical ribbon corner. -/
def ribbonHalfFlow (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (f : OpenDiamondEdge A → ℚ) (d : DirectedDart (checkerArrows N M)) : ℚ :=
  let x := (ribbonEndEquiv hN hM).symm d
  if x.2 then -extendDiamondChain A f x.1 else extendDiamondChain A f x.1

@[simp] theorem ribbonHalfFlow_end (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (f : OpenDiamondEdge A → ℚ) (v : Fin N × Fin M) (b : Bool) :
    ribbonHalfFlow hN hM A f (ribbonEndEquiv hN hM (v, b)) =
      if b then -extendDiamondChain A f v else extendDiamondChain A f v := by
  simp only [ribbonHalfFlow, Equiv.symm_apply_apply]

theorem sum_ribbonHalfFlow_pairing (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (f : OpenDiamondEdge A → ℚ) (g : FaceVertex N M true → ℚ) :
    (∑ d : DirectedDart (checkerArrows N M),
      g (ribbonFace hN hM d) * ribbonHalfFlow hN hM A f d) =
      -(∑ u, g u * diamondBoundary hN hM A f u) := by
  classical
  rw [diamondBoundary_pairing, ← (ribbonEndEquiv hN hM).sum_comp]
  conv_lhs => rw [Fintype.sum_prod_type]
  have hc : (∑ e, diamondCoboundary hN hM A g e * f e) =
      ∑ e : OpenDiamondEdge A,
        (g (faceEndpoint hN hM true e.val true) - g (faceEndpoint hN hM true e.val false)) *
          extendDiamondChain A f e.val := Finset.sum_congr rfl (by simp_all)
  rw [hc, ← Finset.sum_subtype (univ.filter fun v => A v = true)
    (by intro v; simp) fun v =>
      (g (faceEndpoint hN hM true v true) - g (faceEndpoint hN hM true v false)) *
        extendDiamondChain A f v, Finset.sum_filter, ← Finset.sum_neg_distrib] 
  grind [Fintype.sum_bool, ribbonFace_end, ribbonHalfFlow_end, extendDiamondChain_closed]

/-- Vertex conservation is the four-corner zero-sum identity on every primal disc. -/
theorem sum_ribbonHalfFlow_corners (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (f : diamondCycleSpace hN hM A) (v : FaceVertex N M true) :
    (∑ p : Port, ribbonHalfFlow hN hM A f.val (ribbonCornerEquiv hN hM (v, p))) = 0 := by
  classical
  have he := sum_ribbonHalfFlow_pairing hN hM A f.val fun w => if v = w then 1 else 0
  rw [f.property] at he
  simp  at he
  rw [← (ribbonCornerEquiv hN hM).sum_comp, Fintype.sum_prod_type] at he
  have hx : ∀ (w : FaceVertex N M true) (p : Port),
      ribbonFace hN hM (ribbonCornerEquiv hN hM (w, p)) = w :=
    fun w p => Subtype.ext (leftFace_faceCorner w.val p)
  simp_all

end PottsDiscontinuity.Torus
