module

public import Chazelle.Core.ShotListLeaf

/-!
# Shooting at a list of arcs with holes, part 6: the shooting context and the leaf

`ShotCtx`: the facts every shot of the wrapper needs (the context `X` in memory with room for the
weight bound, the model descriptor of the chain model at `R`, the chain descriptor at `R + 34`,
the constants).  It survives the frames of the wrapper's steps (`ShotCtx.frame`, using
`X.CapLocal`).  `leaf_exec`: one shot at the piece of level `3` with the shooter `sh`.
-/

namespace Chazelle.Core

namespace ShotList

open Machine Machine.Stmt Programs SignK SweepPrim
open Chazelle.Visibility (rayPt)

@[expose] public section

/-! ## Descriptors survive memory changes above the allocator -/

/-- A well-formed model descriptor of a chain model below `E` survives a change of the memory at
or above `E` (and a larger bound). -/
theorem modelDesc_keep {P : Polygon} {m m' : ℕ → ℕ} {D E E' : ℕ} {H : Host} {C : Chain}
    (hwf : ModelDescWF P E m D) (h0 : m D = 0) (hC : ChainDescAt m (D + 1) (Qof P) H C)
    (he : ∀ a, a < E → m' a = m a) (hE : E ≤ E') :
    ModelDescWF P E' m' D ∧ m' D = 0 ∧ ChainDescAt m' (D + 1) (Qof P) H C := by
  obtain ⟨hD6, hch⟩ := hwf
  have hcw := hch h0
  obtain ⟨-, -, hEb, -⟩ := hcw.2 H C hC
  have hc : ∀ j, j < 5 → m' (D + 1 + j) = m (D + 1 + j) := fun j hj => he _ (by omega)
  have hC' := chainDescAt_copy hC hEb he hc
  have h0' : m' D = 0 := by grind
  refine ⟨⟨by omega, fun _ => chainWF_copy hcw hC he hc (by omega) hE⟩, h0', hC'⟩

/-! ## Bands -/

theorem rd_shoot (c : Config) (i : ℕ) : rd c bShoot i = c.nreg (140000 + i) := by rfl

/-- The caller's registers are outside the oracle bands. -/
theorem band_R {R : ℕ} (hR : RegsOK R) {i : ℕ} (hi : i < 300) : bandOf (R + i) ∉ oracleBands := by
  unfold RegsOK at hR
  simp only [oracleBands, kernelBands, bSign, bSort, bBuild, bLocate, bDecomp, bOQuery, bShoot,
    bCut, bCluster, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, bandOf]
  omega

theorem band_prim {r : ℕ} (h : Bprim r = true) : bandOf r ∈ oracleBands := by
  have := (Bprim_band r h).1
  simp only [primBands, oracleBands, kernelBands, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton] at this ⊢
  tauto

theorem band_locate {r : ℕ} (h : 50000 ≤ r ∧ r < 60000) : bandOf r ∈ oracleBands := by
  simp only [oracleBands, kernelBands, bSign, bSort, bBuild, bLocate, bDecomp, bOQuery, bShoot,
    bCut, bCluster, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, bandOf]
  omega

theorem band_shoot {r : ℕ} (h : 140000 ≤ r ∧ r < 150000) : bandOf r ∈ oracleBands := by
  simp only [oracleBands, kernelBands, bSign, bSort, bBuild, bLocate, bDecomp, bOQuery, bShoot,
    bCut, bCluster, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, bandOf]
  omega

end

end ShotList

end Chazelle.Core
