module

public import Chazelle.Auto
public import Chazelle.Core.DownPhaseHostSimple
public import Chazelle.Core.RestoreFind

/-!
# WP-E, the search: every region of a nonempty normal form has an arc

A region is faced at a non-cut walk position (`exists_faces_nc`); the non-cut key lies inside an
arc of the region it faces (`arc_around`, `faces_unique`), and the arc records list it.
-/

namespace Chazelle.Core.Restore

@[expose] public section

open Chazelle.Chain (sideInArc)

/-- **Every region of a nonempty valid normal form has an arc record.** -/
theorem region_arc {M : Model} {Q : Polygon} {N : NF} {reg : ℕ → Set Point}
    (hM : WalkAx M) (hN : M.IsNF Q N) (hregs : M.NFRegs Q N reg)
    (hne : (N.F M Q).Nonempty) {r : ℕ} (hr : r < N.nRegions) :
    0 < (N.region r).arcs.length ∧ (N.region r).arcs.getD 0 0 < N.arcs.length ∧
      (N.arc ((N.region r).arcs.getD 0 0)).reg = r := by
  have hR := hregs.1.1 r hr
  obtain ⟨p, t, hp, ht0, ht1, hnc, hf⟩ := DownHost.exists_faces_nc hM hN.1.2.1 hN.1.1 hR
  obtain ⟨X, hX, l, r', harc, hin⟩ := hM.arc_around hN.1.2.1 hN.1.1 hne hnc
  rw [WalkAx.faces_unique hX hR (auto harc.2.2.2.2.2.2 p t) hf] at harc
  obtain ⟨j, hj, hjr, -⟩ := hregs.2.2.1.2.2.1 r hr l r' harc
  have hmem := (auto (hregs.2.2.1.2.2.2 r hr j).2)
  obtain ⟨a⟩ := (hregs.2.2.1.2.2.2 r hr _).1 (show (N.region r).arcs.getD 0 0 ∈ (N.region r).arcs by
      grind)
  grind
