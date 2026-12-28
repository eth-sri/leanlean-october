module

public import Chazelle.Auto
public import Chazelle.Core.DownPhaseDrvBShot
public import Chazelle.Core.DownPhaseDrvMBase
public import Chazelle.Core.DownPhaseDrvOrient
public import Chazelle.Core.DownPhaseMathWalkAll
public import Chazelle.Core.DownPhaseMathHostList

/-!
# Down-phase base (D9): the polygon in which a region shoots

For a region `R` of the interior family `S`, the base case shoots inside a simple polygon `W₀`
with the interior on its left, whose interior is `R` and whose boundary lies on `∂Q` and on the
chords of `S` (`RegOK`), and which has every vertex of `Q` from which a missing vertex chord of
`R` starts (completeness).

* `RegOK.sound`: a shot inside `W₀` from a vertex of `W₀` that is a vertex `i` of `Q` is the vertex
  chord of `Q` at `i`, not in `S`, with its domain part in `R` (`DownDrv.chord_of_host`);
* `regOK_host`: for region `r` of `N = buildNF I Q L E` (`K > 0`), the walk-order points of the
  driver's host `regHost` (`DownMath.walk_rep`) form the rotated host polygon (`poly_of_rep`), which
  is `RegOK` (`polyFacts_rotate`, `hostPoly_orient`, completeness `DownDrv.missing_found`);
* `regOK_empty`: for `K = 0` the interior walk of `Q` itself is `RegOK` for the empty family.

`wlist li pts`: the walk-order list of the points `pts` of a host stored in increasing index of
`Q` (reversed when `¬ LeftInside Q`).
-/

namespace Chazelle.Core.DrvB

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (regionsIn freeIn)
open Chazelle.Visibility (DirInterior rayPt chordEnd chordSet chordParam chords hseg)
open DrvR (ivB qE walkItems regHost)
open BuildNF (buildNF)

/-! ## The shooting polygon of a region -/

variable {i k r : ℕ} {pts l : List SymPt} {li : Bool}

/-- **The shooting polygon** `W₀` of the region `R` of `S`: simple, interior on its left, interior
`R`, boundary on `∂Q ∪ ⋃ S`, and complete for the missing vertex chords of `R`. -/
structure RegOK (Q : Polygon) (S : Set (Set Point)) (R : Set Point) (W₀ : Polygon) : Prop where
  simple : W₀.Simple
  orient : Mountain.orient W₀ = 1
  int : W₀.filled \ W₀.boundary = R
  bd : W₀.boundary ⊆ Q.boundary ∪ ⋃₀ S
  reg : R ∈ Q.interiorModel.regions S
  complete : ∀ i σ, i < Q.n → (σ = 1 ∨ σ = -1) → DirInterior Q i σ → chordSet Q i σ ∉ S →
    chordSet Q i σ ∩ Q.interiorModel.D ⊆ R →
      ∃ k, k < W₀.n ∧ W₀.vtx k = Q.vtx i ∧ DirInterior W₀ k σ

variable {Q : Polygon} {S : Set (Set Point)} {R : Set Point} {W₀ : Polygon}

/-- **Soundness of a shot in the shooting polygon.** -/
theorem RegOK.sound (h : RegOK Q S R W₀) (hQ : Q.Simple)
    (hFam : Q.interiorModel.ChordFamily Q S) (hi : i < Q.n)
    (hv : W₀.vtx k = Q.vtx i) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hdir : DirInterior W₀ k σ) :
    DirInterior Q i σ ∧ chordSet Q i σ = chordSet W₀ k σ ∧ chordSet Q i σ ∈ chords Q ∧
      chordSet Q i σ ∉ S ∧ chordSet Q i σ ∩ Q.interiorModel.D ⊆ R :=
  DownDrv.chord_of_host hQ hFam h.reg h.simple h.int h.bd hi hv hσ hdir

/-! ## Rotations keep the orientation -/

/-- A rotation of a simple polygon has its orientation. -/
theorem orient_rotate {P : Polygon} (hP : P.Simple) (s : ℕ) :
    Mountain.orient (P.rotate s) = Mountain.orient P := by
  have hn := Chazelle.Jordan.simple_three_le hP
  refine Mountain.orient_eq_of_filled_subset hP (Existence.simple_rotate P s hP) (i := s % P.n) (j := 0)
    (auto Nat.mod_lt) (by rw [Existence.n_rotate]; omega) ?_ ?_ (by rw [Existence.filled_rotate])
  · grind [Polygon.rotate, Polygon.vtx]
  · rwd [Existence.vtx_rotate_succ]; simp

/-! ## The walk-order list of a host -/

/-- The walk-order list of host points stored in increasing index of `Q`. -/
def wlist (li : Bool) (pts : List SymPt) : List SymPt := if li then pts else pts.reverse

theorem wlist_length (li : Bool) (pts : List SymPt) : (wlist li pts).length = pts.length := by
  grind [wlist]

/-- The point of walk-order index `k` is the stored point `k` (or `N - 1 - k` if reversed). -/
theorem wlist_getD (li : Bool) (hk : k < pts.length) :
    (wlist li pts).getD k (.vtx 0) = pts.getD (if li then k else pts.length - 1 - k) (.vtx 0) := by
  grind [wlist]

/-- The polygon of a list of symbolic points. -/
noncomputable def polyOf (Q : Polygon) (l : List SymPt) : Polygon := ⟨l.map (SymPt.eval Q)⟩

theorem polyOf_n (Q : Polygon) (l : List SymPt) : (polyOf Q l).n = l.length := by
  simp [polyOf, Polygon.n]

theorem polyOf_vtx (Q : Polygon) (hk : k < l.length) :
    (polyOf Q l).vtx k = (l.getD k (.vtx 0)).eval Q := by
  grind [Polygon.vtx, polyOf]

/-! ## The host of a region (`K > 0`) -/

/-- **The driver's host of a region gives a shooting polygon** (walk order). -/
theorem regOK_host {L : List (ℕ × ℕ × ℕ)} {E : List ℕ} {reg : ℕ → Set Point}
    (X : DownMath.RegCtx Q L E reg r) (hli : li = true ↔ Q.LeftInside) :
    RegOK Q ((buildNF Q.interiorModel Q L E).F Q.interiorModel Q) (reg r)
      (polyOf Q (wlist li ((regHost li Q.n (buildNF Q.interiorModel Q L E) r).pts Q.n))) := by
  set N := buildNF Q.interiorModel Q L E with hNdef
  set S := N.F Q.interiorModel Q with hS
  obtain ⟨i0, g, hrep, hlen, hgK⟩ := DownMath.walk_rep X hli
  set WP := (walkItems li Q.n N r).flatMap (DownMath.wpts li Q.n) with hWP
  have hQ := X.hQ
  have hFam : Q.interiorModel.ChordFamily Q S := (DownMath.isNF_build hQ X.hL X.hperm X.hsort).1
  have hne : S.Nonempty :=
    ⟨_, (DownMath.chordPos_attach (DownMath.isNF_build hQ X.hL X.hperm X.hsort) (show 0 < N.nChords by rw [DownMath.nChords_build hQ X.hL X.hperm X.hsort]; exact X.hK) (Or.inl rfl)).1⟩
  have hR : reg r ∈ Q.interiorModel.regions S := X.hregs.1.1 r X.hr
  set K := DownHost.nk Q.interiorModel S (reg r) with hKdef
  rw [show polyOf Q (wlist li ((regHost li Q.n N r).pts Q.n)) =
      (Q.hostPoly S (reg r)).rotate i0 by
      rw [show wlist li ((regHost li Q.n N r).pts Q.n) = WP by
          rw [DownMath.regHost_pts]
          unfold wlist
          grind]; exact DownMath.poly_of_rep hQ hFam hne hR hli X.hdh hlen fun j hj => auto hrep j]
  obtain ⟨hs, hint, hbd, -⟩ := DownMath.polyFacts_rotate hQ hFam hne hR i0
  have hHs : (Q.hostPoly S (reg r)).Simple := auto DownHost.hostPts_simple
  refine ⟨hs, ?_, hint, hbd, hR, ?_⟩
  · rw [orient_rotate hHs]; exact auto DownDrv.hostPoly_orient
  · intro i σ hi hσ hdir hcS hcR
    have hc : chordSet Q i σ ∈ chords Q := ⟨i, σ, hi, hσ, hdir, rfl⟩
    obtain ⟨R', hR', i', σ', hi', hσ', hceq, hdir', hcR', j, hj, hjv, hdirj⟩ :=
      DownDrv.missing_found hQ hFam hne hc hcS
    obtain ⟨-, -, -, hnon⟩ := DownDrv.full_in_region hQ hFam hc hcS
    obtain ⟨rfl, rfl⟩ := DownDrv.chordSet_inj hQ X.hdh hi hi' hσ hσ' hdir hdir' hceq
    have hRR : reg r = R' := by
      rcases Chazelle.Chain.regionsIn_eq_or_disjoint hR hR' with h | h
      · omega
      · obtain ⟨z⟩ := hnon
        grind
    subst hRR
    obtain ⟨k, hk, hkj⟩ := auto Existence.exists_rot_index _ i0 j hj
    refine ⟨k, by grind [Polygon.n, Polygon.rotate], ?_, ?_⟩
    · rw [auto Existence.vtx_rotate, hkj, hjv]
    · unfold DirInterior
      rwa [auto Existence.vtx_rotate, hkj, Existence.filled_rotate, Existence.boundary_rotate]

/-! ## The whole walk (`K = 0`) -/

section
variable (hQ : Q.Simple)
include hQ

/-- The interior of a simple polygon is the only region of the empty family. -/
theorem region_empty :
    Q.interiorModel.D ∈ Q.interiorModel.regions (∅) := by
  have hM := walkAx_interiorModel hQ
  obtain ⟨z, hz⟩ := hM.nonempty
  have hfree : freeIn Q.interiorModel.D (∅) = Q.interiorModel.D := by
    grind [freeIn]
  refine ⟨z, by grind, ?_⟩
  rw [hfree]
  exact (hM.preconn.connectedComponentIn hz).symm

/-- **The interior walk is the shooting polygon of the empty family.** -/
theorem regOK_empty (hli : li = true ↔ Q.LeftInside) :
    RegOK Q ∅ Q.interiorModel.D Q.interiorWalk := by
  obtain ⟨hs, hb, hf, ho⟩ := FactsInterior.interiorWalk_spec hQ
  refine ⟨hs, ho, by grind [Polygon.interiorModel], by grind, region_empty hQ, ?_⟩
  intro i σ hi hσ hdir _ _
  have hk := DownMath.ivB_lt li hi
  refine ⟨ivB li Q.n i, by grind [Polygon.n, Polygon.interiorWalk], ?_, ?_⟩
  · rw [DownMath.walk_vtx hli hk, ivB_ivB li hi]
  · unfold DirInterior
    rwa [DownMath.walk_vtx hli hk, ivB_ivB li hi, hf, hb]

/-- The walk-order list of the host `[.run 0 (n - 1)]` is the interior walk. -/
theorem polyOf_wlist_run (hli : li = true ↔ Q.LeftInside) :
    polyOf Q (wlist li (Host.pts Q.n [HostItem.run 0 (Q.n - 1)])) = Q.interiorWalk := by
  have hn := Chazelle.Jordan.simple_three_le hQ
  have hpts : Host.pts Q.n [HostItem.run 0 (Q.n - 1)] =
      (List.range Q.n).map fun k => SymPt.vtx k := by
    simp only [Host.pts, List.flatMap_cons, List.flatMap_nil, List.append_nil, HostItem.pts]
    rw [Nat.sub_add_cancel (by omega : 1 ≤ Q.n)]
    apply List.map_congr_left
    intro k hk
    rw [List.mem_range] at hk
    rw [Nat.zero_add, Nat.mod_eq_of_lt hk]
  have hlen : (wlist li (Host.pts Q.n [HostItem.run 0 (Q.n - 1)])).length = Q.n := by
    grind [wlist]
  apply DownMath.poly_eq_of_vtx
  · rw [polyOf_n, hlen, DownMath.walk_n]
  · intro k hk
    rw [polyOf_n, hlen] at hk
    rw [auto polyOf_vtx Q, DownMath.walk_vtx hli hk,
      auto wlist_getD li, hpts]
    grind [SymPt.eval, ivB]
