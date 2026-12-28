module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseRegionBox

/-!
# WP-M (X, part 10): the region lies in the domain of its host chain

For a region `R` of a nonempty interior submap `S` of a simple polygon `Q` and a gap `g` of its
host keys, the host chain `C = hostChain Q S R g` has `R ⊆ C.dom` (`region_sub_dom`):
* `R` lies in the box of `C`, because it lies within the coordinate bound of its host points
  (`region_abs_le`);
* `R` misses the chain: every chain edge is a piece of the walk or a chord of `S`
  (`hostEdge_sub`);
* `R` misses the slit: `R` lies below the top vertex (`region_below`), and the only slit point at
  that height is the top vertex.
-/

namespace Chazelle.Core.DownHost

@[expose] public section

open Set
open Chazelle.Chain (sideInArc freeIn regionsIn)
open Chazelle.Geometry (lerp)

variable {i : ℕ}

variable {Q : Polygon} {S : Set (Set Point)} {R : Set Point}

/-- **The host edges avoid the region**: the segment between consecutive host points is a piece
of the walk or a chord of `S`. -/
theorem hostEdge_not_mem (hQ : Q.Simple) (hFam : Q.interiorModel.ChordFamily Q S)
    (hne : S.Nonempty) (hR : R ∈ Q.interiorModel.regions S)
 (hi : i < nk Q.interiorModel S R) {z : Point}
    (hz : z ∈ Chazelle.segment (hostPt Q.interiorModel.W (hk Q.interiorModel S R i))
      (hostPt Q.interiorModel.W
        (hk Q.interiorModel S R ((i + 1) % nk Q.interiorModel S R)))) :
    z ∉ R := by
  set M := Q.interiorModel
  have_hM
  have_hF
  have_h3_4
  intro hzR
  have hzfree := Chazelle.Chain.regionsIn_subset hR hzR
  rcases gap_cases hM hF hfin hne hR (by omega) hi with ⟨a', b', harc, hsub⟩ | ⟨c, hc, p, p', t, t', hA, hB,
    ha, hb, hAB⟩
  · have_hsi
    exact hM.trace q hq s hs0 hs1.le (hzq ▸ hzfree.1)
  · have_hPb
    obtain ⟨hcab, -⟩ := hM.attach_seg (hF hc) hA hB hAB
    rw [show hostPt M.W (hk M S R i) = M.W.sidePt p t by
        rw [ha, hostPt_eq M.W hA.2.1 hA.2.2.1], hPb, ← hcab] at hz
    exact auto hzfree.2

variable {g : ℕ} {h3 : 3 ≤ nk Q.interiorModel S R}

/-- **The region lies in the domain of the host chain.** -/
theorem region_sub_dom (hQ : Q.Simple) (hFam : Q.interiorModel.ChordFamily Q S)
    (hne : S.Nonempty) (hR : R ∈ Q.interiorModel.regions S) :
    R ⊆ (hostChain Q S R g h3).dom := by
  set M := Q.interiorModel
  set C := hostChain Q S R g h3
  set N := nk M S R
  have hN : 0 < N := by omega
  have hCn : C.P.n = N := hostPoly_n
  -- every host point is a chain vertex
  have hvert : ∀ i, i < N → ∃ k, k ≤ C.m ∧ C.vertex k = hostPt M.W (hk M S R i) := by
    intro i hi
    refine ⟨(i + N - (g + 1) % N) % N, by
      have := Nat.mod_lt (i + N - (g + 1) % N) hN; show _ ≤ N - 1; omega, ?_⟩
    rw [hostChain_vertex, add_steps_mod (Nat.mod_lt _ hN) hi]
  -- the box
  have hset : ∀ z ∈ R, z ∉ C.set := by
    intro z hz ⟨k, hk, hzk⟩
    rw [C.chainEdge_eq, hostChain_vertex, hostChain_vertex] at hzk
    set i := ((g + 1) % N + k) % N
    have hi : i < N := Nat.mod_lt _ hN
    grind [hostEdge_not_mem]
  -- the slit
  have htop : ∀ z ∈ R, z.2 ≤ C.top.2 := by
    refine region_below hQ hFam hne hR fun i hi => ?_
    obtain ⟨k, hk, e⟩ := hvert i hi
    rw [← e]; exact C.vertex_snd_le_top hk
  intro z hz
  refine (C.mem_dom_iff).2 ⟨(show ∀ z ∈ R, z ∈ Chazelle.Chain.box C.radius by
      intro z hz
      exact region_abs_le hQ hFam hne hR (by
            intro i hi
            obtain ⟨k, hk, e⟩ := hvert i hi
            rw [← e]
            exact C.abs_le_coordBound_of_mem_set (C.vertex_mem_set hk)) z hz) z hz, hset z hz, fun hs => ?_⟩
  obtain ⟨h1, h2, -⟩ := C.mem_slit_iff.1 hs
  exact hset z hz ((show z = C.top by grind) ▸ C.top_mem_set)

/-- **Every host point is a chain vertex.** -/
theorem host_vertex
    (hi : i < nk Q.interiorModel S R) :
    ∃ k, k ≤ (hostChain Q S R g h3).m ∧
      (hostChain Q S R g h3).vertex k = hostPt Q.interiorModel.W (hk Q.interiorModel S R i) := by
  set N := nk Q.interiorModel S R
  have hN : 0 < N := by omega
  refine ⟨(i + N - (g + 1) % N) % N, by
    have := Nat.mod_lt (i + N - (g + 1) % N) hN; grind [hostChain], ?_⟩
  rw [hostChain_vertex, add_steps_mod (Nat.mod_lt _ hN) hi]

/-- **The region lies below the top of its host chain.** -/
theorem region_below_top (hQ : Q.Simple) (hFam : Q.interiorModel.ChordFamily Q S)
    (hne : S.Nonempty) (hR : R ∈ Q.interiorModel.regions S) :
    ∀ z ∈ R, z.2 ≤ (hostChain Q S R g h3).top.2 := by
  refine region_below hQ hFam hne hR fun i hi => ?_
  obtain ⟨k, hk, e⟩ := host_vertex (g := g) (h3 := h3) hi
  rw [← e]; exact (hostChain Q S R g h3).vertex_snd_le_top hk
