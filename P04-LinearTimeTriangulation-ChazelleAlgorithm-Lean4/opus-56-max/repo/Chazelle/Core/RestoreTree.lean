module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.RestoreCounts
public import Chazelle.Core.NFDecompTree

/-!
# WP-E, Lemma 3.2 part 5: the two sides of a chord in the record tree

The descent of the Lemma 3.2 search walks down the tree decomposition (`IsDecomp`) of a canonical
normal form: at the node of chord `k` it must choose the child (`lo` for the regions on the low
side `N.lowSide k`, `hi` for the high side) that contains the region faced by a candidate walk
position.  This file relates the combinatorial sides of the record tree to the walk keys.

* `cover`: every region is on the low or the high side of every chord (record tree connectivity,
  `Dec.RecTree.conn`).
* `low_sub`, `high_sub`: the regions of the low (high) side lie in the component of `D \ c` of
  the region below (above) the chord `c`; `comp_ne`: these two components differ.
* `decide_side`: if a walk position inside an edge faces region `r` and its key is strictly on
  the same side of the chord's two attachment keys as the key of a position facing the region
  below the chord, then `r` is on the low side (and on the high side otherwise).
-/

namespace Chazelle.Core.Restore

@[expose] public section

open Set Filter Topology Metric Relation
open Chazelle.Chain (ChordSystem sideInArc SideSectorIn freeIn regionsIn TouchesIn regionsIn_subset regionsIn_isPreconnected regionsIn_nonempty sideKey_inj)

variable {D k r i r₀ pa pb p p₀ : ℕ} {A X : Set Point} {z w : Point} {ta tb t t₀ : ℝ}

variable {M : Model} {Q : Polygon} {N : NF} {reg : ℕ → Set Point}

/-- **Every region is on one side of every chord** (the record tree is connected). -/
theorem cover (hT : Dec.RecTree N D) (hk : k < N.nChords)
    (hr : r < N.nRegions) : r ∈ N.lowSide k ∨ r ∈ N.highSide k := by
  have hreach := hT.conn _ _ ((hT.ends_lt k hk).2) hr
  clear hr
  induction hreach with
  | refl => exact Or.inl ReflTransGen.refl
  | @tail s s' _ hadj ih =>
    grind [NF.lowSide, NF.AdjAvoid, NF.highSide, Dec.RecAdj]

/-- A point of the open part of a chord record. -/
theorem exists_chord_pt (hM : WalkAx M) (hN : M.IsNF Q N) (hi : i < N.nChords) :
    ∃ z, z ∈ (N.chord i).toSet M Q ∧ z ∈ M.D := by
  obtain ⟨a, b, -, heq, -, hopen, -⟩ := hM.ends _ (hN.1.2.1 ⟨N.chord i, Dec.chord_mem hi, rfl⟩)
  refine ⟨Geometry.lerp a b (1 / 2), ?_, by grind⟩
  grind [segment]

/-- A preconnected subset of `D \ c` meeting a component of `D \ c` lies in it. -/
theorem sub_comp (hX : IsPreconnected X) (hXA : X ⊆ A)
 (hz : z ∈ X) (hzw : z ∈ connectedComponentIn A w) :
    X ⊆ connectedComponentIn A w := by
  rw [connectedComponentIn_eq hzw]
  exact hX.subset_connectedComponentIn hz hXA

set_option hygiene false

local macro "have_hregsub" : tactic => `(tactic| (
    have hregsub : ∀ r, r < N.nRegions → reg r ⊆ M.D \ c := fun r hr x hx =>
      ⟨(regionsIn_subset (hR r hr) hx).1, fun hxc => auto (regionsIn_subset (hR r hr) hx).2⟩))

section
variable (hM : WalkAx M) (hN : M.IsNF Q N) (hS : ChordSidesOK M Q N reg)
  (hR : ∀ r, r < N.nRegions → reg r ∈ M.regions (N.F M Q))
include hM hN hS hR

/-- **Neighbours through another chord are in the same component.** -/
theorem adj_same_comp
    (hk : k < N.nChords)
    (hi : i < N.nChords) (_hik : i ≠ k) (hne : (N.chord i).toSet M Q ≠ (N.chord k).toSet M Q)
 :
    reg (N.chord i).up ⊆ connectedComponentIn (M.D \ (N.chord k).toSet M Q) w ↔
      reg (N.chord i).dn ⊆ connectedComponentIn (M.D \ (N.chord k).toSet M Q) w := by
  set c := (N.chord k).toSet M Q with hc
  have hsys := hM.sys _ hN.1.2.1 hN.1.1
  have hck : c ∈ N.F M Q := ⟨N.chord k, Dec.chord_mem hk, rfl⟩
  obtain ⟨z, hzc, hzD⟩ := auto exists_chord_pt
  have hzc' : z ∉ c := fun h => auto hsys.inter_subset_compl ⟨N.chord i, Dec.chord_mem hi, rfl⟩ hck hne _ hzD
  obtain ⟨ρ, hρ, hball⟩ := auto Metric.isOpen_iff.1 (hM.isOpen.sdiff (hsys.isClosed_chord hck)) z
  obtain ⟨hup, hdn, hside⟩ := hS i hi
  obtain ⟨ε₀, hε₀, hε⟩ := hside z hzc hzD
  set ε := min (ε₀ / 2) (ρ / 2) with hεdef
  obtain ⟨hu, hd⟩ := auto hε ε _ ((by grind))
  have hbu : ((z.1, z.2 + ε) : Point) ∈ ball z ρ := by
    rw_mem_ball
    grind
  have hbd : ((z.1, z.2 - ε) : Point) ∈ ball z ρ := by
    rw_mem_ball
    grind
  have_hregsub
  constructor
  · intro h
    exact sub_comp (regionsIn_isPreconnected (hR _ hdn)) (hregsub _ hdn) hd ((sub_comp ((convex_ball z ρ).isPreconnected) hball hbu (h hu)) hbd)
  · intro h
    exact sub_comp (regionsIn_isPreconnected (hR _ hup)) (hregsub _ hup) hu ((sub_comp ((convex_ball z ρ).isPreconnected) hball hbd (h hd)) hbu)

/-- The components of `D \ c` of the regions below and above a chord `c`. -/
theorem comps_of
    (hk : k < N.nChords) :
    ∃ zd zu,
      reg (N.chord k).dn ⊆ connectedComponentIn (M.D \ (N.chord k).toSet M Q) zd ∧
      reg (N.chord k).up ⊆ connectedComponentIn (M.D \ (N.chord k).toSet M Q) zu ∧
      Disjoint (connectedComponentIn (M.D \ (N.chord k).toSet M Q) zd)
        (connectedComponentIn (M.D \ (N.chord k).toSet M Q) zu) := by
  set c := (N.chord k).toSet M Q with hc
  obtain ⟨z, hzc, hzD⟩ := auto exists_chord_pt
  obtain ⟨hup, hdn, hside⟩ := hS k hk
  obtain ⟨ε₀, hε₀, hε⟩ := hside z hzc hzD
  have hsub : ({c}) ⊆ N.F M Q := singleton_subset_iff.2 ⟨N.chord k, Dec.chord_mem hk, rfl⟩
  obtain ⟨ε₁, hε₁, hsep⟩ := (hM.sys _ hN.1.2.1 hN.1.1).chord_separates_in hsub (mem_singleton c) hzc hzD
  set ε := min (ε₀ / 2) (ε₁ / 2) with hεdef
  obtain ⟨hu, hd⟩ := auto hε ε _ ((by grind))
  obtain ⟨hu', hd', hne⟩ := auto hsep ε _ ((by grind))
  rw [show freeIn M.D {c} = M.D \ c by ext w; simp [freeIn]] at hu' hd' hne
  have_hregsub
  refine ⟨(z.1, z.2 - ε), (z.1, z.2 + ε),
    (regionsIn_isPreconnected (hR _ hdn)).subset_connectedComponentIn hd (hregsub _ hdn),
    (regionsIn_isPreconnected (hR _ hup)).subset_connectedComponentIn hu (hregsub _ hup),
    components_disjoint (Ne.symm hne)⟩

/-- **The regions of the low side lie in the component of the region below the chord** (and
those of the high side in the component of the region above). -/
theorem side_sub
    (hinj : ∀ i i', i < N.nChords → i' < N.nChords →
      (N.chord i).toSet M Q = (N.chord i').toSet M Q → i = i')
 (hk : k < N.nChords)
    (h₀ : reg r₀ ⊆ connectedComponentIn (M.D \ (N.chord k).toSet M Q) w)
    (hr : ReflTransGen (N.AdjAvoid k) r₀ r) :
    reg r ⊆ connectedComponentIn (M.D \ (N.chord k).toSet M Q) w := by
  induction hr with
  | refl => omega
  | @tail s s' _ hadj ih =>
    grind [adj_same_comp, NF.AdjAvoid]

end

/-- **Deciding the side of a region.**  Let the walk position `(p, t)` inside an edge face the
region `reg r`, and the position `(p₀, t₀)` inside an edge face the region below the chord `k`.
If their keys are strictly inside the same one of the two key intervals cut by the attachments
of the chord, `r` is on the low side of `k`; if they are strictly inside different ones, `r` is on
the high side. -/
theorem decide_side (hGM : M.GoodModel) (hN : M.IsNF Q N) (hT : Dec.RecTree N D)
    (hcorr : RegionCorr M Q N reg) (hS : ChordSidesOK M Q N reg)
 (hk : k < N.nChords)
    (hA : M.W.SideAttach ((N.chord k).toSet M Q) pa ta)
    (hB : M.W.SideAttach ((N.chord k).toSet M Q) pb tb)
    (hAB : M.W.sidePt pa ta ≠ M.W.sidePt pb tb)
 (hr : r < N.nRegions) (hp : p < M.W.n) (ht : 0 < t) (ht1 : t < 1)
    (hf : M.Faces p t (reg r)) (hp₀ : p₀ < M.W.n) (ht₀ : 0 < t₀)
    (ht₀1 : t₀ < 1) (hf₀ : M.Faces p₀ t₀ (reg (N.chord k).dn)) :
    ((sideInArc (pa + ta) (pb + tb) (p + t) ∧ sideInArc (pa + ta) (pb + tb) (p₀ + t₀)) ∨
        (sideInArc (pb + tb) (pa + ta) (p + t) ∧ sideInArc (pb + tb) (pa + ta) (p₀ + t₀)) →
      r ∈ N.lowSide k) ∧
    ((sideInArc (pa + ta) (pb + tb) (p + t) ∧ sideInArc (pb + tb) (pa + ta) (p₀ + t₀)) ∨
        (sideInArc (pb + tb) (pa + ta) (p + t) ∧ sideInArc (pa + ta) (pb + tb) (p₀ + t₀)) →
      r ∈ N.highSide k) := by
  have hM := walkAx_of_goodModel hGM
  have hR := hcorr.1
  set c := (N.chord k).toSet M Q with hc
  have hck : c ∈ N.F M Q := ⟨N.chord k, Dec.chord_mem hk, rfl⟩
  obtain ⟨K₁, K₂, hK, ⟨c₁, hK₁⟩, ⟨c₂, hK₂⟩, hsec₁⟩ := hM.split (hN.1.2.1 hck) hA hB hAB
  obtain ⟨zd, zu, hdK, huK, hdisj⟩ := auto comps_of
  have_hregsub
  obtain ⟨hup, hdn, -⟩ := hS k hk
  -- a region faced at a key strictly inside a side lies in that side's component
  have inK : ∀ r', r' < N.nRegions → ∀ q s, q < M.W.n → 0 < s → s < 1 →
      M.Faces q s (reg r') → ∀ K w, K = connectedComponentIn (M.D \ c) w →
      SideSectorIn M.W K q s → reg r' ⊆ K := by
    intro r' hr' q s hq hs hs1 hfq K w hKw hsec
    obtain ⟨x, hx1, hx2⟩ := auto hM.faces_meets hq _ hsec hfq
    rw [hKw] at hx2 ⊢
    exact sub_comp (regionsIn_isPreconnected (hR r' hr')) (hregsub r' hr') hx1 hx2
  have hne : ∀ r', r' < N.nRegions → (reg r').Nonempty := fun r' hr' =>
    regionsIn_nonempty (hR r' hr')
  -- two regions in a common component `K`: if one is on the low side, so is the other, etc.
  have ceq : ∀ {x w w' : Point}, x ∈ connectedComponentIn (M.D \ c) w →
      x ∈ connectedComponentIn (M.D \ c) w' →
      connectedComponentIn (M.D \ c) w = connectedComponentIn (M.D \ c) w' := fun h h' =>
    (connectedComponentIn_eq h).trans (connectedComponentIn_eq h').symm
  have same : ∀ K : Set Point, ∀ w, K = connectedComponentIn (M.D \ c) w →
      reg r ⊆ K → reg (N.chord k).dn ⊆ K → r ∈ N.lowSide k := by
    intro K w hKw hrK hdK'
    rcases cover hT hk hr with h | h
    · omega
    · exfalso
      obtain ⟨x, hx⟩ := hne r hr
      obtain ⟨y, hy⟩ := hne _ hdn
      -- `K` is the component of `zu` (through `x`) and of `zd` (through `y`)
      have e1 :=
        (ceq (((fun r' h =>
            auto side_sub hM hN hS hR hN.2.1) r h) hx) (hKw ▸ hrK hx)).trans hKw.symm
      have e2 :=
        (ceq (hdK hy) (hKw ▸ hdK' hy)).trans hKw.symm
      exact auto hdisj.notMem_of_mem_left (hdK hy)
  have diff : ∀ K K' : Set Point, ∀ w w', K = connectedComponentIn (M.D \ c) w →
      K' = connectedComponentIn (M.D \ c) w' → Disjoint K K' →
      reg r ⊆ K → reg (N.chord k).dn ⊆ K' → r ∈ N.highSide k := by
    intro K K' w w' hKw hKw' hKK hrK hdK'
    rcases cover hT hk hr with h | h
    · exfalso
      obtain ⟨x, hx⟩ := hne r hr
      obtain ⟨y, hy⟩ := hne _ hdn
      exact hKK.notMem_of_mem_left (((ceq (((fun r' h =>
              side_sub hM hN hS hR hN.2.1 hk hdK h) r h) hx) (hKw ▸ hrK hx)).trans hKw.symm) ▸ hdK hy) (((ceq (hdK hy) (hKw' ▸ hdK' hy)).trans hKw'.symm) ▸ hdK hy)
    omega
  have hdisj12 : Disjoint K₁ K₂ := by
    rw [hK₁, hK₂]; rw [hK₁, hK₂] at hK; exact components_disjoint hK
  constructor
  · rintro (⟨h1⟩ | ⟨h1⟩)
    all_goals grind
  · rintro (⟨h1⟩ | ⟨h1⟩)
    all_goals grind
