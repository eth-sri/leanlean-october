module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.FactsTie

/-!
# WP-C (BuildNF): walk-axiom facts for the region identification

Facts used to identify the regions of a submap with the labels of the stack pass
(`Chazelle.Core.NFBuildStack`):

* `WalkAx.exists_faces_nc`: every region is faced at a **non-cut** position inside a walk edge
  (the proof of `WalkAx.exists_faces`, which picks a position at a generic height, gives it);
* `WalkAx.separates_iff`: a chord separates two keys that are not its attachment keys iff exactly
  one of them lies in the arc from one attachment to the other;
* `WalkAx.not_touches_of_split`: a region faced strictly inside one arc of a chord `j` does not
  touch a chord `i ≠ j` attached strictly inside the other arc of `j`.
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (sideInArc sideLeft ChordSystem freeIn regionsIn TouchesIn sideKey_inj sideLeft_edge sideInArc_swap)
open Chazelle.Jordan (offset convex_det_pos)
open Chazelle.Geometry (lerp point_ext lerp_mem_segment)

namespace WalkAx

variable {F : Set (Set Point)} {U c i j : Set Point} {pa pb p pc : ℕ} {ta tb x x' t tc : ℝ}

variable {M : Model}

section
variable (hM : WalkAx M)
include hM

/-- **Every region is faced at a non-cut position** inside a walk edge. -/
theorem exists_faces_nc (hF : F ⊆ M.Adm) (hfin : F.Finite)
 (hU : U ∈ M.regions F) :
    ∃ p t, p < M.W.n ∧ 0 < t ∧ t < 1 ∧ ¬ M.IsCut F (p + t) ∧ M.Faces p t U := by
  have_hsys
  obtain_y_3
  set_z
  obtain_s
  obtain_r₂
  have_hne
  set ε := min (min r₁ r₂) s / 2 with hε
  have_hε0
  refine ⟨p, t, hp, ht.1, ht.2, ?_, ?_⟩
  · rintro ⟨c, hc, p', t', hA', hk⟩
    obtain ⟨rfl, rfl⟩ := sideKey_inj ht.1.le ht.2 hA'.2.1 hA'.2.2.1 hk
    have hmem := hA'.2.2.2.1
    grind
  filter_upwards_eventually_offset_l
  rw [← sideLeft_edge hne ht]
  grind

/-- **Separation by a chord in terms of one arc.** -/
theorem separates_iff (hc : c ∈ M.Adm)
    (hA : M.W.SideAttach c pa ta) (hB : M.W.SideAttach c pb tb)
    (hAB : M.W.sidePt pa ta ≠ M.W.sidePt pb tb) (hxa : x ≠ pa + ta)
    (hxb : x ≠ pb + tb) (hx'a : x' ≠ pa + ta) (hx'b : x' ≠ pb + tb) :
    M.Separates c x x' ↔
      (sideInArc (pa + ta) (pb + tb) x ↔ ¬ sideInArc (pa + ta) (pb + tb) x') := by
  constructor
  · rintro ⟨pa', pb', ta', tb', hA', hB', hAB'⟩
    obtain ⟨e, -, -, -, -, -, hoth⟩ := hM.attach_other_end hc hA
    have hBe : M.W.sidePt pb tb = e := by grind
    -- every attachment of `c` is `A` or `B`
    have hcase : ∀ q τ, M.W.SideAttach c q τ →
        (q = pa ∧ τ = ta) ∨ (q = pb ∧ τ = tb) := by
      intro q τ hQ
      by_cases h : M.W.sidePt q τ = M.W.sidePt pa ta
      · exact Or.inl (auto hM.attach_unique)
      · exact Or.inr (auto hM.attach_unique)
    have hkab := key_ne_of_pt_ne hA hB hAB
    rcases hcase pa' ta' hA' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hcase pb' tb' hB' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals grind [sideInArc]
  · intro h
    exact ⟨pa, pb, ta, tb, hA, hB, hAB, h⟩

/-- **A region inside one arc of a chord does not touch a chord attached inside the other arc.** -/
theorem not_touches_of_split (hF : F ⊆ M.Adm)
    (hfin : F.Finite) (hi : i ∈ F) (hj : j ∈ F) (hij : i ≠ j)
 (hA : M.W.SideAttach j pa ta) (hB : M.W.SideAttach j pb tb)
    (hAB : M.W.sidePt pa ta ≠ M.W.sidePt pb tb) (hU : U ∈ M.regions F)
    (hp : p < M.W.n) (ht : t ∈ Ioo 0 1) (hin : sideInArc (pa + ta) (pb + tb) (p + t))
    (hf : M.Faces p t U) (hC : M.W.SideAttach i pc tc)
    (hout : sideInArc (pb + tb) (pa + ta) (pc + tc)) : ¬ TouchesIn M.D i U := by
  rintro ⟨z, ⟨hzi⟩, hzU⟩
  have hsys := hM.sys F hF hfin
  obtain ⟨K₁, K₂, hne, ⟨k₁, rfl⟩, ⟨k₂, rfl⟩, hK₁, hK₂⟩ := hM.split (hF hj) hA hB hAB
  obtain ⟨r, hr, hsecr⟩ := hK₂ pc hC.1 tc hC.2.1 hC.2.2.1 hout
  obtain ⟨e, hev, -, hie, hopen, -⟩ := hM.attach_other_end (hF hi) hC
  obtain ⟨s, hs0, hs1, hdist, hleft⟩ := auto exists_left_on_chord
  set x := lerp (M.W.sidePt pc tc) e s
  have hxi : x ∈ i ∩ M.D := ⟨by grind [segment],
    by grind⟩
  have hsub : i ∩ M.D ⊆ M.D \ j := fun y hy =>
    ⟨hy.2, fun hyj => auto hsys.inter_subset_compl hi hj hij _ hy.2⟩
  have hcon := (hsys.chord_inter_nonempty_isPreconnected hi).2.subset_connectedComponentIn
    hxi hsub
  obtain ⟨u, huK, huU⟩ := mem_closure_iff.1 hzU _ ((hM.isOpen.sdiff (hsys.isClosed_chord hj)).connectedComponentIn) (by
      rw [connectedComponentIn_eq (hsecr _ (by rw [mem_ball]; omega) hleft)]; grind)
  apply hne
  rw [connectedComponentIn_eq ((hM.region_subset_of_sector hj hU hp ht hf (by grind)) huU), connectedComponentIn_eq huK]
