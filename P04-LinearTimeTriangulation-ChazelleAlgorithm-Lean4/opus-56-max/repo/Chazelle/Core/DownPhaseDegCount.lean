module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseDegSide

/-!
# Degree bound on host curves, part 4: the degree bound

`HSegObs.deg_leH`: in the setting `HSegObs.GoodH R S t` (segment obstacles that may be horizontal
and share heights, at most `t` vertices per height), every region of a finite family of
horizontal chords of the domain containing the vertex chords is touched by at most `2 (t + 1)`
chords.  The proof is `SegObs.deg_le_four` with the side count `Trap.ncard_sideH` in place of the
two-chord side count: above the region lies either one crossing chord or at most `t + 1` chords of
the top side, and symmetrically below.
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (IsHChordIn freeIn regionsIn TouchesIn box)
open Chazelle.Visibility (hseg)
open Chazelle.Geometry (point_ext)

namespace HSegObs

open SegObs SegObs.Trap

variable {R : ℝ} {S : Set (Point × Point)} {t : ℕ}

/-- **Degree `≤ 2 (t + 1)`**: every region of a finite family of horizontal chords of the domain
that contains the vertex chords is touched by at most `2 (t + 1)` of them. -/
theorem deg_leH (hS : GoodH R S t) {G : Set (Set Point)} (hG : ∀ c ∈ G, HCD (dom R S) c)
    (hGfin : G.Finite) (hfull : FullAt R S G) {U : Set Point}
    (hU : U ∈ regionsIn (dom R S) G) :
    {c | c ∈ G ∧ TouchesIn (dom R S) c U}.ncard ≤ 2 * (t + 1) := by
  classical
  set D := dom R S with hD
  obtain ⟨q, hqf, rfl⟩ := hU
  obtain ⟨sL, sR, y₁, y₂, h⟩ := exists_trapH hS hfull hqf.1 hqf.2
  set T := tr sL sR y₁ y₂ with hTdef
  set U := connectedComponentIn (freeIn D G) q with hUdef
  have hUT : U ⊆ T := auto h.region_subsetH
  have hTD : T ⊆ D := h.tr_subset_domH hS
  have_hqT
  have hmid : ∀ z ∈ D, z ∈ ctr sL sR y₁ y₂ → y₁ < z.2 → z.2 < y₂ → z ∈ T := by
    intro_z
    exact ⟨hz1, hz2, lt_of_le_of_ne h3 fun e => hzD.2 (h.memLH h1 h2 e.symm),
      lt_of_le_of_ne h4 fun e => hzD.2 (auto h.memRH)⟩
  -- a chord meeting `T` contains its whole slice
  have_hslice
  have_habove
  have_hclle
  have hE₁ : E₁.ncard ≤ t + 1 := by
    by_cases_hA
    · obtain_c₀_2
      calc E₁.ncard ≤ ({c₀} : Set (Set Point)).ncard := ncard_le_ncard hsub1 (finite_singleton _)
        _ ≤ t + 1 := by rw [ncard_singleton]; omega
    · push Not at hA
      refine h.ncard_sideH hS h.y₁_lt_y₂.le le_rfl (sideOK_top hS h) fun c hc => ?_
      obtain_z
  -- at most two chords below
  have hE₂ : E₂.ncard ≤ t + 1 := by
    by_cases_hA_2
    · obtain_c₀
      calc E₂.ncard ≤ ({c₀} : Set (Set Point)).ncard := ncard_le_ncard hsub1 (finite_singleton _)
        _ ≤ t + 1 := by rw [ncard_singleton]; omega
    · push Not at hA
      refine h.ncard_sideH hS le_rfl h.y₁_lt_y₂.le (sideOK_bot hS h) fun c hc => ?_
      obtain_z_2
  calc {c | c ∈ G ∧ TouchesIn D c U}.ncard ≤ (E₁ ∪ E₂).ncard := ncard_le_ncard (by
      rintro_c_4
      · rcases h1.lt_or_eq with h1 | h1
        · rcases_lt_or_gt_of_ne
          · exact Or.inl ⟨hc, z, hz, hzD, hzU, by grind⟩
          · exact Or.inr ⟨hc, z, hz, hzD, hzU, by grind⟩
        · exact_inr
      · exact Or.inl ⟨hc, z, hz, hzD, hzU, Or.inl h2⟩) ((hGfin.subset fun c hc => hc.1).union (hGfin.subset fun c hc => hc.1))
    _ ≤ E₁.ncard + E₂.ncard := ncard_union_le _ _
    _ ≤ 2 * (t + 1) := by omega
