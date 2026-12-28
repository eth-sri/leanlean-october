module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseLocal

/-!
# Down step, part 1: independence across regions

Chords are added to a family `S` inside several of its regions at once (`T ⊇ S`).  For a region
`R` of `S` and an intermediate family `S ⊆ G ⊆ T` such that every chord of `T` outside `G` meets
the domain only inside another region `R' ≠ R` of `S` (`OutOther`), a region `V ⊆ R` of `T`:

* is a region of `G` (`region_restrict`);
* is touched by the same chords in `T` and in `G` (`touch_restrict`, `exits_restrict`);
* has the same weight in `T` and in `G` (`weight_restrict`, by `Gran.weightLocal`, removing the
  chords of the other regions one at a time).

Design: `docs/design-downphase-nf.md` §4.2.
-/

namespace Chazelle.Core.DownStep

@[expose] public section

open Set Filter Topology
open Chazelle.Chain (ChordSystem freeIn regionsIn TouchesIn)

/-- Every chord of `T` outside `G` meets the domain only inside a region `R' ≠ R` of `S`. -/
def OutOther (D : Set Point) (S G T : Set (Set Point)) (R : Set Point) : Prop :=
  ∀ c ∈ T, c ∉ G → ∃ R' ∈ regionsIn D S, R' ≠ R ∧ c ∩ D ⊆ R'

variable {D : Set Point} {S G T : Set (Set Point)} {R V : Set Point}

theorem OutOther.mono {H : Set (Set Point)} (h : OutOther D S G T R) (hGH : G ⊆ H) :
    OutOther D S H T R := fun c hc hcH => auto h c

/-- **A region inside `R` of the full family is a region of the intermediate family.** -/
theorem region_restrict (hSG : S ⊆ G) (hGT : G ⊆ T) (hR : R ∈ regionsIn D S)
    (hK : OutOther D S G T R) (hV : V ∈ regionsIn D T) (hVR : V ⊆ R) : V ∈ regionsIn D G := by
  obtain_v
  have hVG : V ⊆ freeIn D G :=
    (Chazelle.Chain.regionsIn_subset hV).trans (Chazelle.Chain.freeIn_anti D hGT)
  set W := connectedComponentIn (freeIn D G) v with hW
  exact ⟨v, hVG hv, Subset.antisymm ((Chazelle.Chain.regionsIn_isPreconnected hV).subset_connectedComponentIn hv hVG) (by
      rw [Chazelle.Chain.regionsIn_eq_component hV hv]
      exact isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn (hVG hv)) fun w hw => by
          have hwG := connectedComponentIn_subset _ _ hw
          refine ⟨hwG.1, ?_⟩
          rintro ⟨c, hc, hwc⟩
          by_cases hcG : c ∈ G
          · exact auto hwG.2
          · obtain ⟨R', hR', hne, hsub⟩ := hK c hc hcG
            exact (Chazelle.Chain.regionsIn_disjoint_of_ne hR' hR hne).le_bot
              ⟨hsub ⟨hwc, hwG.1⟩, (Chazelle.Chain.subset_regionsIn_of_inter hR
                isPreconnected_connectedComponentIn ((connectedComponentIn_subset _ _).trans (Chazelle.Chain.freeIn_anti D hSG)) ⟨v, mem_connectedComponentIn (hVG hv), hVR hv⟩) hw⟩)⟩

section
variable (hsys : ChordSystem D T) (hST : S ⊆ T)
include hsys hST

/-- **The chords of the other regions do not touch `V`.** -/
theorem touch_restrict (hR : R ∈ regionsIn D S)
    (hK : OutOther D S G T R) (hVR : V ⊆ R) {c : Set Point} (hc : c ∈ T) (hcG : c ∉ G) :
    ¬ TouchesIn D c V := by
  rintro ⟨z, ⟨hzc⟩, hzV⟩
  obtain ⟨R', hR', hne, hsub⟩ := hK c hc hcG
  obtain ⟨w, hwR', hwV⟩ := auto mem_closure_iff.1 hzV R' (hsys.regionsIn_open hST hR')
  exact (Chazelle.Chain.regionsIn_disjoint_of_ne hR' hR hne).le_bot ⟨hwR', hVR hwV⟩

/-- **The exits of `V` in the full family are its exits in the intermediate family.** -/
theorem exits_restrict (hGT : G ⊆ T)
    (hR : R ∈ regionsIn D S) (hK : OutOther D S G T R) (hVR : V ⊆ R) :
    {c | c ∈ T ∧ TouchesIn D c V} = {c | c ∈ G ∧ TouchesIn D c V} := by
  grind [touch_restrict]

end

/-- **The weight of `V` in the full family is its weight in the intermediate family.** -/
theorem weight_restrict {M : Model} (hM : WalkAx M) (hT : T ⊆ M.Adm) (hfin : T.Finite)
    (hSG : S ⊆ G) (hGT : G ⊆ T) (hR : R ∈ M.regions S) (hK : OutOther M.D S G T R)
    (hV : V ∈ M.regions T) (hVR : V ⊆ R) : M.weight T V = M.weight G V := by
  have key : ∀ K : Set (Set Point), K.Finite → K ⊆ T \ G →
      M.weight (G ∪ K) V = M.weight G V := by
    intro K hKf
    refine Set.Finite.induction_on K hKf ?_ ?_
    · intro _; rw [union_empty]
    · intro c K hcK _ ih hsub
      set H := G ∪ insert c K with hH
      have hHd : H \ {c} = G ∪ K := by
        grind
      have := auto (Gran.weightLocal hM hT hfin) H _ c _ V (auto region_restrict (hSG.trans subset_union_left) _ hR (hK.mono subset_union_left)) (touch_restrict (hM.sys T hT hfin) (hSG.trans hGT) hR hK hVR (by grind) (by grind))
      grind
  rw [show T = G ∪ (T \ G) by grind]
  exact key _ (hfin.subset sdiff_subset) subset_rfl
