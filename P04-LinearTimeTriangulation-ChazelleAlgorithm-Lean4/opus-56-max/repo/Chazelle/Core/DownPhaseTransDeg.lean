module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseTransClip

/-!
# WP-M (T, part 4): regions and degrees after the transition

For the top chain `C` of a simple polygon `Q` (last edge not horizontal) and a chord family `F₀`
of `chainModel C`, with pieces `S₀ = pieces Q F₀`:
* every point of a chord of `F₀` inside `Q` lies on a piece (`mem_piece`);
* every region `V` of `S₀` lies in a region `U` of `F₀` (`exists_chain_region`);
* **(T2)** the degree of `V` is at most the degree of `U` (`deg_le`): each exit of `V` is the
  piece of an exit of `U`, and different exits of `V` come from different chords (`one_piece`).
-/

namespace Chazelle.Core.Trans

@[expose] public section

open Set
open Chazelle.Chain (IsHChordIn TouchesIn freeIn regionsIn)
open Chazelle.Visibility (hseg)

variable {F₀ : Set (Set Point)} {c V U : Set Point}

variable {Q : Polygon} {C : Chain}

section
variable (hQ : Q.Simple) (T : Top Q C)
include hQ T

/-- **Every interior point of a chain chord lies on a piece.** -/
theorem mem_piece
    (hF₀ : F₀ ⊆ C.model.Adm) (hc : c ∈ F₀) {z : Point} (hzc : z ∈ c)
    (hzD : z ∈ Q.interiorModel.D) : ∃ d ∈ pieces Q F₀, z ∈ d := by
  obtain ⟨y, a, b, hch, -, rfl⟩ := hF₀ hc
  obtain ⟨hzy, hza⟩ := hzc
  have hdom := T.interior_sub_dom hQ
  obtain ⟨a', b', ha', ha'x, hxb', hb', hch'⟩ := auto sub_chord _
    (fun h => hch.left_not (hdom h)) (fun h => hch.right_not (hdom h)) (show ((z.1, y) : Point) ∈ Q.filled \ Q.boundary by
      rwa [← hzy])
  refine ⟨hseg y a' b', ⟨⟨y, a', b', hch', rfl⟩, hseg y a b, hc, fun p hp =>
    ⟨hp.1, by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩, hzy, ha'x.le, hxb'.le⟩

/-- **Every region of the pieces lies in a region of the chain family.** -/
theorem exists_chain_region
    (hF₀ : F₀ ⊆ C.model.Adm)
    (hV : V ∈ Q.interiorModel.regions (pieces Q F₀)) :
    ∃ U ∈ C.model.regions F₀, V ⊆ U := by
  obtain_v
  have hfree : V ⊆ freeIn C.model.D F₀ := by
    intro z hz
    have hzV := Chazelle.Chain.regionsIn_subset hV hz
    refine ⟨T.interior_sub_dom hQ hzV.1, fun ⟨c, hc, hzc⟩ => ?_⟩
    obtain ⟨d⟩ := mem_piece hQ T hF₀ hc hzc hzV.1
    exact auto hzV.2
  exact ⟨_, ⟨v, hfree hv, rfl⟩,
    (Chazelle.Chain.regionsIn_isPreconnected hV).subset_connectedComponentIn hv hfree⟩

/-- **(T2) The degree does not grow.** -/
theorem deg_le (hh : (Q.vtx C.m).2 ≠ (Q.vtx 0).2)
 (hF₀ : C.model.ChordFamily C.P F₀)
    (hVU : V ⊆ U) :
    Q.interiorModel.deg (pieces Q F₀) V ≤ C.model.deg F₀ U := by
  classical
  unfold Model.deg
  have_hch
  refine Set.ncard_le_ncard_of_injOn f ?_ ?_ (auto hF₀.1.subset)
  · rintro d ⟨hd, z, ⟨hzd, hzD⟩, hzcl⟩
    exact ⟨hf d hd, z, ⟨hfd d hd hzd, (T.interior_sub_dom hQ) hzD⟩, closure_mono hVU hzcl⟩
  · intro d₁ h₁ d₂ h₂ e
    obtain ⟨y, a, b, hc, -, hcab⟩ := hF₀.2.1 (hf d₁ h₁.1)
    have s1 := hfd d₁ h₁.1
    have s2 := hfd d₂ h₂.1
    rw [← e] at s2
    rw [hcab] at s1 s2
    exact one_piece hQ T hh hc h₁.1.1 h₂.1.1 s1 s2

/-- **(T2) The pieces of a conformal chain family are conformal.** -/
theorem degLe_pieces (hh : (Q.vtx C.m).2 ≠ (Q.vtx 0).2)
 (hF₀ : C.model.ChordFamily C.P F₀) {D : ℕ}
    (hD : C.model.DegLe F₀ D) : Q.interiorModel.DegLe (pieces Q F₀) D := by
  intro V hV
  obtain ⟨U, hU, hVU⟩ := exists_chain_region hQ T hF₀.2.1 hV
  exact (auto deg_le).trans (hD U hU)
