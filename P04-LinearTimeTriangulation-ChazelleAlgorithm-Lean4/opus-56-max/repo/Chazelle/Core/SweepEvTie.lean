module

public import Chazelle.Auto
public import Chazelle.Core.SweepEvKey

/-!
# The sweep (WP-D), stage 3: ties on the `C₁` part and the pieces of a chord of `S₂`

* `tie_dom`: two distinct chords of `F₂⁺` attached at one position off the open right stretch
  meet at a point of the domain of `C₂`, or at the shared vertex;
* `parent_unique`: a chord with two distinct points inside two chords of `S₂` determines them;
* `pieces_le_two`: three chords of `F₂⁺` inside one chord `c ∈ S₂`, attached at points of the
  domain of `C₂`, are not pairwise distinct (each is the piece seen from an end of `c`,
  `piece_of_parent`).
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (sideInArc)
namespace Sweep

section Tie

variable {f e e' c c' e₁ e₂ e₃ : Set Point} {p p₁ p₂ p₃ : ℕ} {t t₁ t₂ t₃ : ℝ} {z u w : Point}
  {S₂ : Set (Set Point)}

variable {J : Merge.Junction}

/-- Every point of an admissible chord of `C` attached at a position has the height of the
position's point. -/
theorem attach_snd_eq (hP : J.P.Simple) (hf : f ∈ J.whole.augChords)
 (hA : J.whole.model.W.SideAttach f p t) (hz : z ∈ f) :
    z.2 = (J.whole.model.W.sidePt p t).2 := by
  obtain ⟨a, b, -, hfab, hy, -⟩ := (FactsChain.walkAx J.whole hP).ends f hf
  have key : ∀ w ∈ f, w.2 = a.2 := by
    grind [segment]
  rw [key z hz, key _ hA.2.2.2.1]

set_option hygiene false

local macro "have_h1_6" : tactic => `(tactic| (
    have h1 := (J.whole.dom_subset_box hzED)
    have e1 := hE zE hzE
    have e2 := hW zW hzW
    refine ⟨abs_lt.2 ⟨?_, ?_⟩, by rw [← hzE2]; exact h1.2⟩))

/-- **The point of a tie off the open right stretch** is in the domain of `C₂` or is the shared
vertex. -/
theorem tie_dom (hP : J.P.Simple) (hS₂ : S₂ ⊆ J.right.augChords)
    (hS₂f : S₂.Finite) (he : e ∈ J.F₂plus S₂) (he' : e' ∈ J.F₂plus S₂)
    (hne : e ≠ e') (hA : J.whole.model.W.SideAttach e p t)
    (hA' : J.whole.model.W.SideAttach e' p t)
    (hout : ¬ (0 < J.oW (p + t) ∧ J.oW (p + t) < Lst J)) :
    J.whole.model.W.sidePt p t ∈ J.right.dom ∨
      J.whole.model.W.sidePt p t = J.shared := by
  have hC := auto corr_right0 J
  set x := J.whole.model.W.sidePt p t with hx
  have hpt : ∀ {f : Set Point}, f ∈ J.F₂plus S₂ → J.whole.model.W.SideAttach f p t →
      ∃ z ∈ f, z ∈ J.whole.dom ∧ z.2 = x.2 := by
    intro f hf hAf
    obtain ⟨z, hz, hzD⟩ := exists_mem_dom hC.hM (hC.hF hf) hAf
    exact ⟨z, hz, hzD, attach_snd_eq hP (F₂plus_subset J hS₂ hf) hAf hz⟩
  -- `x` lies strictly inside the box
  have hbox : x ∈ Chain.box J.whole.radius := by
    rcases hC.hM.tie_pair hC.hF he he' hne hA hA' with ⟨hE, hW⟩ | ⟨hW, hE⟩
    · obtain ⟨zE, hzE, hzED, hzE2⟩ := hpt he hA
      obtain ⟨zW, hzW, hzWD, -⟩ := hpt he' hA'
      have_h1_6
      · linarith [(abs_lt.1 (J.whole.dom_subset_box hzWD).1).1]
      · linarith [(abs_lt.1 h1.1).2]
    · obtain ⟨zE, hzE, hzED, hzE2⟩ := hpt he' hA'
      obtain ⟨zW, hzW, hzWD, -⟩ := hpt he hA
      have_h1_6
      · linarith [(abs_lt.1 (J.whole.dom_subset_box hzWD).1).1]
      · linarith [(abs_lt.1 h1.1).2]
  have hR := FuseMath.radius_of_P J (C' := J.right) rfl
  have hy : x.2 ≤ J.right.top.2 := F₂plus_snd_le J hS₂ he hA.2.2.2.1
  by_cases hxd : x ∈ J.right.dom
  · grind
  · right
    rcases (Merge.not_mem_dom_iff J.right hy).1 hxd with h | h
    · grind
    · by_contra hv
      exact hout (off_right_pt J hP hS₂ hS₂f hA.1 hA.2.1 hA.2.2.1 h hv)

/-- **A chord of `S₂` containing two distinct points of a chord is determined.** -/
theorem parent_unique (hS₂ : S₂ ⊆ J.right.augChords)
 (hc : c ∈ S₂) (hc' : c' ∈ S₂) (huw : u ≠ w) (hu : u ∈ c)
    (hw : w ∈ c) (hu' : u ∈ c') (hw' : w ∈ c') : c = c' := by
  obtain ⟨y, a, b, hH, -, rfl, -⟩ := Merge.augChords_spec (hS₂ hc)
  obtain ⟨y', a', b', hH', -, rfl, -⟩ := Merge.augChords_spec (hS₂ hc')
  have hx : u.1 ≠ w.1 := fun h => huw (Prod.ext h (hu.1.trans hw.1.symm))
  have hconv : ∀ {y a b : ℝ}, u ∈ Visibility.hseg y a b → w ∈ Visibility.hseg y a b →
      (((u.1 + w.1) / 2, y) : Point) ∈ Visibility.hseg y a b ∧
        (((u.1 + w.1) / 2, y) : Point) ≠ (a, y) ∧ (((u.1 + w.1) / 2, y) : Point) ≠ (b, y) := by
    grind [Visibility.hseg]
  have hyy := hu.1.symm.trans hu'.1
  subst hyy
  obtain ⟨hm, hma⟩ := hconv hu hw
  obtain ⟨hm', -⟩ := hconv hu' hw'
  rcases Chain.hchordIn_inter hH hH' hm hm' with ⟨-, rfl, rfl⟩ | ⟨h1, -⟩
  all_goals grind

/-- **At most two pieces of a chord of `S₂`**: three chords of `F₂⁺` inside `c ∈ S₂`, attached at
points of the domain of `C₂`, are not pairwise distinct. -/
theorem pieces_le_two (hP : J.P.Simple)
    (hS₂ : S₂ ⊆ J.right.augChords) (hc : c ∈ S₂)
    (he₁ : e₁ ∈ J.F₂plus S₂) (he₂ : e₂ ∈ J.F₂plus S₂) (he₃ : e₃ ∈ J.F₂plus S₂) (h₁ : e₁ ⊆ c)
    (h₂ : e₂ ⊆ c) (h₃ : e₃ ⊆ c)
    (hA₁ : J.whole.model.W.SideAttach e₁ p₁ t₁)
    (hA₂ : J.whole.model.W.SideAttach e₂ p₂ t₂)
    (hA₃ : J.whole.model.W.SideAttach e₃ p₃ t₃)
    (hD₁ : J.whole.model.W.sidePt p₁ t₁ ∈ J.right.dom)
    (hD₂ : J.whole.model.W.sidePt p₂ t₂ ∈ J.right.dom)
    (hD₃ : J.whole.model.W.sidePt p₃ t₃ ∈ J.right.dom) :
    e₁ = e₂ ∨ e₁ = e₃ ∨ e₂ = e₃ := by
  rcases piece_of_parent J hP hS₂ he₁ hc h₁ hA₁ hD₁ with ⟨-, k₁⟩ | ⟨-, k₁⟩ <;>
    rcases piece_of_parent J hP hS₂ he₂ hc h₂ hA₂ hD₂ with ⟨-, k₂⟩ | ⟨-, k₂⟩ <;>
    rcases auto piece_of_parent J with ⟨-, k₃⟩ | ⟨-, k₃⟩
  all_goals grind
