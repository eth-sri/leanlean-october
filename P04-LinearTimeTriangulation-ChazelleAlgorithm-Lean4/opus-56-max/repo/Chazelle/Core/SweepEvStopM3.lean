module

public import Chazelle.Auto
public import Chazelle.Core.SweepEvStopL

/-!
# The sweep (WP-D), stage 2: the attachments of a stop chord and its auxiliary data (mathematics)

For an admissible code `(kind, k, b)` with a free direction, the stop chord `e` has exactly two
attachments: the arrival position of its origin `a` (direction `-σ`) and that of its far end `w`
(direction `σ`) (`orig_attach`).  Hence (`anc_iff`, `pocket_iff`) `e` is anchored (a bracket)
iff one of them (none of them) is at offset `< Lst`, and it is a pocket iff one of them is at
offset `0`.  The parent of `e` (`parent_*`): the chord `k` for a wall piece; for the shared and
top chords the chord of `N₂` with its end in the direction `σ` at the origin.
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology
open Chazelle.Chain (sideLeft)
open Chazelle.Visibility (rayPt rayPt_fst rayPt_snd)
namespace SweepStop

open Sweep

variable {kind k b p₀ p₁ q : ℕ} {t₀ t₁ s : ℝ} {c c' : Set Point}

variable {P : Polygon} {J : Merge.Junction} {N : NF}

/-- The data of an admissible code with a free direction. -/
structure OrgD (P : Polygon) (J : Merge.Junction) (N : NF) (kind k b : ℕ) : Prop where
  ok : StOK P J N kind k b
  free : J.whole.FreeAt (J.stOrig P.sheared N kind k b) (dirOf b)

variable (hP : J.P.Simple) (hN : J.right.model.IsNF P.sheared N)
include hP hN

section
variable (hD : OrgD P J N kind k b)
include hD

/-- **The attachments of a stop chord.** -/
theorem orig_attach :
    (∀ p t, Arrival J.whole.model.W (J.stOrig P.sheared N kind k b) (-dirOf b) p t →
      J.whole.model.W.SideAttach (J.stopSet P.sheared N kind k b) p t ∧
      J.whole.model.W.sidePt p t = (if b = 1 then Merge.lend (J.stopSet P.sheared N kind k b)
        else Merge.rend (J.stopSet P.sheared N kind k b))) ∧
    (∀ p t, Arrival J.whole.model.W
        (farPt J.whole (J.stOrig P.sheared N kind k b) (dirOf b)) (dirOf b) p t →
      J.whole.model.W.SideAttach (J.stopSet P.sheared N kind k b) p t ∧
      J.whole.model.W.sidePt p t = (if 1 - b = 1 then
        Merge.lend (J.stopSet P.sheared N kind k b) else Merge.rend (J.stopSet P.sheared N kind k b))) ∧
    (∀ p t, J.whole.model.W.SideAttach (J.stopSet P.sheared N kind k b) p t →
      Arrival J.whole.model.W (J.stOrig P.sheared N kind k b) (-dirOf b) p t ∨
      Arrival J.whole.model.W
        (farPt J.whole (J.stOrig P.sheared N kind k b) (dirOf b)) (dirOf b) p t) := by
  obtain ⟨hok, hf⟩ := hD
  obtain ⟨haD, ha2, -⟩ := auto stOrig_facts
  have ha : (J.stOrig P.sheared N kind k b).2 ≤ J.whole.top.2 := le_trans ha2 J.right_top_le
  have hσ := dirOf_cases' b
  rw [stopSet_eq]
  set a := J.stOrig P.sheared N kind k b
  obtain ⟨hT, -⟩ := auto Merge.hit_of_freeAt J.whole
  have hends : (if b = 1 then Merge.lend (J.whole.shoot a (dirOf b))
        else Merge.rend (J.whole.shoot a (dirOf b))) = a ∧
      (if 1 - b = 1 then Merge.lend (J.whole.shoot a (dirOf b))
        else Merge.rend (J.whole.shoot a (dirOf b))) = farPt J.whole a (dirOf b) := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hok.2.1 with rfl | rfl
    · rw [dirOf_zero] at hT ⊢
      obtain ⟨h1⟩ := ends_shoot_neg J.whole hT.le
      grind
    · rw [dirOf_one] at hT ⊢
      obtain ⟨h1⟩ := ends_shoot_pos J.whole hT.le
      grind
  refine ⟨fun p t hA => ⟨auto attach_of_origin, by rw [hends.1]; exact hA.2.2.2.1⟩,
    fun p t hA => ⟨auto attach_of_far, by rw [hends.2]; exact hA.2.2.2.1⟩,
    fun p t hA => ?_⟩
  rcases attach_cases hP ha hσ hf hA with ⟨-, h⟩ | ⟨-, h⟩
  all_goals grind

/-- **The two attachments** of a stop chord: any attachment is the arrival position of the
origin or that of the far end. -/
theorem attach_two
    (h₀ : Arrival J.whole.model.W (J.stOrig P.sheared N kind k b) (-dirOf b) p₀ t₀)
    (h₁ : Arrival J.whole.model.W
      (farPt J.whole (J.stOrig P.sheared N kind k b) (dirOf b)) (dirOf b) p₁ t₁)
 (hA : J.whole.model.W.SideAttach (J.stopSet P.sheared N kind k b) q s) :
    (q = p₀ ∧ s = t₀) ∨ (q = p₁ ∧ s = t₁) := by
  obtain ⟨i1, i2, i3⟩ := auto orig_attach
  have hM := FactsChain.walkAx J.whole hP
  rcases i3 q s hA with h | h
  · exact Or.inl (auto hM.attach_unique (F₂plus_subset J hN.1.2.1 ((stop_mem hP hN hD.ok hD.free).1)))
  · exact Or.inr (auto hM.attach_unique (F₂plus_subset J hN.1.2.1 ((stop_mem hP hN hD.ok hD.free).1)))

/-- **Anchored, pocket**: from the offsets of the two attachments. -/
theorem anc_pocket_iff
    (h₀ : Arrival J.whole.model.W (J.stOrig P.sheared N kind k b) (-dirOf b) p₀ t₀)
    (h₁ : Arrival J.whole.model.W
      (farPt J.whole (J.stOrig P.sheared N kind k b) (dirOf b)) (dirOf b) p₁ t₁) :
    (¬ EvBrk J (J.stopSet P.sheared N kind k b) ↔
      J.oW (p₀ + t₀) < Lst J ∨ J.oW (p₁ + t₁) < Lst J) ∧
    ((∀ q s, J.whole.model.W.SideAttach (J.stopSet P.sheared N kind k b) q s →
      J.oW (q + s) ≠ 0) ↔ J.oW (p₀ + t₀) ≠ 0 ∧ J.oW (p₁ + t₁) ≠ 0) := by
  obtain ⟨i1, i2, -⟩ := auto orig_attach
  refine ⟨⟨fun h => ?_, fun h hb => ?_⟩, ⟨by grind, fun h q s hA => ?_⟩⟩
  · unfold EvBrk at h
    grind [attach_two]
  · rcases h with h | h
    · exact absurd (hb _ _ ((i1 p₀ t₀ h₀).1)) (not_le.2 h)
    · exact absurd (hb _ _ ((i2 p₁ t₁ h₁).1)) (not_le.2 h)
  grind [attach_two]

/-- The origin and the far end of a stop chord are distinct points of it. -/
theorem orig_far_ne :
    J.stOrig P.sheared N kind k b ≠ farPt J.whole (J.stOrig P.sheared N kind k b) (dirOf b) ∧
      J.stOrig P.sheared N kind k b ∈ J.stopSet P.sheared N kind k b ∧
      farPt J.whole (J.stOrig P.sheared N kind k b) (dirOf b) ∈ J.stopSet P.sheared N kind k b := by
  obtain ⟨hok, hf⟩ := hD
  obtain ⟨-, ha2, -⟩ := auto stOrig_facts
  have hσ := dirOf_cases' b
  obtain ⟨hT, -⟩ := Merge.hit_of_freeAt J.whole (le_trans ha2 J.right_top_le) hσ hf
  rw [stopSet_eq]
  refine ⟨fun h => ?_, ?_, rayPt_mem_shoot _ _ _ hT.le le_rfl⟩
  · have := congrArg Prod.fst h
    unfold farPt at this
    simp only [rayPt_fst] at this
    rcases hσ with h' | h' <;> rw [h'] at this hT <;> linarith
  · have := rayPt_mem_shoot J.whole (J.stOrig P.sheared N kind k b) (dirOf b) le_rfl hT.le
    grind

/-- **At most one parent**: two chords of `S₂` containing a stop chord are equal. -/
theorem parent_eq
    (hc : c ∈ N.F J.right.model P.sheared) (hc' : c' ∈ N.F J.right.model P.sheared)
    (h : J.stopSet P.sheared N kind k b ⊆ c) (h' : J.stopSet P.sheared N kind k b ⊆ c') : c = c' := by
  obtain ⟨hne, h1, h2⟩ := auto orig_far_ne
  exact parent_unique hN.1.2.1 hc hc' hne (h h1) (h h2) (h' h1) (h' h2)

end

omit hP hN in
/-- **The parent of a wall piece** is its chord. -/
theorem parent_wall (hN : J.right.model.IsNF P.sheared N)
    (hD : OrgD P J N 1 k b) :
    J.stopSet P.sheared N 1 k b ⊆ (N.chord k).toSet J.right.model P.sheared := by
  obtain ⟨-, hb, hw, -⟩ := hD.ok
  obtain ⟨hk, -⟩ := hw rfl
  obtain ⟨-, hcase⟩ := auto stOrig_wall
  rw [stopSet_eq]
  refine shoot_sub_end hN.1.2.1 (chord_mem hk) ?_
  rcases hcase with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · exact Or.inl ⟨dirOf_one, h⟩
  · exact Or.inr ⟨dirOf_zero, h⟩

omit hP in
omit hN in
/-- **The parent of a shared or top chord**: a chord `c` of `S₂` contains it iff its end in the
direction `σ` is the origin. -/
theorem parent_vt_iff {S₂ : Set (Set Point)} (hS₂ : S₂ ⊆ J.right.augChords)
    {a : Point}
    (haR : a ∈ J.right.set) (hb : b ≤ 1)
    (hf : J.whole.FreeAt a (dirOf b)) (hc : c ∈ S₂) :
    J.whole.shoot a (dirOf b) ⊆ c ↔
      (b = 1 ∧ Merge.lend c = a) ∨ (b = 0 ∧ Merge.rend c = a) := by
  obtain ⟨hT, -⟩ := Merge.hit_of_freeAt J.whole (le_trans (J.right.snd_le_top_of_mem_set haR) J.right_top_le) (dirOf_cases' b) hf
  constructor
  · intro hsub
    obtain ⟨y, l, r, hH, -, rfl, hl⟩ := Merge.augChords_spec (hS₂ hc)
    have ha0 : a ∈ Visibility.hseg y l r := hsub (by
      have := rayPt_mem_shoot J.whole a (dirOf b) le_rfl hT.le
      grind)
    obtain ⟨hay, hal, har⟩ := ha0
    -- `a` is an end of the chord
    have hend : a.1 = l ∨ a.1 = r := by
      by_contra hne
      push Not at hne
      exact (fun hd => J.right.not_mem_set_of_mem_dom hd haR) (by
        have := auto hH.open_mem a.1 _ (lt_of_le_of_ne har hne.2)
        grind)
    -- the points just after `a` along the ray are in the chord
    set s := min (J.whole.hitParam a (dirOf b)) ((r - l) / 2) with hs
    have hs0 : 0 < s := lt_min hT (by linarith [hH.lt])
    have hmem := hsub (rayPt_mem_shoot J.whole a (dirOf b) hs0.le (min_le_left _ _))
    obtain ⟨-, h1, h2⟩ := hmem
    simp only [rayPt_fst] at h1 h2
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hb with rfl | rfl
    · rw [dirOf_zero] at h1 h2
      grind
    · rw [dirOf_one] at h1 h2
      grind
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
    · exact shoot_sub_end hS₂ hc (Or.inl ⟨dirOf_one, h.symm⟩)
    · exact shoot_sub_end hS₂ hc (Or.inr ⟨dirOf_zero, h.symm⟩)
