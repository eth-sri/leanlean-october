module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepTop
public import Chazelle.Core.SweepChainT2

/-!
# The sweep (WP-D), part 11: the event-loop invariant (stack rule for wall pieces)

* `side_region_exists`, `after_side`, `before_side`, `after_side_tie`: the region faced just after
  (before) a cut key lies on a side of a chord attached there (event-loop item (c)).
* `transparent_closed`, `composite_transparent`: a closed block of keys is transparent; in
  particular two wall pieces of one wall-to-wall chord of `S₂` meeting at a vertex of `C₁` form a
  transparent bracket (the stack rule, design §10.t).
* `Valid`: the invariant of the sweep's label `λ` for the current region `G` of `F₂⁺`: every
  label of `G` is `λ`, and if `G` has no label, `λ` is a virtual label of `G` or `G` is the middle
  region of a tie leaving the stretch.
* `valid_of_vlabel`, `valid_of_rlabel`, `valid_of_tieOut`: the rules of the event loop establish
  `Valid`; `detect_valid`: from a valid state, the next stretch-anchored cut is found.
* `F₂plus_cases`, `shared_tie_partner`: event-loop item (b).

## RAM obligations (accepted design, §10.t and round 8)

* **Wall pieces (stack rule).**  Both attachments of every piece seen from a box-wall endpoint of
  a chord of `S₂` are precomputed stops.  At the first one the label is pushed, at the second one
  it is popped (`bracket_transparent`, `composite_transparent`), except when the attachment on
  `C₁` is a tie with a stretch-anchored piece of the same chord, where the fused rule of that
  piece applies.  The precomputation shoots from the wall point `b` in the model of `C₁` at the
  arcs of the region of `S₁` of `b`, **splitting the subarc at the key of `b`** so that the origin
  is not on the target subarc (`ShooterOK`, finding E2).
* **Queries at the shared vertex** are answered by the shared chord in the query's direction
  (when free); no shot is made in the model of `C₂` (E2).
* **Detection shots** are made from endpoints of exit chords of the label that are neither the
  shared vertex (shared chords are always candidates) nor on the box (wall pieces are stops) nor
  on the slit of `C₁` (such a chord is at or above the top of `C₁` and meets `C₁` at most at its
  top vertex, a vertex case; otherwise the shot is skipped).
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (sideInArc sideLeft sideKey_inj)
open WalkEmbed

namespace Sweep

/-! ## The region after a cut key (item (c)) -/

variable {M : Model} {F S₂ : Set (Set Point)} {c U U' e G ce cw L : Set Point} {ρ t dir t₀ : ℝ}
  {p p₀ : ℕ} {Q : Polygon}

/-- Every chord of a finite admissible family has a region on each side. -/
theorem side_region_exists (hM : WalkAx M) (hF : F ⊆ M.Adm)
    (hfin : F.Finite) (hc : c ∈ F) (hρ : ρ = 1 ∨ ρ = -1) :
    ∃ U ∈ M.regions F, M.SideOf ρ c U := by
  obtain_Up
  · exact ⟨Up, hUp, fun z hz hzD => auto (hside z hz hzD).mono⟩
  · exact_Dn

/-- Two regions faced just after the same position are equal. -/
theorem after_unique (ht1 : t < 1)
 (hU : U ∈ M.regions F) (hU' : U' ∈ M.regions F)
    (h : AfterFaces M p t U) (h' : AfterFaces M p t U') : U = U' := by
  obtain ⟨δ, hδ, h1⟩ := h
  obtain ⟨δ', hδ'⟩ := h'
  set s := min (min δ δ') (1 - t) / 2 with hs
  have hs2 : s < δ' := by
    grind
  exact auto WalkAx.faces_unique hU hU' (auto h1 s)

/-- Two regions faced just before the same position are equal. -/
theorem before_unique (ht0 : 0 ≤ t)
 (hU : U ∈ M.regions F) (hU' : U' ∈ M.regions F)
    (h : BeforeFaces M p t U) (h' : BeforeFaces M p t U') : U = U' := by
  obtain ⟨δ, hδ, h1a, h1b⟩ := h
  obtain ⟨δ', hδ'⟩ := h'
  rcases ht0.lt_or_eq with htp | ht00
  · set s := min (min δ δ') t / 2 with hs
    have hs2 : s < δ' := by
      grind
    exact auto WalkAx.faces_unique hU hU' (auto h1a htp s)
  · subst ht00
    set s := min δ δ' / 2 with hs
    exact auto WalkAx.faces_unique hU hU' (auto h1b rfl s)

section
variable (hGM : M.GoodModel) (hFam : M.ChordFamily Q F) (he : e ∈ F) (hA : M.W.SideAttach e p t)
  (huniq : ∀ e' ∈ F, M.W.SideAttach e' p t → e' = e)
  (hdir : (dir = 1 ∧ ∀ z ∈ e, (M.W.sidePt p t).1 ≤ z.1) ∨ (dir = -1 ∧ ∀ z ∈ e, z.1 ≤ (M.W.sidePt p t).1))
  (hG : G ∈ M.regions F)
include hGM hFam he hA huniq hdir hG

/-- **The region faced just after a uniquely attached chord** lies on its side `-dir` (item
(c)). -/
theorem after_side
    (hW : AfterFaces M p t G) : M.SideOf (-dir) e G := by
  have hρ : -dir = 1 ∨ -dir = -1 := by
    grind
  obtain ⟨U, hU, hS⟩ := side_region_exists (walkAx_of_goodModel hGM) hFam.2.1 hFam.1 he hρ
  rw [after_unique hA.2.2.1 hG hU hW (auto ((auto faced_or_middle).1 huniq).1)]
  omega

/-- **The region faced just before a uniquely attached chord** lies on its side `dir` (item
(c)). -/
theorem before_side
    (hW : BeforeFaces M p t G) : M.SideOf dir e G := by
  have hρ : dir = 1 ∨ dir = -1 := by
    grind
  obtain ⟨U, hU, hS⟩ := side_region_exists (walkAx_of_goodModel hGM) hFam.2.1 hFam.1 he hρ
  rw [before_unique hA.2.1 hG hU hW (auto ((auto faced_or_middle).1 huniq).2)]
  omega

end

/-- **The regions faced around a tie** (item (c)): at a tie whose leaving edge goes down, the
region faced just after is below the east chord and the region faced just before is below the
west chord; when the edge goes up, the region faced just after is above the west chord and the
region faced just before is above the east chord. -/
theorem after_side_tie (hGM : M.GoodModel)
    (hFam : M.ChordFamily Q F) (hce : ce ∈ F) (hcw : cw ∈ F)
    (hne : cw ≠ ce) (hAe : M.W.SideAttach ce p t)
    (hAw : M.W.SideAttach cw p t) (hE : ∀ z ∈ ce, (M.W.sidePt p t).1 ≤ z.1)
    (hWd : ∀ z ∈ cw, z.1 ≤ (M.W.sidePt p t).1) (hG : G ∈ M.regions F) :
    ((M.wb p).2 < (M.wa p).2 → AfterFaces M p t G → M.SideOf (-1) ce G) ∧
    ((M.wb p).2 < (M.wa p).2 → BeforeFaces M p t G → M.SideOf (-1) cw G) ∧
    ((M.wa p).2 < (M.wb p).2 → AfterFaces M p t G → M.SideOf 1 cw G) ∧
    ((M.wa p).2 < (M.wb p).2 → BeforeFaces M p t G → M.SideOf 1 ce G) := by
  have hM := walkAx_of_goodModel hGM
  have_hF
  obtain ⟨Ue, hUe, hSe⟩ := side_region_exists hM hF hfin hce (Or.inr rfl)
  obtain ⟨Uw, hUw, hSw⟩ := side_region_exists hM hF hfin hcw (Or.inr rfl)
  obtain ⟨Ue', hUe', hSe'⟩ := side_region_exists hM hF hfin hce (Or.inl rfl)
  obtain ⟨Uw', hUw', hSw'⟩ := side_region_exists hM hF hfin hcw (Or.inl rfl)
  have fe := fun {ρ U} hρ hU (hS : M.SideOf ρ ce U) =>
    auto (faced_or_middle hGM hFam hce hAe hρ hU hS (Or.inl ⟨rfl, hE⟩)).2 cw
  have fw := fun {ρ U} hρ hU (hS : M.SideOf ρ cw U) =>
    (faced_or_middle hGM hFam hcw hAw hρ hU hS (Or.inr ⟨rfl, hWd⟩)).2 ce hce hne.symm hAe
  refine ⟨fun hdn hW => ?_, fun hdn hW => ?_, fun hup hW => ?_, fun hup hW => ?_⟩
  · obtain ⟨-, -, h, -⟩ := fe (Or.inr rfl) hUe hSe
    rw [after_unique hAe.2.2.1 hG hUe hW (auto ((h hdn).2 rfl).1)]; omega
  · obtain ⟨-, -, h, -⟩ := fw (Or.inr rfl) hUw hSw
    rw [before_unique hAw.2.1 hG hUw hW (auto ((h hdn).2 rfl).2)]; omega
  · obtain ⟨-, -, -, h⟩ := fw (Or.inl rfl) hUw' hSw'
    rw [after_unique hAw.2.2.1 hG hUw' hW (auto ((h hup).2 rfl).1)]; omega
  · obtain ⟨-, -, -, h⟩ := fe (Or.inl rfl) hUe' hSe'
    rw [before_unique hAe.2.1 hG hUe' hW (auto ((h hup).2 rfl).2)]; omega

/-! ## Transparent blocks (the stack rule) -/

/-! ## The invariant -/

section Inv

variable (J : Merge.Junction)

/-- **The middle region of a tie of top chords leaving the stretch** (case G, above the two top
chords at the split vertex): two distinct chords of `F₂⁺` through the top of `C₂` attached at a
vertex position inside the right stretch (not its base), with far attachments off the stretch,
and `G` on the same side of both. -/
def TieOut (S₂ : Set (Set Point)) (G : Set Point) : Prop :=
  ∃ e e' d pb pb' tb tb' ρ,
    e ∈ J.F₂plus S₂ ∧ e' ∈ J.F₂plus S₂ ∧ e' ≠ e ∧ d ≠ 0 ∧ d < J.rL1 + J.rL2 ∧
    J.whole.model.W.SideAttach e ((6 + J.whole.tpos J.m₁ + d) % J.whole.model.W.n) 0 ∧
    J.whole.model.W.SideAttach e'
      ((6 + J.whole.tpos J.m₁ + d) % J.whole.model.W.n) 0 ∧
    J.whole.model.W.SideAttach e pb tb ∧ J.whole.model.W.SideAttach e' pb' tb' ∧
    J.whole.model.W.sidePt pb tb ≠ J.whole.model.W.sidePt
      ((6 + J.whole.tpos J.m₁ + d) % J.whole.model.W.n) 0 ∧
    J.whole.model.W.sidePt pb' tb' ≠ J.whole.model.W.sidePt
      ((6 + J.whole.tpos J.m₁ + d) % J.whole.model.W.n) 0 ∧
    ¬ (0 < off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (pb + tb) ∧
      off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (pb + tb) <
        ((J.rL1 + J.rL2 : ℕ))) ∧
    ¬ (0 < off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (pb' + tb') ∧
      off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (pb' + tb') <
        ((J.rL1 + J.rL2 : ℕ))) ∧
    (ρ = 1 ∨ ρ = -1) ∧ J.whole.model.SideOf ρ e G ∧ J.whole.model.SideOf ρ e' G ∧
    J.right.top ∈ e ∧ J.right.top ∈ e'

/-- **The invariant of the sweep's label** `λ` for the current region `G`: every label of `G` is
`λ`; if `G` has no label, `λ` is a virtual label of `G` or `G` is the middle region of a tie
leaving the stretch (the cases in which the next stretch-anchored cut is found). -/
def Valid (S₂ : Set (Set Point)) (G L : Set Point) : Prop :=
  (∀ V ∈ J.right.model.regions S₂, J.RLabel S₂ G V → LabS J S₂ L V) ∧
    ((∀ V, ¬ J.RLabel S₂ G V) → VLabel J S₂ G L ∨ TieOut J S₂ G)

section
variable (hP : J.P.Simple)
include hP

/-- **Rule for fused chords, events after the stack pops of tie partners** (λ := the recorded side
of the chord of `S₂`): a virtual label is valid. -/
theorem valid_of_vlabel
    (hS₂ : J.right.model.ChordFamily Q S₂)
    (hF : J.whole.model.ChordFamily Q (J.F₂plus S₂))
    (hG : G ∈ J.whole.model.regions (J.F₂plus S₂))
    (hL : L ∈ J.right.model.regions S₂) (hVL : VLabel J S₂ G L) : Valid J S₂ G L :=
  ⟨fun V hV hR => by
    rcases label_of_vlabel J hP hS₂ hF hG hL hV hVL hR with h | ⟨h, -⟩
    all_goals grind [LabS], by grind⟩

/-- **Rule for faced sides** (top chords, shared chords, the start; λ := the region located in
`N₂`): a label is valid. -/
theorem valid_of_rlabel
    (hS₂ : S₂ ⊆ J.right.augChords) (hS₂f : S₂.Finite)
    (hG : G ∈ J.whole.model.regions (J.F₂plus S₂))
    (hL : L ∈ J.right.model.regions S₂) (hR : J.RLabel S₂ G L) : Valid J S₂ G L :=
  ⟨fun V hV hR' => by
    rcases label_right3 J hP hS₂ hS₂f hG hV hL hR' hR with h | ⟨h, -⟩
    all_goals grind [LabS],
    by grind⟩

/-- **The middle region of a tie leaving the stretch** is valid for every `λ`. -/
theorem valid_of_tieOut
    (hS₂ : J.right.model.ChordFamily Q S₂)
    (hG : G ∈ J.whole.model.regions (J.F₂plus S₂)) (hT : TieOut J S₂ G) (L : Set Point) :
    Valid J S₂ G L := by
  obtain ⟨e, e', d, pb, pb', tb, tb', ρ, he, he', hne, hd0, hd, hA, hA', hB, hB', hBne, hBne',
    hout, hout', hρ, hS, hS', ht, ht'⟩ := hT
  have hU := tie_unlabelled J hP hS₂ he he' hne hd0 hd hA hA' hB hB' hBne hBne' hout hout'
    hρ hG hS hS'
  exact ⟨by grind, fun _ => Or.inr ⟨e, e', d, pb, pb', tb, tb', ρ, he, he',
    hne, hd0, hd, hA, hA', hB, hB', hBne, hBne', hout, hout', hρ, hS, hS', ht, ht'⟩⟩

/-- **Detection from a valid state.**  Let the sweep be at a non-cut position of the `C₁` part
facing `G` with a valid label `λ`.  Then:
* if `G` has a label, every fused chord `h ⊆ c'` attached at a stretch position (not the base or
  the split vertex) with `G` on its side has `c'` touching `λ` (so `h` is a candidate);
* if `G` has no label, either the bracket conclusion holds with `λ` (the next stretch-anchored
  cut is made by a chord of a chord of `S₂` touching `λ`, or at the shared vertex), or `G` is the
  middle of a tie leaving the stretch (the next stretch-anchored cut is made by one of its two
  chords, a top chord in the case of the top of `C₂`). -/
theorem detect_valid
    (hS₂ : J.right.model.ChordFamily Q S₂)
    (hF : J.whole.model.ChordFamily Q (J.F₂plus S₂))
    (hG : G ∈ J.whole.model.regions (J.F₂plus S₂))
    (hL : L ∈ J.right.model.regions S₂) (hvalid : Valid J S₂ G L)
 (hp₀ : p₀ < J.whole.model.W.n) (ht₀ : t₀ ∈ Ioo 0 1)
    (hnc₀ : ¬ J.whole.model.IsCut (J.F₂plus S₂) (p₀ + t₀))
    (hfG₀ : J.whole.model.Faces p₀ t₀ G)
    (ho₀ : ((J.rL1 + J.rL2 : ℕ)) <
      off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (p₀ + t₀)) :
    ((∃ V₀ ∈ J.right.model.regions S₂, J.RLabel S₂ G V₀) →
      ∀ h c' V' ρ' d t, (ρ' = 1 ∨ ρ' = -1) →
        h ∈ J.F₂plus S₂ → c' ∈ S₂ → h ⊆ c' → d < J.rL1 + J.rL2 → 0 ≤ t → t < 1 →
        (t = 0 → d ≠ 0 ∧ d ≠ J.rL1) →
        J.whole.model.W.SideAttach h
          ((6 + J.whole.tpos J.m₁ + d) % J.whole.model.W.n) t →
        J.whole.model.SideOf ρ' h G → V' ∈ J.right.model.regions S₂ →
        J.right.model.SideOf ρ' c' V' →
        LabS J S₂ L V' ∧ Chazelle.Chain.TouchesIn J.right.model.D c' V') ∧
    ((∀ V, ¬ J.RLabel S₂ G V) →
      (∃ ρ, (ρ = 1 ∨ ρ = -1) ∧ BracketConcl2 J S₂ ρ L
        (off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (p₀ + t₀))) ∨
      TieOut J S₂ G) := by
  refine ⟨fun ⟨V₀, hV₀, hR⟩ h c' V' ρ' d t hρ' hh hc' hhc hd ht0 ht1 hsec hhA hGs hV' hVs => ?_,
    fun hU => ?_⟩
  · exact ⟨labS_trans J (hvalid.1 V₀ hV₀ hR) (auto label_side_gen2 J), touches_of_sideOf J hS₂.2.1 hc' hVs⟩
  · rcases hvalid.2 hU with h1 | h1
    · exact Or.inl (auto detect_unlabelled J)
    grind

end

/-! ## Item (b): the partner at a tie of a shared-vertex chord -/

set_option hygiene false

local macro "rw_empty_union" : tactic => `(tactic| (
    rw [empty_union] at hc
    left
    refine ⟨c, hc, ?_⟩
    obtain ⟨y, a, b, hH, -, hcdef, hl, hr⟩ := Merge.augChords_spec (hS₂ hc)))

/-- **The kinds of chords of `F₂⁺`**: contained in a chord of `S₂`, horizontal through the shared
vertex (the shared chords), or horizontal through the top of `C₂` (the top chords). -/
theorem F₂plus_cases (hS₂ : S₂ ⊆ J.right.augChords)
    (he : e ∈ J.F₂plus S₂) :
    (∃ c ∈ S₂, e ⊆ c) ∨ (J.shared ∈ e ∧ ∀ z ∈ e, z.2 = J.shared.2) ∨
      (J.right.top ∈ e ∧ ∀ z ∈ e, z.2 = J.right.top.2) := by
  have hvert : ∀ k σ, J.whole.vertex k ∈ J.whole.chordSet k σ ∧
      ∀ z ∈ J.whole.chordSet k σ, z.2 = (J.whole.vertex k).2 := by
    intro k σ
    refine ⟨Geometry.left_mem_segment _ _, fun z hz => ?_⟩
    rw [Chain.chordSet_eq_hseg] at hz
    exact hz.1
  rcases he with he | ⟨σ, -, -, rfl⟩
  · rcases J.fusion_subset_image ∅ S₂ he with (⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩) | hsh
    · rw_empty_union
      obtain ⟨-, -, -, hrd⟩ := J.ends_right (hS₂ hc)
      show J.whole.shoot (Merge.lend c) 1 ⊆ c
      rw [hl, hcdef]
      rw [hr] at hrd
      exact Merge.shoot_subset_pos J.whole hH.lt hrd
    · rw_empty_union
      obtain ⟨-, hld, -⟩ := J.ends_right (hS₂ hc)
      show J.whole.shoot (Merge.rend c) (-1) ⊆ c
      rw [hr, hcdef]
      rw [hl] at hld
      exact Merge.shoot_subset_neg J.whole hH.lt hld
    · obtain ⟨σ, -, -, rfl⟩ := hsh
      right; left
      have hv : J.whole.vertex J.m₁ = J.shared := rfl
      grind
  · right; right
    have_hv_5
    grind
