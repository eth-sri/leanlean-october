module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepMachine7

/-!
# The sweep (WP-D), part 24: the abstract machine, the next event and its detection

* `StopChord`: the chords the RAM precomputes as stops (design §9.2): the shared chords and the
  chords seen from an endpoint of a chord of `S₂` off `C₂` (a box-wall endpoint).
* `stretch_end`: a chord of `F₂⁺` that is not a stop chord has an attachment on the open right
  stretch.
* `next_event_origin` (**completeness of the detection**): from a valid label `λ` of the region
  faced at a non-cut position of the `C₁` part, the next cut key that carries no stop chord
  carries a chord seen from an endpoint (on `C₂`, not the shared vertex) of an exit chord of `λ`,
  or from the top of `C₂` — the RAM's shot origins.
* `top_of_genuine`: a genuine hit of the shot from the top of `C₂` in the model of `C₁` is the
  first hit in `C` (the top chord).
* `cut_of_genuine` (**soundness of the detection**): a genuine hit of a shot from an endpoint of a
  chord of `S₂` (before its far end), arriving at a position of the left stretch, is a cut of
  `F₂⁺` at the corresponding position of `C`, at the offset `L + d + t`.
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (sideInArc sideLeft sideCross freeIn regionsIn)
open Chazelle.Visibility (rayPt rayPt_fst rayPt_snd hseg)
open Chazelle.Geometry (lerp point_ext)
open WalkEmbed

namespace Sweep

section Machine

variable {σ t₀ tK : ℝ} {S₂ : Set (Set Point)} {c e G L : Set Point} {p₀ pK : ℕ}

variable (J : Merge.Junction)

/-- **The stop chords** (precomputed by the RAM, design §9.2): the shared chords, and the chords
seen from an endpoint of a chord of `S₂` that is not on `C₂` (a box-wall endpoint). -/
def StopChord (S₂ : Set (Set Point)) (e : Set Point) : Prop :=
  (∃ σ, (σ = 1 ∨ σ = -1) ∧ J.whole.FreeAt J.shared σ ∧ e = J.whole.shoot J.shared σ) ∨
  (∃ c ∈ S₂, ∃ a σ, ((σ = 1 ∧ a = Merge.lend c) ∨ (σ = -1 ∧ a = Merge.rend c)) ∧
    a ∉ J.right.set ∧ J.whole.FreeAt a σ ∧ e = J.whole.shoot a σ)

/-- The origin of a chord seen from a point off the domain is an end of it, off the domain. -/
theorem origin_mem {a : Point} : a ∈ J.whole.shoot a σ :=
  Geometry.left_mem_segment _ _

/-- An endpoint of a chord of `S₂` is off the domain of `C`. -/
theorem end_not_mem_dom (hS₂ : S₂ ⊆ J.right.augChords)
 (hc : c ∈ S₂) :
    Merge.lend c ∉ J.whole.dom ∧ Merge.rend c ∉ J.whole.dom := by
  obtain ⟨y, l, r, hH, hy, -, hl, hr⟩ := Merge.augChords_spec (hS₂ hc)
  rw [hl, hr]
  exact ⟨fun hd => hH.left_not (dom_right J hd hy), fun hd => hH.right_not (dom_right J hd hy)⟩

/-- **A non-stop chord has an attachment on the open right stretch.** -/
theorem stretch_end (hP : J.P.Simple)
 (hS₂ : S₂ ⊆ J.right.augChords)
    (hS₂f : S₂.Finite) (he : e ∈ J.F₂plus S₂) (hns : ¬ StopChord J S₂ e) :
    ∃ pB tB, J.whole.model.W.SideAttach e pB tB ∧
      0 < off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (pB + tB) ∧
      off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (pB + tB) <
        ((J.rL1 + J.rL2 : ℕ)) ∧
      J.whole.model.W.sidePt pB tB ∈ J.right.set ∧
      J.whole.model.W.sidePt pB tB ≠ J.shared := by
  have hA := F₂plus_subset J hS₂ he
  have key : ∀ x, x ∈ e → x ∈ J.right.set → x ≠ J.shared → ∃ pB tB,
      J.whole.model.W.SideAttach e pB tB ∧
      0 < off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (pB + tB) ∧
      off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (pB + tB) <
        ((J.rL1 + J.rL2 : ℕ)) ∧
      J.whole.model.W.sidePt pB tB ∈ J.right.set ∧
      J.whole.model.W.sidePt pB tB ≠ J.shared := by
    intro x hxe hx hxv
    obtain ⟨a, b, -, hcab, -, hopen, ⟨⟨pa, ta, hAa, hAa'⟩, -⟩, ⟨⟨pb, tb, hBb, hBb'⟩, -⟩⟩ :=
      (FactsChain.walkAx J.whole hP).ends e hA
    have hxab : x = a ∨ x = b := by
      by_cases hxa : x = a
      · grind
      · right
        rw [hcab] at hxe
        exact seg_end hxe (fun hd =>
            J.whole.not_mem_set_of_mem_dom hd (J.right_set_subset hx)) hopen hxa
    rcases hxab with rfl | rfl
    · refine ⟨pa, ta, hAa, ?_⟩
      have := auto off_right_pt J hP hS₂ hS₂f hAa.1 hAa.2.1 hAa.2.2.1
      grind
    · refine ⟨pb, tb, hBb, ?_⟩
      have := auto off_right_pt J hP hS₂ hS₂f hBb.1 hBb.2.1 hBb.2.2.1
      grind
  -- a chord through the shared vertex is a shared chord, a stop chord
  have hshared : J.shared ∉ e := by
    intro hv'
    obtain ⟨σ⟩ := chord_eq_shoot_of_end J.whole hA hv' fun hd =>
        J.whole.not_mem_set_of_mem_dom hd (J.left_set_subset J.shared_mem_left)
    exact hns (auto Or.inl)
  rcases_he
  · by_cases hr : Merge.lend c' ∈ J.right.set
    · exact key _ (origin_mem J) hr fun h => hshared (h ▸ origin_mem J)
    · exact absurd (Or.inr ⟨c', by grind, _, 1, Or.inl ⟨rfl, rfl⟩, hr, hfree, rfl⟩) hns
  · by_cases hr : Merge.rend c' ∈ J.right.set
    · exact key _ (origin_mem J) hr fun h => hshared (h ▸ origin_mem J)
    · exact absurd (Or.inr ⟨c', by grind, _, -1, Or.inr ⟨rfl, rfl⟩, hr, hfree, rfl⟩) hns
  · obtain ⟨σ, hσ, hfree, rfl⟩ := hsh
    exact absurd (Or.inl ⟨σ, hσ, (Merge.freeAt_vertex _ _ _).2 hfree, rfl⟩) hns
  · obtain ⟨σ, hσ, hfree, rfl⟩ := htop
    have hmem : J.right.top ∈ J.whole.chordSet (J.m₁ + J.right.topIdx) σ := by
      rw [← show J.whole.vertex (J.m₁ + J.right.topIdx) = J.right.top by
          rw [Merge.Junction.whole_vertex_add]; rfl]; exact Geometry.left_mem_segment _ _
    exact auto key _ hmem J.right.top_mem_set

/-- **Completeness of the detection**: from a valid label `λ` of the region faced at a non-cut
position of the `C₁` part, the next cut key `K` without stop chords carries a chord seen from an
endpoint (on `C₂`, not the shared vertex) of an exit chord of `λ` or of a region at a side of
the slit of `C₂`, or from the top of `C₂`. -/
theorem next_event_origin (hP : J.P.Simple)
    {Q : Polygon}
    (hS₂ : J.right.model.ChordFamily Q S₂)
    (hF : J.whole.model.ChordFamily Q (J.F₂plus S₂))
    (hG : G ∈ J.whole.model.regions (J.F₂plus S₂))
    (hL : L ∈ J.right.model.regions S₂) (hvalid : Valid J S₂ G L)
 (hp₀ : p₀ < J.whole.model.W.n) (ht₀ : t₀ ∈ Ioo 0 1)
    (hnc₀ : ¬ J.whole.model.IsCut (J.F₂plus S₂) (p₀ + t₀))
    (hfG₀ : J.whole.model.Faces p₀ t₀ G)
    (ho₀ : ((J.rL1 + J.rL2 : ℕ)) <
      off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (p₀ + t₀))
 (hpK : pK < J.whole.model.W.n) (htK0 : 0 ≤ tK) (htK1 : tK < 1)
    (hoK : off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (p₀ + t₀) <
      off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (pK + tK))
    (hgap : ∀ x, J.whole.model.IsCut (J.F₂plus S₂) x → 0 ≤ x →
      x < J.whole.model.W.n →
      ¬ (off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (p₀ + t₀) <
          off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) x ∧
        off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) x <
          off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (pK + tK)))
 (he : e ∈ J.F₂plus S₂) (heK : J.whole.model.W.SideAttach e pK tK)
    (hstop : ∀ e' ∈ J.F₂plus S₂, J.whole.model.W.SideAttach e' pK tK →
      ¬ StopChord J S₂ e') :
    ∃ h ∈ J.F₂plus S₂, J.whole.model.W.SideAttach h pK tK ∧
      ∃ a σ, (σ = 1 ∨ σ = -1) ∧ J.whole.FreeAt a σ ∧
        h = J.whole.shoot a σ ∧
        ((∃ c ∈ S₂, (∃ V, LabS J S₂ L V ∧ Chazelle.Chain.TouchesIn J.right.model.D c V) ∧
          ((σ = 1 ∧ a = Merge.lend c) ∨ (σ = -1 ∧ a = Merge.rend c)) ∧
          a ∈ J.right.set ∧ a ≠ J.shared) ∨ a = J.right.top) := by
  obtain ⟨pB, tB, heB, hB0, hBL, hBr⟩ :=
    stretch_end J hP hS₂.2.1 hS₂.1 he (hstop e he heK)
  obtain ⟨h, hh, hhK⟩ := next_event_detected J hP hS₂ hF hG hL hvalid hp₀ ht₀ hnc₀ hfG₀ ho₀
    hpK htK0 htK1 hoK hgap he heK heB (by
      intro h
      have := auto off_right_pt J hP hS₂.2.1 hS₂.1
      grind) hB0 hBL (by
      intro e' he' heK'
      obtain ⟨pb, tb, hb, -, hbL, -⟩ :=
        stretch_end J hP hS₂.2.1 hS₂.1 he' (hstop e' he' heK')
      grind)
  refine ⟨h, hh.1, hhK, ?_⟩
  have hns := hstop h hh.1 hhK
  rcases cand_cases J hS₂.2.1 hh with ⟨c⟩ | ⟨σ, hσ, hfree, rfl⟩ |
      ⟨σ, hσ, hfree, rfl⟩
  all_goals grind [StopChord]
