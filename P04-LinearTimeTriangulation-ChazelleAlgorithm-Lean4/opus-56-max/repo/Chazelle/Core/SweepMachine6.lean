module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepMachine5

/-!
# The sweep (WP-D), part 22: the abstract machine, candidate chords and their shot origins

* `chord_eq_shoot_of_end`: an admissible chord of `C` is the chord seen from either of its ends.
* `cand_cases`: a candidate chord of the label `λ` (`Cand`) is seen from an endpoint of an exit
  chord of `λ` (the RAM's shot origins), or is a shared chord (seen from the shared vertex; the RAM
  precomputes them), or is seen from the top of `C₂` (the RAM always shoots from it).
* `detect_hit`: a chord seen from a point `a` (not above the top of `C₁`), attached at a position
  of the left stretch of `C`, is a genuine hit of the shot from `a` in the model of `C₁`, arriving at
  the corresponding position (`genuine_of_attach`, stated for the RAM's origins).
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (sideInArc sideLeft sideCross freeIn regionsIn)
open Chazelle.Visibility (rayPt rayPt_fst rayPt_snd hseg)
open Chazelle.Geometry (lerp point_ext)
namespace Sweep

variable {h L : Set Point}

/-- **An admissible chord is the chord seen from either end.** -/
theorem chord_eq_shoot_of_end (C : Chain) (hh : h ∈ C.augChords)
    {w : Point} (hw : w ∈ h) (hwD : w ∉ C.dom) :
    ∃ σ, (σ = 1 ∨ σ = -1) ∧ C.FreeAt w σ ∧ h = C.shoot w σ := by
  obtain ⟨y, l, r, hH, hy, rfl, -⟩ := Merge.augChords_spec hh
  have hlr := hH.lt
  obtain ⟨hwy, hwl, hwr⟩ := hw
  have hend : w.1 = l ∨ w.1 = r := by
    rcases hwl.lt_or_eq with h1 | h1
    · rcases hwr.lt_or_eq with h2 | h2
      · exact absurd (by rw [show w = ((w.1, y) : Point) from Prod.ext rfl hwy]; exact auto hH.open_mem) hwD
      grind
    grind
  rcases hend with hl | hr
  · -- from the left end, to the right
    have hfree : C.FreeAt w 1 := by
      filter_upwards_Ioo_mem_nhdsGT_2
      rw [show rayPt w 1 s = ((w.1 + s, y) : Point) from
        (by grind)]
      exact auto hH.open_mem
    obtain ⟨hT, hTD, hTdom⟩ := auto Merge.hit_of_freeAt C _ (Or.inl rfl) hfree
    refine ⟨1, Or.inl rfl, hfree, ?_⟩
    unfold Chain.shoot
    rw [show C.hitParam w 1 = r - l by
        rcases lt_trichotomy (C.hitParam w 1) (r - l) with h | h | h
        · exfalso; apply hTD
          rw [show rayPt w 1 (C.hitParam w 1) = ((w.1 + C.hitParam w 1, y) : Point) from
            (by grind)]
          exact hH.open_mem _ (by linarith) (by linarith)
        · omega
        · exfalso
          have := hTdom (r - l) (by linarith) h
          rw [show rayPt w 1 (r - l) = ((r, y) : Point) from
            auto point_ext] at this
          exact hH.right_not this]
    ext z
    rw [Geometry.mem_segment_iff_lerp]
    constructor
    · rintro ⟨hzy, hzl, hzr⟩
      refine ⟨(z.1 - l) / (r - l), div_nonneg (by linarith) (by linarith),
        (div_le_one (by linarith)).2 (by linarith), ?_⟩
      grind
    · rintro ⟨u, hu0, hu1, rfl⟩
      refine ⟨by grind, ?_, ?_⟩ <;> simp [lerp, rayPt, hl] <;> nlinarith
  · -- from the right end, to the left
    have hfree : C.FreeAt w (-1) := by
      filter_upwards_Ioo_mem_nhdsGT_2
      rw [show rayPt w (-1) s = ((w.1 - s, y) : Point) from
        auto point_ext]
      exact auto hH.open_mem
    obtain ⟨hT, hTD, hTdom⟩ := auto Merge.hit_of_freeAt C _ (Or.inr rfl) hfree
    refine ⟨-1, Or.inr rfl, hfree, ?_⟩
    unfold Chain.shoot
    rw [show C.hitParam w (-1) = r - l by
        rcases lt_trichotomy (C.hitParam w (-1)) (r - l) with h | h | h
        · exfalso; apply hTD
          rw [show rayPt w (-1) (C.hitParam w (-1)) = ((w.1 - C.hitParam w (-1), y) : Point) from
            auto point_ext]
          exact hH.open_mem _ (by linarith) (by linarith)
        · omega
        · exfalso
          have := hTdom (r - l) (by linarith) h
          rw [show rayPt w (-1) (r - l) = ((l, y) : Point) from
            auto point_ext] at this
          exact hH.left_not this]
    ext z
    rw [Geometry.mem_segment_iff_lerp]
    constructor
    · rintro ⟨hzy, hzl, hzr⟩
      refine ⟨(r - z.1) / (r - l), div_nonneg (by linarith) (by linarith),
        (div_le_one (by linarith)).2 (by linarith), ?_⟩
      grind
    · rintro ⟨u, hu0, hu1, rfl⟩
      refine ⟨by grind, ?_, ?_⟩ <;> simp [lerp, rayPt, hr] <;> nlinarith

section Machine

variable (J : Merge.Junction)

/-- **The shot origins of the candidate chords**: a candidate chord of `λ` is seen from an
endpoint of an exit chord of `λ` or of a region at a side of the slit of `C₂` along it, or from the shared vertex, or from the top of `C₂`. -/
theorem cand_cases {S₂ : Set (Set Point)} (hS₂ : S₂ ⊆ J.right.augChords)
 (hh : h ∈ Cand J S₂ L) :
    (∃ c ∈ S₂, (∃ V, LabS J S₂ L V ∧ Chazelle.Chain.TouchesIn J.right.model.D c V) ∧
      ((J.whole.FreeAt (Merge.lend c) 1 ∧ h = J.whole.shoot (Merge.lend c) 1) ∨
        (J.whole.FreeAt (Merge.rend c) (-1) ∧ h = J.whole.shoot (Merge.rend c) (-1)))) ∨
    (∃ σ, (σ = 1 ∨ σ = -1) ∧ J.whole.FreeAt J.shared σ ∧ h = J.whole.shoot J.shared σ) ∨
    (∃ σ, (σ = 1 ∨ σ = -1) ∧ J.whole.FreeAt J.right.top σ ∧
      h = J.whole.shoot J.right.top σ) := by
  obtain ⟨hF, hc⟩ := hh
  have hA := F₂plus_subset J hS₂ hF
  have_hvD_2
  have htD : J.right.top ∉ J.whole.dom := fun hd =>
    J.whole.not_mem_set_of_mem_dom hd (J.right_set_subset J.right.top_mem_set)
  rcases hc with ⟨c, hcS, hhc, htouch⟩ | hv | ht
  · rcases hF with ((⟨c', hc', hfree, rfl⟩ | ⟨c', hc', hfree, rfl⟩) | hsh) | htop
    · have hc'S : c' ∈ S₂ := by grind
      have := s2_eq_of_sub J hS₂ hcS hc'S hA hhc (by
        obtain ⟨y, l, r, hH, hy, hceq, hl, -⟩ := Merge.augChords_spec (hS₂ hc'S)
        rw [hl, hceq]
        exact Merge.shoot_subset_pos J.whole hH.lt fun hd => hH.right_not
          (dom_right J hd hy))
      grind
    · have hc'S : c' ∈ S₂ := by grind
      have := s2_eq_of_sub J hS₂ hcS hc'S hA hhc (by
        obtain ⟨y, l, r, hH, hy, hceq, -, hr⟩ := Merge.augChords_spec (hS₂ hc'S)
        rw [hr, hceq]
        exact Merge.shoot_subset_neg J.whole hH.lt fun hd => hH.left_not
          (dom_right J hd hy))
      grind
    · obtain_σ_2
    · obtain ⟨σ, hσ, hfree, rfl⟩ := htop
      have_hv_5
      refine Or.inr (Or.inr ⟨σ, hσ, ?_, ?_⟩)
      · grind [Chain.FreeAt, Chain.DirFree]
      · rw [← hv]; rfl
  all_goals grind [chord_eq_shoot_of_end]
