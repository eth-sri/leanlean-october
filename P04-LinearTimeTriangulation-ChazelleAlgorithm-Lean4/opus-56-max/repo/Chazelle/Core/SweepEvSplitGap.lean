module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepEvStopLabSG
public import Chazelle.Core.SweepChainT
public import Chazelle.Core.SweepEvKey

/-!
# The sweep (WP-D), stage 2: the middle of a split tie with a partner ending on `C₂` (Task SG)

Case G: two chords `e ≠ e'` of `F₂⁺` at the split vertex `u` (the top of `C₂`), `e` also attached
on the `C₁` part, `e'` also attached at a point `Y ≠ u` of the open right stretch, and a region
`G` on the same side `ρ` of both.

* `ρ = -1` is impossible (`sg_sep`): the tie at the split vertex descends, so the region above
  `e'` is also above `e`; the points just below and just above an inner point of `e'` lie in one
  region of the family `{e}`, which then lies on both sides of `e`.
* `ρ = 1`: `e'` is an augmented chord of `C₂` (`partner_cases`), the region `V` of `S₂` above it
  is a gap label (`split_copy`, `faced_or_middle` at the copy of `u`), and at `Y` either `G` is
  faced with `V` faced at the counterpart (`RLabel`), or a chord `f'` of a chord `c ∈ S₂` is
  tied with `e'` at `Y` (`local_step2`), giving the virtual label `V` (`VLabel`); `f'` cannot
  pass through `u` (`sg_top_not_mem`).

**`splitGapTask : SplitGapTask`**.
-/

namespace Chazelle.Core.SweepEv

open Set Filter Topology Metric Sweep WalkEmbed
open Chazelle.Chain (freeIn regionsIn)

@[expose] public section

variable {F S₂ : Set (Set Point)} {e e' G U f' : Set Point} {p Pu q : ℕ} {t s : ℝ}

/-- **No region lies below two chords whose upper regions agree**: if the region `U` is above both
chords `e` and `e'`, and the region `G` is below both, and the points of `e'` are on a vertical
line off `e`, then the regions of `{e}` on the two sides of `e` would meet. -/
theorem sg_sep {M : Model} (hM : WalkAx M) (hF : F ⊆ M.Adm)
 (he : e ∈ F) (heA : M.W.SideAttach e p t) {z : Point}
    (hz : z ∈ e') (hzD : z ∈ M.D) (hze : ∀ w ∈ e, w.1 ≠ z.1)
    (hG : G ∈ M.regions F) (hU : U ∈ M.regions F) (hGe : M.SideOf (-1) e G)
    (hUe : M.SideOf 1 e U) (hGe' : M.SideOf (-1) e' G) (hUe' : M.SideOf 1 e' U) : False := by
  obtain ⟨R₁, hR₁, hS1⟩ := auto side_region_exists' hM _ (finite_singleton e) (mem_singleton e) (Or.inr rfl)
  obtain ⟨R₂, hR₂, hS2⟩ := auto side_region_exists' hM _ (finite_singleton e) (mem_singleton e) (Or.inl rfl)
  have into : ∀ {X R : Set Point} {ρ : ℝ}, X ∈ M.regions F → R ∈ M.regions {e} →
      M.SideOf ρ e X → M.SideOf ρ e R → X ⊆ R := by
    intro X R ρ hX hR hXs hRs
    obtain ⟨w, hw, hwD⟩ := adm_mem_dom hM (hF he)
    obtain ⟨δ, h1, h2⟩ := ((hXs w hw hwD).and (hRs w hw hwD)).exists
    obtain ⟨x, hx, rfl⟩ := hX
    exact subset_region hR isPreconnected_connectedComponentIn
      ((connectedComponentIn_subset _ _).trans (auto sdiff_subset_sdiff_right)) h1 h2
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hM.isOpen z hzD
  obtain ⟨δ, ⟨hGd, hUd⟩, hδr⟩ := (((hGe' z hz hzD).and (hUe' z hz hzD)).and
    (Ioo_mem_nhdsGT hr)).exists
  set S := (fun s : ℝ => ((z.1, z.2 + s) : Point)) '' Icc (-δ) δ with hSdef
  exact (side_regions_ne hM (by grind) (finite_singleton e) (mem_singleton e) heA hR₂ hR₁ hS2 hS1) ((Chazelle.Chain.regionsIn_eq_component hR₂ ((auto into) hUd)).trans (Chazelle.Chain.regionsIn_eq_component hR₁ ((subset_region hR₁ (isPreconnected_Icc.image _ (by fun_prop : Continuous fun s : ℝ => ((z.1, z.2 + s) : Point)).continuousOn) (by
          rintro _ ⟨s, ⟨hs1⟩, rfl⟩
          refine ⟨hball ?_, ?_⟩
          · rw [Metric.mem_ball, Prod.dist_eq]
            simp only [dist_self, Real.dist_eq, add_sub_cancel_left]
            grind
          grind) (by grind) ((into hG hR₁ hGe hS1) hGd)) (show ((z.1, z.2 + 1 * δ) : Point) ∈ S by grind))).symm)

/-- **A chord tied with `e'` at its far end does not pass through the top of `C₂`.** -/
theorem sg_top_not_mem {J : Merge.Junction} (hP : J.P.Simple)
    (hS₂ : S₂ ⊆ J.right.augChords) (he' : e' ∈ J.F₂plus S₂)
    (hf' : f' ∈ J.F₂plus S₂) (hne : f' ≠ e')
    (hA1 : J.whole.model.W.SideAttach e' Pu 0)
    (hpt1 : J.whole.model.W.sidePt Pu 0 = J.right.top)
    (hA2 : J.whole.model.W.SideAttach e' q s)
    (hne2 : J.whole.model.W.sidePt q s ≠ J.whole.model.W.sidePt Pu 0)
    (hf'A : J.whole.model.W.SideAttach f' q s) (hu : J.right.top ∈ f') : False := by
  have huD := (FactsChain.walkAx J.whole hP).trace _ hA1.1 0 le_rfl zero_le_one
  have hYD := (FactsChain.walkAx J.whole hP).trace _ hA2.1 s hA2.2.1 hA2.2.2.1.le
  have hue := hA1.2.2.2.1
  have hYe := hA2.2.2.2.1
  have hYf := hf'A.2.2.2.1
  rw [hpt1] at hue huD hne2
  set u := J.right.top
  set Y := J.whole.model.W.sidePt q s
  have he'A := F₂plus_subset J hS₂ he'
  have hf'Ad := F₂plus_subset J hS₂ hf'
  obtain ⟨y, a, b, hH, -, he'd, -⟩ := Merge.augChords_spec he'A
  obtain ⟨y', a', b', -, -, hf'd, -⟩ := Merge.augChords_spec hf'Ad
  have hab := hH.lt
  have hend : ∀ w ∈ e', w ∉ J.whole.model.D → w.1 = a ∨ w.1 = b := by
    intro w hw hwD
    rw [he'd] at hw
    obtain ⟨hwy, hwa, hwb⟩ := hw
    rcases hwa.lt_or_eq with h1 | h1
    · rcases hwb.lt_or_eq with h2 | h2
      · exact absurd (show w ∈ J.whole.model.D by
          rw [show w = (w.1, y) from Prod.ext rfl hwy]; exact hH.open_mem w.1 h1 h2) hwD
      grind
    grind
  have hu1 := hend u hue huD
  have hY1 := hend Y hYe hYD
  have huy : u.2 = y := by grind [Visibility.hseg]
  have hYy : Y.2 = y := by grind [Visibility.hseg]
  have huY : u.1 ≠ Y.1 := by grind
  rw [hf'd] at hu hYf
  obtain ⟨huy'⟩ := hu
  obtain ⟨-, hYa'⟩ := hYf
  exact hne (augChords_nest he'A hf'Ad (by grind [Visibility.hseg])).symm

set_option maxHeartbeats 4000000 in
/-- **Task SG: the middle region of a split tie with a partner ending on `C₂`.** -/
theorem splitGapTask : SplitGapTask := by
  intro J Q S₂ hP hS₂ hF hδ e he e' he' hne heA he'A ⟨qe, se, heB, heL⟩
    ⟨q, s, hYA, hYne, hY0, hYL⟩ ρ hρ G hG hGe hGe'
  have_hC
  have hM := hC.hM
  have hS₂a : S₂ ⊆ J.right.augChords := hS₂.2.1
  have hFs := hC.hF
  have_hGM₂
  obtain ⟨hpt, -⟩ := split_facts J hδ
  set_W_3
  set Pu := (6 + J.whole.tpos J.m₁ + J.rL1) % W.n with hPudef
  have heA' : W.SideAttach e Pu 0 := heA
  have he'A' : W.SideAttach e' Pu 0 := he'A
  have hY0' : 0 < off W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (q + s) := hY0
  have hYL' : off W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (q + s) <
      ((J.rL1 + J.rL2 : ℕ)) := hYL
  have hYne' : W.sidePt q s ≠ W.sidePt Pu 0 := hYne
  -- `e'` is an augmented chord of `C₂`
  have he'R : e' ∈ J.right.augChords := by
    rcases partner_cases J hP hS₂a hS₂.1 he' he'A' (by
        rw [auto hC.off_M]
        have_h1_4
        grind) with h | h
    · omega
    · exact auto absurd _ (h q s hYA hYne')
  rcases hρ with rfl | rfl
  · -- above: a gap label
    have hSx := S₂x_family J hS₂ hF
    have hc : e' ∈ S₂x J S₂ := auto Or.inr
    obtain ⟨U₂, hU₂, hU₂s⟩ := side_region_exists' hC.hM₂ (S₂x_subset J hS₂a) hSx.1 hc (Or.inl rfl)
    obtain ⟨V, hV, hU₂V⟩ := super_region (subset_S₂x J S₂) hU₂
    obtain ⟨-, -, hp1, hp2, -⟩ := copy_facts J hδ
    refine ⟨V, by
        rcases split_copy J hP hδ (F₂plus_subset J hS₂a he') ((S₂x_subset J hS₂a) hc) subset_rfl he'A' with
          ⟨hcW, hAk⟩ | ⟨hcE, hAk⟩
        · exact ⟨hδ, hV, Or.inl (afterFaces_mono (((faced_or_middle hGM₂ hSx hc hAk (Or.inl rfl) hU₂ hU₂s (Or.inr ⟨rfl, fun z hz => by grind⟩)).1
              fun c'' hc'' hA'' => auto oneAt_right J hP (S₂x_subset J hS₂a) hδ J.rL1 (Or.inl rfl)
                c'' hc'' e').1 (by norm_num)) hU₂V)⟩
        · exact ⟨hδ, hV, Or.inr (beforeFaces_mono (((faced_or_middle hGM₂ hSx hc hAk (Or.inl rfl) hU₂ hU₂s (Or.inl ⟨rfl, fun z hz => by grind⟩)).1
              fun c'' hc'' hA'' => auto oneAt_right J hP (S₂x_subset J hS₂a) hδ (J.rL1 + J.rδ)
                (Or.inr rfl) c'' hc'' e').2 (by norm_num)) hU₂V)⟩, ?_⟩
    -- at the far end `Y`
    obtain ⟨dY, hdY, hdY0, hqY⟩ := stretch_decomp J hP hS₂a hS₂.1 hYA.1 hYA.2.1 hYA.2.2.1 hY0'
      hYL'
    have hsecY : s = 0 → dY ≠ 0 ∧ dY ≠ J.rL1 := by
      grind
    rcases auto local_step2 J hP hS₂ hF hdY hYA.2.1 hYA.2.2.1 hsecY he' hc subset_rfl _
      (Or.inl rfl) hG hV hGe' (sideOf_mono hU₂s hU₂V) with hR | ⟨hs0, f', hf', hfne, hf'A, hf'G, hcase⟩
    · grind
    · subst hs0
      have hnotu : J.right.top ∉ f' := fun hu =>
        auto sg_top_not_mem hP hS₂a he' hf' hfne he'A' hpt hYA hYne'
          _ hu
      have hnotv : J.shared ∉ f' := by
        intro hv
        apply hnotu
        obtain ⟨y', a', b', -, -, hf'd, -⟩ := Merge.augChords_spec (F₂plus_subset J hS₂a hf')
        have hYf : W.sidePt q 0 ∈ f' := by rw [hqY]; exact hf'A.2.2.2.1
        have huy : (W.sidePt Pu 0).2 = (W.sidePt q 0).2 := by
          obtain ⟨y, a, b, -, -, he'd, -⟩ :=
            Merge.augChords_spec (F₂plus_subset J hS₂a he')
          have h1 := he'A'.2.2.2.1
          have h2 := hYA.2.2.2.1
          rw [he'd] at h1 h2
          exact h1.1.trans h2.1.symm
        rw [hf'd] at hv hYf
        have hsh := shared_eq_top_of_snd J (by rw [← hpt, huy, hYf.1, hv.1])
        grind
      have vlab : ∀ c ∈ S₂, f' ⊆ c → J.right.model.SideOf 1 c V →
          VLabel J S₂ G V := fun c hcS hfc hcV =>
        ⟨f', c, 1, dY, 0, hf', hcS, hfc, Or.inl rfl, hdY, le_rfl, zero_lt_one, hsecY, hf'A,
          hf'G, hcV⟩
      rcases hcase with ⟨c', hc', hfc', hc'V⟩ | ⟨hk, -⟩
      · right
        rcases hc' with hc'S | ⟨hc'F, hc'R⟩
        · grind
        · have hfeq :=
            augChords_nest (F₂plus_subset J hS₂a hf') (F₂plus_subset J hS₂a hc'F) hfc'
          subst hfeq
          rcases F₂plus_kind J hS₂a hf' with ⟨c, hcS, hfc⟩ | hv | hu
          · have hcc := augChords_nest hc'R (hS₂a hcS) hfc
            grind
          all_goals grind
      grind
  · -- below: impossible
    exfalso
    -- the tie at the split vertex descends
    have hwb : (J.whole.model.wb Pu).2 ≤ J.right.top.2 := by
      have e0 := hC.sideNext_eq hd
      obtain ⟨-, g2, -, -, -, -, -, v7⟩ := gap_walk J hδ
      rw [show dq J.rL1 J.rδ J.rL1 = J.rL1 + J.rδ by
          grind, g2] at e0
      show (W.sideNext Pu).2 ≤ J.right.top.2
      rw [e0, show W₂.sideNext 6 = J.right.sideTour J.right.sideBeta 1 by
          unfold Polygon.sideNext; rw [cm_n J.right, auto Nat.mod_eq_of_lt]; omega]
      have := sideTour_sub_top_snd J.right J.right.sideBeta 1
      simp only [Prod.snd_sub] at this
      linarith
    obtain ⟨U, hU, hUs⟩ := side_region_exists' hM hFs (F₂plus_finite J hS₂.1) he' (Or.inl rfl)
    obtain ⟨de', hde'⟩ := dirAt_exists hM (hFs he') he'A'
    obtain ⟨-, hhor, hdn, -⟩ :=
      (auto faced_or_middle (Or.inl ⟨J.whole, hP, rfl⟩) hF he' he'A' (Or.inl rfl)).2 e he hne.symm heA'
    obtain ⟨z, hz, hzD⟩ := adm_mem_dom hM (hFs he')
    have huD := hM.trace _ he'A'.1 0 le_rfl zero_le_one
    obtain ⟨y, a, b, -, -, he'd, -⟩ := Merge.augChords_spec (F₂plus_subset J hS₂a he')
    have hzy : z.2 = (W.sidePt Pu 0).2 := by
      have h1 := he'A'.2.2.2.1
      grind [Visibility.hseg]
    exact sg_sep hM hFs he heA' hz hzD (by
        rcases hM.tie_pair hFs he he' hne.symm heA' he'A' with ⟨h1⟩ | ⟨h1⟩
        all_goals grind) hG hU hGe (by grind [Model.wa, Polygon.sidePt]) hGe' hUs
