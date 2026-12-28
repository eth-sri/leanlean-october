module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepEvStopLab3
public import Chazelle.Core.SweepEvStopLabSG

/-!
# The sweep (WP-D), stage 2: the side labels of an anchored stop chord (`LabTask`)

`labTask_of (h : SplitGapTask) : LabTask`.  For each side of the stop chord `e` attached at the
position `(gW + d, t)` of the open right stretch:

* the faced sides: the label faced at the counterpart position (`slb_faced`);
* away from the split vertex: the sides of the chord of `S₂` containing `e` (`slb_part1`), the
  middle region of a tie with a fused partner (`slb_middle_fused`; non-fused partners do not occur,
  `slb_nonfused_tie`);
* at the split vertex (case G): `split_step` for a chord inside a chord of `S₂`; the middle region
  of a tie is `TieOut` (`slb_tieOut`) or has a gap label (`SplitGapTask`).
-/

namespace Chazelle.Core.SweepEv

open Set Sweep
@[expose] public section

variable {Q : Polygon} {S₂ Λ : Set (Set Point)} {e Va Vb G e' L : Set Point} {t ρ : ℝ}

variable {J : Merge.Junction}

/-- **The faced sides, and the middle sides through a handler.** -/
theorem slb_part2_core (hP : J.P.Simple)
    (hS₂ : J.right.model.ChordFamily Q S₂)
    (hF : J.whole.model.ChordFamily Q (J.F₂plus S₂))
    (he : e ∈ J.F₂plus S₂) {d : ℕ} (hd : d < Lst J) (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hd1 : t = 0 → 1 ≤ d)
    (hA : J.whole.model.W.SideAttach e ((gW J + d) % J.whole.model.W.n) t)
 (hVa : Va ∈ J.right.model.regions S₂)
    (hVb : Vb ∈ J.right.model.regions S₂)
    (ha : AfterFaces J.right.model (cpA J d) t Va)
    (hb0 : 0 < t → BeforeFaces J.right.model (cpA J d) t Vb)
    (hb1 : t = 0 → BeforeFaces J.right.model (cpB J d) 0 Vb)
 (hρ : ρ = 1 ∨ ρ = -1)
    (hG : G ∈ J.whole.model.regions (J.F₂plus S₂))
    (hS : J.whole.model.SideOf ρ e G)
    (hmid : ∀ e' ∈ J.F₂plus S₂, e' ≠ e →
      J.whole.model.W.SideAttach e' ((gW J + d) % J.whole.model.W.n) 0 → t = 0 →
      J.whole.model.SideOf ρ e' G → EvVal J S₂ {Va, Vb} G) :
    EvVal J S₂ {Va, Vb} G := by
  have_hC
  obtain ⟨dir, hdir1, hdir⟩ : ∃ dir : ℝ, (dir = 1 ∨ dir = -1) ∧
      ((dir = 1 ∧ ∀ z ∈ e, (J.whole.model.W.sidePt
          ((gW J + d) % J.whole.model.W.n) t).1 ≤ z.1) ∨
        (dir = -1 ∧ ∀ z ∈ e, z.1 ≤ (J.whole.model.W.sidePt
          ((gW J + d) % J.whole.model.W.n) t).1)) := by
    rcases hC.hM.attach_dir (hC.hF he) hA with h | h
    · exact ⟨1, Or.inl rfl, by grind⟩
    · exact ⟨-1, Or.inr rfl, by grind⟩
  have hfo := faced_or_middle (Or.inl ⟨J.whole, hP, rfl⟩) hF he hA hρ hG hS hdir
  have faced := fun (hfac : FacedSide J.whole.model
      ((gW J + d) % J.whole.model.W.n) t ρ dir G) =>
    slb_faced hP hS₂ hd ht0 ht1 hd1 hG hfac (by grind) hVa hVb ha hb0 hb1
  grind

/-- **The middle region of a tie at the split vertex.** -/
theorem slb_split_middle (hSG : SplitGapTask) (hP : J.P.Simple)
 (hS₂ : J.right.model.ChordFamily Q S₂)
    (hF : J.whole.model.ChordFamily Q (J.F₂plus S₂))
    (he : e ∈ J.F₂plus S₂) (he' : e' ∈ J.F₂plus S₂) (hne : e' ≠ e) (hlt : J.rL1 < Lst J)
    (hd0 : J.rL1 ≠ 0)
    (hA : J.whole.model.W.SideAttach e ((gW J + J.rL1) % J.whole.model.W.n) 0)
    (hA' : J.whole.model.W.SideAttach e' ((gW J + J.rL1) % J.whole.model.W.n) 0)
    (hK : ∃ q s, J.whole.model.W.SideAttach e q s ∧ (Lst J) ≤ J.oW (q + s))
 (hρ : ρ = 1 ∨ ρ = -1)
    (hG : G ∈ J.whole.model.regions (J.F₂plus S₂))
    (hS : J.whole.model.SideOf ρ e G) (hS' : J.whole.model.SideOf ρ e' G)
 (hL : L ∈ Λ)
    (hLr : L ∈ J.right.model.regions S₂) : EvVal J S₂ Λ G := by
  by_cases hOff : OffOut J e' ((gW J + J.rL1) % J.whole.model.W.n) 0
  · exact slb_evVal hL hLr (valid_of_tieOut J hP hS₂ hG
      (slb_tieOut hP hS₂ hF he he' hne hlt hd0 hA hA' hK hOff hρ hS hS') L)
  · unfold OffOut at hOff
    push Not at hOff
    obtain ⟨p', t', h1, h2, h3, h4⟩ := hOff
    obtain ⟨Vg, hgap, hRL⟩ := auto hSG J Q S₂ hP hS₂ hF (slb_rδ_pos hlt) e he e' he' hne hA hA' hK
      ⟨p', t', h1, h2, h3, h4⟩ ρ hρ G
    rcases hRL with hRL | hVL
    · exact ⟨Vg, Or.inr hgap, hgap.2.1, valid_of_rlabel J hP hS₂.2.1 hS₂.1 hG hgap.2.1 hRL⟩
    · exact ⟨Vg, Or.inr hgap, hgap.2.1, valid_of_vlabel J hP hS₂ hF hG hgap.2.1 hVL⟩

/-- **`LabTask` from `SplitGapTask`.** -/
theorem labTask_of (hSG : SplitGapTask) : LabTask := by
  intro J Q S₂ e hP hS₂ hF he _hstop _hnp hK d t hd ht0 ht1 hd0 hA
  have hd1 : t = 0 → 1 ≤ d := by grind
  by_cases hsp : t = 0 ∧ d = J.rL1
  · -- the split vertex
    obtain ⟨rfl, rfl⟩ := hsp
    refine ⟨fun c hc hec Vu hVu Vd hVd hsu hsd => ?_, fun hnf Va hVa Vb hVb ha hb0 hb1 => ?_⟩
    · intro G hG ρ hρ hS
      have key : ∀ V, V ∈ ({Vu, Vd} : Set (Set Point)) → V ∈ J.right.model.regions S₂ →
          J.right.model.SideOf ρ c V → EvVal J S₂ {Vu, Vd} G := by
        intro V hVΛ hV hVs
        rcases auto split_step J hP hS₂ hF (slb_rδ_pos hd) he (subset_S₂x J S₂ hc) with
          hRL | ⟨-, Vg, hgVg, hRLg⟩ | ⟨-, f', hf', hf'ne, hf'A, hf'S, -⟩
        · exact slb_evVal hVΛ hV (auto valid_of_rlabel J hP hS₂.2.1 hS₂.1)
        · exact ⟨Vg, Or.inr hgVg, hgVg.2.1, valid_of_rlabel J hP hS₂.2.1 hS₂.1 hG hgVg.2.1 hRLg⟩
        · exact auto slb_split_middle hSG hP hS₂ hF he hf' hf'ne hd (hd0 rfl)
      rcases hρ with rfl | rfl
      all_goals grind
    · intro G hG ρ hρ hS
      exact slb_part2_core hP hS₂ hF he hd le_rfl zero_lt_one hd1 hA hVa hVb ha hb0 hb1 hρ hG hS
        fun e' he' hne hA' _ hS' => slb_split_middle hSG hP hS₂ hF he he' hne hd (hd0 rfl) hA hA'
          hK hρ hG hS hS' (Set.mem_insert _ _) hVa
  · -- away from the split vertex
    have hsec : t = 0 → d ≠ 0 ∧ d ≠ J.rL1 := by grind
    refine ⟨fun c hc hec Vu hVu Vd hVd hsu hsd =>
      slb_part1 hP hS₂ hF he hc hec hd ht0 ht1 hsec hA hVu hVd hsu hsd,
      fun hnf Va hVa Vb hVb ha hb0 hb1 => ?_⟩
    intro G hG ρ hρ hS
    refine slb_part2_core hP hS₂ hF he hd ht0 ht1 hd1 hA hVa hVb ha hb0 hb1 hρ hG hS ?_
    intro e' he' hne hA' ht hS'
    subst ht
    obtain ⟨hd0', hdr⟩ := hsec rfl
    by_cases hfus : ∃ c' ∈ S₂, e' ⊆ c'
    · obtain ⟨c', hc', he'c'⟩ := hfus
      exact slb_middle_fused hP hS₂ hF he he' hne hnf hc' he'c' hd hd0' hdr hA hA' hρ hG hS'
        hVa hVb ha (hb1 rfl)
    · push Not at hfus
      exact (slb_nonfused_tie hP hS₂ he he' hne hnf hfus hd hd0' hdr hA hA').elim
