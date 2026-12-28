module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepLoop

/-!
# The sweep (WP-D), part 12: the walk along the `C₁` part (detection of the next event)

The event loop of the sweep walks the `C₁` part of the walk of `C` (offsets beyond the right
stretch) from event to event.  From a non-cut position `x₀` facing a region `G` with a valid label
`λ` (`Valid`), the next cut key `K` (no cut strictly between) that is not an attachment of a
bracket chord (a chord with both attachments on the `C₁` part: the wall pieces, precomputed
stops) carries a chord of the candidate set `Cand λ`: a piece of a chord of `S₂` touching `λ`, a
chord through the shared vertex, or a chord through the top of `C₂` (`next_event_detected`).

* `off_sub`, `before_faces_of_gap`: the positions just before the next cut key face `G`.
* `Cand`: the candidate chords of the sweep for the label `λ`.
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (sideInArc sideLeft sideKey_inj)
open WalkEmbed

namespace Sweep

variable {n g k y s t₀ tK t σ tB t' : ℝ} {M : Model} {F S₂ : Set (Set Point)}
  {G L h V e U U' : Set Point} {p₀ pK p pB p' : ℕ} {Q : Polygon}

/-- Offsets of a key moved back by `s`. -/
theorem off_sub (hg0 : 0 ≤ g) (hgn : g < n)
    (hy : y = k - s ∨ y = k - s + n) (hyn : y < n) (hs : 0 < s)
    (hso : s < off n g k) : off n g y = off n g k - s := by
  grind [off]

/-- **The positions just before the next cut key face the current region**: if `x₀` (non-cut,
inside a walk edge) faces `G` and no cut lies strictly between `x₀` and the key `K` (in offsets
from `g`, `o(x₀) < o(K)`), then `G` is faced just before `K`. -/
theorem before_faces_of_gap (hM : WalkAx M) (hF : F ⊆ M.Adm)
    (hfin : F.Finite) (hg0 : 0 ≤ g) (hgn : g < M.W.n)
    (hG : G ∈ M.regions F) (hp₀ : p₀ < M.W.n) (ht₀ : t₀ ∈ Ioo 0 1)
    (hnc₀ : ¬ M.IsCut F (p₀ + t₀)) (hfG₀ : M.Faces p₀ t₀ G)
    (hpK : pK < M.W.n) (htK0 : 0 ≤ tK) (htK1 : tK < 1)
    (ho : off M.W.n g (p₀ + t₀) < off M.W.n g (pK + tK))
    (hgap : ∀ x, M.IsCut F x → 0 ≤ x → x < M.W.n →
      ¬ (off M.W.n g (p₀ + t₀) < off M.W.n g x ∧ off M.W.n g x < off M.W.n g (pK + tK))) :
    BeforeFaces M pK tK G := by
  set n := M.W.n with hndef
  set o := off n g with hodef
  obtain ⟨x0, x1⟩ := Corr.key_mem hp₀ ht₀.1.le ht₀.2
  obtain ⟨k0, k1⟩ := Corr.key_mem hpK htK0 htK1
  have hx0o : 0 ≤ o (p₀ + t₀) := off_nonneg x0 hgn
  set δ := o (pK + tK) - o (p₀ + t₀) with hδ
  have key : ∀ (q : ℕ) (u s : ℝ), q < n → u ∈ Ioo (0 : ℝ) 1 → 0 < s → s < δ →
      ((q : ℝ) + u = (pK : ℝ) + tK - s ∨ (q : ℝ) + u = (pK : ℝ) + tK - s + n) →
      M.Faces q u G := by
    intro q u s hq hu hs0 hs1 hqu
    obtain ⟨y0, y1⟩ := Corr.key_mem hq hu.1.le hu.2
    have hoy : o (q + u) = o (pK + tK) - s :=
      off_sub hg0 hgn hqu y1 hs0 (by linarith)
    have hnc : ¬ M.IsCut F (q + u) := by
      grind
    obtain ⟨U, hU, hfU⟩ := auto hM.exists_faces_of_not_cut
    have heq : G = U := by
      refine (hM.eq_iff_not_separates hF hfin hG hU hp₀ hq ht₀ hu hnc₀ hnc hfG₀ hfU).2
        fun c hc ⟨qa, qb, sa, sb, hQA, hQB, hQAB, hsep⟩ => ?_
      obtain ⟨a0, a1⟩ := Corr.key_mem hQA.1 hQA.2.1 hQA.2.2.1
      obtain ⟨b0, b1⟩ := Corr.key_mem hQB.1 hQB.2.1 hQB.2.2.1
      have hsep' := (auto sep_iff_btw hg0 hgn a0 a1 b0 b1 x0 x1 y0 y1 (WalkAx.key_ne_of_pt_ne hQA hQB hQAB) _ (fun h => hnc₀ ⟨c, hc, qa, sa, hQA, h⟩) (fun h => hnc₀ ⟨c, hc, qb, sb, hQB, h⟩) (fun h => hnc ⟨c, hc, qa, sa, hQA, h⟩) fun h => hnc ⟨c, hc, qb, sb, hQB, h⟩).1 hsep
      have hnot : ∀ {r : ℕ} {v : ℝ}, M.W.SideAttach c r v →
          ¬ Btw (o (p₀ + t₀)) (o (q + u)) (o (r + v)) := by
        intro r v hR hb
        obtain ⟨r0⟩ := Corr.key_mem hR.1 hR.2.1 hR.2.2.1
        have hcut : M.IsCut F (r + v) := ⟨c, hc, r, v, hR, rfl⟩
        unfold Btw at hb
        grind
      grind
    grind
  refine ⟨min δ 1, lt_min (by linarith) one_pos, fun htp s hs0 hs1 hs2 => ?_, fun ht s hs0 hs1 => ?_⟩
  · grind
  · subst ht
    have hs1' : s < 1 := by grind
    refine key _ (1 - s) s (auto Nat.mod_lt) (by grind) hs0
      (by grind) ?_
    rcases Nat.eq_zero_or_pos pK with h0 | h0
    · subst h0
      right
      rwd [show (0 + n - 1) % n = n - 1 by rw [auto Nat.mod_eq_of_lt]; omega,
        Nat.cast_sub]
      grind
    · left
      rwd [show (pK + n - 1) % n = pK - 1 by
        rwd [show pK + n - 1 = (pK - 1) + n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt], Nat.cast_sub]
      grind

section Cand

variable (J : Merge.Junction)

/-- **The candidate chords** of the sweep for the label `λ`: pieces of chords of `S₂` touching `λ`
or a region at a side of the slit of `C₂` (the label triple, F2)
(the pieces seen from the endpoints of the exit chords of `λ`), the chords through the shared
vertex (the shared chords), and the chords through the top of `C₂` (the top chords). -/
def Cand (S₂ : Set (Set Point)) (L : Set Point) : Set (Set Point) :=
  {h | h ∈ J.F₂plus S₂ ∧ ((∃ c ∈ S₂, h ⊆ c ∧ ∃ V, LabS J S₂ L V ∧
    Chazelle.Chain.TouchesIn J.right.model.D c V) ∨ J.shared ∈ h ∨ J.right.top ∈ h)}

section
variable (hP : J.P.Simple)
include hP

/-- The attachment at offset `0` of the stretch is the shared vertex. -/
theorem sidePt_off_zero
    (hS₂ : S₂ ⊆ J.right.augChords) (hS₂f : S₂.Finite)
    (hp : p < J.whole.model.W.n) (ht0 : 0 ≤ t) (ht1 : t < 1)
    (h0 : off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (p + t) = 0) :
    J.whole.model.W.sidePt p t = J.shared := by
  have hC := auto corr_right0 J
  have_hg0
  have_hgn
  obtain ⟨k0, k1⟩ := Corr.key_mem hp ht0 ht1
  have hk := off_inj hg0 hgn k0 k1 hg0 hgn (by rw [h0, off_self])
  obtain ⟨rfl, rfl⟩ := sideKey_inj ht0 ht1 le_rfl zero_lt_one
    (show p + t = ((6 + J.whole.tpos J.m₁ : ℕ)) + 0 by rwa [add_zero])
  rw [Chazelle.Chain.sidePt_zero]
  have := hC.A1 0 (Nat.zero_le _)
  rw [add_zero, add_zero, Nat.mod_eq_of_lt hC.hg, Nat.mod_eq_of_lt hC.hg'] at this
  rw [this]
  exact right_vtx0 J

/-- The split vertex (offset `rL1` inside the stretch, case G) is the top of `C₂`. -/
theorem sidePt_split
    (hS₂ : S₂ ⊆ J.right.augChords) (hS₂f : S₂.Finite) (hlt : J.rL1 < J.rL1 + J.rL2) :
    J.whole.model.W.sidePt
      ((6 + J.whole.tpos J.m₁ + J.rL1) % J.whole.model.W.n) 0 = J.right.top := by
  have hC := auto corr_right0 J
  rw [Chazelle.Chain.sidePt_zero]
  have := hC.A2 0 (Nat.zero_le _)
  rw [add_zero, add_zero] at this
  rw [this, show 6 + J.right.tpos 0 + J.rL1 + J.rδ = 6 + J.right.tpos 0 + (J.rL1 + J.rδ) by ring]
  exact right_split_top J (by
      by_contra h0
      have := auto hC.hδ
      omega)

/-- **A chord of `F₂⁺` bounding a labelled region, with an attachment in the stretch, is a
candidate**: if `G` has a label and is on the side `σ` of `h`, and `h` has an attachment at an
offset below the length of the stretch, then `h ∈ Cand λ` for a valid `λ`. -/
theorem cand_of_side
    (hS₂ : J.right.model.ChordFamily Q S₂)
    (hF : J.whole.model.ChordFamily Q (J.F₂plus S₂))
    (hG : G ∈ J.whole.model.regions (J.F₂plus S₂))
    (_hL : L ∈ J.right.model.regions S₂) (hvalid : Valid J S₂ G L)
    (hlab : ∃ V₀ ∈ J.right.model.regions S₂, J.RLabel S₂ G V₀)
 (hh : h ∈ J.F₂plus S₂) (hσ : σ = 1 ∨ σ = -1)
    (hS : J.whole.model.SideOf σ h G)
    (hB : J.whole.model.W.SideAttach h pB tB)
    (hBL : off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (pB + tB) <
      ((J.rL1 + J.rL2 : ℕ))) : h ∈ Cand J S₂ L := by
  have_hC
  obtain ⟨k0, k1⟩ := Corr.key_mem hB.1 hB.2.1 hB.2.2.1
  have hBpt := hB.2.2.2.1
  rcases F₂plus_cases J hS₂.2.1 hh with ⟨c, hc, hhc⟩ | ⟨hv, -⟩ | ⟨ht, -⟩
  · rcases (off_nonneg k0 (show ((6 + J.whole.tpos J.m₁ : ℕ) : ℝ) < J.whole.model.W.n by
        exact_mod_cast hC.hg)).lt_or_eq with hpos | hzero
    · -- a proper position of the stretch, or the split vertex
      obtain ⟨hpd, hoff⟩ := hC.decomp hB.1 hB.2.1 hB.2.2.1
      set dB := dOf J.whole.model.W.n (6 + J.whole.tpos J.m₁) pB with hdB
      rw [hoff] at hpos hBL
      have hdL : dB < J.rL1 + J.rL2 := by
        have : dB < ((J.rL1 + J.rL2 : ℕ) : ℝ) := by linarith [hB.2.1]
        exact_mod_cast this
      rw [← hpd] at hB hBpt
      by_cases hsplit : tB = 0 ∧ dB = J.rL1
      · obtain ⟨rfl, hdr⟩ := hsplit
        rw [hdr] at hB hBpt hdL
        refine ⟨hh, Or.inr (Or.inr ?_)⟩
        rw [← sidePt_split J hP hS₂.2.1 hS₂.1 hdL]
        omega
      · obtain ⟨V', hV', hVs'⟩ := side_region_exists hC.hM₂ hC.hS hC.hSfin hc hσ
        obtain ⟨V₀, hV₀, hR⟩ := hlab
        exact ⟨hh, Or.inl ⟨c, hc, hhc, V', labS_trans J (hvalid.1 V₀ hV₀ hR) (auto label_side_gen2 J hP hS₂ hF hdL hB.2.1 hB.2.2.1 (by
              intro ht0
              refine ⟨fun h0 => ?_, by grind⟩
              rw [h0, ht0] at hpos; grind)),
          touches_of_sideOf J hS₂.2.1 hc hVs'⟩⟩
    · refine ⟨hh, Or.inr (Or.inl ?_)⟩
      rw [← sidePt_off_zero J hP hS₂.2.1 hS₂.1 hB.1 hB.2.1 hB.2.2.1 hzero.symm]
      omega
  · exact ⟨hh, by grind⟩
  · exact ⟨hh, by grind⟩

/-- **A labelled region has a label among the regions of `S₂`.** -/
theorem rlabel_region
    (hS₂ : S₂ ⊆ J.right.augChords) (hS₂f : S₂.Finite)
    (hR : J.RLabel S₂ G V) : ∃ V' ∈ J.right.model.regions S₂, J.RLabel S₂ G V' := by
  have hC := auto corr_right0 J
  obtain ⟨d, hd, t, ht, hnc, hfG, -⟩ := hR
  set P₂ := (6 + J.right.tpos 0 + dq J.rL1 J.rδ d) % J.right.model.W.n with hP₂
  have hP₂n : P₂ < J.right.model.W.n := Nat.mod_lt _ hC.n₂_pos
  obtain ⟨V', hV', hf⟩ := hC.hM₂.exists_faces_of_not_cut hC.hS hC.hSfin hP₂n ht (by
      rintro ⟨c, hc, q, u, hA, hk⟩
      obtain ⟨rfl, rfl⟩ := sideKey_inj hA.2.1 hA.2.2.1 ht.1.le ht.2 hk.symm
      obtain ⟨e, he, -, -, heA⟩ := auto hC.transfer hd ht.1.le ht.2
      exact hnc ⟨e, he, _, _, heA, rfl⟩)
  exact ⟨V', hV', d, hd, t, ht, hnc, hfG, hf⟩

/-- **Detection of the next event** (the loop over the walk).  Let the sweep be at a non-cut
position `x₀` of the `C₁` part facing `G`, with a valid label `λ`, and let `K` be the next cut key
(no cut strictly between), at which no bracket chord is attached (every chord at `K` has an
attachment inside the stretch) and some chord has an attachment strictly inside the stretch at
positive offset.  Then a candidate chord of `λ` is attached at `K`: the sweep's lazy test finds
the event. -/
theorem next_event_detected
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
 (heB : J.whole.model.W.SideAttach e pB tB)
    (heKB : J.whole.model.W.sidePt pK tK ≠ J.whole.model.W.sidePt pB tB)
    (hB0 : 0 < off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (pB + tB))
    (hBL : off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (pB + tB) <
      ((J.rL1 + J.rL2 : ℕ)))
    (hnobr : ∀ e' ∈ J.F₂plus S₂, J.whole.model.W.SideAttach e' pK tK →
      ∃ pb tb, J.whole.model.W.SideAttach e' pb tb ∧
        off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (pb + tb) <
          ((J.rL1 + J.rL2 : ℕ))) :
    ∃ h ∈ Cand J S₂ L, J.whole.model.W.SideAttach h pK tK := by
  have_hC
  have_hM_2
  have_hGM
  have_hg0
  have_hgn
  set_o
  obtain ⟨kK0, kK1⟩ := Corr.key_mem hpK htK0 htK1
  -- a chord of `F₂⁺` attached at a cut key of the `C₁` part after `x₀` is attached at `K`
  have hatK : ∀ {h : Set Point} {pz : ℕ} {tz : ℝ}, h ∈ J.F₂plus S₂ →
      J.whole.model.W.SideAttach h pz tz → o (p₀ + t₀) < o (pz + tz) →
      o (pz + tz) ≤ o (pK + tK) → J.whole.model.W.SideAttach h pK tK := by
    intro h pz tz hh hZ h1 h2
    obtain ⟨z0, z1⟩ := Corr.key_mem hZ.1 hZ.2.1 hZ.2.2.1
    rcases h2.lt_or_eq with h2 | h2
    · exact auto absurd _ (hgap _ ⟨h, hh, pz, tz, hZ, rfl⟩ z0 z1)
    · obtain ⟨rfl, rfl⟩ := sideKey_inj hZ.2.1 hZ.2.2.1 htK0 htK1 (off_inj hg0 hgn z0 z1 kK0 kK1 h2)
      omega
  by_cases hlab : ∃ V₀ ∈ J.right.model.regions S₂, J.RLabel S₂ G V₀
  · -- a labelled region: the chord at `K` on the side of `G`
    have hW := before_faces_of_gap hM hFs hF.1 hg0 hgn hG hp₀ ht₀ hnc₀ hfG₀ hpK htK0 htK1 hoK
      hgap
    by_cases htie : ∃ e' ∈ J.F₂plus S₂, e' ≠ e ∧ J.whole.model.W.SideAttach e' pK tK
    · obtain ⟨e', he', hne, hA'⟩ := htie
      have hside : ∃ h ∈ J.F₂plus S₂, J.whole.model.W.SideAttach h pK tK ∧
          ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ J.whole.model.SideOf σ h G := by
        rcases hM.tie_pair hFs he he' (Ne.symm hne) heK hA' with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · obtain ⟨-, hhor, -⟩ := hM.tie_shape hFs he he' heK hA' h1 h2
          have hs := after_side_tie hGM hF he he' hne heK hA' h1 h2 hG
          grind
        · obtain ⟨-, hhor, -⟩ := hM.tie_shape hFs he' he hA' heK h2 h1
          have hs := auto after_side_tie hGM hF he' he (Ne.symm hne)
          grind
      obtain ⟨h, hh, hhK, σ⟩ := hside
      obtain ⟨pb⟩ := hnobr h hh hhK
      grind [cand_of_side]
    · push Not at htie
      have huniq : ∀ e' ∈ J.F₂plus S₂, J.whole.model.W.SideAttach e' pK tK → e' = e := by
        grind
      have hS : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ J.whole.model.SideOf σ e G := by
        rcases hM.attach_dir (hFs he) heK with hd | hd
        · exact ⟨1, Or.inl rfl, before_side hGM hF he heK huniq (by grind) hG hW⟩
        · exact ⟨-1, Or.inr rfl, before_side hGM hF he heK huniq (by grind) hG hW⟩
      obtain ⟨σ⟩ := hS
      grind [cand_of_side]
  · -- an unlabelled region
    have hU : ∀ V, ¬ J.RLabel S₂ G V := by
      intro V hR
      exact hlab (rlabel_region J hP hS₂.2.1 hS₂.1 hR)
    rcases (detect_valid J hP hS₂ hF hG hL hvalid hp₀ ht₀ hnc₀ hfG₀ ho₀).2 hU with
      ⟨ρ, -, hZ, hhZ, pz, tz, hZA, htrack, hzpos, hfinal⟩ | hT
    · have hnot : ¬ (o (pz + tz) = 0 ∨ o (pK + tK) < o (pz + tz)) := by grind
      push Not at hnot
      obtain ⟨hz0, hzK⟩ := hnot
      rcases hzpos with h | ⟨-, hz⟩
      · grind
      refine ⟨hZ, ⟨hhZ, ?_⟩, auto hatK⟩
      rcases htrack with ⟨c, hc, hZc, V', -, hrel, hVs⟩ | hk | hk
      · refine Or.inl ⟨c, hc, hZc, V', ?_, touches_of_sideOf J hS₂.2.1 hc hVs⟩
        grind [LabS]
      all_goals grind
    · obtain ⟨e₁, e₂, d, pb, pb', tb, tb', ρ, he₁, he₂, hne, hd0, hd, hA₁, hA₂, hB₁, hB₂, hBne₁,
        hBne₂, hout₁, hout₂, hρ, hS₁, hS₂', ht₁, ht₂⟩ := hT
      set W := J.whole.model.W with hWdef
      set A := (6 + J.whole.tpos J.m₁ + d) % W.n with hAdef
      obtain ⟨-, hy₁, -⟩ := hM.attach_seg (hFs he₁) hA₁ hB₁ (Ne.symm hBne₁)
      obtain ⟨-, hy₂, -⟩ := hM.attach_seg (hFs he₂) hA₂ hB₂ (Ne.symm hBne₂)
      have hx₁ : (W.sidePt pb tb).1 ≠ (W.sidePt A 0).1 :=
        by grind
      have hx₂ : (W.sidePt pb' tb').1 ≠ (W.sidePt A 0).1 :=
        by grind
      have hopp := tie_opposite hM hFs he₁ he₂ hne hA₁ hA₂ hB₁.2.2.2.1 hB₂.2.2.2.1 hx₁ hx₂
      obtain ⟨θ, hθ, hori⟩ := exists_sign hρ (sub_ne_zero.2 (Ne.symm hx₁))
      have hθρ : θ * ρ * (θ * ρ) = 1 := by
        rcases hθ with rfl | rfl <;> grind <;> norm_num
      have_hori
      have hAL : o (A + 0) < ((J.rL1 + J.rL2 : ℕ)) := by
        rw [show o (A + 0) = d + 0 from auto hC.off_M]
        have_d
        linarith
      -- the forward chord of the tie and its far attachment
      obtain ⟨ff, hff, pf, tf, hfF, htf, hfe, hclear⟩ : ∃ ff ∈ J.F₂plus S₂, ∃ pf tf,
          W.SideAttach ff pf tf ∧ J.right.top ∈ ff ∧
          (o (pf + tf) = 0 ∨ (((J.rL1 + J.rL2 : ℕ)) ≤ o (pf + tf) ∧
            o (p₀ + t₀) < o (pf + tf))) ∧
          ∀ e ∈ J.F₂plus S₂, ∀ pw tw pb tb,
            W.SideAttach e pw tw → W.SideAttach e pb tb → W.sidePt pw tw ≠ W.sidePt pb tb →
            o (p₀ + t₀) < o (pw + tw) → (o (pf + tf) = 0 ∨ o (pw + tw) < o (pf + tf)) →
            o (pb + tb) < ((J.rL1 + J.rL2 : ℕ)) → o (pb + tb) ≠ 0 → False := by
        rcases hθ with rfl | rfl
        · obtain ⟨h1, h2⟩ := bracket_tie J hP hS₂ hF hρ hG he₂ he₁ hne hAL hA₂ hA₁ hB₂ hB₁
            (Ne.symm hBne₂) (Ne.symm hBne₁) hS₂' hS₁ (by linarith) hori hout₂ hout₁ hp₀ ht₀ hnc₀
            hfG₀ ho₀
          exact ⟨e₁, he₁, pb, tb, hB₁, ht₁, h1, h2⟩
        · obtain ⟨h1, h2⟩ := bracket_tie J hP hS₂ hF hρ hG he₁ he₂ (Ne.symm hne) hAL hA₁ hA₂
            hB₁ hB₂ (Ne.symm hBne₁) (Ne.symm hBne₂) hS₁ hS₂' hori (by linarith) hout₁ hout₂ hp₀
            ht₀ hnc₀ hfG₀ ho₀
          exact ⟨e₂, he₂, pb', tb', hB₂, ht₂, h1, h2⟩
      have hnot : ¬ (o (pf + tf) = 0 ∨ o (pK + tK) < o (pf + tf)) := fun h =>
        hclear e he pK tK pB tB heK heB heKB hoK h hBL hB0.ne'
      push Not at hnot
      obtain ⟨hz0⟩ := hnot
      rcases hfe with h | ⟨-, hz⟩
      · grind
      exact ⟨ff, ⟨hff, by grind⟩, by grind⟩

end

/-! ## The loop invariant of the RAM -/

omit J in
/-- **No cut between two positions**: two non-cut positions inside walk edges with no cut strictly
between them (in offsets from `g`) face the same region. -/
theorem same_region_of_gap (hM : WalkAx M) (hF : F ⊆ M.Adm)
    (hfin : F.Finite) (hg0 : 0 ≤ g) (hgn : g < M.W.n)
    (hU : U ∈ M.regions F) (hU' : U' ∈ M.regions F) (hp : p < M.W.n)
    (hp' : p' < M.W.n) (ht : t ∈ Ioo 0 1) (ht' : t' ∈ Ioo 0 1)
    (hc : ¬ M.IsCut F (p + t)) (hc' : ¬ M.IsCut F (p' + t')) (hf : M.Faces p t U)
    (hf' : M.Faces p' t' U') (hlt : off M.W.n g (p + t) < off M.W.n g (p' + t'))
    (hgap : ∀ x, M.IsCut F x → 0 ≤ x → x < M.W.n →
      ¬ (off M.W.n g (p + t) < off M.W.n g x ∧ off M.W.n g x < off M.W.n g (p' + t'))) :
    U = U' := by
  refine (hM.eq_iff_not_separates hF hfin hU hU' hp hp' ht ht' hc hc' hf hf').2
    fun c hcF ⟨qa, qb, sa, sb, hQA, hQB, hQAB, hsep⟩ => ?_
  obtain_x0
  obtain ⟨y0, y1⟩ := Corr.key_mem hp' ht'.1.le ht'.2
  obtain ⟨a0, a1⟩ := Corr.key_mem hQA.1 hQA.2.1 hQA.2.2.1
  obtain ⟨b0, b1⟩ := Corr.key_mem hQB.1 hQB.2.1 hQB.2.2.1
  have hsep' := (auto sep_iff_btw hg0 hgn a0 a1 b0 b1 x0 x1 y0 y1 (WalkAx.key_ne_of_pt_ne hQA hQB hQAB) _ (fun h => hc ⟨c, hcF, qa, sa, hQA, h⟩) (fun h => hc ⟨c, hcF, qb, sb, hQB, h⟩) (fun h => hc' ⟨c, hcF, qa, sa, hQA, h⟩) fun h => hc' ⟨c, hcF, qb, sb, hQB, h⟩).1 hsep
  grind [Btw, Model.IsCut]
