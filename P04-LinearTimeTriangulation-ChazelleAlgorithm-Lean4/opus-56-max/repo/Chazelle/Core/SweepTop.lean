module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepBracketT

/-!
# The sweep (WP-D), part 10: labels from faced sides (top chords, shared chords, the start)

The label rule for chords of `F₂⁺` that are not contained in a chord of `S₂` (the top chords at
the top of `C₂`, the shared chords at the shared vertex) and the initial label of the sweep are
read off the walk of `C₂` directly: if the region `G` of `F₂⁺` is faced just after (before) a
position of the right stretch, its label is the region of `S₂` faced just after (before) the
corresponding position of the walk of `C₂` (`rlabel_after`, `rlabel_before0`).  Which side of a
chord is faced near its attachment is `faced_or_middle`; the middle region of a tie whose two
chords leave the right stretch has no label (`tie_unlabelled`).

* `rlabel_before0`: `RLabel` from the positions just before a vertex position of the stretch,
  including the split vertex and the end of the stretch (read in the walk of `C₂` just before
  the position following the predecessor).
* `rlabel_of_faced`, `label_faced`, `label_faced_tie`: the label of the faced side of a chord.
* `tie_unlabelled`: the middle region of a tie with both far attachments off the stretch.
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (sideInArc sideLeft sideKey_inj)
open Chazelle.Jordan (offset)
open Chazelle.Geometry (lerp)
open WalkEmbed

namespace Sweep

section Top

variable {S₂ : Set (Set Point)} {d pb pb' p₀ pa pbb pff : ℕ} {G V e e' V' c fb ff : Set Point}
  {t ρ dir tb tb' t₀ tbb tff : ℝ} {Q : Polygon}

variable (J : Merge.Junction)

section
variable (hP : J.P.Simple) (hS₂ : S₂ ⊆ J.right.augChords) (hS₂f : S₂.Finite)
include hP hS₂ hS₂f

/-- **`RLabel` from the positions just before a vertex position of the stretch** (offset
`1 ≤ d ≤ rL1 + rL2`): the corresponding positions of the walk of `C₂` are those just before the
position following the counterpart of `d - 1`.  This covers the split vertex (`d = rL1`, case G)
and the end of the stretch (`d = rL1 + rL2`). -/
theorem rlabel_before0
    (hd1 : 1 ≤ d)
    (hd : d ≤ J.rL1 + J.rL2)
    (hW : BeforeFaces J.whole.model
      ((6 + J.whole.tpos J.m₁ + d) % J.whole.model.W.n) 0 G)
    (hW₂ : BeforeFaces J.right.model
      ((6 + J.right.tpos 0 + (dq J.rL1 J.rδ (d - 1) + 1)) % J.right.model.W.n) 0 V) :
    J.RLabel S₂ G V := by
  have_hC_3
  set_P_2
  set_P
  grind [Merge.Junction.RLabel]

/-- **The label of a faced side.**  If the region `G` is the faced side `ρ` of a chord going in
direction `dir` at a position of the right stretch, its label is the region of `S₂` faced on the
same side of the corresponding position of the walk of `C₂` (just after it if `ρ · dir = -1`,
just before it if `ρ · dir = 1`; at a vertex position, just before the position following the
counterpart of the predecessor). -/
theorem rlabel_of_faced
    (hd : d < J.rL1 + J.rL2) (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hfac : FacedSide J.whole.model
      ((6 + J.whole.tpos J.m₁ + d) % J.whole.model.W.n) t ρ dir G) :
    (ρ * dir = -1 → ∀ V, AfterFaces J.right.model
      ((6 + J.right.tpos 0 + dq J.rL1 J.rδ d) % J.right.model.W.n) t V →
        J.RLabel S₂ G V) ∧
    (ρ * dir = 1 → ∀ V,
      (0 < t → BeforeFaces J.right.model
        ((6 + J.right.tpos 0 + dq J.rL1 J.rδ d) % J.right.model.W.n) t V →
          J.RLabel S₂ G V) ∧
      (t = 0 → 1 ≤ d → BeforeFaces J.right.model
        ((6 + J.right.tpos 0 + (dq J.rL1 J.rδ (d - 1) + 1)) % J.right.model.W.n) 0 V →
          J.RLabel S₂ G V)) := by
  refine ⟨fun h V hV => rlabel_after J hP hS₂ hS₂f hd ht0 ht1 (hfac.1 h) hV,
    fun h V => ⟨fun htp hV => ?_, fun ht hd1 hV => ?_⟩⟩
  · exact auto rlabel_before J hP hS₂ hS₂f hd ht0 ht1 _ (hfac.2 h)
  · subst ht
    exact rlabel_before0 J hP hS₂ hS₂f hd1 hd.le (hfac.2 h) hV

end

/-- **The middle region of a tie leaving the stretch has no label.**  Let two distinct chords of
`F₂⁺` be attached at a vertex position inside the right stretch (not its base), with far
attachments off the stretch, and let `G` be on the same side `ρ` of both.  Then `G` has no
label. -/
theorem tie_unlabelled (hP : J.P.Simple)
 (hS₂ : J.right.model.ChordFamily Q S₂)
    (he : e ∈ J.F₂plus S₂) (he' : e' ∈ J.F₂plus S₂) (hne : e' ≠ e)
    (hd0 : d ≠ 0) (hd : d < J.rL1 + J.rL2)
    (heA : J.whole.model.W.SideAttach e
      ((6 + J.whole.tpos J.m₁ + d) % J.whole.model.W.n) 0)
    (heA' : J.whole.model.W.SideAttach e'
      ((6 + J.whole.tpos J.m₁ + d) % J.whole.model.W.n) 0)
 (hB : J.whole.model.W.SideAttach e pb tb)
    (hB' : J.whole.model.W.SideAttach e' pb' tb')
    (hBne : J.whole.model.W.sidePt pb tb ≠ J.whole.model.W.sidePt
      ((6 + J.whole.tpos J.m₁ + d) % J.whole.model.W.n) 0)
    (hBne' : J.whole.model.W.sidePt pb' tb' ≠ J.whole.model.W.sidePt
      ((6 + J.whole.tpos J.m₁ + d) % J.whole.model.W.n) 0)
    (hout : ¬ (0 < off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (pb + tb) ∧
      off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (pb + tb) <
        ((J.rL1 + J.rL2 : ℕ))))
    (hout' : ¬ (0 < off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (pb' + tb') ∧
      off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (pb' + tb') <
        ((J.rL1 + J.rL2 : ℕ))))
 (hρ : ρ = 1 ∨ ρ = -1)
    (hG : G ∈ J.whole.model.regions (J.F₂plus S₂))
    (hS : J.whole.model.SideOf ρ e G) (hS' : J.whole.model.SideOf ρ e' G) :
    ∀ V, ¬ J.RLabel S₂ G V := by
  rintro V ⟨d'', hd'', t'', ht'', hnc, hfG, -⟩
  have_hC
  have_hM_2
  set_W_2
  set A := (g + d) % W.n with hAdef
  have hg0 : 0 ≤ (g : ℝ) := Nat.cast_nonneg _
  have hgn : (g : ℝ) < W.n := by exact_mod_cast hC.hg
  obtain ⟨-, hy, -⟩ := hM.attach_seg (hFs he) heA hB (Ne.symm hBne)
  obtain ⟨-, hy', -⟩ := hM.attach_seg (hFs he') heA' hB' (Ne.symm hBne')
  have h1 : (W.sidePt pb tb).1 ≠ (W.sidePt A 0).1 :=
    by grind
  have h1' : (W.sidePt pb' tb').1 ≠ (W.sidePt A 0).1 :=
    by grind
  have hopp := tie_opposite hM hFs he he' hne heA heA' hB.2.2.2.1 hB'.2.2.2.1 h1 h1'
  obtain_θ
  have hθρ : θ * ρ * (θ * ρ) = 1 := by
    grind
  have_hori
  have hθ' : -θ = 1 ∨ -θ = -1 := by grind
  have hoA := hC.off_M hd le_rfl zero_lt_one
  have hA0 : 0 < off W.n g (A + 0) := by
    rw [hoA]
    have : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hd0
    linarith
  have hAL : off W.n g (A + 0) < ((J.rL1 + J.rL2 : ℕ)) := by
    rw [hoA]
    have_d
    linarith
  have hb1 := chord_bound hM hFs he heA hB (Ne.symm hBne) hρ hG hS hθ hori hg0 hgn hA0 hAL
    (by grind)
  have hb2 := chord_bound hM hFs he' heA' hB' (Ne.symm hBne') hρ hG hS' hθ' hori' hg0 hgn hA0
    hAL (by grind)
  have ho := hC.off_M hd'' ht''.1.le ht''.2
  have hpos : 0 < off W.n g ((((g + d'') % W.n : ℕ)) + t'') := by
    grind
  have hlt : off W.n g ((((g + d'') % W.n : ℕ)) + t'') <
      ((J.rL1 + J.rL2 : ℕ)) := by
    rw [ho]; have : d'' + 1 ≤ ((J.rL1 + J.rL2 : ℕ) : ℝ) := by exact_mod_cast hd''
    grind
  have x1 := auto hb1 _ t'' (Nat.mod_lt _ hC.n_pos)
  have x2 := auto hb2 _ t'' (Nat.mod_lt _ hC.n_pos)
  linarith

/-! ## The start of the sweep -/

/-! ## Detection -/

/-- **A virtual label** of a region `G` of `F₂⁺`: a region `V` of `S₂` on the side `ρ` of a chord
`c ∈ S₂` containing a chord of `F₂⁺` attached at a position of the right stretch (not the base or
the split vertex) with `G` on its side `ρ`.  This is what the sweep's label is after an event on
such a chord. -/
def VLabel (S₂ : Set (Set Point)) (G V : Set Point) : Prop :=
  ∃ e c ρ d t, e ∈ J.F₂plus S₂ ∧ c ∈ S₂ ∧ e ⊆ c ∧
    (ρ = 1 ∨ ρ = -1) ∧ d < J.rL1 + J.rL2 ∧ 0 ≤ t ∧ t < 1 ∧ (t = 0 → d ≠ 0 ∧ d ≠ J.rL1) ∧
    J.whole.model.W.SideAttach e
      ((6 + J.whole.tpos J.m₁ + d) % J.whole.model.W.n) t ∧
    J.whole.model.SideOf ρ e G ∧ J.right.model.SideOf ρ c V

set_option hygiene false

local macro "obtain_e" : tactic => `(tactic| (
    obtain ⟨e, c, ρ, d, t, he, hc, hec, hρ, hd, ht0, ht1, hsec, heA, hGs, hVs⟩ := hVL))

/-- **A virtual label is the label** whenever the region has one (lemma (E)). -/
theorem label_of_vlabel (hP : J.P.Simple)
 (hS₂ : J.right.model.ChordFamily Q S₂)
    (hF : J.whole.model.ChordFamily Q (J.F₂plus S₂))
    (hG : G ∈ J.whole.model.regions (J.F₂plus S₂))
    (hV : V ∈ J.right.model.regions S₂) (hV' : V' ∈ J.right.model.regions S₂)
    (hVL : VLabel J S₂ G V) (hL : J.RLabel S₂ G V') :
    V' = V ∨ (J.GapLab S₂ V' ∧ J.GapLab S₂ V) := by
  obtain_e
  exact auto label_side_gen2 J

/-- A region on a side of a chord of `S₂` touches it: the chord is an exit chord of the
region. -/
theorem touches_of_sideOf (hS₂ : S₂ ⊆ J.right.augChords)
 (hc : c ∈ S₂) (hVs : J.right.model.SideOf ρ c V) :
    Chazelle.Chain.TouchesIn J.right.model.D c V := by
  obtain ⟨y, a, b, hH, -, hcdef, -⟩ := Merge.augChords_spec (hS₂ hc)
  have hab := hH.lt
  have hz : (((a + b) / 2, y) : Point) ∈ c := by
    grind [Visibility.hseg]
  exact touches_of_side hz (hH.open_mem _ (by linarith) (by linarith)) (hVs _ hz (hH.open_mem _ (by linarith) (by linarith)))

section
variable (hP : J.P.Simple) (hS₂ : J.right.model.ChordFamily Q S₂)
  (hF : J.whole.model.ChordFamily Q (J.F₂plus S₂))
include hP hS₂ hF

/-- **Detection in an unlabelled region** (the bracket lemma in terms of virtual labels): for a
region without a label with a virtual label `V`, and a non-cut position of the `C₁` part facing
it, the next chord of `F₂⁺` with an attachment inside the right stretch is a chord in a chord of
`S₂` with `V` on the side of the region, or ends at the shared vertex. -/
theorem detect_unlabelled
    (hG : G ∈ J.whole.model.regions (J.F₂plus S₂))
    (hV : V ∈ J.right.model.regions S₂) (hU : ∀ V', ¬ J.RLabel S₂ G V')
    (hVL : VLabel J S₂ G V) (hp₀ : p₀ < J.whole.model.W.n)
    (ht₀ : t₀ ∈ Ioo 0 1) (hnc₀ : ¬ J.whole.model.IsCut (J.F₂plus S₂) (p₀ + t₀))
    (hfG₀ : J.whole.model.Faces p₀ t₀ G)
    (ho₀ : ((J.rL1 + J.rL2 : ℕ)) <
      off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (p₀ + t₀)) :
    ∃ ρ, (ρ = 1 ∨ ρ = -1) ∧ BracketConcl2 J S₂ ρ V
      (off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (p₀ + t₀)) := by
  obtain_e
  exact ⟨ρ, hρ, auto bracket2 J⟩

/-- **The bracket of a tie leaving the stretch** (the two top chords at the split vertex in
case G): for a tie at a position inside the right stretch whose two chords have their far
attachments off the stretch, with `G` on the same side of both (`fb` oriented by `-1`, `ff` by
`1`), and a non-cut position of the `C₁` part facing `G`: the far attachment of `ff` is after
that position (or at offset `0`), and no chord of `F₂⁺` with an attachment inside the stretch
(not at offset `0`) is attached between them. -/
theorem bracket_tie
    (hρ : ρ = 1 ∨ ρ = -1)
 (hG : G ∈ J.whole.model.regions (J.F₂plus S₂))
 (hfb : fb ∈ J.F₂plus S₂) (hff : ff ∈ J.F₂plus S₂) (hbf : fb ≠ ff)
    (hAL : off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (pa + 0) <
      ((J.rL1 + J.rL2 : ℕ)))
    (hbA : J.whole.model.W.SideAttach fb pa 0)
    (hfA : J.whole.model.W.SideAttach ff pa 0)
    (hbB : J.whole.model.W.SideAttach fb pbb tbb)
    (hfF : J.whole.model.W.SideAttach ff pff tff)
    (hbne : J.whole.model.W.sidePt pa 0 ≠ J.whole.model.W.sidePt pbb tbb)
    (hfne : J.whole.model.W.sidePt pa 0 ≠ J.whole.model.W.sidePt pff tff)
    (hbS : J.whole.model.SideOf ρ fb G) (hfS : J.whole.model.SideOf ρ ff G)
    (hbo : 0 < -1 * ρ * ((J.whole.model.W.sidePt pa 0).1 -
      (J.whole.model.W.sidePt pbb tbb).1))
    (hfo : 0 < 1 * ρ * ((J.whole.model.W.sidePt pa 0).1 -
      (J.whole.model.W.sidePt pff tff).1))
    (hbout : ¬ (0 < off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (pbb + tbb) ∧
      off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (pbb + tbb) <
        ((J.rL1 + J.rL2 : ℕ))))
    (hfout : ¬ (0 < off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (pff + tff) ∧
      off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (pff + tff) <
        ((J.rL1 + J.rL2 : ℕ))))
 (hp₀ : p₀ < J.whole.model.W.n) (ht₀ : t₀ ∈ Ioo 0 1)
    (hnc₀ : ¬ J.whole.model.IsCut (J.F₂plus S₂) (p₀ + t₀))
    (hfG₀ : J.whole.model.Faces p₀ t₀ G)
    (ho₀ : ((J.rL1 + J.rL2 : ℕ)) <
      off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (p₀ + t₀)) :
    (off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (pff + tff) = 0 ∨
      (((J.rL1 + J.rL2 : ℕ)) ≤
          off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (pff + tff) ∧
        off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (p₀ + t₀) <
          off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (pff + tff))) ∧
    ∀ e ∈ J.F₂plus S₂, ∀ pw tw pb tb,
      J.whole.model.W.SideAttach e pw tw → J.whole.model.W.SideAttach e pb tb →
      J.whole.model.W.sidePt pw tw ≠ J.whole.model.W.sidePt pb tb →
      off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (p₀ + t₀) <
        off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (pw + tw) →
      (off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (pff + tff) = 0 ∨
        off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (pw + tw) <
          off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (pff + tff)) →
      off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (pb + tb) <
        ((J.rL1 + J.rL2 : ℕ)) →
      off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (pb + tb) ≠ 0 → False := by
  have_hC
  have_hM_2
  have_hg0
  have_hgn
  set_o
  obtain ⟨hLb, hbo₀⟩ := back_end J hP hS₂ hρ hG hfb hbA hbB hbne hbS hbo hAL hbout hp₀ ht₀
    hnc₀ hfG₀ ho₀
  have hfe := fwd_end J hP hS₂ hρ hG hff hfA hfF hfne hfS hfo hAL hfout hp₀ ht₀ hnc₀ hfG₀
    ho₀
  refine ⟨hfe, fun e he pw tw pb tb hW hB hWB hoW hoZ hoB hB0 => ?_⟩
  obtain ⟨kA0, kA1⟩ := Corr.key_mem hbA.1 hbA.2.1 hbA.2.2.1
  obtain ⟨kB0, kB1⟩ := Corr.key_mem hB.1 hB.2.1 hB.2.2.1
  have hA0 := off_nonneg kA0 hgn
  have heb : e ≠ fb := by
    rintro rfl
    rcases key_of_two hM (hFs he) hbA hbB hbne hW with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
  have hef : e ≠ ff := by
    rintro rfl
    rcases key_of_two hM (hFs he) hfA hfF hfne hW with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals grind
  -- non-crossing with `fb`: the stretch attachment of `e` is before the tie
  have hBA : o (pb + tb) < o (pa + 0) := by
    rcases (show o (pb + tb) ≤ o (pa + 0) by
        by_contra hc
        push Not at hc
        have := no_cross_off hM hFs hF.1 hfb he (Ne.symm heb) hbA hbB hbne hB hW hg0 hgn
          (by linarith) hc (by linarith)
        grind).lt_or_eq with h | h
    · omega
    · exfalso
      obtain ⟨rfl, rfl⟩ := sideKey_inj hB.2.1 hB.2.2.1 hbA.2.1 hbA.2.2.1 (off_inj hg0 hgn kB0 kB1 kA0 kA1 h)
      rcases tie_third hM hFs hfb hff he hbf hbA hfA hB with h' | h'
      all_goals grind
  rcases hfe with hz | ⟨hLz, hz⟩
  · have hB0' : 0 < o (pb + tb) := lt_of_le_of_ne (off_nonneg kB0 hgn) (Ne.symm hB0)
    have := no_cross_off hM hFs hF.1 hff he (Ne.symm hef) hfF hfA (Ne.symm hfne) hB hW hg0 hgn
      (by grind) (by grind) hBA
    grind
  · rcases hoZ with h | h
    · linarith
    · have := no_cross_off hM hFs hF.1 hff he (Ne.symm hef) hfA hfF hfne hW hB hg0 hgn
        (by linarith) (by linarith) h
      grind
