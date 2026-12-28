module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepBracket
public import Chazelle.Core.SweepChainT2

/-!
# The sweep (WP-D), part 9b: chain brackets without `TopStrict` (F2)

The bracket lemma of `SweepBracket` for a region without a label, with the walk of
`SweepChainT` (the enlarged family `S₂x`, the split step).  The tracked region of `S₂` may switch
to the other side of the slit of `C₂` at the split vertex, so the last chord of the chain lies in
a chord of `S₂` whose side is the region `V` of the start or (with `V`) a gap label
(`ChainKind`), or is a shared chord or a top chord.

* `kind_of_S₂x`: a chord of `F₂⁺` inside a chord of `S₂x` is inside a chord of `S₂`, or is that
  chord, a shared or top chord.
* `chain_gen2`, `bracket_core2`, `bracket2`: as `chain_gen`, `bracket_core`, `bracket`.
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (sideInArc sideLeft sideKey_inj)
open Chazelle.Jordan (offset)
open Chazelle.Geometry (lerp)
open WalkEmbed

namespace Sweep

section ChainWalk2

variable {Q : Polygon} {S₂ : Set (Set Point)} {f f' e G h c V₀ V fb ff Vb Vf : Set Point}
  {pn pf pw pb ph pz p₀ pa pbb pff d : ℕ} {tn tw tb lo ρ th tz t₀ θ tbb tff t : ℝ}

variable (J : Merge.Junction)

section
variable (hP : J.P.Simple) (hS₂ : J.right.model.ChordFamily Q S₂)
include hP hS₂

/-- The facts at a tie step: a chord with an attachment in the `C₁` part is not the chord `f`
arriving at the tie, is not attached at the tie unless it is `f'`, and the two attachments of
`f` have distinct offsets. -/
theorem tie_step_facts2
    (hf : f ∈ J.F₂plus S₂)
    (hf' : f' ∈ J.F₂plus S₂) (hne : f' ≠ f) (hfA : J.whole.model.W.SideAttach f pn tn)
    (hfF : J.whole.model.W.SideAttach f pf 0)
    (hNF : J.whole.model.W.sidePt pn tn ≠ J.whole.model.W.sidePt pf 0)
    (hA' : J.whole.model.W.SideAttach f' pf 0)
    (hnL : off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (pn + tn) <
      ((J.rL1 + J.rL2 : ℕ)))
    (hfL : off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (pf + 0) <
      ((J.rL1 + J.rL2 : ℕ)))
 (he : e ∈ J.F₂plus S₂) (hne' : e ≠ f')
    (hW : J.whole.model.W.SideAttach e pw tw)
    (hB : J.whole.model.W.SideAttach e pb tb)
    (hoW : ((J.rL1 + J.rL2 : ℕ)) <
      off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (pw + tw)) :
    e ≠ f ∧
      off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (pb + tb) ≠
        off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (pf + 0) ∧
      off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (pn + tn) ≠
        off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (pf + 0) := by
  have_hC
  have_hgn
  obtain ⟨n0, n1⟩ := Corr.key_mem hfA.1 hfA.2.1 hfA.2.2.1
  obtain ⟨f0, f1⟩ := Corr.key_mem hfF.1 hfF.2.1 hfF.2.2.1
  obtain ⟨b0, b1⟩ := Corr.key_mem hB.1 hB.2.1 hB.2.2.1
  have hef : e ≠ f := by
    rintro rfl
    rcases key_of_two hC.hM (hC.hF he) hfA hfF hNF hW with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
  refine ⟨hef, fun heq => ?_, fun heq => ?_⟩
  · obtain ⟨rfl, rfl⟩ := sideKey_inj hB.2.1 hB.2.2.1 hfF.2.1 hfF.2.2.1 (auto off_inj (Nat.cast_nonneg _))
    rcases auto tie_third hC.hM hC.hF hf hf' he (Ne.symm hne) with h | h
    all_goals grind
  · exact WalkAx.key_ne_of_pt_ne hfA hfF hNF (auto off_inj (Nat.cast_nonneg _))

/-- The forward invariant propagates across ties. -/
theorem propag_I2
    (hF : J.whole.model.ChordFamily Q (J.F₂plus S₂))
    (hlo : ((J.rL1 + J.rL2 : ℕ)) ≤ lo) : Propag J S₂ (PhiI J S₂ lo) := by
  intro f f' pn tn pf pb tb hf hf' hne hfA hfF hNF hA' hB hBne hn0 hnL hf0 hfL hΦ e he hne'
    pw tw pb' tb' hW hB' hWB hoW hoB
  have_hC
  have_hg0
  obtain ⟨hef, hBF, hNFo⟩ := tie_step_facts2 J hP hS₂ hf hf' hne hfA hfF hNF hA' hnL hfL he
    hne' hW hB' (lt_of_le_of_lt hlo hoW)
  have h1 := auto hΦ e he hef pw tw pb' tb'
  rcases lt_or_gt_of_ne hNFo with h | h
  · linarith
  · by_contra hc
    push Not at hc
    have := auto no_cross_off hC.hM hC.hF hF.1 hf he (Ne.symm hef) hfF hfA (Ne.symm hNF) hB' hW hg0
      (by exact_mod_cast hC.hg)
    grind

/-- The backward invariant propagates across ties. -/
theorem propag_K2
    (hF : J.whole.model.ChordFamily Q (J.F₂plus S₂)) (oA : ℝ) :
    Propag J S₂ (PhiK J S₂ oA) := by
  intro f f' pn tn pf pb tb hf hf' hne hfA hfF hNF hA' hB hBne hn0 hnL hf0 hfL hΦ e he hne'
    pw tw pb' tb' hW hB' hWB hoW hoB hle
  have_hC
  have_hg0
  obtain ⟨hef, hBF, hNFo⟩ := tie_step_facts2 J hP hS₂ hf hf' hne hfA hfF hNF hA' hnL hfL he
    hne' hW hB' hoW
  rcases lt_or_gt_of_ne hNFo with h | h
  · by_cases hb : off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (pb' + tb') ≤
        off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (pn + tn)
    · exact auto hΦ e he hef pw tw pb' tb'
    · push Not at hb
      exfalso
      have := no_cross_off hC.hM hC.hF hF.1 hf he (Ne.symm hef) hfA hfF hNF hB' hW hg0 (by exact_mod_cast hC.hg) h
        hb (lt_of_le_of_ne hle hBF)
      grind
  · exact hΦ e he hef pw tw pb' tb' hW hB' hWB hoW hoB (by linarith)

/-! ## The ends of a chain -/

/-- **The backward end** of a chain (orientation `-1`) lies in the `C₁` part before every
non-cut position facing `G` there. -/
theorem back_end2
    (hρ : ρ = 1 ∨ ρ = -1) (hG : G ∈ J.whole.model.regions (J.F₂plus S₂))
 (hh : h ∈ J.F₂plus S₂)
    (hPa : J.whole.model.W.SideAttach h ph th)
    (hZa : J.whole.model.W.SideAttach h pz tz)
    (hne : J.whole.model.W.sidePt ph th ≠ J.whole.model.W.sidePt pz tz)
    (hS : J.whole.model.SideOf ρ h G)
    (hori : 0 < -1 * ρ * ((J.whole.model.W.sidePt ph th).1 -
      (J.whole.model.W.sidePt pz tz).1))
    (hPL : off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (ph + th) <
      ((J.rL1 + J.rL2 : ℕ)))
    (hZout : ¬ (0 < off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (pz + tz) ∧
      off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (pz + tz) <
        ((J.rL1 + J.rL2 : ℕ))))
 (hp₀ : p₀ < J.whole.model.W.n) (ht₀ : t₀ ∈ Ioo 0 1)
    (hnc₀ : ¬ J.whole.model.IsCut (J.F₂plus S₂) (p₀ + t₀))
    (hfG₀ : J.whole.model.Faces p₀ t₀ G)
    (ho₀ : ((J.rL1 + J.rL2 : ℕ)) <
      off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (p₀ + t₀)) :
    ((J.rL1 + J.rL2 : ℕ)) ≤
        off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (pz + tz) ∧
      off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (pz + tz) <
        off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (p₀ + t₀) := by
  have_hC
  have_hgn
  have_hsa_2
  obtain_kx0
  · omega
  · exact_absurd_2

/-- **The forward end** of a chain (orientation `1`) is the shared vertex copy at offset `0`, or
lies in the `C₁` part after every non-cut position facing `G` there. -/
theorem fwd_end2
    (hρ : ρ = 1 ∨ ρ = -1) (hG : G ∈ J.whole.model.regions (J.F₂plus S₂))
 (hh : h ∈ J.F₂plus S₂)
    (hPa : J.whole.model.W.SideAttach h ph th)
    (hZa : J.whole.model.W.SideAttach h pz tz)
    (hne : J.whole.model.W.sidePt ph th ≠ J.whole.model.W.sidePt pz tz)
    (hS : J.whole.model.SideOf ρ h G)
    (hori : 0 < 1 * ρ * ((J.whole.model.W.sidePt ph th).1 -
      (J.whole.model.W.sidePt pz tz).1))
    (hPL : off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (ph + th) <
      ((J.rL1 + J.rL2 : ℕ)))
    (hZout : ¬ (0 < off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (pz + tz) ∧
      off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (pz + tz) <
        ((J.rL1 + J.rL2 : ℕ))))
 (hp₀ : p₀ < J.whole.model.W.n) (ht₀ : t₀ ∈ Ioo 0 1)
    (hnc₀ : ¬ J.whole.model.IsCut (J.F₂plus S₂) (p₀ + t₀))
    (hfG₀ : J.whole.model.Faces p₀ t₀ G)
    (_ho₀ : ((J.rL1 + J.rL2 : ℕ)) <
      off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (p₀ + t₀)) :
    off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (pz + tz) = 0 ∨
      (((J.rL1 + J.rL2 : ℕ)) ≤
          off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (pz + tz) ∧
        off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (p₀ + t₀) <
          off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (pz + tz)) := by
  have_hC
  have_hgn
  have_hsa
  grind [sideInArc, Model.IsCut, off]

end


/-- **The kind of the last chord of a chain**: inside a chord of `S₂` whose side `ρ` is the region
`V` of the start, or (with `V`) a gap label; or a shared chord; or a top chord. -/
def ChainKind (S₂ : Set (Set Point)) (ρ : ℝ) (V h : Set Point) : Prop :=
  (∃ c ∈ S₂, h ⊆ c ∧ ∃ V' ∈ J.right.model.regions S₂,
      (V' = V ∨ (J.GapLab S₂ V ∧ J.GapLab S₂ V')) ∧ J.right.model.SideOf ρ c V') ∨
    J.shared ∈ h ∨ J.right.top ∈ h

section
variable (hP : J.P.Simple)
include hP

/-- **A chord of `F₂⁺` inside a chord of `S₂x`** is inside a chord of `S₂` (that chord), or is
the chord itself, a shared or a top chord. -/
theorem kind_of_S₂x
    (hS₂ : S₂ ⊆ J.right.augChords) (hS₂f : S₂.Finite)
    (hf : f ∈ J.F₂plus S₂) (hc : c ∈ S₂x J S₂) (hfc : f ⊆ c) :
    c ∈ S₂ ∨ J.shared ∈ f ∨ J.right.top ∈ f := by
  rcases hc with hc | ⟨hcF, hcA⟩
  · grind
  have hfe := (auto corr_right0 J).nest f hf c hcF hfc
  subst hfe
  rcases F₂plus_kind J hS₂ hf with ⟨c₀, hc₀, hfc₀⟩ | h
  · left
    have := s2_eq_of_sub J subset_rfl hcA (hS₂ hc₀)
      (F₂plus_subset J hS₂ hf) subset_rfl hfc₀
    grind
  grind

/-- The kind of the last chord from the tracked data. -/
theorem chainKind_of
    (hS₂ : S₂ ⊆ J.right.augChords) (hS₂f : S₂.Finite)
    (hh : h ∈ J.F₂plus S₂) (hV : V ∈ J.right.model.regions S₂)
    (hrel : V = V₀ ∨ (J.GapLab S₂ V₀ ∧ J.GapLab S₂ V))
    (htr : (∃ c ∈ S₂x J S₂, h ⊆ c ∧ J.right.model.SideOf ρ c V) ∨
      (J.shared ∈ h ∨ J.right.top ∈ h)) :
    ChainKind J S₂ ρ V₀ h := by
  rcases htr with ⟨c⟩ | hk
  all_goals grind [kind_of_S₂x, ChainKind]

/-- **The end of a chain** (without `TopStrict`): as `ChainEnd`, with the kind of the last chord
(`ChainKind`). -/
def ChainEnd2 (S₂ : Set (Set Point)) (ρ θ : ℝ) (G V : Set Point)
    (Φ : Set Point → ℝ → Prop) : Prop :=
  ∃ h ∈ J.F₂plus S₂, ∃ ph th pz tz,
    J.whole.model.W.SideAttach h ph th ∧ J.whole.model.W.SideAttach h pz tz ∧
    J.whole.model.W.sidePt ph th ≠ J.whole.model.W.sidePt pz tz ∧
    J.whole.model.SideOf ρ h G ∧
    0 < θ * ρ * ((J.whole.model.W.sidePt ph th).1 -
      (J.whole.model.W.sidePt pz tz).1) ∧
    ChainKind J S₂ ρ V h ∧
    0 < off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (ph + th) ∧
    off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (ph + th) <
      ((J.rL1 + J.rL2 : ℕ)) ∧
    ¬ (0 < off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (pz + tz) ∧
      off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (pz + tz) <
        ((J.rL1 + J.rL2 : ℕ))) ∧
    Φ h (off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (ph + th))

/-- **Walking along a chain of an unlabelled region** without `TopStrict`: as `chain_gen`; the
tracked region `V` of `S₂` is `V₀` or (with `V₀`) a gap label. -/
theorem chain_gen2
    (hS₂ : J.right.model.ChordFamily Q S₂)
    (hF : J.whole.model.ChordFamily Q (J.F₂plus S₂)) (hρ : ρ = 1 ∨ ρ = -1)
    (hθ : θ = 1 ∨ θ = -1)
    (hG : G ∈ J.whole.model.regions (J.F₂plus S₂)) (hU : ∀ V', ¬ J.RLabel S₂ G V')
    (Φ : Set Point → ℝ → Prop) (hΦ : Propag J S₂ Φ) :
    ∀ N f pn tn pf tf V,
      V ∈ J.right.model.regions S₂ → (V = V₀ ∨ (J.GapLab S₂ V₀ ∧ J.GapLab S₂ V)) →
      (beyond (J.F₂plus S₂) (θ * ρ) (J.whole.model.W.sidePt pf tf)).ncard ≤ N →
      f ∈ J.F₂plus S₂ → J.whole.model.W.SideAttach f pn tn →
      J.whole.model.W.SideAttach f pf tf →
      J.whole.model.W.sidePt pn tn ≠ J.whole.model.W.sidePt pf tf →
      J.whole.model.SideOf ρ f G →
      0 < θ * ρ * ((J.whole.model.W.sidePt pn tn).1 -
        (J.whole.model.W.sidePt pf tf).1) →
      ((∃ c ∈ S₂x J S₂, f ⊆ c ∧ J.right.model.SideOf ρ c V) ∨
        ((J.shared ∈ f ∨ J.right.top ∈ f) ∧
          ¬ (0 < off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (pf + tf) ∧
            off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (pf + tf) <
              ((J.rL1 + J.rL2 : ℕ))))) →
      0 < off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (pn + tn) →
      off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (pn + tn) <
        ((J.rL1 + J.rL2 : ℕ)) →
      Φ f (off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (pn + tn)) →
      ChainEnd2 J S₂ ρ θ G V₀ Φ := by
  have_hC
  have_hM_2
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro f pn tn pf tf V hV hrel hN hf hfA hfF hNF hS hori htrack hn0 hnL hΦf
  set_W_2
  set L := J.rL1 + J.rL2 with hLdef
  by_cases_hin
  · refine ⟨f, hf, pn, tn, pf, tf, hfA, hfF, hNF, hS, hori, ?_, hn0, hnL, hin, hΦf⟩
    exact auto chainKind_of J hP hS₂.2.1 hS₂.1
  -- the far end is in the right stretch
  obtain ⟨c, hc, hfc, hVs⟩ := auto htrack.resolve_right
  obtain_hpf
  rw [hoF] at hin1
  clear_value d'
  subst hpf
  -- the step to a partner at the far end
  have hstep : ∀ (f' V' : Set Point), tf = 0 → f' ∈ J.F₂plus S₂ → f' ≠ f →
      W.SideAttach f' ((g + d') % W.n) 0 → J.whole.model.SideOf ρ f' G →
      V' ∈ J.right.model.regions S₂ → (V' = V₀ ∨ (J.GapLab S₂ V₀ ∧ J.GapLab S₂ V')) →
      ((∃ c' ∈ S₂x J S₂, f' ⊆ c' ∧ J.right.model.SideOf ρ c' V') ∨
        ((J.shared ∈ f' ∨ J.right.top ∈ f') ∧ OffOut J f' ((g + d') % W.n) 0)) →
      ChainEnd2 J S₂ ρ θ G V₀ Φ := by
    intro f' V' htf0 hf' hne hA' hS' hV' hrel' hpart
    subst_htf0
    set Pn := W.sidePt pn tn with hPndef
    set_Bp
    have hθρ : θ * ρ * θ * ρ = 1 := by
      grind
    have hori' : 0 < θ * ρ * (Pf.1 - Bp.1) := by
      nlinarith [mul_pos hori hori]
    have hΦ' := hΦ f f' pn tn ((g + d') % W.n) pb tb hf hf' hne hfA hfF hNF hA' hB hBne hn0
      hnL hin.1 hin.2 hΦf
    rcases hpart with ⟨c', hc', hfc', hVs'⟩ | ⟨hk, hoff⟩
    · -- recursion along the partner
      exact ih _ (lt_of_lt_of_le (by
          refine_ncard_lt_ncard
          · grind
          · obtain_z_5
            obtain_s_4
            simp only [Geometry.lerp_fst] at hz'
            nlinarith) hN) f' ((g + d') % W.n) 0 pb tb V' hV' hrel' le_rfl hf'
        hA' hB (Ne.symm hBne) hS' hori' (Or.inl ⟨c', hc', hfc', hVs'⟩) hin.1 hin.2 hΦ'
    · -- the partner leaves the stretch
      exact ⟨f', hf', (g + d') % W.n, 0, pb, tb, hA', hB, Ne.symm hBne, hS', hori',
        Or.inr hk, hin.1, hin.2, hoff pb tb hB hBne, hΦ'⟩
  by_cases hsplit : tf = 0 ∧ d' = J.rL1
  · obtain ⟨htf0, hdL⟩ := hsplit
    subst htf0
    subst hdL
    rcases split_step J hP hS₂ hF (by
        by_contra h0
        have := auto hC.hδ
        omega) hf hc hfc hfF hρ hG hV hS hVs with
      hRL | ⟨-, Vg, -, hRLg⟩ | ⟨hgV, f', hf', hne, hA', hS', hpart⟩
    all_goals grind
  · rcases local_step2 J hP hS₂ hF hd' hfF.2.1 hfF.2.2.1 (by
        intro htf
        refine ⟨fun h => ?_, by grind⟩
        subst htf
        rw [h] at hin1
        grind) hf hc hfc hfF hρ hG hV hS hVs
      with hRL | ⟨htf0⟩
    all_goals grind

/-- **The conclusion of the bracket lemma** for a non-cut position with offset `o₀` in the `C₁`
part facing a region without a label: a chord `h` of `F₂⁺` (in a chord of `S₂` with `V` on the
side of the region, or ending at the shared vertex) is attached at a key `Z` after `o₀` (or at
offset `0`), and no chord of `F₂⁺` with an attachment inside the right stretch (not at offset
`0`) has an attachment between `o₀` and `Z`. -/
def BracketConcl2 (S₂ : Set (Set Point)) (ρ : ℝ) (V : Set Point) (o₀ : ℝ) : Prop :=
  ∃ h ∈ J.F₂plus S₂, ∃ pz tz, J.whole.model.W.SideAttach h pz tz ∧
    ChainKind J S₂ ρ V h ∧
    (off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (pz + tz) = 0 ∨
      (((J.rL1 + J.rL2 : ℕ)) ≤
          off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (pz + tz) ∧
        o₀ < off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (pz + tz))) ∧
    ∀ e ∈ J.F₂plus S₂, ∀ pw tw pb tb,
      J.whole.model.W.SideAttach e pw tw → J.whole.model.W.SideAttach e pb tb →
      J.whole.model.W.sidePt pw tw ≠ J.whole.model.W.sidePt pb tb →
      o₀ < off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (pw + tw) →
      (off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (pz + tz) = 0 ∨
        off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (pw + tw) <
          off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (pz + tz)) →
      off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (pb + tb) <
        ((J.rL1 + J.rL2 : ℕ)) →
      off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (pb + tb) ≠ 0 → False

/-- **The bracket lemma, from a tie.**  Let `fb`, `ff` be the two chords of `F₂⁺` of a tie at a
position `A` inside the right stretch, with the region `G` (without a label) on their side `ρ`,
`fb` oriented by `-1` and `ff` by `1`, each contained in a chord of `S₂` with `V` on its side `ρ`
(or ending at the shared vertex).  Then for every non-cut position of the `C₁` part facing `G`,
the conclusion `BracketConcl2` holds. -/
theorem bracket_core2
    (hS₂ : J.right.model.ChordFamily Q S₂)
    (hF : J.whole.model.ChordFamily Q (J.F₂plus S₂)) (hρ : ρ = 1 ∨ ρ = -1)
 (hG : G ∈ J.whole.model.regions (J.F₂plus S₂))
    (hU : ∀ V', ¬ J.RLabel S₂ G V')
 (hfb : fb ∈ J.F₂plus S₂) (hff : ff ∈ J.F₂plus S₂) (hbf : fb ≠ ff)
    (hA0 : 0 < off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (pa + 0))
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
 (hVb : Vb ∈ J.right.model.regions S₂)
    (hVf : Vf ∈ J.right.model.regions S₂)
    (hrel : Vf = V ∨ (J.GapLab S₂ V ∧ J.GapLab S₂ Vf))
    (hbT : (∃ c ∈ S₂x J S₂, fb ⊆ c ∧ J.right.model.SideOf ρ c Vb) ∨
      ((J.shared ∈ fb ∨ J.right.top ∈ fb) ∧
        ¬ (0 < off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (pbb + tbb) ∧
          off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (pbb + tbb) <
            ((J.rL1 + J.rL2 : ℕ)))))
    (hfT : (∃ c ∈ S₂x J S₂, ff ⊆ c ∧ J.right.model.SideOf ρ c Vf) ∨
      ((J.shared ∈ ff ∨ J.right.top ∈ ff) ∧
        ¬ (0 < off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (pff + tff) ∧
          off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (pff + tff) <
            ((J.rL1 + J.rL2 : ℕ)))))
 (hp₀ : p₀ < J.whole.model.W.n) (ht₀ : t₀ ∈ Ioo 0 1)
    (hnc₀ : ¬ J.whole.model.IsCut (J.F₂plus S₂) (p₀ + t₀))
    (hfG₀ : J.whole.model.Faces p₀ t₀ G)
    (ho₀ : ((J.rL1 + J.rL2 : ℕ)) <
      off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (p₀ + t₀)) :
    BracketConcl2 J S₂ ρ V
      (off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (p₀ + t₀)) := by
  have_hC
  have_hM_2
  have_hg0
  have_hgn
  set_o
  set L := ((J.rL1 + J.rL2 : ℕ) : ℝ) with hLdef
  set o₀ := o (p₀ + t₀) with ho₀def
  set oA := o (pa + 0) with hoAdef
  -- the backward run
  obtain ⟨hb, hhb, pP, tP, pZ, tZ, hPa, hZa, hPZ, hSb, horib, -, hP0, hPL, hZout, hΦb⟩ :=
    chain_gen2 J hP hS₂ hF hρ (Or.inr rfl) hG hU (PhiK J S₂ oA)
      (propag_K2 J hP hS₂ hF oA) _ fb pa 0 pbb tbb Vb hVb (Or.inl rfl) le_rfl hfb hbA hbB hbne
      hbS hbo hbT hA0 hAL fun _ _ _ _ _ _ _ _ _ _ _ _ hle => hle
  obtain ⟨hLZb, hZb0⟩ := back_end2 J hP hS₂ hρ hG hhb hPa hZa hPZ hSb horib hPL hZout hp₀ ht₀
    hnc₀ hfG₀ ho₀
  obtain ⟨kP0⟩ := Corr.key_mem hPa.1 hPa.2.1 hPa.2.2.1
  obtain ⟨kA0, kA1⟩ := Corr.key_mem hbA.1 hbA.2.1 hbA.2.2.1
  -- the far attachment of `fb` is before `o₀`
  have hfbfar : ∀ pw tw, J.whole.model.W.SideAttach fb pw tw →
      o₀ < o (pw + tw) → False := by
    intro pw tw hW hoW
    rcases key_of_two hM (hFs hfb) hbA hbB hbne hW with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · linarith
    · have := auto back_end2 J hP hS₂ hρ hG hfb hbA hbB hbne hbS hbo hAL _ hp₀ ht₀ hnc₀ hfG₀ ho₀
      grind
  -- the base of the forward run
  obtain ⟨hf, hhf, qP, sP, qZ, sZ, hQa, hZa', hQZ, hSf, horif, hTf, hQ0, hQL, hZout', hΦf⟩ :=
    chain_gen2 J hP hS₂ hF hρ (Or.inl rfl) hG hU (PhiI J S₂ o₀)
      (propag_I2 J hP hS₂ hF ho₀.le) _ ff pa 0 pff tff Vf hVf hrel le_rfl hff hfA hfF hfne hfS
      hfo hfT hA0 hAL (by
      intro e he hne pw tw pb tb hW hB hWB hoW hoB
      have hehb : e ≠ hb := by
        rintro rfl
        rcases key_of_two hM (hFs he) hPa hZa hPZ hW with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
      obtain ⟨kB0, kB1⟩ := Corr.key_mem hB.1 hB.2.1 hB.2.2.1
      rcases (hΦb e he hehb pw tw pb tb hW hB hWB (by linarith) hoB (by
            by_contra hc
            push Not at hc
            have := no_cross_off hM hFs hF.1 hhb he (Ne.symm hehb) hPa hZa hPZ hB hW hg0 hgn
              (by linarith) hc (by linarith)
            grind)).lt_or_eq with h | h
      · omega
      · exfalso
        obtain ⟨rfl, rfl⟩ := sideKey_inj hB.2.1 hB.2.2.1 hbA.2.1 hbA.2.2.1 (off_inj hg0 hgn kB0 kB1 kA0 kA1 h)
        rcases tie_third hM hFs hff hfb he (Ne.symm hbf) hfA hbA hB with h' | h'
        all_goals grind)
  have hfe := fwd_end2 J hP hS₂ hρ hG hhf hQa hZa' hQZ hSf horif hQL hZout' hp₀ ht₀ hnc₀ hfG₀
    ho₀
  refine ⟨hf, hhf, qZ, sZ, hZa', hTf, hfe, ?_⟩
  intro e he pw tw pb tb hW hB hWB hoW hoZ hoB hB0
  obtain ⟨kB0, kB1⟩ := Corr.key_mem hB.1 hB.2.1 hB.2.2.1
  have hehf : e ≠ hf := by
    rintro rfl
    rcases key_of_two hM (hFs he) hQa hZa' hQZ hW with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals grind
  have h1 := hΦf e he hehf pw tw pb tb hW hB hWB hoW hoB
  rcases hfe with hz | ⟨hLz, hz⟩
  · have hB0' : 0 < o (pb + tb) := lt_of_le_of_ne (off_nonneg kB0 hgn) (Ne.symm hB0)
    have := no_cross_off hM hFs hF.1 hhf he (Ne.symm hehf) hZa' hQa (Ne.symm hQZ) hB hW hg0 hgn
      (by grind) (by grind) h1
    grind
  · rcases hoZ with h | h
    · linarith
    · have := no_cross_off hM hFs hF.1 hhf he (Ne.symm hehf) hQa hZa' hQZ hW hB hg0 hgn
        (by linarith) (by linarith) h
      grind

/-- **The bracket lemma.**  Let `G` be a region of `F₂⁺` without a label, on the side `ρ` of a
chord `e ⊆ c ∈ S₂` of `F₂⁺` attached at a position of the right stretch (not the base or the
split vertex), with `V` on the side `ρ` of `c`.  Then for every non-cut position of the `C₁` part
facing `G`, the next chord of `F₂⁺` with an attachment in the right stretch is a chord in a
chord of `S₂` with `V` on the side of `G` (or ends at the shared vertex) — `BracketConcl2`. -/
theorem bracket2
    (hS₂ : J.right.model.ChordFamily Q S₂)
    (hF : J.whole.model.ChordFamily Q (J.F₂plus S₂)) (hρ : ρ = 1 ∨ ρ = -1)
 (hG : G ∈ J.whole.model.regions (J.F₂plus S₂))
    (hV : V ∈ J.right.model.regions S₂) (hU : ∀ V', ¬ J.RLabel S₂ G V')
 (he : e ∈ J.F₂plus S₂) (hc : c ∈ S₂) (hec : e ⊆ c)
    (hd : d < J.rL1 + J.rL2) (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hsec : t = 0 → d ≠ 0 ∧ d ≠ J.rL1)
    (heA : J.whole.model.W.SideAttach e
      ((6 + J.whole.tpos J.m₁ + d) % J.whole.model.W.n) t)
    (hGs : J.whole.model.SideOf ρ e G) (hVs : J.right.model.SideOf ρ c V)
 (hp₀ : p₀ < J.whole.model.W.n) (ht₀ : t₀ ∈ Ioo 0 1)
    (hnc₀ : ¬ J.whole.model.IsCut (J.F₂plus S₂) (p₀ + t₀))
    (hfG₀ : J.whole.model.Faces p₀ t₀ G)
    (ho₀ : ((J.rL1 + J.rL2 : ℕ)) <
      off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (p₀ + t₀)) :
    BracketConcl2 J S₂ ρ V
      (off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (p₀ + t₀)) := by
  have_hC
  have_hM_2
  have hcx := subset_S₂x J S₂ hc
  rcases auto local_step2 J with
    hRL | ⟨rfl, f', hf', hne, hA', hS', hpart⟩
  · grind
  set_W_2
  set A := (g + d) % W.n with hAdef
  obtain_pb
  have h1 : (W.sidePt pb tb).1 ≠ (W.sidePt A 0).1 :=
    by grind
  have hopp := auto tie_opposite hM hFs he hf' hne heA hA' hB.2.2.2.1 hB'.2.2.2.1
  obtain_θ
  have hori' : 0 < -θ * ρ * ((W.sidePt A 0).1 - (W.sidePt pb' tb').1) := by
    rw [show -θ * ρ * ((W.sidePt A 0).1 - (W.sidePt pb' tb').1) =
        θ * ρ * ((W.sidePt pb' tb').1 - (W.sidePt A 0).1) by ring]
    exact pos_of_mul_pos_right (by
        rw [show (θ * ρ * ((W.sidePt A 0).1 - (W.sidePt pb tb).1)) *
          (θ * ρ * ((W.sidePt pb' tb').1 - (W.sidePt A 0).1)) =
          (θ * ρ * (θ * ρ)) * (-(((W.sidePt pb tb).1 - (W.sidePt A 0).1) *
            ((W.sidePt pb' tb').1 - (W.sidePt A 0).1))) by ring, show θ * ρ * (θ * ρ) = 1 by
            grind, one_mul]
        linarith) hori.le
  have hoA := auto hC.off_M
  have hA0 : 0 < off W.n g (A + 0) := by
    rw [hoA]
    have : (1 : ℝ) ≤ d := by exact_mod_cast auto Nat.one_le_iff_ne_zero.2
    linarith
  have hAL : off W.n g (A + 0) < ((J.rL1 + J.rL2 : ℕ)) := by
    rw [hoA]
    have_d
    linarith
  have hTf' : (∃ c ∈ S₂x J S₂, f' ⊆ c ∧ J.right.model.SideOf ρ c V) ∨
      ((J.shared ∈ f' ∨ J.right.top ∈ f') ∧
        ¬ (0 < off W.n g (pb' + tb') ∧ off W.n g (pb' + tb') <
          ((J.rL1 + J.rL2 : ℕ)))) := by
    grind [OffOut]
  rcases hθ with rfl | rfl
  · exact auto bracket_core2 J hP hS₂ hF hρ hG hU hf' he hne hA0 hAL hA' heA hB' hB
      (Ne.symm hBne') (Ne.symm hBne) hS' hGs (by linarith) hori hV hV (Or.inl rfl)
  · exact auto bracket_core2 J hP hS₂ hF hρ hG hU he hf' (Ne.symm hne) hA0 hAL heA hA' hB hB'
      (Ne.symm hBne) (Ne.symm hBne') hGs hS' hori (by linarith) hV hV (Or.inl rfl)
