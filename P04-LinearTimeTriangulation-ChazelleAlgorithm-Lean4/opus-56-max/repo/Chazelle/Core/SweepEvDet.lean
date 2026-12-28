module

public import Chazelle.Auto
public import Chazelle.Core.SweepEvAnchor2

/-!
# The sweep (WP-D), stage 3: completeness of the detection from the invariant

* `stop_of_brk`: a chord with no attachment in the open right stretch is a stop chord;
* `det_of_evInv` (**completeness**): from `EvInv` at a key `K`, the next cut key `K*` carries a stop
  chord, or a chord seen from an endpoint `a` (on `C₂`, neither the shared vertex nor the top of
  `C₂`) of a chord `c ∈ S₂` touching a region of the label set or a gap region — the RAM's
  detection origins;
* `partner_of_parent`: a second chord at a key of the `C₁` part (beyond the start) is a piece of the
  chord of `S₂` containing the first (the RAM finds it from the other end).
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (sideInArc)
namespace Sweep

section Det

variable {S₂ Λ : Set (Set Point)} {e e' c : Set Point} {oK tK t : ℝ} {pK p : ℕ}

variable {J : Merge.Junction}

section
variable (hP : J.P.Simple)
include hP

/-- **A chord without attachment in the open right stretch is a stop chord.** -/
theorem stop_of_out
    (hS₂ : S₂ ⊆ J.right.augChords) (hS₂f : S₂.Finite)
    (he : e ∈ J.F₂plus S₂)
    (hout : ∀ q s, J.whole.model.W.SideAttach e q s →
      ¬ (0 < J.oW (q + s) ∧ J.oW (q + s) < Lst J)) : StopChord2 J S₂ e := by
  by_contra h
  obtain ⟨pB, tB, hB, h1, h2, -⟩ := stretch_end J hP hS₂ hS₂f he fun h' => h (Or.inl h')
  exact hout pB tB hB ⟨h1, h2⟩

/-- **Completeness of the detection from the invariant.** -/
theorem det_of_evInv {Q : Polygon}
    (hS₂ : J.right.model.ChordFamily Q S₂)
    (hF : J.whole.model.ChordFamily Q (J.F₂plus S₂))
    (hLK : (Lst J) ≤ oK) (hInv : EvInv J S₂ oK Λ)
    (hpK : pK < J.whole.model.W.n) (htK0 : 0 ≤ tK) (htK1 : tK < 1)
    (hoK : oK < J.oW (pK + tK))
    (hgap : ∀ e ∈ J.F₂plus S₂, ∀ q s, J.whole.model.W.SideAttach e q s →
      ¬ (oK < J.oW (q + s) ∧ J.oW (q + s) < J.oW (pK + tK)))
 (he : e ∈ J.F₂plus S₂) (heK : J.whole.model.W.SideAttach e pK tK) :
    (∃ s ∈ J.F₂plus S₂, J.whole.model.W.SideAttach s pK tK ∧ StopChord2 J S₂ s) ∨
    ∃ h ∈ J.F₂plus S₂, J.whole.model.W.SideAttach h pK tK ∧
      ∃ a σ c V, c ∈ S₂ ∧ V ∈ J.right.model.regions S₂ ∧
        (V ∈ Λ ∨ J.GapLab S₂ V) ∧ Chazelle.Chain.TouchesIn J.right.model.D c V ∧
        ((σ = 1 ∧ a = Merge.lend c) ∨ (σ = -1 ∧ a = Merge.rend c)) ∧ a ∈ J.right.set ∧
        a ≠ J.shared ∧ a ≠ J.right.top ∧ J.whole.FreeAt a σ ∧ h = J.whole.shoot a σ := by
  have hS₂a := hS₂.2.1
  have hS₂f := hS₂.1
  have hC := auto corr_right0 J
  obtain ⟨Rb, hRb, -, w, u, hw, hu, hncw, hfw, h1, h2, hgw⟩ := before_region_exists' hP hS₂a hS₂f
    hpK htK0 htK1 (by linarith) (show 0 < J.oW (pK + tK) - oK by linarith)
  have hpos := auto hInv w u hw hu hncw (by linarith)
  rcases hpos with hE | hval
  · -- enclosed: every chord at `K*` is a stop chord
    left
    obtain ⟨e', he', qa, qb, sa, sb, hA, hB, hAB, hLa, hay, hby⟩ := hE
    have hqa : J.oW (qa + sa) ≤ oK := by
      grind
    rcases hby with hby | hby
    · -- a bracket
      have hqb : J.oW (pK + tK) ≤ J.oW (qb + sb) := by
        grind
      rcases hqb.lt_or_eq with hqb | hqb
      · -- `K*` strictly inside: `e` is a bracket
        refine ⟨e, he, heK, stop_of_out hP hS₂a hS₂f he fun q s hQ h => ?_⟩
        by_cases hee : e' = e
        · subst hee
          rcases key_of_two hC.hM (hC.hF he') hA hB hAB hQ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            grind
        · have := closed_nested hP hS₂a hS₂f he' he hee hA hB (by linarith) heK (by linarith) hqb hQ
          grind
      · -- `K*` is the closer: the bracket chord itself is a stop
        obtain ⟨rfl, rfl⟩ := pos_eq_of_oW hP hS₂a hS₂f hB.1 hpK hB.2.1 hB.2.2.1 htK0 htK1 hqb.symm
        refine ⟨e', he', hB, stop_of_out hP hS₂a hS₂f he' fun q s hQ h => ?_⟩
        rcases key_of_two hC.hM (hC.hF he') hA hB hAB hQ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          grind
    · -- a pocket: the chords after it are stops
      refine ⟨e, he, heK, stop_of_out hP hS₂a hS₂f he fun q s hQ h => ?_⟩
      have := closed_nested hP hS₂a hS₂f he' he (by
          rintro rfl
          rcases key_of_two hC.hM (hC.hF he') hA hB hAB heK with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith) hB hA (by linarith) hQ (by grind)
        (by grind) heK
      grind
  · -- a valid label: the next event of `next_event_origin`
    obtain ⟨L, hL, hLr, hv⟩ := hval Rb hRb hfw
    by_cases hstop : ∃ s ∈ J.F₂plus S₂, J.whole.model.W.SideAttach s pK tK ∧ StopChord J S₂ s
    · obtain ⟨s, hs, hsK, hss⟩ := hstop
      exact Or.inl ⟨s, hs, hsK, Or.inl hss⟩
    push Not at hstop
    obtain ⟨h, hh, hhK, a, σ, hσ, hfree, rfl, hcase⟩ := auto next_event_origin J hP hS₂ hF hRb hLr hv hw hu
      hncw hfw (show (Lst J) < J.oW (w + u) by linarith) hpK htK0 htK1 h2
      fun x hx hx0 hxn ⟨h3, h4⟩ => hgw x hx hx0 hxn ⟨h3, h4⟩
    rcases hcase with ⟨c, hc, ⟨V, hLV, hT⟩, hac⟩ | hat
    · by_cases hatop : a = J.right.top
      · subst hatop
        exact Or.inl ⟨_, hh, hhK, auto Or.inr⟩
      right
      have hV : V ∈ J.right.model.regions S₂ ∧ (V ∈ Λ ∨ J.GapLab S₂ V) := by
        rcases hLV with rfl | hg
        all_goals grind [Merge.Junction.GapLab]
      grind
    · subst hat
      exact Or.inl ⟨_, hh, hhK, auto Or.inr⟩

/-- **The partner at a tie** (beyond the start): a second chord `e'` at the key of a chord `e`
inside `c ∈ S₂` is the chord seen from an end of `c`. -/
theorem partner_of_parent
    (hS₂ : S₂ ⊆ J.right.augChords) (hS₂f : S₂.Finite) (hNTV : NoTieV J S₂)
 (he : e ∈ J.F₂plus S₂) (he' : e' ∈ J.F₂plus S₂) (hne : e ≠ e')
    (hc : c ∈ S₂) (hec : e ⊆ c) (hA : J.whole.model.W.SideAttach e p t)
    (hA' : J.whole.model.W.SideAttach e' p t) (hL : (Lst J) < J.oW (p + t)) :
    (J.whole.FreeAt (Merge.lend c) 1 ∧ e' = J.whole.shoot (Merge.lend c) 1) ∨
      (J.whole.FreeAt (Merge.rend c) (-1) ∧ e' = J.whole.shoot (Merge.rend c) (-1)) := by
  have hC := auto corr_right0 J
  have hD : J.whole.model.W.sidePt p t ∈ J.right.dom := by
    rcases auto tie_dom hP hS₂ hS₂f he he' hne hA hA' with h | h
    · omega
    · exact (auto hNTV e he e' he' hne p t).elim
  obtain ⟨c', hc', hec', he'c'⟩ := auto tie_parent J hP hS₂ he he' (Ne.symm hne)
  -- two distinct points of `e`
  obtain ⟨pb, tb, hB, hBne⟩ := hC.hM.other_attach (hC.hF he) hA
  have hcc := parent_unique hS₂ hc' hc hBne (hec' hB.2.2.2.1) (hec' hA.2.2.2.1)
    (hec hB.2.2.2.1) (hec hA.2.2.2.1)
  subst hcc
  exact auto piece_of_parent J
