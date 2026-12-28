module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepEvDet
public import Chazelle.Core.SweepEvNoTie

/-!
# The sweep (WP-D), stage 3: the step of the event loop

* `f2_cases`: a chord of `F₂⁺` is seen from an end of a chord of `S₂` along it, or is a shared
  chord, or a top chord;
* `nonstop_cases`: a chord of `F₂⁺` that is not a stop chord is seen from an end `a` of a chord
  `c ∈ S₂` lying on `C₂`, other than the shared vertex and the top of `C₂` (an endpoint query);
* `nonstop_found` (**all non-stop chords at the next key are found**): from the invariant at
  `oK ≥ Lst`, every non-stop chord at the next cut key `K` is seen from an end of a chord of `S₂`
  touching a region of the label set or a gap region, or of the chord of `S₂` containing a stop
  chord at `K`;
* `evInv_step` (**the label rule**): at the next key, a pocket chord resets nothing (every later
  position is enclosed), anchored chords give the new label set (their side labels), and bracket
  chords alone keep the label set.
-/

namespace Chazelle.Core

@[expose] public section

open Set
namespace Sweep

section Step

variable {S₂ Λ Λ' : Set (Set Point)} {e c : Set Point} {σ oK tK oL : ℝ} {Q : Polygon} {pK : ℕ}

variable {J : Merge.Junction}

/-- **The three kinds of chords of `F₂⁺`.** -/
theorem f2_cases
    (he : e ∈ J.F₂plus S₂) :
    (∃ c ∈ S₂, ∃ a σ, ((σ = 1 ∧ a = Merge.lend c) ∨ (σ = -1 ∧ a = Merge.rend c)) ∧
      J.whole.FreeAt a σ ∧ e = J.whole.shoot a σ) ∨
    (∃ σ, (σ = 1 ∨ σ = -1) ∧ J.whole.FreeAt J.shared σ ∧ e = J.whole.shoot J.shared σ) ∨
    (∃ σ, (σ = 1 ∨ σ = -1) ∧ J.whole.FreeAt J.right.top σ ∧
      e = J.whole.shoot J.right.top σ) := by
  rcases_he
  · grind
  · grind
  · obtain_σ_2
  · obtain ⟨σ, hσ, hfree, rfl⟩ := htop
    have_hv_5
    refine Or.inr (Or.inr ⟨σ, hσ, ?_, ?_⟩)
    · grind [Chain.FreeAt, Chain.DirFree]
    · rw [← hv]; rfl

section
variable (hS₂ : S₂ ⊆ J.right.augChords)
include hS₂

/-- A chord seen from an end of a chord of `S₂` along it lies in it. -/
theorem shoot_sub_end
    (hc : c ∈ S₂) {a : Point}
    (ha : (σ = 1 ∧ a = Merge.lend c) ∨ (σ = -1 ∧ a = Merge.rend c)) :
    J.whole.shoot a σ ⊆ c := by
  obtain ⟨y, l, r, hH, hy, hceq, hl, hr⟩ := Merge.augChords_spec (hS₂ hc)
  rcases_ha
  · rw [hl, hceq]
    exact Merge.shoot_subset_pos J.whole hH.lt fun hd => hH.right_not (dom_right J hd hy)
  · rw [hr, hceq]
    exact Merge.shoot_subset_neg J.whole hH.lt fun hd => hH.left_not (dom_right J hd hy)

/-- **A non-stop chord is an endpoint-query chord.** -/
theorem nonstop_cases
    (he : e ∈ J.F₂plus S₂) (hns : ¬ StopChord2 J S₂ e) :
    ∃ c ∈ S₂, ∃ a σ, ((σ = 1 ∧ a = Merge.lend c) ∨ (σ = -1 ∧ a = Merge.rend c)) ∧
      a ∈ J.right.set ∧ a ≠ J.shared ∧ a ≠ J.right.top ∧ J.whole.FreeAt a σ ∧
      e = J.whole.shoot a σ := by
  rcases f2_cases he with ⟨c, hc, a, σ, ha, hfree, rfl⟩ | ⟨σ, hσ, hfree, rfl⟩ |
      ⟨σ, hσ, hfree, rfl⟩
  · refine ⟨c, hc, a, σ, ha, ?_, ?_, ?_, hfree, rfl⟩
    all_goals grind [StopChord, StopChord2]
  · exact absurd (Or.inl (Or.inl ⟨σ, hσ, hfree, rfl⟩)) hns
  · exact absurd (Or.inr ⟨σ, hσ, hfree, rfl⟩) hns

end

/-- **Every non-stop chord at the next key is found** from the label set, the gap regions, or
the chord of `S₂` containing a stop chord at the key. -/
theorem nonstop_found (hP : J.P.Simple)
    (hS₂ : J.right.model.ChordFamily Q S₂)
    (hF : J.whole.model.ChordFamily Q (J.F₂plus S₂))
    (hLK : (Lst J) ≤ oK) (hInv : EvInv J S₂ oK Λ)
    (hpK : pK < J.whole.model.W.n) (htK0 : 0 ≤ tK) (htK1 : tK < 1)
    (hoK : oK < J.oW (pK + tK))
    (hgap : ∀ e ∈ J.F₂plus S₂, ∀ q s, J.whole.model.W.SideAttach e q s →
      ¬ (oK < J.oW (q + s) ∧ J.oW (q + s) < J.oW (pK + tK)))
 (he : e ∈ J.F₂plus S₂) (heK : J.whole.model.W.SideAttach e pK tK)
    (hns : ¬ StopChord2 J S₂ e) :
    ∃ c ∈ S₂, ∃ a σ, ((σ = 1 ∧ a = Merge.lend c) ∨ (σ = -1 ∧ a = Merge.rend c)) ∧
      a ∈ J.right.set ∧ a ≠ J.shared ∧ a ≠ J.right.top ∧ J.whole.FreeAt a σ ∧
      e = J.whole.shoot a σ ∧
      ((∃ V ∈ J.right.model.regions S₂, (V ∈ Λ ∨ J.GapLab S₂ V) ∧
          Chazelle.Chain.TouchesIn J.right.model.D c V) ∨
        (∃ s ∈ J.F₂plus S₂, J.whole.model.W.SideAttach s pK tK ∧ StopChord2 J S₂ s ∧
          s ⊆ c)) := by
  have hS₂a := hS₂.2.1
  obtain ⟨c, hc, a, σ, ha, haR, hav, hat, hfree, rfl⟩ := auto nonstop_cases
  rcases auto det_of_evInv with
    ⟨s, hs, hsK, hss⟩ | ⟨h, hh, hhK, a', σ', c', V, hc', hV, hVΛ, hT, ha', ha'R, ha'v, ha't,
      hfree', rfl⟩
  · -- a stop chord at the key: it is the other piece of `c`
    have hpar := auto partner_of_parent hP hS₂a hS₂.1 (noTieV hP hS₂a) he hs _ hc (auto shoot_sub_end) heK hsK (by linarith)
    refine ⟨c, hc, a, σ, ha, haR, hav, hat, hfree, rfl, Or.inr ⟨s, hs, hsK, hss, ?_⟩⟩
    rcases hpar with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact auto shoot_sub_end
    · exact auto shoot_sub_end
  · by_cases hhe : J.whole.shoot a' σ' = J.whole.shoot a σ
    · grind
    · -- the other piece of `c'`
      have hpar := partner_of_parent hP hS₂a hS₂.1 (noTieV hP hS₂a) hh he hhe hc' (auto shoot_sub_end) hhK heK (by linarith)
      rcases hpar with ⟨hf₁, he₁⟩ | ⟨hf₁, he₁⟩
      · rw [he₁] at hns ⊢
        obtain ⟨c₂⟩ :=
          nonstop_cases hS₂a (he₁ ▸ he) hns
        have hR : Merge.lend c' ∈ J.right.set := by
          by_contra hn
          exact hns (Or.inl (auto Or.inr))
        have hv : Merge.lend c' ≠ J.shared := by
          intro hv; exact hns (Or.inl (auto Or.inl))
        have ht : Merge.lend c' ≠ J.right.top := by
          intro ht; exact hns (auto Or.inr)
        grind
      · rw [he₁] at hns ⊢
        have hR : Merge.rend c' ∈ J.right.set := by
          by_contra hn
          exact hns (Or.inl (auto Or.inr))
        have hv : Merge.rend c' ≠ J.shared := by
          intro hv; exact hns (Or.inl (auto Or.inl))
        have ht : Merge.rend c' ≠ J.right.top := by
          intro ht; exact hns (auto Or.inr)
        grind

/-- The right stretch is not empty. -/
theorem Lst_pos (J : Merge.Junction) : (0 : ℝ) < Lst J := by
  have h1 := J.right.one_le
  have h2 : J.right.m = J.m₂ := rfl
  exact_mod_cast (by grind [Merge.Junction.rL1, Merge.Junction.rL2, Lst])

/-- **The label rule at a key.**  From the invariant at `oL`, at the next key `K` (no cut in
between): if a chord at `K` is attached at offset `0` (a pocket), any label set; if some chord at
`K` is anchored, a label set containing the side labels of every anchored chord at `K`; otherwise
(bracket chords only) the old label set. -/
theorem evInv_step (hP : J.P.Simple)
    (hS₂ : J.right.model.ChordFamily Q S₂)
    (hF : J.whole.model.ChordFamily Q (J.F₂plus S₂))
    (hInv : EvInv J S₂ oL Λ)
    (hpK : pK < J.whole.model.W.n) (htK0 : 0 ≤ tK) (htK1 : tK < 1)
    (hLst : (Lst J) ≤ J.oW (pK + tK)) (hoL : oL ≤ J.oW (pK + tK))
    (hgap : ∀ e ∈ J.F₂plus S₂, ∀ q s, J.whole.model.W.SideAttach e q s →
      ¬ (oL < J.oW (q + s) ∧ J.oW (q + s) < J.oW (pK + tK)))
    (hrule : (∃ e ∈ J.F₂plus S₂, J.whole.model.W.SideAttach e pK tK ∧
        ∃ q s, J.whole.model.W.SideAttach e q s ∧ J.oW (q + s) = 0) ∨
      ((∃ Z ∈ J.F₂plus S₂, J.whole.model.W.SideAttach Z pK tK ∧ ¬ EvBrk J Z) ∧
        ∀ e ∈ J.F₂plus S₂, J.whole.model.W.SideAttach e pK tK → ¬ EvBrk J e →
          EvSideLab J S₂ Λ' e) ∨
      ((∀ e ∈ J.F₂plus S₂, J.whole.model.W.SideAttach e pK tK → EvBrk J e) ∧ Λ' = Λ)) :
    EvInv J S₂ (J.oW (pK + tK)) Λ' := by
  have_hC
  by_cases hpock : ∃ e ∈ J.F₂plus S₂, J.whole.model.W.SideAttach e pK tK ∧
      ∃ q s, J.whole.model.W.SideAttach e q s ∧ J.oW (q + s) = 0
  · obtain ⟨e, he, heK, q, s, hQ, hQ0⟩ := hpock
    exact evInv_pocket he heK hQ (by
        intro h
        obtain ⟨rfl, rfl⟩ := hC.hM.attach_unique (hC.hF he) heK hQ h
        have := Lst_pos J
        linarith) hLst hQ0 Λ'
  push Not at hpock
  rcases hrule with h | ⟨⟨Z, hZ, hZK, hZb⟩, hlab⟩ | ⟨hbr, rfl⟩
  · grind
  · unfold EvBrk at hZb
    push Not at hZb
    obtain ⟨pz, tz, hZz, hzL⟩ := hZb
    exact evInv_anchor hP hS₂ hF (noTieV hP hS₂.2.1) hpK htK0 htK1 hLst hZ hZK hZz hzL
      (by omega)
      (by grind)
  · refine evInv_mono hInv hoL fun e he q s hQ h1 h2 => ?_
    rcases h2.lt_or_eq with h2 | h2
    · grind
    · obtain ⟨rfl, rfl⟩ := auto pos_eq_of_oW hP hS₂.2.1 hS₂.1 hQ.1 hpK hQ.2.1 hQ.2.2.1
      grind
