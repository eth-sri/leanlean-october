module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.RestoreLink

/-!
# WP-E, Lemma 3.2 part 1: the pruning lemma

The search of Lemma 3.2 restricts the candidate points of an arc `Aᵢ` by chords of the host model
`M`: a chord `e` shot from a point of `Aᵢ` splits the walk into two cyclic key intervals, and a
chord `s` (the seeing segment of a candidate) that is disjoint from `e` in the domain has both of
its attachments on one side.

* `same_side`: if one attachment of an admissible chord `s ≠ e` lies strictly on one side of
  the admissible chord `e`, no attachment of `s` lies strictly on the other side.
-/

namespace Chazelle.Core.Restore

@[expose] public section

open Set
open Chazelle.Chain (ChordSystem sideInArc SideSectorIn)

variable {e s R : Set Point} {pa pb pv pw p p' : ℕ} {ta tb tv tw t t' : ℝ}

variable {M : Model}

section
variable (hM : WalkAx M) (he : e ∈ M.Adm)
include hM he

/-- **The pruning lemma.**  Two distinct admissible chords do not cross on the walk: if `s` is
attached strictly inside the key interval `(ka, kb)` cut by the attachments of `e`, it is not
attached strictly inside `(kb, ka)`. -/
theorem same_side (hs : s ∈ M.Adm)
    (hes : s ≠ e) (hA : M.W.SideAttach e pa ta)
    (hB : M.W.SideAttach e pb tb) (hAB : M.W.sidePt pa ta ≠ M.W.sidePt pb tb)
 (hv : M.W.SideAttach s pv tv) (hw : M.W.SideAttach s pw tw)
    (hvin : sideInArc (pa + ta) (pb + tb) (pv + tv)) :
    ¬ sideInArc (pb + tb) (pa + ta) (pw + tw) := by
  intro hwin
  obtain_K₁
  have hF : ChordSystem M.D {e, s} :=
    auto hM.sys _ _ (toFinite _)
  obtain ⟨hvp, hv0, hv1, -⟩ := id hv
  obtain ⟨hwp, hw0, hw1, -⟩ := id hw
  obtain ⟨x₁, hx₁, hxK₁⟩ := exists_near_attach hM hs hv (auto hsec₁ pv hvp tv)
  obtain ⟨x₂, hx₂, hxK₂⟩ := exists_near_attach hM hs hw (auto hsec₂ pw hwp tw)
  have hsD : s ∩ M.D ⊆ M.D \ e := fun z hz =>
    ⟨hz.2, fun hze => auto hF.inter_subset_compl (Or.inr rfl) (Or.inl rfl) hes _ hz.2⟩
  exact hK ((connectedComponentIn_eq hxK₁).trans ((connectedComponentIn_eq (((hF.chord_inter_nonempty_isPreconnected (Or.inr rfl)).2
      |>.subset_connectedComponentIn hx₁ hsD) hx₂)).trans (connectedComponentIn_eq hxK₂).symm))

/-- **An admissible chord has one attachment per endpoint**: two attachments of `e` with the
same point are the same position. -/
theorem attach_unique
    (hA : M.W.SideAttach e p t) (hA' : M.W.SideAttach e p' t')
    (hpt : M.W.sidePt p t = M.W.sidePt p' t') : p = p' ∧ t = t' := by
  obtain ⟨a, b, hab, rfl, -, hopen, hEa, hEb⟩ := hM.ends e he
  by_contra hne
  obtain ⟨hp, ht0, ht1, hmem, r, hr, hsec⟩ := hA
  obtain ⟨hp', ht0', ht1', -, r', hr', hsec'⟩ := hA'
  have key : ∀ u v : Point, u ≠ v → (∀ s ∈ Set.Ioo 0 1, Geometry.lerp u v s ∈ M.D) →
      Chazelle.segment u v = Chazelle.segment a b → WalkEnd M.W (Chazelle.segment a b) u →
      M.W.sidePt p t = u → False := by
    intro u v huv hop hseg hE hu
    obtain ⟨ρ, hρ, hdisj⟩ := auto hE.2 p p' t t' hp ht0 ht1 hp' ht0' ht1' _ hu (hpt ▸ hu)
    obtain ⟨s, hs0, hs1, hsne, hsd⟩ := exists_lerp_near huv (lt_min hρ (lt_min hr hr'))
    have hx : Geometry.lerp u v s ∈ Chazelle.segment a b := by
      grind [segment]
    exact hdisj _ (by exact lt_of_lt_of_le hsd (min_le_left _ _)) (hsec _ hx (by rwa [hu])
        (by rw [hu]; exact lt_of_lt_of_le hsd ((min_le_right _ _).trans (min_le_left _ _)))) (hsec' _ hx (by rwa [← hpt, hu])
        (by rw [← hpt, hu]; exact lt_of_lt_of_le hsd ((min_le_right _ _).trans (min_le_right _ _))))
  rcases hM.attach_endpoint hopen ⟨hp, ht0, ht1, hmem, r, hr, hsec⟩ with h | h
  · grind
  · exact key b a hab.symm (WalkAx.open_rev hopen) (Geometry.segment_comm _ _) hEb h

end

theorem not_sideInArc_left (a b : ℝ) : ¬ sideInArc a b a := by
  grind [sideInArc]

theorem not_sideInArc_right (a b : ℝ) : ¬ sideInArc a b b := by
  grind [sideInArc]

section
variable (hM : WalkAx M)
include hM

/-- An admissible chord is attached strictly inside a side of itself at no position. -/
theorem not_attach_strict (he : e ∈ M.Adm)
 (hA : M.W.SideAttach e pa ta) (hB : M.W.SideAttach e pb tb)
    (hAB : M.W.sidePt pa ta ≠ M.W.sidePt pb tb) (hat : M.W.SideAttach e p t)
    (hin : sideInArc (pa + ta) (pb + tb) (p + t) ∨ sideInArc (pb + tb) (pa + ta) (p + t)) :
    False := by
  obtain ⟨hseg, -, hopen, -⟩ := hM.attach_seg he hA hB hAB
  have hat' := hat
  rw [hseg] at hat'
  rcases hM.attach_endpoint hopen hat' with h | h
  all_goals grind [sideInArc, attach_unique]

/-- **Counting decides a good split.**  An admissible chord `e`, attached at two positions with
distinct points, with at least two exit chords of the region `R` attached strictly on each side,
is not a chord of `S`, lies in `R`, and splits `R` well. -/
theorem splitsWell_of_counts {S : Set (Set Point)} (hS : S ⊆ M.Adm)
    (hfin : S.Finite) (hR : R ∈ Chazelle.Chain.regionsIn M.D S)
    (he : e ∈ M.Adm)
    (hA : M.W.SideAttach e pa ta) (hB : M.W.SideAttach e pb tb)
    (hAB : M.W.sidePt pa ta ≠ M.W.sidePt pb tb)
    (h1 : 2 ≤ (sideExits M S R (pa + ta) (pb + tb)).ncard)
    (h2 : 2 ≤ (sideExits M S R (pb + tb) (pa + ta)).ncard) : SplitsWell M S R e := by
  obtain ⟨K₁, K₂, hK, ⟨c₁', rfl⟩, ⟨c₂', rfl⟩, hsec₁, hsec₂⟩ := hM.split he hA hB hAB
  obtain ⟨d₁, hd₁⟩ := Set.nonempty_of_ncard_ne_zero
    (show (sideExits M S R (pa + ta) (pb + tb)).ncard ≠ 0 by omega)
  obtain ⟨d₂, hd₂⟩ := Set.nonempty_of_ncard_ne_zero
    (show (sideExits M S R (pb + tb) (pa + ta)).ncard ≠ 0 by omega)
  -- a side exit touches `R` and has points of the domain in the component of its side
  have side : ∀ c₀ (k₁ k₂), (k₁ = pa + ta ∧ k₂ = pb + tb ∨ k₁ = pb + tb ∧ k₂ = pa + ta) →
      (∀ p < M.W.n, ∀ t : ℝ, 0 ≤ t → t < 1 → sideInArc k₁ k₂ (p + t) →
        SideSectorIn M.W (connectedComponentIn (M.D \ e) c₀) p t) →
      ∀ d ∈ sideExits M S R k₁ k₂, d ≠ e ∧ ∃ x ∈ d ∩ M.D, x ∈ connectedComponentIn (M.D \ e) c₀ := by
    rintro c₀ k₁ k₂ hk hsec d ⟨⟨hdS, -⟩, p, t, hat, hin⟩
    obtain ⟨hp, ht0, ht1, -⟩ := id hat
    exact ⟨by
        grind [not_attach_strict], auto exists_near_attach hM (hS hdS)⟩
  obtain ⟨hne1, x₁, hx₁, hxK₁⟩ := auto side c₁' _ _ _ hsec₁ d₁
  obtain ⟨hne2, x₂, hx₂, hxK₂⟩ := auto side c₂' _ _ _ hsec₂ d₂
  have hdisj := components_disjoint hK
  -- `e ∉ S` and `e ∩ D ⊆ R`: otherwise `R` avoids `e` and lies in both components
  have key : e ∉ S ∧ e ∩ M.D ⊆ R := by
    by_contra hcon
    have hRe : R ⊆ M.D \ e := by
      intro z hz
      refine ⟨(Chazelle.Chain.regionsIn_subset hR hz).1, fun hze => ?_⟩
      by_cases heS : e ∈ S
      · exact auto (Chazelle.Chain.regionsIn_subset hR hz).2
      · obtain ⟨R', hR', heR'⟩ := Merge.exists_region_of_chord (hM.sys _ (insert_subset he hS) (hfin.insert e)) (subset_insert e S)
          (mem_insert e S) heS
        have hRR : R = R' := by
          rw [Chazelle.Chain.regionsIn_eq_component hR hz,
            Chazelle.Chain.regionsIn_eq_component hR' (heR' ⟨hze, (Chazelle.Chain.regionsIn_subset hR hz).1⟩)]
        grind
    have hR1 := subset_component_of_touches hM.isOpen (hM.sys {d₁, e} (insert_subset (hS hd₁.1.1) (singleton_subset_iff.2 he)) (toFinite _)) (Or.inl rfl) (Or.inr rfl) hne1 hx₁ hxK₁
      hRe (Chazelle.Chain.regionsIn_isPreconnected hR) hd₁.1.2
    have hR2 := subset_component_of_touches hM.isOpen (hM.sys {d₂, e} (insert_subset (hS hd₂.1.1) (singleton_subset_iff.2 he)) (toFinite _)) (Or.inl rfl) (Or.inr rfl) hne2 hx₂ hxK₂
      hRe (Chazelle.Chain.regionsIn_isPreconnected hR) hd₂.1.2
    obtain ⟨z⟩ := Chazelle.Chain.regionsIn_nonempty hR
    grind
  exact splitsWell_of_sideExits hM hS hfin hR he key.1 key.2 hA hB hAB h1 h2
