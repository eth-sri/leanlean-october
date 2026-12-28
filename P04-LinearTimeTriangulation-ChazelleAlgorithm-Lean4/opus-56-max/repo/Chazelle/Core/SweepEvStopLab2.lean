module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepEvStopLab

/-!
# The sweep (WP-D), stage 2: the side labels of an anchored stop chord (part 2, ties)

At a tie of the open right stretch (a vertex position, not the base, not the split vertex) of a
chord `e` of `F₂⁺` lying in no chord of `S₂` and a chord `e' ⊆ c' ∈ S₂`:

* `slb_U2`: `c'` is the only chord of `S₂` attached at the counterpart position of the walk of
  `C₂` (a chord of `S₂` going the way of `e` would contain `e`);
* `slb_middle_fused`: the middle region of the tie has as label the region faced just after or
  just before the counterpart position (the two sides of `c'`).
-/

namespace Chazelle.Core.SweepEv

open Set Sweep
@[expose] public section

variable {S₂ : Set (Set Point)} {e c e' c' c'' G Va Vb : Set Point} {Q : Polygon} {d : ℕ}

variable {J : Merge.Junction}

/-- A chord of `F₂⁺` going east (west) from a point `w` of `C₂`, and a chord of `S₂` going the same
way from `w`: the first lies in the second. -/
theorem slb_sub_same_way
    (hS₂ : S₂ ⊆ J.right.augChords) (he : e ∈ J.F₂plus S₂)
    (hc : c ∈ S₂) {w : Point} (hwe : w ∈ e) (hwc : w ∈ c)
    (hdir : ((∀ z ∈ e, w.1 ≤ z.1) ∧ ∀ z ∈ c, w.1 ≤ z.1) ∨
      ((∀ z ∈ e, z.1 ≤ w.1) ∧ ∀ z ∈ c, z.1 ≤ w.1)) : e ⊆ c := by
  obtain ⟨y, a, b, hH, hyt, rfl, -⟩ := Merge.augChords_spec (hS₂ hc)
  obtain ⟨y₁, a₁, b₁, hH₁, -, rfl, -⟩ := Merge.augChords_spec (F₂plus_subset J hS₂ he)
  have hy1 : y₁ ≤ J.right.top.2 := by
    grind [Visibility.hseg]
  obtain ⟨hwy, hwa, hwb⟩ := hwc
  obtain ⟨hwy₁, hwa₁, hwb₁⟩ := hwe
  have hyy := hwy₁.symm.trans hwy
  subst hyy
  rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have ea := le_antisymm hwa (h2 (a, y₁) ⟨rfl, le_rfl, hH.lt.le⟩)
    have hbb : b₁ ≤ b := by
      by_contra hlt
      push Not at hlt
      apply hH.right_not
      exact dom_right J (hH₁.open_mem b (by linarith [hH.lt]) hlt) hy1
    grind [Visibility.hseg]
  · have eb : b = w.1 := le_antisymm (h2 (b, y₁) ⟨rfl, hH.lt.le, le_rfl⟩) hwb
    have haa : a ≤ a₁ := by
      by_contra hlt
      push Not at hlt
      apply hH.left_not
      exact dom_right J (hH₁.open_mem a hlt (by linarith [hH.lt])) hy1
    grind [Visibility.hseg]

/-- **One chord of `S₂` at the counterpart of a tie with a stop chord.** -/
theorem slb_U2 (hP : J.P.Simple)
    (hS₂ : J.right.model.ChordFamily Q S₂)
    (he : e ∈ J.F₂plus S₂) (he' : e' ∈ J.F₂plus S₂) (hne : e' ≠ e)
    (hnf : ∀ c ∈ S₂, ¬ e ⊆ c) (hc' : c' ∈ S₂) (he'c' : e' ⊆ c') (hd : d < Lst J)
    (hA : J.whole.model.W.SideAttach e ((gW J + d) % J.whole.model.W.n) 0)
    (hA' : J.whole.model.W.SideAttach e' ((gW J + d) % J.whole.model.W.n) 0)
    (hcA : J.right.model.W.SideAttach c' (cpA J d) 0) (hc'' : c'' ∈ S₂)
    (hA'' : J.right.model.W.SideAttach c'' (cpA J d) 0) : c'' = c' := by
  have_hC
  have hM := hC.hM
  have hM₂ := hC.hM₂
  have hw : J.whole.model.W.sidePt ((gW J + d) % J.whole.model.W.n) 0 =
      J.right.model.W.sidePt (cpA J d) 0 := hC.sidePt_eq hd 0
  set w := J.whole.model.W.sidePt ((gW J + d) % J.whole.model.W.n) 0 with hwd
  have hwc'' : w ∈ c'' := by rw [hw]; exact hA''.2.2.2.1
  have dE := hM.attach_dir (hC.hF he) hA
  have dE' := hM.attach_dir (hC.hF he') hA'
  have dC' := hM₂.attach_dir (hS₂.2.1 hc') hcA
  have dC'' := hM₂.attach_dir (hS₂.2.1 hc'') hA''
  rw [← hw] at dC' dC''
  -- `e`, `e'` go opposite ways
  have hopp : ((∀ z ∈ e, w.1 ≤ z.1) ∧ ∀ z ∈ e', z.1 ≤ w.1) ∨
      ((∀ z ∈ e, z.1 ≤ w.1) ∧ ∀ z ∈ e', w.1 ≤ z.1) := by
    rcases dE with h1 | h1 <;> rcases dE' with h2 | h2
    · exact absurd (auto hM.attach_east_unique hC.hF) hne
    · grind
    · grind
    · exact absurd (auto hM.attach_west_unique hC.hF) hne
  -- `c'` goes the way of `e'`
  have hc'way : ((∀ z ∈ e', w.1 ≤ z.1) → ∀ z ∈ c', w.1 ≤ z.1) ∧
      ((∀ z ∈ e', z.1 ≤ w.1) → ∀ z ∈ c', z.1 ≤ w.1) := by
    constructor
    · intro h
      rcases dC' with h' | h'
      · omega
      · exact (auto dir_not_both hM (hC.hF he')).elim
    · intro h
      rcases dC' with h' | h'
      · exact (auto dir_not_both hM (hC.hF he')).elim
      omega
  rcases hopp with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · -- `e` east, `e'` and `c'` west
    have hc'w := hc'way.2 h2
    rcases dC'' with h3 | h3
    · exact absurd (auto slb_sub_same_way hS₂.2.1 he hc'' hA.2.2.2.1)
        (hnf c'' hc'')
    · exact auto hM₂.attach_west_unique hS₂.2.1
  · have hc'e := hc'way.1 h2
    rcases dC'' with h3 | h3
    · exact auto hM₂.attach_east_unique hS₂.2.1
    · exact absurd (auto slb_sub_same_way hS₂.2.1 he hc'' hA.2.2.2.1)
        (hnf c'' hc'')

theorem slb_cpB_eq (hd0 : d ≠ 0) (hdr : d ≠ J.rL1) : cpB J d = cpA J d := by
  grind [cpA, cpB]

/-- **The middle region of a tie with a fused partner** (away from the base and the split
vertex): its label is faced at the counterpart position. -/
theorem slb_middle_fused (hP : J.P.Simple)
    (hS₂ : J.right.model.ChordFamily Q S₂)
    (hF : J.whole.model.ChordFamily Q (J.F₂plus S₂))
    (he : e ∈ J.F₂plus S₂) (he' : e' ∈ J.F₂plus S₂) (hne : e' ≠ e)
    (hnf : ∀ c ∈ S₂, ¬ e ⊆ c) (hc' : c' ∈ S₂) (he'c' : e' ⊆ c') (hd : d < Lst J)
    (hd0 : d ≠ 0) (hdr : d ≠ J.rL1)
    (hA : J.whole.model.W.SideAttach e ((gW J + d) % J.whole.model.W.n) 0)
    (hA' : J.whole.model.W.SideAttach e' ((gW J + d) % J.whole.model.W.n) 0)
    {ρ : ℝ} (hρ : ρ = 1 ∨ ρ = -1)
    (hG : G ∈ J.whole.model.regions (J.F₂plus S₂))
    (hS' : J.whole.model.SideOf ρ e' G)
    (hVa : Va ∈ J.right.model.regions S₂) (hVb : Vb ∈ J.right.model.regions S₂)
    (ha : AfterFaces J.right.model (cpA J d) 0 Va)
    (hb : BeforeFaces J.right.model (cpB J d) 0 Vb) : EvVal J S₂ {Va, Vb} G := by
  have_hC
  have hGM₂ : J.right.model.GoodModel := Or.inl ⟨J.right, hP, rfl⟩
  rw [slb_cpB_eq hd0 hdr] at hb
  have hcA : J.right.model.W.SideAttach c' (cpA J d) 0 :=
    auto attach_counterpart2 J hP hS₂.2.1 hS₂.1 hd le_rfl zero_lt_one _ he'
      (hS₂.2.1 hc')
  have huniq : ∀ c'' ∈ S₂, J.right.model.W.SideAttach c'' (cpA J d) 0 → c'' = c' :=
    fun c'' hc'' h => slb_U2 hP hS₂ he he' hne hnf hc' he'c' hd hA hA' hcA hc'' h
  have lab := fun {V : Set Point} hV
      (hVs : J.right.model.SideOf ρ c' V) =>
    auto sideLabel_fused J hP hS₂ hF he' hc' he'c' hd le_rfl zero_lt_one _ hA' hρ hV hVs G
  rcases hC.hM₂.attach_dir (hS₂.2.1 hc') hcA with h | h
  · have sa := after_side hGM₂ hS₂ hc' hcA huniq (Or.inl ⟨rfl, h⟩) hVa ha
    have sb := before_side hGM₂ hS₂ hc' hcA huniq (Or.inl ⟨rfl, h⟩) hVb hb
    rcases hρ with rfl | rfl
    all_goals grind [EvVal]
  · have sa := after_side hGM₂ hS₂ hc' hcA huniq (Or.inr ⟨rfl, h⟩) hVa ha
    have sb := before_side hGM₂ hS₂ hc' hcA huniq (Or.inr ⟨rfl, h⟩) hVb hb
    rcases hρ with rfl | rfl
    · exact auto slb_evVal (Set.mem_insert _ _)
    grind [EvVal]
