module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepEvGL

/-!
# The sweep (WP-D), stage 3: the local structure at a key

At a cut key `(p, t)` of a chord family at most two chords are attached.  `keyStruct` packages the
local picture (`after_side`, `before_side`, `after_side_tie`, `faced_or_middle`): there are chords
`X` (bounding the region faced just before the key, on its side `dX`) and `Y` (bounding the region
faced just after it, on its side `-dY`), `dX`, `dY` the directions in which they leave the key,
every chord at the key is `X` or `Y`, and if `X ≠ Y` (a tie) the region on the side `dY` of `Y` is
the region on the side `-dX` of `X` (the middle region).

Also: `side_regions_ne` (the two sides of a chord are distinct regions), `before_region_exists'`
(a region faced just before a key of positive offset, with cut-free positions just before it),
`faced_both_arcs` (a region is not faced in both arcs of a chord).
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (sideInArc SideSectorIn)
open WalkEmbed

namespace Sweep

variable {W Q : Polygon} {e c U V R : Set Point} {p pa pb q : ℕ} {t d ta tb s ε : ℝ}
  {F S₂ : Set (Set Point)}

/-- The direction `d` (`1` east, `-1` west) in which a chord leaves the position `(p, t)`. -/
def DirAt (W : Polygon) (e : Set Point) (p : ℕ) (t d : ℝ) : Prop :=
  (d = 1 ∧ ∀ z ∈ e, (W.sidePt p t).1 ≤ z.1) ∨ (d = -1 ∧ ∀ z ∈ e, z.1 ≤ (W.sidePt p t).1)

theorem DirAt.cases (h : DirAt W e p t d) :
    d = 1 ∨ d = -1 := by
  grind [DirAt]

section Key

variable {M : Model}

section
variable (hM : WalkAx M)
include hM

/-- Every attached chord leaves its position in some direction. -/
theorem dirAt_exists (hc : c ∈ M.Adm)
    (hA : M.W.SideAttach c p t) : ∃ d, DirAt M.W c p t d := by
  rcases hM.attach_dir hc hA with h | h
  · exact ⟨1, auto Or.inl⟩
  · exact ⟨-1, auto Or.inr⟩

/-- **The two sides of a chord are distinct regions.** -/
theorem side_regions_ne (hF : F ⊆ M.Adm) (hfin : F.Finite)
 (hc : c ∈ F) (hA : M.W.SideAttach c p t)
    (hU : U ∈ M.regions F) (hV : V ∈ M.regions F) (hSU : M.SideOf 1 c U)
    (hSV : M.SideOf (-1) c V) : U ≠ V := by
  obtain ⟨U', V', hU', hV', hne, hside, -⟩ := chordSides_of_system (hM.sys F hF hfin) hc
  obtain ⟨z, hz, hzD⟩ := exists_mem_dom hM (hF hc) hA
  rw [sideOf_eq hU hU' hSU (fun z hz hzD => auto (hside z hz hzD).mono) hz hzD, sideOf_eq hV hV' hSV (fun z hz hzD => (hside z hz hzD).mono fun δ h => by
      simpa [sub_eq_add_neg] using h.2) hz hzD]
  omega

end

/-- **The local structure at a key.** -/
theorem keyStruct (hGM : M.GoodModel)
    (hFam : M.ChordFamily Q F) (he : e ∈ F)
    (hA : M.W.SideAttach e p t) :
    ∃ X Y dX dY, X ∈ F ∧ Y ∈ F ∧ M.W.SideAttach X p t ∧
      M.W.SideAttach Y p t ∧ DirAt M.W X p t dX ∧ DirAt M.W Y p t dY ∧
      (∀ c ∈ F, M.W.SideAttach c p t → c = X ∨ c = Y) ∧
      (∀ R ∈ M.regions F, AfterFaces M p t R → M.SideOf (-dY) Y R) ∧
      (∀ R ∈ M.regions F, BeforeFaces M p t R → M.SideOf dX X R) ∧
      (X ≠ Y → ∀ R ∈ M.regions F, (M.SideOf dY Y R ↔ M.SideOf (-dX) X R)) ∧
      (X = Y → dX = dY) := by
  have hM := walkAx_of_goodModel hGM
  by_cases htie : ∃ e' ∈ F, e' ≠ e ∧ M.W.SideAttach e' p t
  · obtain ⟨e', he', hne, hA'⟩ := htie
    -- the east chord and the west chord
    obtain ⟨ce, cw, hce, hcw, hAe, hAw, hE, hW, hnew⟩ : ∃ ce cw : Set Point, ce ∈ F ∧ cw ∈ F ∧
        M.W.SideAttach ce p t ∧ M.W.SideAttach cw p t ∧ (∀ z ∈ ce, (M.W.sidePt p t).1 ≤ z.1) ∧
        (∀ z ∈ cw, z.1 ≤ (M.W.sidePt p t).1) ∧ cw ≠ ce := by
      rcases hM.tie_pair hFam.2.1 he he' hne.symm hA hA' with ⟨h1⟩ | ⟨h1⟩
      all_goals grind
    obtain ⟨-, hhor, hall⟩ := hM.tie_shape hFam.2.1 hce hcw hAe hAw hE hW
    have hT := fun {G} (hG : G ∈ M.regions F) => after_side_tie hGM hFam hce hcw hnew hAe hAw hE hW hG
    have mid := fun {ρ U} hρ hU (hS : M.SideOf ρ ce U) =>
      auto (faced_or_middle hGM hFam hce hAe hρ hU hS (Or.inl ⟨rfl, hE⟩)).2 cw
    have mid' := fun {ρ U} hρ hU (hS : M.SideOf ρ cw U) =>
      (faced_or_middle hGM hFam hcw hAw hρ hU hS (Or.inr ⟨rfl, hW⟩)).2 ce hce hnew.symm hAe
    rcases lt_or_gt_of_ne hhor with hdn | hup
    · -- descending: `Y = ce`, `X = cw`
      refine ⟨cw, ce, -1, 1, hcw, hce, hAw, hAe, Or.inr ⟨rfl, hW⟩, Or.inl ⟨rfl, hE⟩,
        fun c hc hc' => (hall c hc hc').symm, fun R hR hR' => (hT hR).1 hdn hR',
        fun R hR hR' => (hT hR).2.1 hdn hR', fun _ R hR => ?_, fun h => absurd h hnew⟩
      grind
    · -- ascending: `Y = cw`, `X = ce`
      refine ⟨ce, cw, 1, -1, hce, hcw, hAe, hAw, Or.inl ⟨rfl, hE⟩, Or.inr ⟨rfl, hW⟩,
        by omega, fun R hR hR' => by rw [neg_neg]; exact (hT hR).2.2.1 hup hR',
        fun R hR hR' => (hT hR).2.2.2 hup hR', fun _ R hR => ?_, fun h => absurd h.symm hnew⟩
      grind
  · push Not at htie
    have huniq : ∀ e' ∈ F, M.W.SideAttach e' p t → e' = e := by
      grind
    obtain ⟨d, hd⟩ := dirAt_exists hM (hFam.2.1 he) hA
    exact ⟨e, e, d, d, he, he, hA, hA, hd, hd, by grind,
      fun R hR hR' => after_side hGM hFam he hA huniq hd hR hR',
      fun R hR hR' => before_side hGM hFam he hA huniq hd hR hR', by grind,
      fun _ => rfl⟩

/-- **A region is not faced in both arcs of a chord.** -/
theorem faced_both_arcs (hM : WalkAx M) (hF : F ⊆ M.Adm)
    (hc : c ∈ F) (hA : M.W.SideAttach c pa ta)
    (hB : M.W.SideAttach c pb tb) (hAB : M.W.sidePt pa ta ≠ M.W.sidePt pb tb)
    (hR : R ∈ M.regions F) (hp : p < M.W.n) (hq : q < M.W.n)
    (ht : t ∈ Ioo 0 1) (hs : s ∈ Ioo 0 1)
    (h1 : sideInArc (pa + ta) (pb + tb) (p + t)) (h2 : sideInArc (pb + tb) (pa + ta) (q + s))
    (hf1 : M.Faces p t R) (hf2 : M.Faces q s R) : False := by
  obtain ⟨K₁, K₂, hne, ⟨c₁, rfl⟩, ⟨c₂, rfl⟩, k₁, k₂⟩ := hM.split (hF hc) hA hB hAB
  obtain ⟨w, hw⟩ := Chazelle.Chain.regionsIn_nonempty hR
  exact hne ((connectedComponentIn_eq ((hM.region_subset_of_sector hc hR hp ht hf1 (k₁ p hp t ht.1.le ht.2 h1)) hw)).trans (connectedComponentIn_eq ((hM.region_subset_of_sector hc hR hq hs hf2 (k₂ q hq s hs.1.le hs.2 h2)) hw)).symm)

end Key

section Junction

variable {J : Merge.Junction}

section
variable (hP : J.P.Simple) (hS₂ : S₂ ⊆ J.right.augChords) (hS₂f : S₂.Finite)
include hP hS₂ hS₂f

/-- **`faced_both_arcs` in offsets.** -/
theorem faced_both_off
    (hc : c ∈ J.F₂plus S₂)
    (hA : J.whole.model.W.SideAttach c pa ta) (hB : J.whole.model.W.SideAttach c pb tb)
    (hAB : J.oW (pa + ta) < J.oW (pb + tb))
    (hR : R ∈ J.whole.model.regions (J.F₂plus S₂))
    (hp : p < J.whole.model.W.n) (hq : q < J.whole.model.W.n)
    (ht : t ∈ Ioo 0 1) (hs : s ∈ Ioo 0 1)
    (h1 : J.oW (pa + ta) < J.oW (p + t)) (h1' : J.oW (p + t) < J.oW (pb + tb))
    (h2 : J.oW (q + s) < J.oW (pa + ta) ∨ J.oW (pb + tb) < J.oW (q + s))
    (hf1 : J.whole.model.Faces p t R) (hf2 : J.whole.model.Faces q s R) : False := by
  have hC := auto corr_right0 J
  have_hgn
  obtain_a0_2
  obtain_x0
  obtain ⟨y0, y1⟩ := Corr.key_mem hq hs.1.le hs.2
  exact faced_both_arcs hC.hM hC.hF hc hA hB (pt_ne_of_off_ne hP hS₂ hS₂f hc hA hB hAB.ne) hR hp hq
    ht hs ((sideInArc_iff_off (Nat.cast_nonneg _) hgn a0 a1 b0 b1 x0 x1 hAB).2 ⟨h1, h1'⟩)
    ((sideInArc_rev_iff_off (Nat.cast_nonneg _) hgn a0 a1 b0 b1 y0 y1 hAB).2 h2) hf1 hf2

/-- **A region faced just before a key of positive offset**, with non-cut positions facing it
arbitrarily close before the key and no cut in between. -/
theorem before_region_exists'
    (hp : p < J.whole.model.W.n) (ht0 : 0 ≤ t) (ht1 : t < 1) (hpos : 0 < J.oW (p + t))
 (hε : 0 < ε) :
    ∃ R ∈ J.whole.model.regions (J.F₂plus S₂), BeforeFaces J.whole.model p t R ∧
      ∃ q u, q < J.whole.model.W.n ∧ u ∈ Ioo 0 1 ∧
        ¬ J.whole.model.IsCut (J.F₂plus S₂) (q + u) ∧ J.whole.model.Faces q u R ∧
        J.oW (p + t) - ε < J.oW (q + u) ∧ J.oW (q + u) < J.oW (p + t) ∧
        ∀ x, J.whole.model.IsCut (J.F₂plus S₂) x → 0 ≤ x →
          x < J.whole.model.W.n → ¬ (J.oW (q + u) < J.oW x ∧ J.oW x < J.oW (p + t)) := by
  have hC := auto corr_right0 J
  have hM := hC.hM
  set n := J.whole.model.W.n with hndef
  have_hg0
  have hgn : ((6 + J.whole.tpos J.m₁ : ℕ) : ℝ) < n := by exact_mod_cast hC.hg
  obtain ⟨k0⟩ := Corr.key_mem hp ht0 ht1
  -- the key just before `(p, t)`: `X - s`
  set X := if 0 < t ∨ 1 ≤ p then p + t else n with hX
  -- the position at distance `s` before the key
  have hw : ∀ s, 0 < s → s < 1 → (0 < t → s < t) →
      ∃ q u, q < n ∧ u ∈ Ioo 0 1 ∧ q + u = X - s ∧
        J.oW (q + u) = J.oW (p + t) - s := by
    intro s hs0 hs1 hst
    rcases ht0.lt_or_eq with htp | rfl
    · refine ⟨p, t - s, hp, by grind, by grind, off_before_edge hC.hg hp hs0 (hst htp) ht1⟩
    · refine ⟨(p + n - 1) % n, 1 - s, auto Nat.mod_lt, by grind, ?_,
        auto off_before_vertex hC.hg⟩
      rcases Nat.eq_zero_or_pos p with rfl | hp1
      · rw [hX, ite_eq_right (by simp), show (0 + n - 1) % n = n - 1 by
          rw [auto Nat.mod_eq_of_lt]; omega, auto Nat.cast_sub]
        grind
      · rwd [hX, ite_eq_left, show (p + n - 1) % n = p - 1 by
          rwd [show p + n - 1 = (p - 1) + n by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt], Nat.cast_sub]
        grind
  obtain ⟨δ₀, hδ₀, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (eventually_not_cut_before hM hC.hF hC.hfin X)
  set δ := min (min δ₀ ε) (min 1 (if 0 < t then t else 1)) with hδ
  have hδ0 : 0 < δ := lt_min (lt_min hδ₀ hε) (auto lt_min)
  have hδ2 : δ ≤ ε := by grind
  have hδ3 : δ ≤ 1 := by grind
  have hδ4 : 0 < t → δ ≤ t := by grind
  have hnc : ∀ s, 0 < s → s < δ → ∀ (q : ℕ) u, q + u = X - s →
      ¬ J.whole.model.IsCut (J.F₂plus S₂) (q + u) := by
    intro s hs0 hs1 q u hqu
    have := hsub ⟨hs0, lt_of_lt_of_le hs1 (le_trans (min_le_left _ _) (min_le_left _ _))⟩
    rwa [hqu]
  -- the position at `δ / 2`
  obtain ⟨q, u, hq, hu, hqu, hoff⟩ := auto hw (δ / 2) (by linarith) (by linarith)
  have hnc0 := hnc (δ / 2) (by linarith) (by linarith) q u hqu
  obtain ⟨R, hR, hfR⟩ := auto hM.exists_faces_of_not_cut hC.hF hC.hfin
  have hgap : ∀ x, J.whole.model.IsCut (J.F₂plus S₂) x → 0 ≤ x →
      x < n → ¬ (J.oW (q + u) < J.oW x ∧ J.oW x < J.oW (p + t)) := by
    rintro x hx hx0 hxn ⟨h1, h2⟩
    set s' := J.oW (p + t) - J.oW x with hs'
    obtain ⟨q', u', hq', hu', hqu', hoff'⟩ := auto hw s' (by linarith) (by linarith)
    have hk := Corr.key_mem hq' hu'.1.le hu'.2
    exact hnc s' (by linarith) (by linarith) q' u' hqu' ((off_inj hg0 hgn hx0 hxn hk.1 hk.2 (by rw [← oW_eq, ← oW_eq, hoff', hs']; ring)) ▸ hx)
  refine ⟨R, hR, before_faces_of_gap hM hC.hF hC.hfin hg0 hgn hR hq hu hnc0 hfR hp ht0 ht1
    (by rw [← oW_eq, ← oW_eq, hoff]; linarith) hgap, q, u, hq, hu, hnc0, hfR,
    by grind, by grind, hgap⟩
