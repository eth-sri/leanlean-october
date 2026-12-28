module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseTransDom

/-!
# WP-M (T, part 3): clipping the chords of the top chain to the interior of `Q`

For the top chain `C` of a simple polygon `Q` whose last edge `e_{n-1}` is not horizontal:
* `cross_sides`: a horizontal line crossing an open non-horizontal edge has the interior on
  exactly one side of the crossing point;
* `sub_chord`: through every interior point of a chain chord there is an interior chord of `Q`
  inside it;
* `one_piece`: a chain chord contains at most one interior chord of `Q` (it meets `∂Q` at most
  once, on `e_{n-1}`, and crosses there);
* `pieces F₀`, the interior chords inside chords of `F₀`, form a chord family of the interior
  model with at most as many chords as `F₀` (`chordFamily_pieces`, `ncard_pieces_le`).
-/

namespace Chazelle.Core.Trans

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (IsHChordIn)
open Chazelle.Geometry (lerp)
open Chazelle.Jordan (offset nrm)
open Chazelle.Visibility (hseg)

variable {t₀ y a b x : ℝ}

/-- **Crossing an open non-horizontal edge horizontally**: for small `ε`, exactly one of the two
horizontal neighbours of a point of the open edge is in the filled polygon. -/
theorem cross_sides {P : Polygon} (hP : P.Simple) {i : ℕ} (hi : i < P.n)
    (ht₀ : t₀ ∈ Ioo 0 1) (hh : (P.vtx i).2 ≠ (P.vtx ((i + 1) % P.n)).2) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ →
      ((((lerp (P.vtx i) (P.vtx ((i + 1) % P.n)) t₀).1 - ε,
        (lerp (P.vtx i) (P.vtx ((i + 1) % P.n)) t₀).2)) ∈ P.filled ↔
      (((lerp (P.vtx i) (P.vtx ((i + 1) % P.n)) t₀).1 + ε,
        (lerp (P.vtx i) (P.vtx ((i + 1) % P.n)) t₀).2)) ∉ P.filled) := by
  set_u
  set w := lerp u v t₀ with hw
  obtain ⟨r, hr, hstrip⟩ := auto Chazelle.Jordan.strip
  have h0 : offset u v t₀ 0 = w := by simp [offset, hw]
  have hev1 : ∀ᶠ δ in 𝓝[>] 0, offset u v t₀ δ ∈ ball w r :=
    ((show Continuous (fun δ : ℝ => offset u v t₀ δ) by unfold offset; fun_prop).tendsto 0).mono_left nhdsWithin_le_nhds (by rw [h0]; exact ball_mem_nhds w hr)
  have hev2 : ∀ᶠ δ in 𝓝[>] 0, offset u v t₀ (-δ) ∈ ball w r :=
    ((show Continuous (fun δ : ℝ => offset u v t₀ (-δ)) by unfold offset; fun_prop).tendsto 0).mono_left nhdsWithin_le_nhds (by rw [show offset u v t₀ (-0) = w by grind]; exact ball_mem_nhds w hr)
  obtain ⟨δ, hδs, hδ1, hδ2, hδ0⟩ := ((auto Chazelle.Jordan.edge_sides).and
    (hev1.and (hev2.and self_mem_nhdsWithin))).exists
  have hsq := Chazelle.Jordan.sqLen_pos (show u ≠ v by grind)
  -- the two half-disks
  set Hp := ball w r ∩ {x | 0 < 1 * Chazelle.det u v x} with hHp
  set Hm := ball w r ∩ {x | 0 < (-1) * Chazelle.det u v x} with hHm
  have hpre : ∀ σ : ℝ, IsPreconnected (ball w r ∩ {x | 0 < σ * Chazelle.det u v x}) := fun σ =>
    ((convex_ball w r).inter (Chazelle.Jordan.convex_det_pos u v σ)).isPreconnected
  have hsub : ∀ σ : ℝ, ball w r ∩ {x | 0 < σ * Chazelle.det u v x} ⊆ P.boundaryᶜ := fun σ =>
    Chazelle.Jordan.side_subset_compl P hstrip σ
  have hL : offset u v t₀ δ ∈ Hp := ⟨hδ1, by
    show 0 < 1 * Chazelle.det u v _
    rw [Chazelle.Jordan.det_offset]; nlinarith⟩
  have hR : offset u v t₀ (-δ) ∈ Hm := ⟨hδ2, by
    show 0 < -1 * Chazelle.det u v _
    rw [Chazelle.Jordan.det_offset]; nlinarith⟩
  refine ⟨r, hr, fun ε hε0 hεr => ?_⟩
  have hdist : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ((w.1 + σ * ε, w.2) : Point) ∈ ball w r := by
    intro σ hσ
    rw [mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero,
      show w.1 + σ * ε - w.1 = σ * ε by ring, abs_mul, abs_of_pos hε0]
    rcases hσ with rfl | rfl <;> norm_num <;> grind
  have hm := hdist (-1) (Or.inr rfl)
  have hp := hdist 1 (Or.inl rfl)
  rw [show w.1 + -1 * ε = w.1 - ε by ring] at hm
  rw [show w.1 + 1 * ε = w.1 + ε by ring] at hp
  have hdp : Chazelle.det u v ((w.1 + ε, w.2) : Point) = -(ε * (v.2 - u.2)) := by
    grind
  have hLR : offset u v t₀ δ ∈ P.filled ↔ offset u v t₀ (-δ) ∉ P.filled := hδs
  rcases lt_or_gt_of_ne (sub_ne_zero.2 (Ne.symm hh)) with hneg | hpos
  · -- `v.2 < u.2`: the right neighbour is on the positive side
    have hpH : ((w.1 + ε, w.2) : Point) ∈ Hp := ⟨hp, by
      show 0 < 1 * _; nlinarith⟩
    have e1 := FactsInterior.filled_iff_of_preconnected hP (hpre 1) (hsub 1) hpH hL
    have e2 := auto FactsInterior.filled_iff_of_preconnected hP (hpre (-1)) _ (show ((w.1 - ε, w.2) : Point) ∈ Hm by grind)
    grind
  · -- `u.2 < v.2`: the left neighbour is on the positive side
    have hmH : ((w.1 - ε, w.2) : Point) ∈ Hp := ⟨hm, by
      show 0 < 1 * _; rw [show Chazelle.det u v ((w.1 - ε, w.2) : Point) = ε * (v.2 - u.2) by
                          grind]; nlinarith⟩
    have e1 := FactsInterior.filled_iff_of_preconnected hP (hpre 1) (hsub 1) hmH hL
    have e2 := auto FactsInterior.filled_iff_of_preconnected hP (hpre (-1)) _ (show ((w.1 + ε, w.2) : Point) ∈ Hm by grind)
    grind

variable {Q : Polygon} {C : Chain}

/-- **A sub-chord through an interior point**: inside a horizontal segment whose ends are off the
interior of `Q`, every interior point lies on an interior chord of `Q` contained in the segment. -/
theorem sub_chord (hab : a ≤ x ∧ x ≤ b)
    (ha : ((a, y)) ∉ Q.filled \ Q.boundary) (hb : ((b, y)) ∉ Q.filled \ Q.boundary)
    (hx : ((x, y)) ∈ Q.filled \ Q.boundary) (hQ : Q.Simple) :
    ∃ a' b', a ≤ a' ∧ a' < x ∧ x < b' ∧ b' ≤ b ∧ IsHChordIn (Q.filled \ Q.boundary) y a' b' := by
  set A := Icc a x ∩ {t : ℝ | ((t, y) : Point) ∉ Q.filled \ Q.boundary} with hA
  have hAc : IsClosed A := isClosed_Icc.inter ((Chazelle.Jordan.isOpen_filled_sdiff_boundary hQ).isClosed_compl.preimage (by fun_prop))
  have hAbdd : BddAbove A := ⟨x, fun t ht => ht.1.2⟩
  have ha'A := hAc.csSup_mem ⟨a, by grind, ha⟩ hAbdd
  set a' := sSup A with ha'
  have ha'x : a' < x := by grind
  have hleft : ∀ t, a' < t → t ≤ x → ((t, y) : Point) ∈ Q.filled \ Q.boundary := by
    intro t ht1 ht2
    by_contra hn
    have : t ≤ a' := auto le_csSup
    linarith
  -- the right end
  set B := Icc x b ∩ {t : ℝ | ((t, y) : Point) ∉ Q.filled \ Q.boundary} with hB
  have hBc : IsClosed B := isClosed_Icc.inter ((Chazelle.Jordan.isOpen_filled_sdiff_boundary hQ).isClosed_compl.preimage (by fun_prop))
  have hBbdd : BddBelow B := ⟨x, fun t ht => ht.1.1⟩
  have hb'B := hBc.csInf_mem ⟨b, by grind, hb⟩ hBbdd
  set b' := sInf B with hb'
  have hxb' : x < b' := by grind
  have hright : ∀ t, x ≤ t → t < b' → ((t, y) : Point) ∈ Q.filled \ Q.boundary := by
    intro t ht1 ht2
    by_contra hn
    have : b' ≤ t := auto csInf_le
    linarith
  refine ⟨a', b', ha'A.1.1, ha'x, hxb', hb'B.1.2,
    ⟨by linarith, ha'A.2, hb'B.2, fun t ht1 ht2 => ?_⟩⟩
  rcases le_or_gt t x with h | h
  · exact hleft t ht1 h
  · exact hright t h.le ht2

set_option hygiene false

local macro "intro_a" : tactic => `(tactic| (
    intro a' b' hc'
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    set m := min (ε / 2) ((b' - a') / 2)
    have hm0 : 0 < m := lt_min (by linarith) (by linarith [hc'.lt])
    have hm1 : m < ε := by grind
    have hm2 : m < b' - a' := by grind))

/-- **One piece per chord.**  A horizontal chord of the domain of the top chain contains at most
one interior chord of `Q`, when the last edge of `Q` is not horizontal. -/
theorem one_piece (hQ : Q.Simple) (T : Top Q C) (hh : (Q.vtx C.m).2 ≠ (Q.vtx 0).2)
 (hc : IsHChordIn C.dom y a b)
    {d₁ d₂ : Set Point} (hd₁ : d₁ ∈ Q.interiorModel.Adm) (hd₂ : d₂ ∈ Q.interiorModel.Adm)
    (h₁ : d₁ ⊆ hseg y a b) (h₂ : d₂ ⊆ hseg y a b) : d₁ = d₂ := by
  obtain ⟨y₁, a₁, b₁, hc₁, rfl⟩ := hd₁
  obtain ⟨y₂, a₂, b₂, hc₂, rfl⟩ := hd₂
  have hmem : ∀ {y' a' b' : ℝ}, IsHChordIn (Q.filled \ Q.boundary) y' a' b' →
      hseg y' a' b' ⊆ hseg y a b → y' = y ∧ a ≤ a' ∧ b' ≤ b := by
    intro y' a' b' hc' hs
    have e1 := hs (show ((a', y') : Point) ∈ hseg y' a' b' from ⟨rfl, le_rfl, hc'.lt.le⟩)
    exact ⟨e1.1, e1.2.1, (hs (show ((b', y') : Point) ∈ hseg y' a' b' from ⟨rfl, hc'.lt.le, le_rfl⟩)).2.2⟩
  obtain ⟨hy₁, ha₁, hb₁⟩ := hmem hc₁ h₁
  obtain ⟨hy₂, ha₂, hb₂⟩ := hmem hc₂ h₂
  rw [hy₁] at hc₁ ⊢
  rw [hy₂] at hc₂ ⊢
  -- a boundary point of `Q` inside the chord lies on `e_{n-1}` at height `y`
  have hbd : ∀ e : ℝ, a < e → e < b → ((e, y) : Point) ∉ Q.filled \ Q.boundary →
      ((e, y) : Point) ∈ closure (Q.filled \ Q.boundary) →
      ∃ s ∈ Ioo 0 1, ((e, y) : Point) = lerp (Q.vtx C.m) (Q.vtx 0) s := by
    intro e hae heb hnD hcl
    have hf : ((e, y) : Point) ∈ Q.filled :=
      auto closure_minimal _ (Chazelle.Jordan.isClosed_filled Q) hcl
    exact auto T.boundary_dom _ (hc.open_mem e hae heb)
  -- the parameter on `e_{n-1}` is determined by the height
  have hclL : ∀ {a' b' : ℝ}, IsHChordIn (Q.filled \ Q.boundary) y a' b' →
      ((b', y) : Point) ∈ closure (Q.filled \ Q.boundary) := by
    intro_a
    refine ⟨(b' - m, y), hc'.open_mem _ (by linarith) (by linarith), ?_⟩
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero,
      show b' - (b' - m) = m by ring, abs_of_pos hm0]
    grind
  have hclR : ∀ {a' b' : ℝ}, IsHChordIn (Q.filled \ Q.boundary) y a' b' →
      ((a', y) : Point) ∈ closure (Q.filled \ Q.boundary) := by
    intro_a
    refine ⟨(a' + m, y), hc'.open_mem _ (by linarith) (by linarith), ?_⟩
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero,
      show a' - (a' + m) = -m by ring, abs_neg, abs_of_pos hm0]
    grind
  -- two distinct pieces would be separated by a crossing with the interior on both sides
  have key : ∀ {a₁ b₁ a₂ b₂ : ℝ}, IsHChordIn (Q.filled \ Q.boundary) y a₁ b₁ →
      IsHChordIn (Q.filled \ Q.boundary) y a₂ b₂ → a ≤ a₁ → b₂ ≤ b → b₁ ≤ a₂ → False := by
    intro a₁ b₁ a₂ b₂ hc₁ hc₂ ha₁ hb₂ h12
    obtain ⟨s, hs, e⟩ := hbd b₁ (by linarith [hc₁.lt]) (by linarith [hc₂.lt]) hc₁.right_not
      (hclL hc₁)
    obtain ⟨s', hs', e'⟩ := hbd a₂ (by linarith [hc₁.lt]) (by linarith [hc₂.lt]) hc₂.left_not
      (hclR hc₂)
    obtain ⟨rfl, rfl⟩ := (show ∀ e e' s s' : ℝ, ((e, y) : Point) = lerp (Q.vtx C.m) (Q.vtx 0) s →
      ((e', y) : Point) = lerp (Q.vtx C.m) (Q.vtx 0) s' → s = s' ∧ e = e' by
        grind) _ _ _ _ e e'
    have hmn : C.m < Q.n := by have := T.hm; omega
    have hsucc : (C.m + 1) % Q.n = 0 := by rw [T.hm, Nat.mod_self]
    obtain ⟨ε₀, hε₀, hcross⟩ := auto cross_sides
    set ε := min (ε₀ / 2) (min ((b₁ - a₁) / 2) ((b₂ - b₁) / 2)) with hεd
    have hε0 : 0 < ε := lt_min (by linarith) (lt_min (by linarith [hc₁.lt]) (by linarith [hc₂.lt]))
    have hε1 : ε < ε₀ := by have := min_le_left (ε₀ / 2) (min ((b₁ - a₁) / 2) ((b₂ - b₁) / 2)); linarith
    have hε2 : ε < b₁ - a₁ := by
      grind
    have hε3 : ε < b₂ - b₁ := by
      grind
    have hl := hc₁.open_mem (b₁ - ε) (by linarith) (by linarith)
    have hr := hc₂.open_mem (b₁ + ε) (by linarith) (by linarith)
    grind
  rcases lt_trichotomy a₁ a₂ with h | h | h
  · have hb₁a₂ : b₁ ≤ a₂ := by
      by_contra hlt; push Not at hlt
      exact hc₂.left_not (hc₁.open_mem a₂ h hlt)
    grind
  · subst h
    rcases lt_trichotomy b₁ b₂ with h' | h' | h'
    · exact absurd (hc₂.open_mem b₁ hc₁.lt h') hc₁.right_not
    · grind
    · exact absurd (hc₁.open_mem b₂ hc₂.lt h') hc₂.right_not
  · have hb₂a₁ : b₂ ≤ a₁ := by
      by_contra hlt; push Not at hlt
      exact hc₁.left_not (hc₂.open_mem a₁ h hlt)
    grind

/-- **The pieces** of a chain family: the interior chords of `Q` inside its chords. -/
def pieces (Q : Polygon) (F₀ : Set (Set Point)) : Set (Set Point) :=
  {d | d ∈ Q.interiorModel.Adm ∧ ∃ c ∈ F₀, d ⊆ c}

/-- **The pieces form a chord family of the interior model.** -/
theorem chordFamily_pieces (T : Top Q C) {F₀ : Set (Set Point)}
    (hF₀ : C.model.ChordFamily C.P F₀) (hQ : Q.Simple)
    (hh : (Q.vtx C.m).2 ≠ (Q.vtx 0).2) :
    Q.interiorModel.ChordFamily Q (pieces Q F₀) ∧ (pieces Q F₀).ncard ≤ F₀.ncard := by
  classical
  -- the chosen chord of a piece
  have_hch
  have hinj : Set.InjOn f (pieces Q F₀) := by
    intro d₁ h₁ d₂ h₂ e
    obtain ⟨y, a, b, hc, -, hcab⟩ := hF₀.2.1 (hf d₁ h₁)
    have s1 := hfd d₁ h₁
    have s2 := hfd d₂ h₂
    rw [← e] at s2
    rw [hcab] at s1 s2
    exact one_piece hQ T hh hc h₁.1 h₂.1 s1 s2
  refine ⟨⟨Set.Finite.of_finite_image (auto hF₀.1.subset) hinj, fun d hd => hd.1, fun d hd => ?_⟩, ?_⟩
  · obtain ⟨c, hc, hdc⟩ := hd.2
    obtain ⟨h, hh', a, b, rfl⟩ := hF₀.2.2 c hc
    obtain ⟨y', a', b', hc', rfl⟩ := hd.1
    refine ⟨h, by rw [← T.hP]; omega, a', b', ?_⟩
    rw [show y' = (C.P.vtx h).2 from (hdc (show ((a', y') : Point) ∈ hseg y' a' b' from ⟨rfl, le_rfl, hc'.lt.le⟩)).1, T.hP]
  · exact auto Set.ncard_le_ncard_of_injOn f _ hinj hF₀.1
