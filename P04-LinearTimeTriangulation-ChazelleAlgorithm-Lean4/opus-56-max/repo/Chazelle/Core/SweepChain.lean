module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepEvent
public import Chazelle.Core.FactsTie

/-!
# The sweep (WP-D), part 8: chains of chords (lemma (E) without uniqueness)

At a walk vertex two chords of an admissible family can be attached at one position (a *tie*,
`FactsTie`): one goes east, one goes west, and one region lies on the same side of both (the
*middle* region, which faces no walk position near the vertex).  A region of `F₂⁺` above a fused
chord can therefore be a middle region at the `C₂` end of that chord, and its label must be found
further along the chain of collinear chords through the tie.

* `SideOf`: the region containing the points just on one side (`ρ = 1`: above, `ρ = -1`: below)
  of every point of a chord in the domain.
* `off_step`, `chord_bound`: the arithmetic of offsets behind the planarity argument: the
  positions facing a region on one side of a chord lie beyond the chord in walk order.
* `local_step`: at a position of the right stretch, the side of a fused chord is faced (and then
  carries a label), or the position is a tie whose other chord continues the chain.
* `half_walk`: walking along the chain in one direction gives a label or a bound.
* `label_side_gen` (**lemma (E)**): the labels of the region on the side `ρ` of a fused chord
  `e ⊆ c ∈ S₂` attached in the right stretch are the region on the side `ρ` of `c`.
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (sideInArc sideLeft freeIn regionsIn sideKey_inj)
open Chazelle.Visibility (rayPt rayPt_fst rayPt_snd)
open Chazelle.Jordan (offset)
open Chazelle.Geometry (lerp)
open WalkEmbed

namespace Sweep

/-! ## Sides of a chord -/

variable {M : Model} {c U U' e f G V D c' f' : Set Point} {F S₂ : Set (Set Point)}
  {ρ g L oF oN ox θ t dir tn tf r : ℝ} {z a b : Point} {p pn pf d : ℕ}

/-- `U` contains the points just on the side `ρ` (`1`: above, `-1`: below) of every point of the
chord `c` in the domain. -/
def _root_.Chazelle.Core.Model.SideOf (M : Model) (ρ : ℝ) (c U : Set Point) : Prop :=
  ∀ z ∈ c, z ∈ M.D → ∀ᶠ δ in 𝓝[>] 0, ((z.1, z.2 + ρ * δ)) ∈ U

theorem sideOf_one_iff : M.SideOf 1 c U ↔ M.AboveOf c U := by
  unfold Core.Model.SideOf Model.AboveOf; simp

theorem sideOf_neg_one_iff :
    M.SideOf (-1) c U ↔ M.BelowOf c U := by
  unfold Core.Model.SideOf Model.BelowOf; simp [sub_eq_add_neg]

/-- Two regions on the same side of a chord (with a point in the domain) are equal. -/
theorem sideOf_eq
    (hU : U ∈ M.regions F) (hU' : U' ∈ M.regions F) (h : M.SideOf ρ c U) (h' : M.SideOf ρ c U')
 (hz : z ∈ c) (hzD : z ∈ M.D) : U = U' :=
  region_eq_of_side hU hU' (h z hz hzD) (h' z hz hzD)

/-- A region on the side `ρ` of a horizontal chord contains the points just left of the chord
directed so that `ρ` is on its left. -/
theorem left_of_side (hρ : ρ = 1 ∨ ρ = -1)
    (h : M.SideOf ρ c U) (hab : a.2 = b.2) (hmid : lerp a b (1 / 2) ∈ c)
    (hmidD : lerp a b (1 / 2) ∈ M.D) (hpos : 0 < ρ * (b.1 - a.1)) :
    ∀ᶠ δ in 𝓝[>] 0, offset a b (1 / 2) δ ∈ U := by
  refine (eventually_mul_pos (auto h) hpos).mono fun δ hδ => ?_
  rw [offset_mid_ab hab]
  grind

/-! ## Offsets along a chain -/

/-- Offsets of a key outside a closed cyclic arc. -/
theorem off_not_arc {n a b x : ℝ} (hg : 0 ≤ g) (hgn : g < n) (ha0 : 0 ≤ a) (han : a < n)
    (hb0 : 0 ≤ b) (hbn : b < n) (hx0 : 0 ≤ x) (hxn : x < n) (hab : a ≠ b) (hxa : x ≠ a)
    (hxb : x ≠ b) (h : ¬ sideInArc a b x) :
    (off n g a < off n g b → off n g x < off n g a ∨ off n g b < off n g x) ∧
    (off n g b < off n g a → off n g b < off n g x ∧ off n g x < off n g a) := by
  grind [sideInArc, off]

/-- **One step along a chain** (arithmetic).  With `θ = 1`, the key `x` is outside the closed
arc from the far end `F` to the near end `N`; with `θ = -1`, outside the arc from `N` to `F`.
If `x` is in the stretch `(0, L)`, the near end is in the stretch and `x` is beyond the far end
(or the far end is outside the stretch), then `x` is beyond the near end. -/
theorem off_step (hθ : θ = 1 ∨ θ = -1)
    (h1 : θ = 1 → (oF < oN → ox < oF ∨ oN < ox) ∧ (oN < oF → oN < ox ∧ ox < oF))
    (h2 : θ = -1 → (oN < oF → ox < oN ∨ oF < ox) ∧ (oF < oN → oF < ox ∧ ox < oN))
    (hNF : oN ≠ oF) (hx0 : 0 < ox) (hxL : ox < L) (hN0 : 0 < oN) (hNL : oN < L)
    (hpre : 0 < θ * (ox - oF) ∨ L ≤ oF ∨ oF ≤ 0) : 0 < θ * (ox - oN) := by
  rcases hθ with rfl | rfl
  all_goals grind

/-! ## Faced sides and middle regions at an attachment -/

/-- The faced side of a chord at an attachment: if the chord goes in direction `dir` from the
point of the position, the side `-dir` is faced just after and the side `dir` just before. -/
def FacedSide (M : Model) (p : ℕ) (t ρ dir : ℝ) (U : Set Point) : Prop :=
  (ρ * dir = -1 → AfterFaces M p t U) ∧ (ρ * dir = 1 → BeforeFaces M p t U)

section
variable (hM : WalkAx M) (hc : c ∈ M.Adm) (hA : M.W.SideAttach c p t)
include hM hc hA

/-- A point of an attached admissible chord in the domain. -/
theorem exists_mem_dom : ∃ z ∈ c, z ∈ M.D := by
  obtain ⟨e, -, -, hce, hopen, -⟩ := hM.attach_other_end hc hA
  refine ⟨lerp (M.W.sidePt p t) e (1 / 2), ?_, by grind⟩
  grind [segment]

/-- An attached admissible chord is not vertical: it does not lie on both sides of the point of
its attachment. -/
theorem dir_not_both
    (h1 : ∀ z ∈ c, (M.W.sidePt p t).1 ≤ z.1)
    (h2 : ∀ z ∈ c, z.1 ≤ (M.W.sidePt p t).1) : False := by
  obtain ⟨w, hwne, hwy, hce, -⟩ := hM.attach_other_end hc hA
  have hw : w ∈ c := by rw [hce]; exact Geometry.right_mem_segment _ _
  grind

end

/-- **The regions at an attachment.**  For a chord `e` of a chord family of a good model,
attached at `(p, t)` and going in direction `dir` from its point, and the region `U` on its side
`ρ`:
* if no other chord of the family is attached there, `U` is faced on the side given by
  `FacedSide`;
* if another chord `e'` is attached there (a tie: `t = 0`), then according to the direction of the
  leaving walk edge either `U` is faced as above, or `U` is the middle region, on the same side of
  `e'` (above both chords when the leaving edge goes down, below both when it goes up). -/
theorem faced_or_middle {Q : Polygon} (hGM : M.GoodModel)
    (hFam : M.ChordFamily Q F) (he : e ∈ F)
    (hA : M.W.SideAttach e p t) (hρ : ρ = 1 ∨ ρ = -1)
    (hU : U ∈ M.regions F) (hS : M.SideOf ρ e U)
    (hdir : (dir = 1 ∧ ∀ z ∈ e, (M.W.sidePt p t).1 ≤ z.1) ∨
      (dir = -1 ∧ ∀ z ∈ e, z.1 ≤ (M.W.sidePt p t).1)) :
    ((∀ e' ∈ F, M.W.SideAttach e' p t → e' = e) → FacedSide M p t ρ dir U) ∧
    (∀ e' ∈ F, e' ≠ e → M.W.SideAttach e' p t → t = 0 ∧ (M.wb p).2 ≠ (M.wa p).2 ∧
      ((M.wb p).2 < (M.wa p).2 → (ρ = 1 → M.SideOf ρ e' U) ∧ (ρ = -1 → FacedSide M p t ρ dir U)) ∧
      ((M.wa p).2 < (M.wb p).2 → (ρ = -1 → M.SideOf ρ e' U) ∧ (ρ = 1 → FacedSide M p t ρ dir U))) := by
  have hM := walkAx_of_goodModel hGM
  have hF := hFam.2.1
  obtain ⟨z₀⟩ := exists_mem_dom hM (hF he) hA
  have hn0 : 0 < M.W.n := by have := hA.1; omega
  refine ⟨fun huniq => ?_, fun e' he' hne hA' => ?_⟩
  · -- a unique attachment: `UpSideSpec`
    obtain ⟨U', V', hU', hV', -, ⟨δ, hδ, hfac⟩, hleft, hright⟩ :=
      upSide M Q F hGM hFam e he p t hA huniq
    rw [show Geometry.lerp (M.wa p) (M.wb p) t = M.W.sidePt p t from rfl] at hleft hright
    have hafter : AfterFaces M p t U' := ⟨δ, hδ, fun s h0 h1 h2 =>
      auto (hfac p (t + s) hA.1 (by linarith [hA.2.1]) h2).1⟩
    have hbefore : BeforeFaces M p t V' := by
      refine ⟨min δ 1, lt_min hδ one_pos, fun ht s h0 h1 h2 => ?_, fun ht s h0 h1 => ?_⟩
      · have h1' : s < δ := lt_of_lt_of_le h1 (min_le_left _ _)
        exact auto (hfac p (t - s) hA.1 (by linarith) (by linarith [hA.2.2.1])).2
      subst ht
      have h1' : s < δ := lt_of_lt_of_le h1 (min_le_left _ _)
      have h1'' : s < 1 := by grind
      refine (hfac _ (1 - s) (Nat.mod_lt _ hn0) (by linarith) (by linarith)).2 ?_
      rcases Nat.eq_zero_or_pos p with hp0 | hp0
      · subst hp0
        right
        rwd [show (0 + M.W.n - 1) % M.W.n = M.W.n - 1 by
          rw [auto Nat.mod_eq_of_lt]; omega,
          Nat.cast_sub]
        grind
      · left
        rwd [prev_mod hA.1 hp0, Nat.cast_sub]
        grind
    rcases hdir with ⟨rfl, hd⟩ | ⟨rfl, hd⟩
    · obtain ⟨hb⟩ := hleft hd
      refine ⟨fun h => ?_, fun h => ?_⟩
      all_goals grind [sideOf_neg_one_iff, sideOf_eq, sideOf_one_iff]
    · obtain ⟨ha⟩ := hright hd
      refine ⟨fun h => ?_, fun h => ?_⟩
      all_goals grind [sideOf_neg_one_iff, sideOf_eq, sideOf_one_iff]
  · -- a tie
    have hne' := Ne.symm hne
    have hnot2 : ∀ {c : Set Point}, c ∈ F → M.W.SideAttach c p t →
        (∀ z ∈ c, (M.W.sidePt p t).1 ≤ z.1) → (∀ z ∈ c, z.1 ≤ (M.W.sidePt p t).1) → False :=
      fun hc hAc h1 h2 => auto dir_not_both hM (hF hc)
    obtain ⟨ce, cw, hce, hcw, hAe, hAw, hE, hW, hrole⟩ : ∃ ce cw, ce ∈ F ∧ cw ∈ F ∧
        M.W.SideAttach ce p t ∧ M.W.SideAttach cw p t ∧
        (∀ z ∈ ce, (M.W.sidePt p t).1 ≤ z.1) ∧ (∀ z ∈ cw, z.1 ≤ (M.W.sidePt p t).1) ∧
        ((dir = 1 ∧ ce = e ∧ cw = e') ∨ (dir = -1 ∧ cw = e ∧ ce = e')) := by
      rcases hM.tie_pair hF he he' hne' hA hA' with ⟨h1⟩ | ⟨h1⟩
      all_goals grind
    obtain ⟨ht0, hhor, -⟩ := hM.tie_shape hF hce hcw hAe hAw hE hW
    refine ⟨ht0, hhor, fun hdown => ?_, fun hup => ?_⟩
    · obtain ⟨-, U₁, V₁, R, hU₁, hV₁, hR, hbU, hbV, haRe, haRw, ⟨δ₁⟩,
        ⟨δ₂⟩, -⟩ := hM.tie_down hF hFam.1 hce hcw hAe hAw hE hW hdown
      subst ht0
      refine ⟨fun hρ1 => ?_, fun hρ1 => ?_⟩
      · subst hρ1
        grind [sideOf_one_iff, sideOf_eq]
      · subst hρ1
        rcases hrole with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩
        all_goals grind [FacedSide, AfterFaces, sideOf_neg_one_iff, sideOf_eq, BeforeFaces]
    · obtain ⟨-, U₁, V₁, R, hU₁, hV₁, hR, haU, haV, hbRe, hbRw, ⟨δ₁⟩,
        ⟨δ₂⟩, -⟩ := hM.tie_up hF hFam.1 hce hcw hAe hAw hE hW hup
      subst ht0
      refine ⟨fun hρ1 => ?_, fun hρ1 => ?_⟩
      · subst hρ1
        grind [sideOf_neg_one_iff, sideOf_eq]
      · subst hρ1
        rcases hrole with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩
        all_goals grind [FacedSide, AfterFaces, sideOf_eq, sideOf_one_iff, BeforeFaces]

/-! ## Bounds along a chain -/

/-- The positions inside walk edges, not cuts, facing `G`, with offset (from `g`) in `(0, L)`, lie
beyond the offset `o` in the direction `θ`. -/
def Bound (M : Model) (F : Set (Set Point)) (G : Set Point) (g L θ o : ℝ) : Prop :=
  ∀ p t, p < M.W.n → t ∈ Ioo 0 1 → ¬ M.IsCut F (p + t) → M.Faces p t G →
    0 < off M.W.n g (p + t) → off M.W.n g (p + t) < L → 0 < θ * (off M.W.n g (p + t) - o)

/-- **The bound across one chord.**  Let `f ∈ F` be attached at a near position `N` and a far
position `Fr` (distinct points), `G` on its side `ρ`, oriented by `θ` (`G` is on the left of `f`
directed from `Fr` to `N` if `θ = 1`, from `N` to `Fr` if `θ = -1`).  If the near offset is in
`(0, L)` and every position facing `G` is beyond the far offset (or the far offset is outside
`(0, L)`), then every position facing `G` is beyond the near offset. -/
theorem chord_bound (hM : WalkAx M) (hF : F ⊆ M.Adm)
 (hf : f ∈ F) (hN : M.W.SideAttach f pn tn)
    (hFr : M.W.SideAttach f pf tf) (hNF : M.W.sidePt pn tn ≠ M.W.sidePt pf tf)
    (hρ : ρ = 1 ∨ ρ = -1) (hG : G ∈ M.regions F) (hS : M.SideOf ρ f G)
 (hθ : θ = 1 ∨ θ = -1)
    (hori : 0 < θ * ρ * ((M.W.sidePt pn tn).1 - (M.W.sidePt pf tf).1))
    (hg0 : 0 ≤ g) (hgn : g < M.W.n) (hN0 : 0 < off M.W.n g (pn + tn))
    (hNL : off M.W.n g (pn + tn) < L)
    (hpre : ∀ p t, p < M.W.n → t ∈ Ioo 0 1 → ¬ M.IsCut F (p + t) →
      M.Faces p t G → 0 < off M.W.n g (p + t) → off M.W.n g (p + t) < L →
      0 < θ * (off M.W.n g (p + t) - off M.W.n g (pf + tf)) ∨ L ≤ off M.W.n g (pf + tf) ∨
        off M.W.n g (pf + tf) ≤ 0) :
    Bound M F G g L θ (off M.W.n g (pn + tn)) := by
  intro p t hp ht hnc hfG h0 hL
  obtain ⟨kN0, kNn⟩ := Corr.key_mem hN.1 hN.2.1 hN.2.2.1
  obtain ⟨kF0, kFn⟩ := Corr.key_mem hFr.1 hFr.2.1 hFr.2.2.1
  obtain ⟨kx0, kxn⟩ := Corr.key_mem hp ht.1.le ht.2
  have hkNF := WalkAx.key_ne_of_pt_ne hN hFr hNF
  have hxN : p + t ≠ pn + tn := fun h => hnc ⟨f, hf, pn, tn, hN, h⟩
  have hxF : p + t ≠ pf + tf := fun h => hnc ⟨f, hf, pf, tf, hFr, h⟩
  obtain ⟨hfseg, hy, hopen, -⟩ := hM.attach_seg (hF hf) hN hFr hNF
  have hmid : lerp (M.W.sidePt pn tn) (M.W.sidePt pf tf) (1 / 2) ∈ f := by
    rw [hfseg]; exact auto Geometry.lerp_mem_segment
  have hmidD := hopen (1 / 2) ⟨by norm_num, by norm_num⟩
  have hsym : lerp (M.W.sidePt pf tf) (M.W.sidePt pn tn) (1 / 2) =
      lerp (M.W.sidePt pn tn) (M.W.sidePt pf tf) (1 / 2) := by
    apply Geometry.point_ext <;> simp [Geometry.lerp] <;> ring
  refine off_step hθ (fun hθ1 => ?_) (fun hθ1 => ?_) (fun h => hkNF (off_inj hg0 hgn kN0 kNn kF0 kFn h)) h0 hL hN0 hNL
    (auto hpre p t)
  · subst hθ1
    exact (off_not_arc hg0 hgn kF0 kFn kN0 kNn kx0 kxn (Ne.symm hkNF) hxF hxN fun hin =>
        hM.not_left_of_after hF hf hFr hN (Ne.symm hNF) hG hp ht hin hfG (left_of_side hρ hS hy.symm
          (by rwa [hsym]) (by rwa [hsym]) (by linarith)))
  · subst hθ1
    exact off_not_arc hg0 hgn kN0 kNn kF0 kFn kx0 kxn hkNF hxN hxF fun hin =>
        hM.not_left_of_after hF hf hN hFr hNF hG hp ht hin hfG (left_of_side hρ hS hy hmid
          hmidD (by linarith))

/-! ## Junction facts for the chains -/

section JunctionFacts

variable (J : Merge.Junction)

section
variable (hP : J.P.Simple) (hS₂ : S₂ ⊆ J.right.augChords) (hS₂f : S₂.Finite)
  (hd : d < J.rL1 + J.rL2) (ht0 : 0 ≤ t) (ht1 : t < 1)
include hP hS₂ hS₂f hd ht0 ht1

/-- **`RLabel` from the positions just after a position of the right stretch.** -/
theorem rlabel_after
    (hW : AfterFaces J.whole.model
      ((6 + J.whole.tpos J.m₁ + d) % J.whole.model.W.n) t G)
    (hW₂ : AfterFaces J.right.model
      ((6 + J.right.tpos 0 + dq J.rL1 J.rδ d) % J.right.model.W.n) t V) :
    J.RLabel S₂ G V := by
  have_hC_2
  have hs3 : t + s < 1 := by linarith [lt_of_lt_of_le hs.2 (min_le_right _ _)]
  refine ⟨d, hd, t + s, ⟨by linarith [hs.1], hs3⟩, ?_, h1 s hs.1 (lt_of_lt_of_le hs.2 ((min_le_left _ _).trans (min_le_left _ _))) hs3, h2 s hs.1 (lt_of_lt_of_le hs.2 ((min_le_left _ _).trans (min_le_right _ _))) hs3⟩
  rwa [← add_assoc]

/-- **`RLabel` from the positions just before a position of the right stretch.** -/
theorem rlabel_before
    (hsec : t = 0 → d ≠ 0 ∧ d ≠ J.rL1)
    (hW : BeforeFaces J.whole.model
      ((6 + J.whole.tpos J.m₁ + d) % J.whole.model.W.n) t G)
    (hW₂ : BeforeFaces J.right.model
      ((6 + J.right.tpos 0 + dq J.rL1 J.rδ d) % J.right.model.W.n) t V) :
    J.RLabel S₂ G V := by
  have hC := auto corr_right0 J
  obtain ⟨δ, hδ, h1a, h1b⟩ := hW
  obtain ⟨δ₂, hδ₂, h2a, h2b⟩ := hW₂
  rcases ht0.lt_or_eq with htpos | ht00
  · obtain ⟨s, hnc, hs⟩ := ((eventually_not_cut_before hC.hM hC.hF hC.hfin
      ((((6 + J.whole.tpos J.m₁ + d) % J.whole.model.W.n : ℕ)) + t)).and
      (Ioo_mem_nhdsGT (show 0 < min (min δ δ₂) t from
        lt_min (lt_min hδ hδ₂) htpos))).exists
    have hs3 : s < t := lt_of_lt_of_le hs.2 (min_le_right _ _)
    refine ⟨d, hd, t - s, ⟨by linarith, by linarith [hs.1]⟩, ?_, h1a htpos s hs.1 (lt_of_lt_of_le hs.2 ((min_le_left _ _).trans (min_le_left _ _))) hs3,
      h2a htpos s hs.1 (lt_of_lt_of_le hs.2 ((min_le_left _ _).trans (min_le_right _ _))) hs3⟩
    rwa [show ((((6 + J.whole.tpos J.m₁ + d) % J.whole.model.W.n : ℕ)) + (t - s)) =
      (((6 + J.whole.tpos J.m₁ + d) % J.whole.model.W.n : ℕ)) + t - s by ring]
  · subst ht00
    obtain ⟨hd0, -⟩ := hsec rfl
    set_P_2
    set P' := (P + J.whole.model.W.n - 1) % J.whole.model.W.n with hP'def
    have hPm : (6 + J.whole.tpos J.m₁ + (d - 1)) % J.whole.model.W.n = P' := by
      rw [hP'def, hPdef, mod_pred_mod hC.n_pos _ (show 1 ≤ d by omega)]
    obtain ⟨s, hnc, hs⟩ := ((eventually_not_cut_before hC.hM hC.hF hC.hfin
      (((P' : ℕ)) + 1)).and
      (Ioo_mem_nhdsGT (show 0 < min (min δ δ₂) 1 from
        lt_min (lt_min hδ hδ₂) one_pos))).exists
    have hs3 : s < 1 := lt_of_lt_of_le hs.2 (min_le_right _ _)
    refine ⟨d - 1, by omega, 1 - s, ⟨by linarith, by linarith [hs.1]⟩, ?_, ?_, ?_⟩
    · rwa [hPm, show ((P' : ℕ)) + (1 - s) = ((P' : ℕ)) + 1 - s by ring]
    · rw [hPm]; exact h1b rfl s hs.1 (lt_of_lt_of_le hs.2 ((min_le_left _ _).trans (min_le_left _ _)))
    · rw [show (6 + J.right.tpos 0 + dq J.rL1 J.rδ (d - 1)) % J.right.model.W.n =
        ((6 + J.right.tpos 0 + dq J.rL1 J.rδ d) % J.right.model.W.n +
          J.right.model.W.n - 1) % J.right.model.W.n by
          rw [show dq J.rL1 J.rδ (d - 1) = dq J.rL1 J.rδ d - 1 by
              have := (hsec rfl).2; unfold dq; split_ifs <;> omega, mod_pred_mod hC.n₂_pos _ (by unfold dq; split_ifs <;> omega)]]; exact h2b rfl s hs.1 (lt_of_lt_of_le hs.2 ((min_le_left _ _).trans (min_le_right _ _)))

end

/-- **The shared vertex is outside the right stretch** (in offsets). -/
theorem off_shared_out (hP : J.P.Simple)
    (hS₂ : S₂ ⊆ J.right.augChords) (hS₂f : S₂.Finite)
    (hp : p < J.whole.model.W.n) (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hv : J.whole.model.W.sidePt p t = J.shared) :
    ¬ (0 < off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (p + t) ∧
      off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (p + t) <
        ((J.rL1 + J.rL2 : ℕ))) := by
  rintro ⟨h0, hL⟩
  have hC := auto corr_right0 J
  obtain ⟨hpd, hoff⟩ := auto hC.decomp
  set d := dOf J.whole.model.W.n (6 + J.whole.tpos J.m₁) p with hddef
  rw [hoff] at h0 hL
  have hdL : d < J.rL1 + J.rL2 := by
    have_d_2
    exact_mod_cast this
  have hpt := hC.sidePt_eq hdL t
  rw [hpd] at hpt
  rw [hpt] at hv
  apply hC.noV _ (Nat.mod_lt _ hC.n₂_pos) t ht0 ht1
  · rw [auto hC.off_M₂]
    have : (d : ℝ) ≤ dq J.rL1 J.rδ d := by exact_mod_cast (by unfold dq; split_ifs <;> omega)
    linarith
  · rw [auto hC.off_M₂]
    have h2 : ((dq J.rL1 J.rδ d : ℕ)) + 1 ≤ ((J.rL1 + J.rδ + J.rL2 : ℕ) : ℝ) := by
      exact_mod_cast (by
          have := hC.dq_lt hdL; have := hC.hL₂; unfold dq at *; split_ifs at * <;> omega)
    push_cast at h2 ⊢
    linarith
  · rw [hv]; exact (right_vtx0 J).symm

/-- A point of a segment off a set containing its open part, other than its start, is its end. -/
theorem seg_end (hz : z ∈ Chazelle.segment a b) (hzD : z ∉ D)
    (hopen : ∀ s ∈ Ioo 0 1, lerp a b s ∈ D) (hza : z ≠ a) : z = b := by
  obtain_s_4
  rcases hs0.lt_or_eq with hs0 | hs0
  · rcases hs1.lt_or_eq with hs1 | hs1
    · exact absurd (hopen s ⟨hs0, hs1⟩) hzD
    · rw [hs1, Geometry.lerp_one]
  · exact absurd (by rw [← hs0, Geometry.lerp_zero]) hza

/-- Two chords of `S₂` containing one chord of `F₂⁺` are equal. -/
theorem s2_eq_of_sub (hS₂ : S₂ ⊆ J.right.augChords)
 (hc : c ∈ S₂) (hc' : c' ∈ S₂) (he : e ∈ J.whole.augChords)
    (hec : e ⊆ c) (hec' : e ⊆ c') : c = c' := by
  obtain ⟨y₁, a₁, b₁, hH₁, -, rfl⟩ := he
  obtain ⟨y, a, b, hH, -, hcdef, -⟩ := Merge.augChords_spec (hS₂ hc)
  obtain ⟨y', a', b', hH', -, hc'def, -⟩ := Merge.augChords_spec (hS₂ hc')
  have hab := hH₁.lt
  have hm : (((a₁ + b₁) / 2, y₁) : Point) ∈ Visibility.hseg y₁ a₁ b₁ :=
    ⟨rfl, by linarith, by linarith⟩
  have hmc := hec hm
  have hmc' := hec' hm
  rw [hcdef] at hmc hec ⊢
  rw [hc'def] at hmc' hec' ⊢
  have hl := hec (show ((a₁, y₁) : Point) ∈ Visibility.hseg y₁ a₁ b₁ from ⟨rfl, le_rfl, hab.le⟩)
  have hr := hec (show ((b₁, y₁) : Point) ∈ Visibility.hseg y₁ a₁ b₁ from ⟨rfl, hab.le, le_rfl⟩)
  rcases Chain.hchordIn_inter hH hH' hmc hmc' with ⟨rfl, rfl, rfl⟩ | ⟨h1, -⟩
  · rfl
  · exfalso
    obtain ⟨-, hl1, -⟩ := hl
    obtain ⟨-, -, hr1⟩ := hr
    rcases h1 with h1 | h1 <;> have := congrArg Prod.fst h1 <;> simp only at this <;> linarith

end JunctionFacts

/-! ## The local step at a position of the right stretch -/

section Local

variable (J : Merge.Junction)

end Local

/-! ## Walking along a chain -/

section Walk

variable (J : Merge.Junction)

/-- The chords of `F` with a point beyond `q` in the direction of decreasing `κ x`. -/
def beyond (F : Set (Set Point)) (κ : ℝ) (q : Point) : Set (Set Point) :=
  {h | h ∈ F ∧ ∃ z ∈ h, 0 < κ * (q.1 - z.1)}

/-- Opposite directions of the two chords of a tie. -/
theorem tie_opposite (hM : WalkAx M) (hF : F ⊆ M.Adm)
 (hf : f ∈ F) (hf' : f' ∈ F) (hne : f' ≠ f)
    (hA : M.W.SideAttach f p t) (hA' : M.W.SideAttach f' p t) (ha : a ∈ f)
    (hb : b ∈ f') (ha1 : a.1 ≠ (M.W.sidePt p t).1) (hb1 : b.1 ≠ (M.W.sidePt p t).1) :
    (a.1 - (M.W.sidePt p t).1) * (b.1 - (M.W.sidePt p t).1) < 0 := by
  rcases hM.attach_dir (hF hf) hA with h | h <;> rcases hM.attach_dir (hF hf') hA' with h' | h'
  · exact absurd (auto hM.attach_east_unique) hne
  · have := lt_of_le_of_ne (h a ha) (Ne.symm ha1)
    have := lt_of_le_of_ne (h' b hb) hb1
    nlinarith
  · have := lt_of_le_of_ne (h a ha) ha1
    have := lt_of_le_of_ne (h' b hb) (Ne.symm hb1)
    nlinarith
  · exact absurd (auto hM.attach_west_unique) hne

/-- A sign making a nonzero quantity positive. -/
theorem exists_sign (hρ : ρ = 1 ∨ ρ = -1) (hr : r ≠ 0) :
    ∃ θ, (θ = 1 ∨ θ = -1) ∧ 0 < θ * ρ * r := by
  rcases lt_or_gt_of_ne hr with h | h <;> rcases hρ with rfl | rfl
  · exact ⟨-1, Or.inr rfl, by linarith⟩
  · exact ⟨1, Or.inl rfl, by linarith⟩
  · exact ⟨1, Or.inl rfl, by linarith⟩
  · exact ⟨-1, Or.inr rfl, by linarith⟩
