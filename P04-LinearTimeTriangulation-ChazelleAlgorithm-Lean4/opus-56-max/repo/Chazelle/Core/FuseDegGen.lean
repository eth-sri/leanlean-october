module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.WalkEmbed

/-!
# The degree of the revised fusion, part 1: exit chords seen from the walk (general models)

Facts about one admissible family `F` of a model with the walk axioms, used to bound degrees by
walk combinatorics.

* `sep_false`: a region cannot face the walk on both sides of one of its chords' key pairs.
* `faced_after`, `faced_before`: the positions just after the start (before the end) of an arc
  face its region.
* `one_chord_interior`: at a position inside a walk edge at most one chord is attached.
* `sides_single`: if `e` is the only chord at one of its attachments, a region touching `e` is
  faced just after or just before that attachment.
* `edge_two`: at most two exit chords of a region are attached inside one walk edge (the
  *wall-gap* argument of the review).
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (sideInArc sideLeft sideLeftOf sideCcw sideCross sideDot TouchesIn freeIn regionsIn)
open Chazelle.Geometry (lerp)

namespace FuseDeg

variable {F : Set (Set Point)} {c R c' e Sg X Y d Up Dn dE dW e' A D : Set Point} {pa pb p p' : ℕ}
  {ta tb t t' l r s τ τ' h x₀ x₁ σ x : ℝ} {q a' b' v u qE qW z w y : Point}

variable {M : Model}

/-- The exit chords of a region. -/
def exits (M : Model) (F : Set (Set Point)) (R : Set Point) : Set (Set Point) :=
  {c | c ∈ F ∧ TouchesIn M.D c R}

/-- A region is faced just after the key `k`. -/
def FacedAfter (M : Model) (R : Set Point) (p : ℕ) (t : ℝ) : Prop :=
  ∀ᶠ s in 𝓝[>] 0, M.Faces p (t + s) R

/-- A region is faced just before the key `k`. -/
def FacedBefore (M : Model) (R : Set Point) (p : ℕ) (t : ℝ) : Prop :=
  ∀ᶠ s in 𝓝[>] 0, M.Faces p (t - s) R

/-- **A region is on one side of each chord**: it cannot face positions on both sides of the two
attachments of a chord. -/
theorem sep_false (hM : WalkAx M) (hc : c ∈ F)
    (hcA : c ∈ M.Adm) (hA : M.W.SideAttach c pa ta)
    (hB : M.W.SideAttach c pb tb) (hAB : M.W.sidePt pa ta ≠ M.W.sidePt pb tb)
    (hR : R ∈ M.regions F) (hp : p < M.W.n) (ht : t ∈ Ioo 0 1)
    (hin : sideInArc (pa + ta) (pb + tb) (p + t)) (hf : M.Faces p t R) (hp' : p' < M.W.n)
    (ht' : t' ∈ Ioo 0 1) (hin' : sideInArc (pb + tb) (pa + ta) (p' + t'))
    (hf' : M.Faces p' t' R) : False := by
  obtain ⟨K₁, K₂, hne, ⟨k₁, rfl⟩, ⟨k₂, rfl⟩, hK₁, hK₂⟩ := hM.split hcA hA hB hAB
  obtain ⟨u, hu⟩ := Chazelle.Chain.regionsIn_nonempty hR
  exact hne ((connectedComponentIn_eq ((hM.region_subset_of_sector hc hR hp ht hf (hK₁ p hp t ht.1.le ht.2 hin)) hu)).trans (connectedComponentIn_eq ((hM.region_subset_of_sector hc hR hp' ht' hf' (hK₂ p' hp' t' ht'.1.le ht'.2 hin')) hu)).symm)

/-- The keys just before the end of an interval are inside it. -/
theorem eventually_before_end (_hlr : l ≠ r) :
    ∀ᶠ ε in 𝓝[>] 0, sideInArc l r (r - ε) := by
  unfold sideInArc
  split_ifs with h
  · filter_upwards_self_mem_nhdsWithin_3
  · filter_upwards_self_mem_nhdsWithin_2

section
variable (hp : p < M.W.n)
include hp

theorem faced_after
    (ht : 0 ≤ t) (ht1 : t < 1) (harc : M.IsArc F R (p + t) r) (hne : p + t ≠ r) :
    FacedAfter M R p t := by
  filter_upwards [WalkAx.exists_pos_after ht ht1, WalkAx.eventually_after_start hne]
    with s h1 h2
  exact auto harc.2.2.2.2.2.2 p (t + s) hp h1.1 h1.2

theorem faced_before
    (ht : 0 < t) (ht1 : t < 1) (harc : M.IsArc F R l (p + t)) (hne : l ≠ p + t) :
    FacedBefore M R p t := by
  filter_upwards [eventually_before_end hne, Ioo_mem_nhdsGT ht] with s h1 h2
  refine harc.2.2.2.2.2.2 p (t - s) hp (by grind) (by grind) ?_
  grind

end

/-! ## Chords at one position -/

section
variable (hM : WalkAx M)
include hM

/-- An attached admissible chord from the point `a` in the horizontal direction of `x`. -/
theorem sameDir_eq (hc : c ∈ M.Adm) (hc' : c' ∈ M.Adm)
 (hA : M.W.SideAttach c p t) (hA' : M.W.SideAttach c' p' t')
    (hpt : M.W.sidePt p t = M.W.sidePt p' t')
    (hdir : ∀ q q', q ∈ c → q' ∈ c' → q ≠ M.W.sidePt p t → q' ≠ M.W.sidePt p t →
      ((M.W.sidePt p t).1 < q.1 ↔ (M.W.sidePt p t).1 < q'.1)) : c = c' := by
  obtain ⟨e₁, hce₁, hne₁, hy₁⟩ := hM.chord_from hc hA
  obtain ⟨e₂, hce₂, hne₂, hy₂, hop₂, hD₂⟩ := hM.chord_from hc' hA'
  rw [← hpt] at hce₂ hne₂ hy₂ hop₂
  set a := M.W.sidePt p t
  have key : ∀ {f f' : Point},
      (∀ s ∈ Ioo 0 1, lerp a f s ∈ M.D) → f' ∉ M.D → f.2 = a.2 → f'.2 = a.2 →
      ((a.1 < f'.1 ∧ f'.1 < f.1) ∨ (f.1 < f'.1 ∧ f'.1 < a.1)) → False := by
    intro f f' hop hD hf hf' hbtw
    apply hD
    rw [show f' = lerp a f ((f'.1 - a.1) / (f.1 - a.1)) by
        grind]
    apply hop
    rcases_hbtw
    · exact_div_pos
    · exact_div_pos_of_neg_of_neg
  have hsame := hdir e₁ e₂ (by rw [hce₁]; exact Geometry.right_mem_segment _ _)
    (by rw [hce₂]; exact Geometry.right_mem_segment _ _) hne₁ hne₂
  grind

/-- The far point of an attached chord leaves the position into its left sector. -/
theorem sideLeft_far (hc : c ∈ M.Adm)
    (hA : M.W.SideAttach c p t) (hq : q ∈ c) (hqa : q ≠ M.W.sidePt p t) :
    ∀ᶠ s in 𝓝[>] 0, sideLeft M.W p t (lerp (M.W.sidePt p t) q s) := by
  obtain ⟨e₁, hce₁, -⟩ := hM.chord_from hc hA
  obtain ⟨-, -, -, -, r, hr, hl⟩ := hA
  have hqs : ∀ s ∈ Icc 0 1, lerp (M.W.sidePt p t) q s ∈ c := by
    intro s hs
    have hq' := hq
    rw [hce₁] at hq' ⊢
    obtain ⟨u, hu0, hu1, hqu⟩ := Geometry.mem_segment_iff_lerp.1 hq'
    rw [show lerp (M.W.sidePt p t) q s = lerp (M.W.sidePt p t) e₁ (s * u) by
        grind]
    exact Geometry.lerp_mem_segment _ _ (by nlinarith [hs.1]) (by nlinarith [hs.2])
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (show 0 < min 1 (r / dist q
    (M.W.sidePt p t)) from lt_min one_pos (div_pos hr (dist_pos.2 hqa)))] with s hs hs'
  have hs0 : 0 < s := hs
  refine hl _ (by grind) ?_ ?_
  · intro h
    have : lerp (M.W.sidePt p t) q s = lerp (M.W.sidePt p t) q 0 := by grind
    have := Geometry.lerp_injective (Ne.symm hqa) this
    linarith
  · rw [show dist (lerp (M.W.sidePt p t) q s) (M.W.sidePt p t) = s * dist q (M.W.sidePt p t) by
        rw [dist_comm, dist_eq_norm, dist_eq_norm]
        rw [show M.W.sidePt p t - lerp (M.W.sidePt p t) q s = s • (M.W.sidePt p t - q) by
            apply Geometry.point_ext <;> simp [lerp] <;> ring, norm_smul, Real.norm_eq_abs, abs_of_pos hs0, norm_sub_rev]]
    calc s * dist q (M.W.sidePt p t) < r / dist q (M.W.sidePt p t) * dist q (M.W.sidePt p t) :=
          auto mul_lt_mul_of_pos_right _ (dist_pos.2 hqa)
      _ = r := div_mul_cancel₀ _ (dist_pos.2 hqa).ne'

/-- **At a position inside a walk edge at most one chord is attached.** -/
theorem one_chord_interior (hF : F ⊆ M.Adm)
    (hc : c ∈ F) (hc' : c' ∈ F) (ht : 0 < t) (hA : M.W.SideAttach c p t)
    (hA' : M.W.SideAttach c' p t) : c = c' := by
  have ht1 := hA.2.2.1
  have hne := hM.nd p hA.1
  set u := M.W.vtx p
  set v := M.W.vtx ((p + 1) % M.W.n)
  -- the side of a point of a chord leaving the position
  have hside : ∀ d ∈ M.Adm, M.W.SideAttach d p t → ∀ q ∈ d, q ≠ M.W.sidePt p t →
      0 < -((q.1 - (M.W.sidePt p t).1) * (v.2 - u.2)) := by
    intro d hd hAd q hq hqa
    obtain ⟨e₁, hce₁, -, hy₁, -⟩ := hM.chord_from hd hAd
    obtain ⟨s, hs1, hs2⟩ := ((auto sideLeft_far).and self_mem_nhdsWithin).exists
    rw [Chazelle.Chain.sideLeft_edge hne (by grind)] at hs1
    have hs0 : 0 < s := hs2
    have hpt : M.W.sidePt p t = lerp u v t := rfl
    rw [show det u v (lerp (M.W.sidePt p t) q s) =
        s * -((q.1 - (M.W.sidePt p t).1) * (v.2 - u.2)) by
        grind [segment]] at hs1
    exact pos_of_mul_pos_right hs1 hs0.le
  refine sameDir_eq hM (hF hc) (hF hc') hA hA' rfl fun q q' hq hq' hqa hq'a => ?_
  have h1 := hside c (hF hc) hA q hq hqa
  have h2 := hside c' (hF hc') hA' q' hq' hq'a
  constructor
  · intro h
    by_contra h'
    push Not at h'
    rcases h'.lt_or_eq with h'' | h''
    · nlinarith
    grind
  · intro h
    by_contra h'
    push Not at h'
    rcases h'.lt_or_eq with h'' | h''
    · nlinarith
    grind

/-- **A region touching the only chord at an attachment is faced next to it.** -/
theorem sides_single (hF : F ⊆ M.Adm) (hfin : F.Finite)
 (he : e ∈ F) (hA : M.W.SideAttach e p t)
    (hsole : ∀ c' ∈ F, M.W.SideAttach c' p t → c' = e) (hR : R ∈ M.regions F)
    (hRe : TouchesIn M.D e R) :
    (∃ r, M.IsArc F R (p + t) r) ∨ (∃ l, M.IsArc F R l (p + t)) := by
  obtain ⟨U, V, l, r, hU, hV, hUV, harcU, harcV, htouch⟩ := auto hM.attach_face
  obtain ⟨hUe, hVe⟩ := htouch hsole
  obtain ⟨Up, Dn, -, -, -, -, hiff⟩ := chordSides_of_system (hM.sys F hF hfin) he
  have hR' := (hiff R hR).1 hRe
  have hU' := (hiff U hU).1 hUe
  have hV' := (hiff V hV).1 hVe
  rcases hR' with rfl | rfl <;> rcases hU' with rfl | rfl <;> rcases hV' with rfl | rfl <;> grind

/-! ## Two chords at a walk vertex: the wedge -/

/-- Near a point, the chords of a finite admissible family lie on the horizontal line of the
point. -/
theorem chords_off_line (hF : F ⊆ M.Adm) (hfin : F.Finite)
    (a : Point) : ∃ r > 0, ∀ x ∈ ball a r, x.2 ≠ a.2 → x ∉ ⋃₀ F := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (show ∀ᶠ x in 𝓝 a, ∀ c ∈ F, a ∉ c → x ∉ c by
      refine (Filter.eventually_all_finite hfin).2 fun c hc => ?_
      by_cases hac : a ∈ c
      · exact auto Filter.Eventually.of_forall
      · obtain ⟨u, w, -, rfl, -⟩ := hM.ends c (hF hc)
        filter_upwards [(Geometry.isClosed_segment _ _).isOpen_compl.mem_nhds hac] with x hx _ using hx)
  refine ⟨r, hr, fun x hx hxy ⟨c, hc, hxc⟩ => ?_⟩
  by_cases hac : a ∈ c
  · obtain ⟨u, w, -, rfl, huw, -⟩ := hM.ends c (hF hc)
    grind [segment]
  grind

/-- **A sector part of a walk corner is a preconnected free set** when it lies in the left
sector of the walk at a vertex and off the horizontal line of the vertex. -/
theorem sector_side (hF : F ⊆ M.Adm) (hfin : F.Finite)
 (hp : p < M.W.n) (ha' : a' ≠ M.W.vtx p) (hb' : b' ≠ M.W.vtx p)
    (hsub : ∀ X, sideCcw (b' - M.W.vtx p) X (a' - M.W.vtx p) →
      sideCcw (M.W.sideNext p - M.W.vtx p) X (M.W.sidePrev p 0 - M.W.vtx p) ∧ X.2 ≠ 0) :
    ∃ Sg, Chazelle.Jordan.SectorSide (freeIn M.D F)ᶜ Sg a' (M.W.vtx p) b' 1 := by
  set a := M.W.vtx p
  obtain ⟨r₁, hr₁, hcl⟩ := hM.clean p hp 0 le_rfl one_pos
  obtain ⟨r₂, hr₂, hch⟩ := chords_off_line hM hF hfin a
  have hpt : M.W.sidePt p 0 = a := Chazelle.Chain.sidePt_zero _ _
  refine ⟨_, Chazelle.Chain.sideSector ha' hb' (lt_min hr₁ hr₂) fun x hx hxS hl => hxS ?_⟩
  obtain ⟨hw, hne⟩ := hsub (x - a) hl
  have hx1 : x ∈ ball (M.W.sidePt p 0) r₁ := by
    rw [hpt]; exact ball_subset_ball (min_le_left _ _) hx
  refine ⟨by
      grind [sideLeftOf, sideLeft], fun hxF => hch x (ball_subset_ball (min_le_right _ _) hx) (fun h => hne ?_) hxF⟩
  simp only [Prod.snd_sub]; grind

end

/-- Regions meeting both ends of a sector part coincide. -/
theorem sector_regions_eq
    (hSg : Chazelle.Jordan.SectorSide (freeIn M.D F)ᶜ Sg a' v b' 1)
    (hX : X ∈ M.regions F) (hY : Y ∈ M.regions F)
    (hXo : ∀ᶠ s in 𝓝[>] 0, ∀ᶠ δ in 𝓝[>] 0,
      Chazelle.Jordan.offset a' v (1 - s) δ ∈ X)
    (hYo : ∀ᶠ s in 𝓝[>] 0, ∀ᶠ δ in 𝓝[>] 0,
      Chazelle.Jordan.offset v b' s δ ∈ Y) : X = Y := by
  obtain ⟨hSgS, hSgc, hoff⟩ := hSg
  obtain ⟨s, ⟨h1, h2⟩, h3⟩ := ((hoff.and hXo).and hYo).exists
  obtain ⟨δ, ⟨⟨d1, d2⟩, d3⟩, d4⟩ := ((h1.and h2).and h3).exists
  rw [one_mul] at d1 d2
  have hSgX := auto Chazelle.Chain.subset_regionsIn_of_inter hX hSgc _ ⟨_, d1, d3⟩
  rcases Chazelle.Chain.regionsIn_eq_or_disjoint hX hY with h | h
  all_goals grind

/-- Offsets of a horizontal segment are vertical translates of its points. -/
theorem offset_horiz (huv : u.2 = v.2) (t δ : ℝ) :
    Chazelle.Jordan.offset u v t δ =
      ((lerp u v t).1, (lerp u v t).2 + δ * (v.1 - u.1)) := by
  apply Geometry.point_ext
  · rw [Chazelle.Jordan.offset_fst]; grind
  · rw [Chazelle.Jordan.offset_snd]; grind

/-- **The offsets of a horizontal chord piece lie in its side regions.** -/
theorem offsets_side
    (hside : ∀ z ∈ d, z ∈ M.D → ∀ᶠ δ in 𝓝[>] 0,
      ((z.1, z.2 + δ)) ∈ Up ∧ ((z.1, z.2 - δ)) ∈ Dn)
 (huv : u.2 = v.2) (hseg : ∀ s ∈ Ioo 0 1, lerp u v s ∈ d ∧ lerp u v s ∈ M.D)
 (hs : s ∈ Ioo 0 1) :
    (0 < v.1 - u.1 → ∀ᶠ δ in 𝓝[>] 0, Chazelle.Jordan.offset u v s δ ∈ Up) ∧
      (v.1 - u.1 < 0 → ∀ᶠ δ in 𝓝[>] 0, Chazelle.Jordan.offset u v s δ ∈ Dn) := by
  obtain ⟨hzd, hzD⟩ := hseg s hs
  have h := auto hside
  refine ⟨fun hw => ?_, fun hw => ?_⟩
  · filter_upwards [eventually_mul_pos (h.mono fun _ h => h.1) hw] with δ hδ
    grind [offset_horiz]
  · filter_upwards [eventually_mul_pos (h.mono fun _ h => h.2) (neg_pos.2 hw)] with δ hδ
    grind [offset_horiz]

/-- The sign case at a vertex whose left sector contains both horizontal directions. -/
theorem sign_case {b c E W : Point} (hE2 : E.2 = 0) (hE1 : 0 < E.1) (hW2 : W.2 = 0) (hW1 : W.1 < 0)
    (hbE : sideCcw b E c) (hbW : sideCcw b W c) (hb : b ≠ 0) :
    (b.2 < 0 ∧ c.2 < 0) ∨ (0 < b.2 ∧ 0 < c.2) := by
  have hbb := Chazelle.Chain.sideDot_self_pos hb
  unfold sideCcw sideCross sideDot at *
  rw [hE2] at hbE
  rw [hW2] at hbW
  have hbq : 0 < b.1 ^ 2 + b.2 ^ 2 := by nlinarith
  have I1 : c.2 * (b.1 ^ 2 + b.2 ^ 2) =
      (b.1 * c.1 + b.2 * c.2) * b.2 + b.1 * (b.1 * c.2 - b.2 * c.1) := by ring
  rcases lt_trichotomy b.2 0 with hb2 | hb2 | hb2
  · left
    refine ⟨hb2, ?_⟩
    rcases hbW with ⟨-, h2, -⟩ | ⟨-, h2 | h2⟩ | ⟨-, -, h3⟩ | ⟨h1, h2, -⟩
    · nlinarith
    · nlinarith
    · nlinarith
    · nlinarith
    · rw [h1, mul_zero, add_zero] at I1
      by_contra hc2; nlinarith
  · exfalso
    rw [hb2] at hbE hbW I1
    have hE' : (b.1 * c.2 - 0 * c.1 < 0 ∧ 0 < c.2) ∨
        (b.1 * c.2 - 0 * c.1 = 0 ∧ 0 < b.1 * c.1 + 0 * c.2 ∧ b.1 < 0) := by
      rcases hbE with ⟨-, h2, -⟩ | ⟨h1, h2 | h2⟩ | ⟨-, -, h3⟩ | ⟨h1, h2, h3⟩
      · grind
      · grind
      · left; exact ⟨h1, by nlinarith⟩
      · grind
      · right; refine ⟨h1, h2, ?_⟩
        rcases h3 with h3 | h3
        · grind
        · nlinarith
    have hW' : (b.1 * c.2 - 0 * c.1 < 0 ∧ c.2 < 0) ∨
        (b.1 * c.2 - 0 * c.1 = 0 ∧ 0 < b.1 * c.1 + 0 * c.2 ∧ 0 < b.1) := by
      rcases hbW with ⟨-, h2, -⟩ | ⟨h1, h2 | h2⟩ | ⟨-, -, h3⟩ | ⟨h1, h2, h3⟩
      · grind
      · grind
      · left; exact ⟨h1, by nlinarith⟩
      · grind
      · right; refine ⟨h1, h2, ?_⟩
        rcases h3 with h3 | h3
        · grind
        · nlinarith
    grind
  · right
    refine ⟨hb2, ?_⟩
    rcases hbE with ⟨-, h2, -⟩ | ⟨-, h2 | h2⟩ | ⟨-, -, h3⟩ | ⟨h1, h2, -⟩
    · nlinarith
    · nlinarith
    · nlinarith
    · nlinarith
    · rw [h1, mul_zero, add_zero] at I1
      by_contra hc2; nlinarith

set_option hygiene false

local macro "unfold_sideCcw" : tactic => `(tactic| (
    unfold sideCcw sideCross sideDot at hX
    rw [hE2, hW2] at hX
    rcases hX with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, -, h3⟩ | ⟨-, h2, -⟩))

local macro "rcases_hX" : tactic => `(tactic| (
    rcases hX with ⟨-, -, h3⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ <;> nlinarith))

local macro "rcases_hX_2" : tactic => `(tactic| (
    rcases hX with ⟨-, h2, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ <;> nlinarith))

section
variable (hM : WalkAx M) (hF : F ⊆ M.Adm)
include hM hF

set_option maxHeartbeats 1000000 in
/-- **Two chords at a walk vertex: the wedge.**  Let the chords `dE` (to the east) and `dW` (to
the west) be attached at the walk vertex `p`.  Then, for `τ = 1` (wedge above) or `τ = -1`
(wedge below), the regions touching either chord are the region `X` between them on the side
`τ`, and the regions `U`, `V` faced just after and just before the vertex; `X` contains the
points just on the side `τ` of both chords, and the half-disk on the side `τ` near the vertex
lies in the domain. -/
theorem wedge_core (hfin : F.Finite)
 (hdE : dE ∈ F) (hdW : dW ∈ F)
    (hAE : M.W.SideAttach dE p 0) (hAW : M.W.SideAttach dW p 0)
    (hcE : dE = Chazelle.segment (M.W.vtx p) qE) (hcW : dW = Chazelle.segment (M.W.vtx p) qW)
    (hyE : qE.2 = (M.W.vtx p).2) (hyW : qW.2 = (M.W.vtx p).2)
    (hopE : ∀ s ∈ Ioo 0 1, lerp (M.W.vtx p) qE s ∈ M.D)
    (hopW : ∀ s ∈ Ioo 0 1, lerp (M.W.vtx p) qW s ∈ M.D)
    (hlt : qW.1 < (M.W.vtx p).1) (hgt : (M.W.vtx p).1 < qE.1) :
    ∃ τ, (τ = 1 ∨ τ = -1) ∧ ∃ X U V l r, X ∈ M.regions F ∧
      M.IsArc F U (p + 0) r ∧ M.IsArc F V l (p + 0) ∧
      TouchesIn M.D dE X ∧ TouchesIn M.D dW X ∧
      (TouchesIn M.D dE U ∨ TouchesIn M.D dW U) ∧ (TouchesIn M.D dE V ∨ TouchesIn M.D dW V) ∧
      (∀ R ∈ M.regions F, TouchesIn M.D dE R → R = X ∨ R = U ∨ R = V) ∧
      (∀ R ∈ M.regions F, TouchesIn M.D dW R → R = X ∨ R = U ∨ R = V) ∧
      (∀ z ∈ dE ∪ dW, z ∈ M.D → ∀ᶠ δ in 𝓝[>] 0, ((z.1, z.2 + τ * δ)) ∈ X) ∧
      ∃ r' > 0, ∀ x ∈ ball (M.W.vtx p) r', 0 < τ * (x.2 - (M.W.vtx p).2) → x ∈ M.D := by
  set a := M.W.vtx p with ha
  have hp := hAE.1
  have hn : 0 < M.W.n := by omega
  have hpt : M.W.sidePt p 0 = a := Chazelle.Chain.sidePt_zero _ _
  set nx := M.W.sideNext p with hnx
  set pv := M.W.sidePrev p 0 with hpv
  have hpv' : pv = M.W.vtx ((p + M.W.n - 1) % M.W.n) := by
    grind [Polygon.sidePrev]
  have hmodp : ((p + M.W.n - 1) % M.W.n + 1) % M.W.n = p := by
    rw [Nat.mod_add_mod, show p + M.W.n - 1 + 1 = p + M.W.n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hp]
  have hnxa : nx ≠ a := fun h => hM.nd p hp h.symm
  have hpva : pv ≠ a := by
    rw [hpv']; intro h
    have := hM.nd ((p + M.W.n - 1) % M.W.n) (Nat.mod_lt _ hn)
    grind
  set B := nx - a
  set Av := pv - a
  set E := qE - a
  set Wv := qW - a
  have hE2 : E.2 = 0 := by simp [E, hyE]
  have hE1 : 0 < E.1 := by simp only [E, Prod.fst_sub]; linarith
  have hW2 : Wv.2 = 0 := by simp [Wv, hyW]
  have hW1 : Wv.1 < 0 := by simp only [Wv, Prod.fst_sub]; linarith
  have hB0 : B ≠ 0 := sub_ne_zero.2 hnxa
  have hA0 : Av ≠ 0 := sub_ne_zero.2 hpva
  have hE0 : E ≠ 0 := by grind
  have hW0 : Wv ≠ 0 := by grind
  have hqEa : qE ≠ a := by grind
  have hqWa : qW ≠ a := by grind
  -- both horizontal directions lie in the left sector of the walk
  have hdir : ∀ {d : Set Point} {q : Point}, d ∈ F → M.W.SideAttach d p 0 →
      d = Chazelle.segment a q → q ≠ a → sideCcw B (q - a) Av := by
    intro d q hd hAd hcd hqa
    obtain ⟨s, hs1, hs2⟩ := ((auto sideLeft_far hM (hF hd) hAd (by rw [hcd]; exact Geometry.right_mem_segment _ _)).and
      self_mem_nhdsWithin).exists
    have hs0 : 0 < s := hs2
    unfold sideLeft sideLeftOf at hs1
    rw [hpt] at hs1
    rw [show lerp a q s - a = s • (q - a) by
        apply Geometry.point_ext <;> simp [lerp], Chazelle.Chain.sideCcw_smul hs0] at hs1
    omega
  have hBE : sideCcw B E Av := by grind
  have hBW : sideCcw B Wv Av := by grind
  -- the region faces and sides
  obtain ⟨U, V, l, r, hU, hV, -, harcU, harcV, -⟩ := hM.attach_face hF hfin hdE hAE
  have hne : F.Nonempty := ⟨dE, hdE⟩
  have hUa := faced_after hp le_rfl one_pos harcU (WalkAx.arc_cuts hne harcU).2.2
  have hVne := (WalkAx.arc_cuts hne harcV).2.2
  -- the positions just before the vertex face `V`
  have hVb : ∀ᶠ s in 𝓝[>] 0, M.Faces ((p + M.W.n - 1) % M.W.n) (1 - s) V := by
    rcases Nat.eq_zero_or_pos p with h0 | h0
    · have_hl0
      have hs1 : s < 1 := hs'.2.trans_le (min_le_left _ _)
      rw_h0
    · filter_upwards_eventually_before_e
      grind
  obtain ⟨UpE, DnE, hUpE, hDnE, -, hsideE, hiffE⟩ := chordSides_of_system (hM.sys F hF hfin) hdE
  obtain ⟨UpW, DnW, hUpW, hDnW, -, hsideW, hiffW⟩ := chordSides_of_system (hM.sys F hF hfin) hdW
  -- points of the chords
  have hsegE : ∀ s ∈ Ioo 0 1, lerp a qE s ∈ dE ∧ lerp a qE s ∈ M.D := fun s hs =>
    ⟨by grind [segment], hopE s hs⟩
  have hsegW : ∀ s ∈ Ioo 0 1, lerp a qW s ∈ dW ∧ lerp a qW s ∈ M.D := fun s hs =>
    ⟨by grind [segment], hopW s hs⟩
  have hsegE' : ∀ s ∈ Ioo 0 1, lerp qE a s ∈ dE ∧ lerp qE a s ∈ M.D := fun s hs => by
    rw [Geometry.lerp_symm]; grind
  have hsegW' : ∀ s ∈ Ioo 0 1, lerp qW a s ∈ dW ∧ lerp qW a s ∈ M.D := fun s hs => by
    rw [Geometry.lerp_symm]; grind
  have ev1 : ∀ᶠ s in 𝓝[>] 0, s ∈ Ioo (0 : ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT one_pos] with s hs hs'
    omega
  have ev2 : ∀ᶠ s in 𝓝[>] 0, 1 - s ∈ Ioo (0 : ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT one_pos] with s hs hs'
    grind
  -- walk offsets
  have hwa : M.wa p = a := rfl
  have hwb : M.wb p = nx := rfl
  have hwa' : M.wa ((p + M.W.n - 1) % M.W.n) = pv := hpv'.symm
  have hwb' : M.wb ((p + M.W.n - 1) % M.W.n) = a := by
    grind [Model.wb]
  have hUo : ∀ᶠ s in 𝓝[>] 0, ∀ᶠ δ in 𝓝[>] 0,
      Chazelle.Jordan.offset a nx s δ ∈ U := by
    filter_upwards [hUa] with s hs
    rw [zero_add] at hs
    unfold Model.Faces at hs; exact hs
  have hVo : ∀ᶠ s in 𝓝[>] 0, ∀ᶠ δ in 𝓝[>] 0,
      Chazelle.Jordan.offset pv a (1 - s) δ ∈ V := by
    filter_upwards [hVb] with s hs
    unfold Model.Faces at hs; rw [hwa', hwb'] at hs; exact hs
  -- the clean half-disk
  obtain ⟨r₁, hr₁, hcl⟩ := hM.clean p hp 0 le_rfl one_pos
  have hhalf : ∀ X : Point, sideCcw B X Av → ∀ x ∈ ball a r₁, x - a = X → x ∈ M.D := by
    grind [sideLeftOf, sideLeft]
  rcases sign_case hE2 hE1 hW2 hW1 hBE hBW hB0 with ⟨hb2, hc2⟩ | ⟨hb2, hc2⟩
  · -- wedge above
    have hup : ∀ X : Point, 0 < X.2 → sideCcw B X Av := by
      intro X hX
      refine Chazelle.Chain.sideCcw_sub_right hB0 hE0 hA0 hBE ?_
      unfold sideCcw sideCross; rw [hE2]
      right_inl
    -- the wedge sector
    obtain ⟨Sw, hSw⟩ := sector_side hM hF hfin hp hqWa hqEa fun X hX => by
      have hX2 : 0 < X.2 := by
        unfold_sideCcw
        · grind
        · grind
        · nlinarith
        · nlinarith
      grind
    have hUpEW : UpW = UpE := by
      refine sector_regions_eq hSw hUpW hUpE ?_ ?_
      · filter_upwards [ev2] with s hs
        exact (auto offsets_side).1 (by linarith)
      · filter_upwards [ev1] with s hs
        exact (offsets_side hsideE hyE.symm hsegE hs).1 (by linarith)
    -- the corner after the vertex: below `dE`, then the walk edge
    obtain ⟨Sa, hSa⟩ := sector_side hM hF hfin hp hqEa hnxa fun X hX => by
      refine ⟨Chazelle.Chain.sideCcw_sub_left hB0 hBE hX, ?_⟩
      unfold sideCcw sideCross at hX
      rw [hE2] at hX
      rcases_hX
    have hDnEU : DnE = U := by
      refine sector_regions_eq hSa hDnE hU ?_ hUo
      filter_upwards [ev2] with s hs
      exact (offsets_side hsideE hyE hsegE' hs).2 (by linarith)
    -- the corner before the vertex: the walk edge, then below `dW`
    obtain ⟨Sb, hSb⟩ := sector_side hM hF hfin hp hpva hqWa fun X hX => by
      refine ⟨auto Chazelle.Chain.sideCcw_sub_right, ?_⟩
      unfold sideCcw sideCross at hX
      rw [hW2] at hX
      rcases_hX_2
    have hVDnW : V = DnW := by
      refine sector_regions_eq hSb hV hDnW hVo ?_
      filter_upwards [ev1] with s hs
      exact (offsets_side hsideW hyW.symm hsegW hs).2 (by linarith)
    refine ⟨1, Or.inl rfl, UpE, U, V, l, r, hUpE, harcU, harcV, (hiffE _ hUpE).2 (Or.inl rfl),
      (hiffW _ hUpE).2 (Or.inl hUpEW.symm), Or.inl ((hiffE _ hU).2 (Or.inr hDnEU.symm)),
      Or.inr ((hiffW _ hV).2 (Or.inr hVDnW)), fun R hR h => ?_, fun R hR h => ?_, ?_,
      r₁, hr₁, fun x hx hx2 => hhalf (x - a) (hup _ (by simp only [Prod.snd_sub]; linarith)) x hx rfl⟩
    · rcases (hiffE R hR).1 h with rfl | rfl
      all_goals grind
    · rcases (hiffW R hR).1 h with rfl | rfl
      all_goals grind
    · rintro z (hz | hz) hzD
      · filter_upwards [hsideE z hz hzD] with δ hδ
        grind
      · filter_upwards [hsideW z hz hzD] with δ hδ
        grind
  · -- wedge below
    have hdown : ∀ X : Point, X.2 < 0 → sideCcw B X Av := by
      intro X hX
      refine Chazelle.Chain.sideCcw_sub_right hB0 hW0 hA0 hBW ?_
      unfold sideCcw sideCross; rw [hW2]
      right_inl
    -- the wedge sector
    obtain ⟨Sw, hSw⟩ := sector_side hM hF hfin hp hqEa hqWa fun X hX => by
      have hX2 : X.2 < 0 := by
        unfold_sideCcw
        · grind
        · grind
        · nlinarith
        · nlinarith
      grind
    have hDnEW : DnE = DnW := by
      refine sector_regions_eq hSw hDnE hDnW ?_ ?_
      · filter_upwards [ev2] with s hs
        exact (offsets_side hsideE hyE hsegE' hs).2 (by linarith)
      · filter_upwards [ev1] with s hs
        exact (offsets_side hsideW hyW.symm hsegW hs).2 (by linarith)
    -- the corner after the vertex: above `dW`, then the walk edge
    obtain ⟨Sa, hSa⟩ := sector_side hM hF hfin hp hqWa hnxa fun X hX => by
      refine ⟨auto Chazelle.Chain.sideCcw_sub_left, ?_⟩
      unfold sideCcw sideCross at hX
      rw [hW2] at hX
      rcases_hX
    have hUpWU : UpW = U := by
      refine sector_regions_eq hSa hUpW hU ?_ hUo
      filter_upwards [ev2] with s hs
      exact (auto offsets_side).1 (by linarith)
    -- the corner before the vertex: the walk edge, then above `dE`
    obtain ⟨Sb, hSb⟩ := sector_side hM hF hfin hp hpva hqEa fun X hX => by
      refine ⟨Chazelle.Chain.sideCcw_sub_right hB0 hE0 hA0 hBE hX, ?_⟩
      unfold sideCcw sideCross at hX
      rw [hE2] at hX
      rcases_hX_2
    have hVUpE : V = UpE := by
      refine sector_regions_eq hSb hV hUpE hVo ?_
      filter_upwards [ev1] with s hs
      exact (offsets_side hsideE hyE.symm hsegE hs).1 (by linarith)
    refine ⟨-1, Or.inr rfl, DnE, U, V, l, r, hDnE, harcU, harcV, (hiffE _ hDnE).2 (Or.inr rfl),
      (hiffW _ hDnE).2 (Or.inr hDnEW), Or.inr ((hiffW _ hU).2 (Or.inl hUpWU.symm)),
      Or.inl ((hiffE _ hV).2 (Or.inl hVUpE)), fun R hR h => ?_, fun R hR h => ?_, ?_,
      r₁, hr₁, fun x hx hx2 => hhalf (x - a) (hdown _ (by simp only [Prod.snd_sub]; linarith)) x hx rfl⟩
    · rcases (hiffE R hR).1 h with rfl | rfl
      · exact Or.inr (Or.inr hVUpE.symm)
      · exact Or.inl rfl
    · rcases (hiffW R hR).1 h with rfl | rfl
      · exact Or.inr (Or.inl hUpWU)
      · exact Or.inl hDnEW.symm
    · rintro z (hz | hz) hzD
      · filter_upwards [hsideE z hz hzD] with δ hδ
        rw [show z.2 + -1 * δ = z.2 - δ by ring]; exact hδ.2
      · filter_upwards [hsideW z hz hzD] with δ hδ
        rw [show z.2 + -1 * δ = z.2 - δ by ring, hDnEW]; exact hδ.2

/-! ## Attachments and faced regions -/

/-- Two distinct chords attached at one walk vertex leave it in opposite horizontal directions. -/
theorem opposite_dirs
    (he : e ∈ F) (he' : e' ∈ F) (hA : M.W.SideAttach e p 0) (hA' : M.W.SideAttach e' p 0)
    (hne : e' ≠ e) :
    ∃ q q', e = Chazelle.segment (M.W.vtx p) q ∧ e' = Chazelle.segment (M.W.vtx p) q' ∧
      q.2 = (M.W.vtx p).2 ∧ q'.2 = (M.W.vtx p).2 ∧
      (∀ s ∈ Ioo 0 1, lerp (M.W.vtx p) q s ∈ M.D) ∧
      (∀ s ∈ Ioo 0 1, lerp (M.W.vtx p) q' s ∈ M.D) ∧ q ∉ M.D ∧ q' ∉ M.D ∧
      ((q.1 < (M.W.vtx p).1 ∧ (M.W.vtx p).1 < q'.1) ∨
        (q'.1 < (M.W.vtx p).1 ∧ (M.W.vtx p).1 < q.1)) := by
  have hpt : M.W.sidePt p 0 = M.W.vtx p := Chazelle.Chain.sidePt_zero _ _
  obtain ⟨q, hce, hqa, hqy, hqo, hqD⟩ := hM.chord_from (hF he) hA
  obtain ⟨q', hce', hqa', hqy', hqo', hqD'⟩ := hM.chord_from (hF he') hA'
  rw [hpt] at hce hqa hqy hqo hce' hqa' hqy' hqo'
  refine ⟨q, q', hce, hce', hqy, hqy', hqo, hqo', hqD, hqD', ?_⟩
  set a := M.W.vtx p
  have hx : q.1 ≠ a.1 := by grind
  have hx' : q'.1 ≠ a.1 := by grind
  have hside : ∀ {c : Set Point} {f : Point}, c = Chazelle.segment a f → ∀ z ∈ c, z ≠ a →
      (a.1 < z.1 ↔ a.1 < f.1) := by
    intro c f hc z hz hza
    rw [hc] at hz
    obtain_s_4
    have hs : s ≠ 0 := by grind [segment]
    have hs' : 0 < s := by grind
    simp only [Geometry.lerp_fst]
    constructor
    · intro h; by_contra h'; nlinarith
    · intro h; nlinarith
  grind [sameDir_eq]

/-- **A region touching an attached chord** is faced next to the attachment (it has an arc
starting or ending there), or the attachment is a walk vertex carrying a second chord in the
opposite direction, and the region is the wedge on one side `τ` of both chords. -/
theorem adj_or_wedge (hfin : F.Finite)
 (he : e ∈ F) (hA : M.W.SideAttach e p t)
    (hR : R ∈ M.regions F) (hRe : TouchesIn M.D e R) :
    ((∃ r, M.IsArc F R (p + t) r) ∨ (∃ l, M.IsArc F R l (p + t))) ∨
    (t = 0 ∧ ∃ e' ∈ F, e' ≠ e ∧ M.W.SideAttach e' p 0 ∧ TouchesIn M.D e' R ∧
      ∃ τ, (τ = 1 ∨ τ = -1) ∧
      (∀ z ∈ e ∪ e', z ∈ M.D → ∀ᶠ δ in 𝓝[>] 0, ((z.1, z.2 + τ * δ)) ∈ R) ∧
      ∃ r' > 0, ∀ x ∈ ball (M.W.vtx p) r', 0 < τ * (x.2 - (M.W.vtx p).2) → x ∈ M.D) := by
  by_cases hsole : ∀ c' ∈ F, M.W.SideAttach c' p t → c' = e
  · exact Or.inl (auto sides_single)
  push Not at hsole
  obtain ⟨e', he', hA', hne⟩ := hsole
  have ht : t = 0 := by
    by_contra h
    exact hne (one_chord_interior hM hF he' he (lt_of_le_of_ne hA.2.1 (Ne.symm h)) hA' hA)
  subst ht
  obtain ⟨q, q', hce, hce', hqy, hqy', hqo, hqo', -, -, hdir⟩ :=
    opposite_dirs hM hF he he' hA hA' hne
  rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨τ, hτ, X, U, V, l, r, -, harcU, harcV, hEX, -, -, -, -, hallW, hside, r', hr', hball⟩ :=
      wedge_core hM hF hfin he' he hA' hA hce' hce hqy' hqy hqo' hqo h1 h2
    rcases hallW R hR hRe with rfl | rfl | rfl
    · refine Or.inr ⟨rfl, e', he', hne, hA', hEX, τ, hτ, fun z hz hzD => hside z ?_ hzD, r', hr', hball⟩
      rcases hz with h | h
      · exact Or.inr h
      · exact Or.inl h
    all_goals grind
  · obtain ⟨τ, hτ, X, U, V, l, r, -, harcU, harcV, -, hWX, -, -, hallE, -, hside, r', hr', hball⟩ :=
      wedge_core hM hF hfin he he' hA hA' hce hce' hqy hqy' hqo hqo' h1 h2
    rcases hallE R hR hRe with rfl | rfl | rfl
    · exact Or.inr ⟨rfl, e', he', hne, hA', hWX, τ, hτ, hside, r', hr', hball⟩
    all_goals grind

end

/-- An arc starting or ending at a key inside a walk edge makes its region faced just after or
just before that key. -/
theorem faced_of_arc (hne : F.Nonempty)
    (hp : p < M.W.n) (ht : t ∈ Ioo 0 1)
    (h : (∃ r, M.IsArc F R (p + t) r) ∨ (∃ l, M.IsArc F R l (p + t))) :
    FacedAfter M R p t ∨ FacedBefore M R p t := by
  grind [Model.IsArc, faced_after, faced_before]

/-- A chord is not attached twice inside one walk edge. -/
theorem attach_other_edge (hM : WalkAx M) (hc : c ∈ M.Adm)
 (hA : M.W.SideAttach c p t) (hB : M.W.SideAttach c pb tb)
    (hne : M.W.sidePt p t ≠ M.W.sidePt pb tb) : pb ≠ p := by
  rintro rfl
  obtain ⟨q, hcq, hqa, -, hop, -⟩ := hM.chord_from hc hA
  have hqb : M.W.sidePt pb tb = q := by
    have hmem := hB.2.2.2.1
    rw [hcq] at hmem
    obtain ⟨s, hs0, hs1, hs⟩ := Geometry.mem_segment_iff_lerp.1 hmem
    rcases hs0.lt_or_eq with h0 | h0
    · rcases hs1.lt_or_eq with h1 | h1
      · exact auto absurd _ (hM.trace pb hB.1 tb hB.2.1 hB.2.2.1.le)
      grind [Polygon.sidePt]
    grind [Polygon.sidePt]
  have hmid : lerp (M.W.sidePt pb t) q (1 / 2) = M.W.sidePt pb ((t + tb) / 2) := by
    grind [Polygon.sidePt]
  exact hM.trace pb hB.1 _ (by linarith [hA.2.1, hB.2.1]) (by linarith [hA.2.2.1, hB.2.2.1])
    (hmid ▸ hop (1 / 2) ⟨by norm_num, by norm_num⟩)

/-- The keys of one walk edge around a key of it, against a key of another walk edge. -/
theorem key_sides (hpb : pb ≠ p) (htb : 0 ≤ tb) (htb1 : tb < 1)
    (ht0 : 0 ≤ t) (ht1 : t < 1) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    (t < u → sideInArc (p + t) (pb + tb) (p + u)) ∧
      (u < t → sideInArc (pb + tb) (p + t) (p + u)) := by
  rcases lt_or_gt_of_ne hpb with h | h
  · have h' : (pb : ℝ) + 1 ≤ p := by exact_mod_cast h
    grind [sideInArc]
  · have h' : (p : ℝ) + 1 ≤ pb := by exact_mod_cast h
    grind [sideInArc]

/-- A set of reals without three increasing elements has at most two elements. -/
theorem ncard_le_two_of_no_three {S : Set ℝ}
    (h : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x < y → y < z → False) : S.ncard ≤ 2 := by
  by_contra hlt
  push Not at hlt
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := (Set.two_lt_ncard_iff (auto Set.finite_of_ncard_pos)).1 hlt
  rcases lt_or_gt_of_ne hab with h1 | h1 <;> rcases lt_or_gt_of_ne hac with h2 | h2 <;>
    rcases lt_or_gt_of_ne hbc with h3 | h3 <;> grind

/-- **The wall-gap argument** (review, "at most two (β) chords per wall"): at most two positions
inside one walk edge carry exit chords of a region. -/
theorem edge_two (hM : WalkAx M) (hF : F ⊆ M.Adm) (hfin : F.Finite)
 (hR : R ∈ M.regions F) (p : ℕ) :
    {t : ℝ | 0 < t ∧ ∃ c ∈ exits M F R, M.W.SideAttach c p t}.ncard ≤ 2 := by
  refine ncard_le_two_of_no_three ?_
  rintro t₁ ⟨h₁0, c₁, ⟨hc₁, hc₁R⟩, hA₁⟩ t₂ ⟨h₂0, c₂, ⟨hc₂, hc₂R⟩, hA₂⟩ t₃ ⟨h₃0, c₃, ⟨hc₃⟩, hA₃⟩
    h12 h23
  have hne : F.Nonempty := ⟨c₁, hc₁⟩
  have hface : ∀ {c : Set Point} {t : ℝ}, c ∈ F → TouchesIn M.D c R → 0 < t →
      M.W.SideAttach c p t → FacedAfter M R p t ∨ FacedBefore M R p t := by
    grind [Polygon.SideAttach, sides_single, faced_of_arc, one_chord_interior]
  -- a faced position near `t` in a given interval around it
  have hnear : ∀ {t a b : ℝ}, FacedAfter M R p t ∨ FacedBefore M R p t → a < t → t < b →
      ∃ u ∈ Ioo a b, M.Faces p u R := by
    intro t a b h ha hb
    rcases h with h | h
    · obtain ⟨s⟩ := (h.and (Ioo_mem_nhdsGT (show 0 < b - t by linarith))).exists
      grind
    · obtain ⟨s⟩ := (h.and (Ioo_mem_nhdsGT (show 0 < t - a by linarith))).exists
      grind
  obtain ⟨pb, tb, hB, hBne⟩ := hM.other_attach (hF hc₂) hA₂
  obtain ⟨u₃⟩ := auto hnear _ h23 hA₃.2.2.1
  have hsep := fun {u u' : ℝ} hu hin
      (hf : M.Faces p u R) hu'
      hin' (hf' : M.Faces p u' R) =>
    sep_false hM hc₂ (hF hc₂) hA₂ hB (Ne.symm hBne) hR hA₂.1 hu hin hf hA₂.1 hu' hin' hf'
  have hks := fun {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) =>
    key_sides (attach_other_edge hM (hF hc₂) hA₂ hB (Ne.symm hBne)) hB.2.1 hB.2.2.1 h₂0.le hA₂.2.2.1 hu.1.le hu.2
  grind

/-! ## Sides of chords and strips -/

/-- The region `R` lies on the side `τ` of the chord `e`: the points just on that side of the
chord are in `R`. -/
def SideIn (M : Model) (R e : Set Point) (τ : ℝ) : Prop :=
  ∀ z ∈ e, z ∈ M.D → ∀ᶠ δ in 𝓝[>] 0, ((z.1, z.2 + τ * δ)) ∈ R

/-- The open half-ball on the side `τ` of the point `z` near `z` lies in `A`. -/
def HalfIn (A : Set Point) (τ : ℝ) (z : Point) : Prop :=
  ∃ r > 0, ∀ y ∈ ball z r, 0 < τ * (y.2 - z.2) → y ∈ A

/-- The region `R` is faced next to the key of the position `(p, t)`: it has an arc starting or
ending there. -/
def Adj (M : Model) (F : Set (Set Point)) (R : Set Point) (p : ℕ) (t : ℝ) : Prop :=
  (∃ r, M.IsArc F R (p + t) r) ∨ (∃ l, M.IsArc F R l (p + t))

theorem halfIn_of_mem (hA : IsOpen A) (τ : ℝ) (hz : z ∈ A) :
    HalfIn A τ z := by
  obtain ⟨r⟩ := Metric.isOpen_iff.1 hA z hz
  grind [HalfIn]

/-- **A region is on one side of a chord only.** -/
theorem side_unique (hM : WalkAx M) (hF : F ⊆ M.Adm) (hfin : F.Finite)
 (he : e ∈ F) (hR : R ∈ M.regions F) (hz : z ∈ e)
    (hzD : z ∈ M.D) (hτ : τ = 1 ∨ τ = -1) (hτ' : τ' = 1 ∨ τ' = -1)
    (h : ∀ᶠ δ in 𝓝[>] 0, ((z.1, z.2 + τ * δ)) ∈ R)
    (h' : ∀ᶠ δ in 𝓝[>] 0, ((z.1, z.2 + τ' * δ)) ∈ R) : τ = τ' := by
  obtain ⟨Up, Dn, hUp, hDn, hne, hside, -⟩ := chordSides_of_system (hM.sys F hF hfin) he
  have hmeet : ∀ {X : Set Point}, X ∈ M.regions F → ∀ {σ : ℝ},
      (∀ᶠ δ in 𝓝[>] 0, ((z.1, z.2 + σ * δ) : Point) ∈ R) →
      (∀ᶠ δ in 𝓝[>] 0, ((z.1, z.2 + σ * δ) : Point) ∈ X) → R = X := by
    intro X hX σ h1 h2
    obtain ⟨δ⟩ := (h1.and h2).exists
    exact auto (Chazelle.Chain.regionsIn_eq_or_disjoint hR hX).resolve_right
  have hup : ∀ᶠ δ in 𝓝[>] 0, ((z.1, z.2 + 1 * δ) : Point) ∈ Up := by
    filter_upwards [hside z hz hzD] with δ hδ; grind
  have hdn : ∀ᶠ δ in 𝓝[>] 0, ((z.1, z.2 + -1 * δ) : Point) ∈ Dn := by
    filter_upwards [hside z hz hzD] with δ hδ
    rw [show z.2 + -1 * δ = z.2 - δ by ring]; grind
  rcases hτ with rfl | rfl <;> rcases hτ' with rfl | rfl
  · rfl
  · exact absurd ((hmeet hUp h hup).symm.trans (auto hmeet)) hne
  · exact absurd ((hmeet hUp h' hup).symm.trans (hmeet hDn h hdn)) hne
  grind

/-- The open half-ball is preconnected. -/
theorem isPreconnected_half (z : Point) (r τ : ℝ) :
    IsPreconnected {y | y ∈ ball z r ∧ 0 < τ * (y.2 - z.2)} := by
  exact ((convex_ball z r).inter (show Convex ℝ {y : Point | 0 < τ * (y.2 - z.2)} by
      intro y hy w hw a b ha hb hab
      simp only [mem_ofPred_eq, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hy hw ⊢
      rw [show τ * (a * y.2 + b * w.2 - z.2) = a * (τ * (y.2 - z.2)) + b * (τ * (w.2 - z.2)) by
          grind]
      rcases ha.lt_or_eq with ha' | ha'
      · have := mul_pos ha' hy
        have := mul_nonneg hb hw.le
        linarith
      · rw [← ha', zero_add] at hab
        rw [← ha', hab]; linarith)).isPreconnected

/-- **The strip argument**: if every point of a horizontal segment has its open half-ball on the
side `τ` inside `A`, the points just on that side of its two ends lie in one component of `A`. -/
theorem strip_const (hτ : τ = 1 ∨ τ = -1) (hx : x₀ ≤ x₁)
    (hgood : ∀ x ∈ Icc x₀ x₁, HalfIn A τ ((x, h))) :
    ∃ w ∈ A, (∀ᶠ δ in 𝓝[>] 0, ((x₀, h + τ * δ)) ∈ connectedComponentIn A w) ∧
      (∀ᶠ δ in 𝓝[>] 0, ((x₁, h + τ * δ)) ∈ connectedComponentIn A w) := by
  have hτa : |τ| = 1 := by grind
  let P : ℝ → ℝ → Prop := fun x y => ∃ w ∈ A,
    (∀ᶠ δ in 𝓝[>] 0, ((x, h + τ * δ) : Point) ∈ connectedComponentIn A w) ∧
      (∀ᶠ δ in 𝓝[>] 0, ((y, h + τ * δ) : Point) ∈ connectedComponentIn A w)
  -- the side points of `y` near `x` are in the half-ball at `x`
  have hnear : ∀ {x r y : ℝ}, |y - x| < r → ∀ δ, 0 < δ → δ < r →
      ((y, h + τ * δ) : Point) ∈ {q | q ∈ ball ((x, h) : Point) r ∧ 0 < τ * (q.2 - h)} := by
    intro x r y hy δ hδ hδr
    refine ⟨?_, ?_⟩
    · rw [mem_ball, Prod.dist_eq]
      simp only [Real.dist_eq]
      grind
    · rcases hτ with rfl | rfl <;> norm_num <;> omega
  refine (isPreconnected_Icc.induction₂ P (by
      intro x hx
      obtain ⟨r, hr, hsub⟩ := hgood x hx
      set H := {q : Point | q ∈ ball ((x, h) : Point) r ∧ 0 < τ * (q.2 - h)}
      have hHA : H ⊆ A := by grind
      have hw : ((x, h + τ * (r / 2)) : Point) ∈ H := auto hnear _ _ (by linarith)
        (by linarith)
      have hHc : H ⊆ connectedComponentIn A ((x, h + τ * (r / 2)) : Point) :=
        (isPreconnected_half ((x, h) : Point) r τ).subset_connectedComponentIn hw hHA
      have hev : ∀ {y : ℝ}, |y - x| < r →
          ∀ᶠ δ in 𝓝[>] 0, ((y, h + τ * δ) : Point) ∈
            connectedComponentIn A ((x, h + τ * (r / 2)) : Point) := by
        intro y hy
        filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT hr] with δ hδ hδ'
        grind
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds x hr)] with y hy
      exact ⟨_, hHA hw, auto hev, hev (by exact hy)⟩) ?_ ?_ (by grind) (by grind))
  · rintro x y z - - - ⟨w, hw, h1, h2⟩ ⟨w', hw', h3, h4⟩
    obtain ⟨δ, h5, h6⟩ := (h2.and h3).exists
    refine ⟨w, hw, h1, ?_⟩
    rwa [(connectedComponentIn_eq h5).trans (connectedComponentIn_eq h6).symm]
  grind

/-! ## Chains of wedges -/

/-- An admissible chord from its end in the direction `σ` back to its other end. -/
theorem sigma_end (hM : WalkAx M) (he : e ∈ M.Adm)
    (hσ : σ = 1 ∨ σ = -1) :
    ∃ w q, e = Chazelle.segment w q ∧ q.2 = w.2 ∧ σ * q.1 < σ * w.1 ∧
      (∀ s ∈ Ioo 0 1, lerp w q s ∈ M.D) ∧ WalkEnd M.W e w ∧ q ∉ M.D := by
  obtain ⟨a, b, hab, hce, hy, hop, ha, hb⟩ := hM.ends e he
  have hnD : ∀ {x : Point}, WalkEnd M.W e x → x ∉ M.D := by
    rintro x ⟨⟨p, t, hA, rfl⟩, -⟩
    exact hM.trace p hA.1 t hA.2.1 hA.2.2.1.le
  rcases lt_or_gt_of_ne (show σ * a.1 ≠ σ * b.1 by
      grind) with h | h
  · exact ⟨b, a, hce.trans (Geometry.segment_comm _ _), hy, h, WalkAx.open_rev hop, hb, hnD ha⟩
  grind

section
variable (hy : q.2 = w.2) (hσ : σ = 1 ∨ σ = -1)
include hy hσ

/-- The points of a horizontal segment lie between its ends. -/
theorem mem_seg_sigma
    (hqw : σ * q.1 < σ * w.1) (hyc : y ∈ Chazelle.segment w q) :
    y.2 = w.2 ∧ σ * q.1 ≤ σ * y.1 ∧ σ * y.1 ≤ σ * w.1 := by
  obtain ⟨s, hs0, hs1, rfl⟩ := Geometry.mem_segment_iff_lerp.1 hyc
  simp only [Geometry.lerp_fst, Geometry.lerp_snd]
  refine ⟨by grind, ?_, ?_⟩ <;> rcases hσ with rfl | rfl <;> nlinarith

/-- The points strictly between the ends of a horizontal segment are open points of it. -/
theorem open_pt
    (hop : ∀ s ∈ Ioo 0 1, lerp w q s ∈ D) (h1 : σ * q.1 < σ * x)
    (h2 : σ * x < σ * w.1) :
    ((x, w.2)) ∈ Chazelle.segment w q ∧ ((x, w.2)) ∈ D := by
  set s := (x - w.1) / (q.1 - w.1) with hs
  have hs01 : s ∈ Ioo 0 1 := by
    rcases hσ with rfl | rfl
    · exact_div_pos_of_neg_of_neg
    · exact_div_pos
  grind [segment]

end

/-- The chords beyond `e` in the direction `σ`. -/
def beyond (F : Set (Set Point)) (e : Set Point) (σ : ℝ) : Set (Set Point) :=
  {g | g ∈ F ∧ ∃ x ∈ g, ∀ y ∈ e, σ * y.1 < σ * x.1}

/-- The conclusion of `chain_end`. -/
def ChainOut (M : Model) (F : Set (Set Point)) (R : Set Point) (τ σ : ℝ) (e : Set Point) : Prop :=
  ∃ f ∈ F, TouchesIn M.D f R ∧ (∃ p t, M.W.SideAttach f p t ∧ Adj M F R p t) ∧
    SideIn M R f τ ∧ ∃ z₀ ∈ e, z₀ ∈ M.D ∧ ∃ z₁ ∈ f, z₁ ∈ M.D ∧ z₁.2 = z₀.2 ∧
      σ * z₀.1 ≤ σ * z₁.1 ∧ ∀ x, σ * z₀.1 ≤ σ * x → σ * x ≤ σ * z₁.1 →
        HalfIn M.D τ ((x, z₀.2))

section
variable (hM : WalkAx M)
include hM

/-- **Following a chain of wedges.**  Let the region `R` lie on the side `τ` of a chord `e`.
Going from `e` in the direction `σ` through the wedge vertices of `R`, one reaches a chord `f`
at which `R` is faced next to an attachment; all points of the horizontal segment from a point
of `e` to a point of `f` have their half-balls on the side `τ` in the domain. -/
theorem chain_end (hF : F ⊆ M.Adm) (hfin : F.Finite)
 (hR : R ∈ M.regions F) (hτ : τ = 1 ∨ τ = -1)
    (hσ : σ = 1 ∨ σ = -1) :
    ∀ n, ∀ e ∈ F, TouchesIn M.D e R → SideIn M R e τ → (beyond F e σ).ncard ≤ n →
      ChainOut M F R τ σ e := by
  have hσσ : σ * σ = 1 := by grind
  have hσinj : ∀ {x y : ℝ}, σ * x = σ * y → x = y := by grind
  intro n
  induction n with
  | zero => ?_
  | succ n ih => ?_
  all_goals
    intro e he hRe hside hn
    obtain ⟨w, q, hce, hqy, hqw, hop, hwe, hqD⟩ := sigma_end hM (hF he) hσ
    obtain ⟨⟨p, t, hA, hAw⟩, -⟩ := hwe
    -- a middle point of `e`
    set m : Point := ((σ * σ * ((w.1 + q.1) / 2)), w.2) with hm
    have hm1 : σ * q.1 < σ * m.1 := by grind
    have hm2 : σ * m.1 < σ * w.1 := by grind
    obtain ⟨hme, hmD⟩ := auto open_pt
    rw [← hce] at hme
    rcases auto adj_or_wedge with hadj | ⟨ht0, e', he', hne, hA', hRe', τ', hτ',
      hside', r', hr', hball⟩
    · refine ⟨e, he, hRe, ⟨p, t, hA, hadj⟩, hside, _, hme, hmD, _, hme, hmD, rfl, le_rfl,
        fun x h1 h2 => ?_⟩
      have hx : x = m.1 := by grind
      rw [hx]
      exact halfIn_of_mem hM.isOpen τ hmD
    subst ht0
    have hwv : w = M.W.vtx p := by grind [Polygon.sidePt]
    have hττ : τ = τ' :=
      auto side_unique hM hF hfin he hR hme hmD hτ hτ' (hside m hme hmD)
    subst hττ
    obtain ⟨q₁, q', hce₁, hce', -, hqy', -, hop', -, hqD', hdir⟩ :=
      opposite_dirs hM hF he he' hA hA' hne
    rw [← hwv] at hce₁ hce' hqy' hop'
    have hq₁ : σ * q₁.1 < σ * w.1 := by
      have hq₁e : q₁ ∈ e := by rw [hce₁]; exact Geometry.right_mem_segment _ _
      rw [hce] at hq₁e
      obtain ⟨-, -, h2⟩ := mem_seg_sigma hqy hσ hqw hq₁e
      grind
    have hq' : σ * w.1 < σ * q'.1 := by
      rw [← hwv] at hdir
      rcases hσ with rfl | rfl <;> grind <;>
        grind <;> linarith
    have hce'' : e' = Chazelle.segment q' w := hce'.trans (Geometry.segment_comm _ _)
    have hwq' : w.2 = q'.2 := hqy'.symm
    -- `e'` is beyond `e`, and fewer chords are beyond `e'`
    have hmemw : ∀ y ∈ e, σ * y.1 ≤ σ * w.1 := fun y hy => by
      grind [mem_seg_sigma]
    have hmemw' : ∀ y ∈ e', σ * w.1 ≤ σ * y.1 := fun y hy => by
      grind [mem_seg_sigma]
    have hwe' : w ∈ e' := by rw [hce']; exact Geometry.left_mem_segment _ _
    have hsub : beyond F e' σ ⊂ beyond F e σ := by
      constructor
      · rintro g ⟨hg, x, hx, hlt⟩
        exact ⟨hg, x, hx, by grind⟩
      · intro h
        obtain ⟨-, x, hx, hlt⟩ := h ⟨he', q', by rw [hce']; exact Geometry.right_mem_segment _ _,
          by grind⟩
        grind
    have hlt := Set.ncard_lt_ncard hsub (hfin.subset fun g hg => hg.1)
    have hIH : ChainOut M F R τ σ e' := by
      first
        | exact by omega
        | exact auto ih e' he' hRe' fun z hz hzD => by grind
    obtain ⟨f, hf, hRf, hadjf, hsidef, z₀', hz₀', hz₀'D, z₁, hz₁, hz₁D, hz₁y, hz₀₁, hgood⟩ := hIH
    have hz₀'s : z₀'.2 = w.2 ∧ σ * w.1 ≤ σ * z₀'.1 ∧ σ * z₀'.1 ≤ σ * q'.1 := by
      grind [mem_seg_sigma]
    have hz₀'q : σ * z₀'.1 < σ * q'.1 := by
      grind
    have hmw : m.2 = w.2 := rfl
    refine ⟨f, hf, hRf, hadjf, hsidef, m, hme, hmD, z₁, hz₁, hz₁D, by rw [hz₁y, hz₀'s.1],
      by linarith [hz₀'s.2.1], fun x h1 h2 => ?_⟩
    rw [hmw]
    rcases lt_trichotomy (σ * x) (σ * w.1) with h | h | h
    · exact halfIn_of_mem hM.isOpen τ (open_pt hqy hσ hop (hm1.trans_le h1) h).2
    · grind [HalfIn]
    · rcases lt_or_ge (σ * x) (σ * z₀'.1) with h' | h'
      · have := (open_pt hwq' hσ (WalkAx.open_rev hop') h (h'.trans hz₀'q)).2
        rw [← hwq'] at this
        exact halfIn_of_mem hM.isOpen τ this
      grind

/-! ## Counting chords at points and positions -/

/-- An admissible chord through a point off the domain is a segment from that point. -/
theorem chord_through (hc : c ∈ M.Adm) (hv : v ∈ c)
    (hvD : v ∉ M.D) :
    ∃ q, c = Chazelle.segment v q ∧ q ≠ v ∧ q.2 = v.2 ∧
      (∀ s ∈ Ioo 0 1, lerp v q s ∈ M.D) ∧ q ∉ M.D := by
  obtain ⟨a, b, hab, hce, hy, hop, ha, hb⟩ := hM.ends c hc
  have hnD : ∀ {x : Point}, WalkEnd M.W c x → x ∉ M.D := by
    rintro x ⟨⟨p, t, hA, rfl⟩, -⟩
    exact hM.trace p hA.1 t hA.2.1 hA.2.2.1.le
  rw [hce] at hv
  obtain ⟨s, hs0, hs1, rfl⟩ := Geometry.mem_segment_iff_lerp.1 hv
  rcases hs0.lt_or_eq with h0 | h0
  · rcases hs1.lt_or_eq with h1 | h1
    · grind
    · subst h1
      rw [Geometry.lerp_one]
      exact ⟨a, hce.trans (Geometry.segment_comm _ _), hab, hy, WalkAx.open_rev hop, hnD ha⟩
  grind

/-- **At most two chords of `F` pass through a point off the domain** (one to the east, one to
the west). -/
theorem ncard_through_le (hF : F ⊆ M.Adm)
    (hvD : v ∉ M.D) : {c | c ∈ F ∧ v ∈ c}.ncard ≤ 2 := by
  classical
  let dir : Set Point → Bool := fun c => decide (∃ x ∈ c, v.1 < x.1)
  have hdir : ∀ c : Set Point, ∀ e', c = Chazelle.segment v e' → (dir c = true ↔ v.1 < e'.1) := by
    intro c e' hce
    simp only [dir, decide_eq_true_eq]
    constructor
    · rintro ⟨x, hx, hlt⟩
      rw [hce] at hx
      obtain_s_3
      simp only [Geometry.lerp_fst] at hlt
      by_contra hle; nlinarith
    · intro hlt
      exact ⟨e', by rw [hce]; exact Geometry.right_mem_segment _ _, hlt⟩
  have key : ∀ {f f' : Point}, (∀ s ∈ Ioo 0 1, lerp v f s ∈ M.D) → f' ∉ M.D →
      f.2 = v.2 → f'.2 = v.2 → (v.1 < f'.1 ∧ f'.1 < f.1 ∨ f.1 < f'.1 ∧ f'.1 < v.1) → False := by
    intro f f' hop hD hf hf' hbtw
    apply hD
    rw [show f' = lerp v f ((f'.1 - v.1) / (f.1 - v.1)) by
        grind]
    apply hop
    rcases_hbtw
    · exact_div_pos
    · exact_div_pos_of_neg_of_neg
  calc {c | c ∈ F ∧ v ∈ c}.ncard ≤ Set.univ.ncard :=
        auto ncard_le_ncard_of_injOn dir _ (by
      intro c hc c' hc' hdd
      obtain ⟨e₁⟩ := chord_through hM (hF hc.1) hc.2 hvD
      obtain ⟨e₂⟩ := chord_through hM (hF hc'.1) hc'.2 hvD
      grind)
    _ = 2 := by rw [ncard_univ, Nat.card_eq_fintype_card]; rfl

/-- At most two chords of `F` are attached at any position. -/
theorem ncard_at_le (hF : F ⊆ M.Adm) (hfin : F.Finite)
    (p : ℕ) (t : ℝ) : {c | c ∈ F ∧ M.W.SideAttach c p t}.ncard ≤ 2 := by
  by_cases hp : p < M.W.n ∧ 0 ≤ t ∧ t ≤ 1
  · refine le_trans (Set.ncard_le_ncard ?_
      (auto hfin.subset)) (ncard_through_le hM hF
        (hM.trace p hp.1 t hp.2.1 hp.2.2))
    grind [Polygon.SideAttach]
  · rw [show {c | c ∈ F ∧ M.W.SideAttach c p t} = ∅ by
        grind [Polygon.SideAttach], Set.ncard_empty]; omega
