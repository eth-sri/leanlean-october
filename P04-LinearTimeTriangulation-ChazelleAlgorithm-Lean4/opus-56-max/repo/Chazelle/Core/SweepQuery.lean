module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepLabelJG

/-!
# The sweep (WP-D), part 6: queries (lemma (Q))

A query point `z` of the sweep (on the walk of `C₁`) whose ray, in the model of `C = J.whole`,
starts in the region `G` of `F₂⁺` and first hits `C` at a point `w` of `C₂` (not of `C₁`): then
the ray starts in a region `V` of `S₂` (in the model of `C₂`) and `V` is the label of `G`
(`RLabel`).  With lemma (K) (`label_right`) the label of `G` is unique, so the sweep, which knows
the label of the current region, answers the query by local shooting in `V` (and in the region of
`S₁` of the query, `SweepAnswer`).

## Generic part

* `approach_edge`, `approach_vertex`: a ray approaching a walk position from inside its left
  sector, inside a region `U`: the position is not a cut and faces `U` (inside a walk edge), or
  the positions just after / just before face `U` (at a walk vertex; when a chord is attached
  there, on the side given by the direction of the ray).  These are the facing statements behind
  `hit_mem_arcSet`, stated so that they can be used in two models with the same walk locally.
* `Corr.sideNext_eq`, `Corr.sidePrev_eq`, `Corr.sideLeft_eq`: the correspondence preserves
  sectors.

## The junction

* `pos_tour_of_mem_set`, `right_cover₂`, `right_vtx0`, `right_split_top`, `dom_right`,
  `dom_left`: bookkeeping.
* `query_right`: **lemma (Q)**.
* `answer_of_label`: **answering a query below both tops from its region of `S₁` and the label
  of its region of `F₂⁺`** (first hit on the arcs of the two regions = first hit of `C`).
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (sideInArc sideLeft sideLeftOf sideCcw sideCross sideDot freeIn regionsIn sideLeft_edge sideLeft_zero sideLeft_not_self sideKey_inj sideCcw_smul)
open Chazelle.Visibility (rayPt rayPt_fst rayPt_snd)
open Chazelle.Geometry (lerp lerp_fst lerp_snd point_ext)
open Chazelle.Jordan (offset SectorSide)
open WalkEmbed

namespace Sweep

/-! ## Approaching a walk position -/

section Approach

variable {U : Set Point} {p : ℕ} {t τ : ℝ}

variable {M : Model}

section
variable (hM : WalkAx M)
include hM

/-- **A ray approaching a position inside a walk edge**: the position is not a cut and faces the
region of the ray. -/
theorem approach_edge {F : Set (Set Point)} (hF : F ⊆ M.Adm) (hfin : F.Finite)
 (hU : U ∈ M.regions F) (hp : p < M.W.n)
    (ht : t ∈ Ioo 0 1) (hτ : τ = 1 ∨ τ = -1)
    (hsec : ∀ s > 0, sideLeft M.W p t (rayPt (M.W.sidePt p t) τ s))
    (happ : ∀ᶠ s in 𝓝[>] 0, rayPt (M.W.sidePt p t) τ s ∈ U) :
    ¬ M.IsCut F (p + t) ∧ M.Faces p t U := by
  obtain ⟨r, hr, hsf⟩ := sector_free hM hF hfin hp ht.1.le ht.2
  have hne := hM.nd p hp
  obtain ⟨s₁, ⟨hs₁U, hs₁B⟩, hs₁pos⟩ := ((happ.and (show ∀ᶠ s in 𝓝[>] 0, rayPt (M.W.sidePt p t) τ s ∈ ball (M.W.sidePt p t) r by
      filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT hr] with s hs hs'
      rw [mem_ball, dist_rayPt _ hτ (le_of_lt hs)]
      grind)).and self_mem_nhdsWithin).exists
  have havoid : ∀ c ∈ F, ∀ᶠ s in 𝓝[>] 0, rayPt (M.W.sidePt p t) τ s ∉ c := by
    intro c hc
    filter_upwards [happ] with s hs hsc
    exact auto ((Chazelle.Chain.regionsIn_subset hU) hs).2
  have hcut : ¬ M.IsCut F (p + t) := by
    rintro ⟨c, hcF, p', t', hA', hk⟩
    obtain ⟨hpp, htt⟩ := sideKey_inj ht.1.le ht.2 hA'.2.1 hA'.2.2.1 hk
    rw [← hpp, ← htt] at hA'
    obtain ⟨d, hd, -, -, hcmem⟩ := attached_opposite hM (hF hcF) hA' hτ (havoid c hcF)
    obtain ⟨r₃, hr₃, hcl⟩ := hA'.2.2.2.2
    set_s₂_2
    have h1 := (sideLeft_edge hne ht _).1 (hsec 1 one_pos)
    have h2 := (sideLeft_edge hne ht _).1 (by
        refine hcl _ (hcmem s₂ hs₂0 (lt_of_le_of_lt (min_le_left _ _) (by linarith))) ?_ ?_
        · intro_h_2
        · rw [dist_rayPt _ (by rcases hτ with rfl | rfl <;> norm_num) hs₂0.le]; grind)
    have_hw0
  refine ⟨hcut, ?_⟩
  have hHc : IsPreconnected (ball (M.W.sidePt p t) r ∩
      {x : Point | 0 < 1 * det (M.W.vtx p) (M.W.vtx ((p + 1) % M.W.n)) x}) :=
    ((convex_ball _ r).inter (Chazelle.Jordan.convex_det_pos _ _ 1)).isPreconnected
  filter_upwards [hM.eventually_offset_left hp ht hr] with δ hδ
  exact (subset_region hU hHc (fun x hx =>
        (show ∀ x ∈ ball (M.W.sidePt p t) r, sideLeft M.W p t x → x ∈ freeIn M.D F by
          intro_x
          exact hcut ⟨c, hcF, p, t, hxc c hcF hxc', rfl⟩) x hx.1 ((sideLeft_edge hne ht x).2 (by grind))) ⟨hs₁B, by simpa using (sideLeft_edge hne ht _).1 (hsec s₁ hs₁pos)⟩ hs₁U) ⟨hδ.1, by simpa using (sideLeft_edge hne ht _).1 hδ.2⟩

/-- **A ray approaching a walk vertex**: if no chord is attached there, the positions just after
and just before face the region of the ray; if a chord is attached there, the ray turns
counterclockwise from the next walk edge or clockwise from the previous one, and the positions
on that side face the region of the ray. -/
theorem approach_vertex {F : Set (Set Point)} (hF : F ⊆ M.Adm) (hfin : F.Finite)
 (hU : U ∈ M.regions F) (hp : p < M.W.n) (hp1 : 1 ≤ p)
    (hτ : τ = 1 ∨ τ = -1)
    (hsec : ∀ s > 0, sideLeft M.W p 0 (rayPt (M.W.sidePt p 0) τ s))
    (happ : ∀ᶠ s in 𝓝[>] 0, rayPt (M.W.sidePt p 0) τ s ∈ U) :
    (¬ M.IsCut F (p + 0) → (∀ᶠ s in 𝓝[>] 0, M.Faces p s U) ∧
      ∀ᶠ s in 𝓝[>] 0, M.Faces (p - 1) (1 - s) U) ∧
    (M.IsCut F (p + 0) →
      (0 < sideCross (M.W.vtx ((p + 1) % M.W.n) - M.W.vtx p) ((τ, 0)) ∨
        0 < sideCross ((τ, 0)) (M.W.vtx ((p + M.W.n - 1) % M.W.n) - M.W.vtx p)) ∧
      (0 < sideCross (M.W.vtx ((p + 1) % M.W.n) - M.W.vtx p) ((τ, 0)) →
        ∀ᶠ s in 𝓝[>] 0, M.Faces p s U) ∧
      (0 < sideCross ((τ, 0)) (M.W.vtx ((p + M.W.n - 1) % M.W.n) - M.W.vtx p) →
        ∀ᶠ s in 𝓝[>] 0, M.Faces (p - 1) (1 - s) U)) := by
  obtain_r_2
  have hUfree := Chazelle.Chain.regionsIn_subset hU
  have hne := hM.nd p hp
  have hball : ∀ᶠ s in 𝓝[>] 0, rayPt (M.W.sidePt p 0) τ s ∈ ball (M.W.sidePt p 0) r := by
    filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT hr] with s hs hs'
    rw [mem_ball, dist_rayPt _ hτ (le_of_lt hs)]
    grind
  obtain ⟨s₁, ⟨hs₁U⟩, hs₁pos⟩ := ((happ.and hball).and self_mem_nhdsWithin).exists
  have hs₁pos' : 0 < s₁ := hs₁pos
  have havoid : ∀ c ∈ F, ∀ᶠ s in 𝓝[>] 0, rayPt (M.W.sidePt p 0) τ s ∉ c := by
    intro c hc
    filter_upwards [happ] with s hs hsc
    exact auto (hUfree hs).2
  have_hn0
  have_hwv
  have_hbv
  have_hB0
  have_hsecv
  have_hs₁B
  refine ⟨fun hcut => ?_, fun hcut => ?_⟩
  · -- no chord is attached at the vertex: the whole sector is free
    have hfreeS : ∀ x ∈ ball (M.W.sidePt p 0) r, sideLeft M.W p 0 x → x ∈ freeIn M.D F := by
      intro_x
      exact hcut ⟨c, hcF, p, 0, hxc c hcF hxc', rfl⟩
    obtain ⟨-, hHc, hoff⟩ := auto Chazelle.Chain.sideSector hav hbv (S := ∅) hr
    have hHfree : ball v r ∩ {x | sideLeftOf a v b x} ⊆ freeIn M.D F := by grind [sideLeftOf]
    have hs₁H : rayPt v τ s₁ ∈ ball v r ∩ {x | sideLeftOf a v b x} := by
      grind [sideLeftOf]
    have hHU := auto subset_region
    refine ⟨?_, ?_⟩
    · filter_upwards_hoff
      have := hHU hδ.2
      rwa [one_mul] at this
    · filter_upwards_hoff
      have := hHU hδ.1
      rw [one_mul] at this
      show_offset
      omega
  -- a chord is attached at the vertex
  obtain_c_10
  obtain ⟨hpp, htt⟩ := sideKey_inj le_rfl one_pos hA'.2.1 hA'.2.2.1 hk
  rw_hpp
  set_s₂
  have hx₂ : sideLeft M.W p 0 (rayPt (M.W.sidePt p 0) (-τ) s₂) := by
    refine hcl _ (hcmem s₂ hs₂0 hs₂d) ?_ ?_
    · intro_h_2
    · rw [dist_rayPt _ (by rcases hτ with rfl | rfl <;> norm_num) hs₂0.le]; omega
  have_hττ
  have_hdm0
  have_hdp
  -- chord points through the sector are on the chord's ray
  have_hchord
  refine ⟨hdich, fun h => ?_, fun h => ?_⟩
  · -- the ray is between the edge after the vertex and the chord
    obtain_hHc_2
    have hHU := auto subset_region
    filter_upwards_hoff
    have := hHU hδ.2
    rwa [one_mul] at this
  · -- the ray is between the chord and the edge before the vertex
    obtain_hHc
    have hHU := auto subset_region
    filter_upwards_hoff
    have := hHU hδ.1
    rw [one_mul] at this
    show_offset
    omega

end

end Approach

/-! ## Non-cut keys near a key -/

/-! ## Two walks along a correspondence: sectors -/

namespace Corr

variable {M M₂ : Model} {F S : Set (Set Point)} {g g' L1 L2 δ : ℕ}

end Corr

namespace Corr0

variable {M M₂ : Model} {F S : Set (Set Point)} {g g' L1 L2 δ : ℕ}

/-- Agreeing next points. -/
theorem sideNext_eq (hC : Corr0 M M₂ F S g g' L1 L2 δ) {d : ℕ} (hd : d < L1 + L2) :
    M.W.sideNext ((g + d) % M.W.n) = M₂.W.sideNext ((g' + dq L1 δ d) % M₂.W.n) := by
  unfold dq
  split_ifs with h
  · exact hC.A1.sideNext_eq h
  · have := auto hC.A2.sideNext_eq (d := d - L1)
    grind

/-- Agreeing previous points (away from the base and the split vertex). -/
theorem sidePrev_eq (hC : Corr0 M M₂ F S g g' L1 L2 δ) {d : ℕ} (hd : d < L1 + L2) {t : ℝ}
    (hsec : t = 0 → d ≠ 0 ∧ d ≠ L1) :
    M.W.sidePrev ((g + d) % M.W.n) t = M₂.W.sidePrev ((g' + dq L1 δ d) % M₂.W.n) t := by
  unfold dq
  split_ifs with h
  · exact auto hC.A1.sidePrev_eq hC.n_pos hC.n₂_pos
  · have := auto hC.A2.sidePrev_eq hC.n_pos hC.n₂_pos (d := d - L1) _ (t := t)
    grind

/-- Agreeing left sectors (away from the base and the split vertex). -/
theorem sideLeft_eq (hC : Corr0 M M₂ F S g g' L1 L2 δ) {d : ℕ} (hd : d < L1 + L2) {t : ℝ}
    (hsec : t = 0 → d ≠ 0 ∧ d ≠ L1) :
    sideLeft M.W ((g + d) % M.W.n) t = sideLeft M₂.W ((g' + dq L1 δ d) % M₂.W.n) t := by
  funext x
  unfold sideLeft
  rw [hC.sidePrev_eq hd hsec, hC.sidePt_eq hd, hC.sideNext_eq hd]

end Corr0

/-! ## Chain facts for the queries -/

/-- A position of the walk of a chain model whose point is a point of the chain other than its
top is a position of the tour, before its last vertex. -/
theorem pos_tour_of_mem_set (C : Chain) (β : Bool) {p : ℕ} (hp : p < (C.sideWalk β).n) {t : ℝ}
    (ht : 0 ≤ t) (ht1 : t < 1) (h : (C.sideWalk β).sidePt p t ∈ C.set)
    (hne : (C.sideWalk β).sidePt p t ≠ C.top) : ∃ i, i < 2 * C.m ∧ p = i + 6 := by
  have hb := C.abs_le_coordBound_of_mem_set h
  have hcb := C.coordBound_lt_radius
  have htop := C.snd_le_top_of_mem_set h
  have_htopR
  · exfalso
    interval_cases p
    · grind
    · grind
    · grind
    · grind
    · grind
    · rw [h5] at htop; nlinarith
  · exfalso
    rw [h6] at htop; nlinarith
  grind

/-- A horizontal subchord through an endpoint of a horizontal chord contains the start of the
ray from that endpoint along the chord. -/
theorem ray_sub_hseg {y a b y' a' b' : ℝ} (hab' : a' < b')
    (hsub : Visibility.hseg y' a' b' ⊆ Visibility.hseg y a b) {w : Point}
    (hw : w ∈ Visibility.hseg y' a' b') (hwend : w = (a, y) ∨ w = (b, y)) {τ : ℝ}
    (hτ : τ = 1 ∨ τ = -1) :
    ∃ ε > 0, ∀ s, 0 < s → s < ε → rayPt w τ s ∈ Visibility.hseg y a b →
      rayPt w τ s ∈ Visibility.hseg y' a' b' := by
  obtain ⟨hwy, hwa, hwb⟩ := hw
  obtain ⟨hy1, ha1, hb1⟩ : ((a', y') : Point) ∈ Visibility.hseg y a b :=
    hsub ⟨rfl, le_rfl, hab'.le⟩
  obtain ⟨hy2, ha2, hb2⟩ : ((b', y') : Point) ∈ Visibility.hseg y a b :=
    hsub ⟨rfl, hab'.le, le_rfl⟩
  rcases hτ with rfl | rfl <;> rcases hwend with rfl | rfl <;> simp only at hwy hwa hwb
  · refine ⟨b' - a, by linarith, fun s hs0 hs1 _ => ⟨?_, ?_, ?_⟩⟩ <;>
      grind <;> linarith
  · refine ⟨1, one_pos, fun s hs0 _ hc => ?_⟩
    grind [Visibility.hseg]
  · refine ⟨1, one_pos, fun s hs0 _ hc => ?_⟩
    grind [Visibility.hseg]
  · refine ⟨b - a', by linarith, fun s hs0 hs1 _ => ⟨?_, ?_, ?_⟩⟩ <;>
      grind <;> linarith

section Junction

variable (J : Merge.Junction)

/-- Points of the domain of `C` not above the top of `C₂` are in the domain of `C₂`. -/
theorem dom_right {x : Point} (hx : x ∈ J.whole.dom) (hx2 : x.2 ≤ J.right.top.2) :
    x ∈ J.right.dom := by
  by_contra h
  rcases (Merge.not_mem_dom_iff J.right hx2).1 h with h1 | h1
  · apply h1
    exact J.whole.dom_subset_box hx
  · exact J.whole.not_mem_set_of_mem_dom hx (J.right_set_subset h1)

/-- The base of the walk of `C₂` is the shared vertex. -/
theorem right_vtx0 : J.right.model.W.vtx (6 + J.right.tpos 0) = J.shared := by
  have hn₂ := cm_n J.right
  have hτ := tpos_lt J.right 0
  have := auto walk_tour J.right 0 0
  rw [add_zero, auto Nat.mod_eq_of_lt, tourV_right_zero] at this
  omega

/-- In case G, the vertex after the gap is the top of `C₂`. -/
theorem right_split_top (h : 0 < J.rδ) :
    J.right.model.W.vtx ((6 + J.right.tpos 0 + (J.rL1 + J.rδ)) %
      J.right.model.W.n) = J.right.top := by
  rw [show J.rL1 + J.rδ = 2 * J.right.m - J.right.tpos 0 + 7 by
      grind [Merge.Junction.rL1, Merge.Junction.rδ], show 6 + J.right.tpos 0 + (2 * J.right.m - J.right.tpos 0 + 7) =
    6 + J.right.tpos 0 + (2 * J.right.m - J.right.tpos 0) + 7 by omega]
  exact walk_box J.right 0 7 le_rfl

/-- **Every tour position of `C₂` (before its last vertex) is covered by the correspondence.** -/
theorem right_cover₂ {i : ℕ} (hi : i < 2 * J.right.m) :
    ∃ d < J.rL1 + J.rL2, dq J.rL1 J.rδ d =
      dOf J.right.model.W.n (6 + J.right.tpos 0) (6 + i) := by
  have hτ' := tpos_lt J.right 0
  have_hm2_2
  rwd [cm_n J.right, FuseMath.dOf_six]
  refine ⟨if (if J.right.tpos 0 ≤ i then i - J.right.tpos 0
      else i + (2 * J.right.m + 7) - J.right.tpos 0) < J.rL1
    then (if J.right.tpos 0 ≤ i then i - J.right.tpos 0
      else i + (2 * J.right.m + 7) - J.right.tpos 0)
    else (if J.right.tpos 0 ≤ i then i - J.right.tpos 0
      else i + (2 * J.right.m + 7) - J.right.tpos 0) - J.rδ, ?_, ?_⟩ <;>
  grind [Merge.Junction.rL1, Merge.Junction.rL2, Merge.Junction.rδ]

end Junction

/-! ## Lemma (Q) -/

section Query

variable (J : Merge.Junction)

set_option hygiene false

local macro "by_cases_hc2" : tactic => `(tactic| (
    by_cases hc2 : J.right.model.IsCut S₂ (((i + 6 : ℕ)) + 0)))

/-- **Lemma (Q): a query sees `C₂` from the label of its region.**  Let the initial part of the
horizontal ray from `z` (not above the top of `C₂`) lie in the region `G` of `F₂⁺` (model of `C`),
and let the first hit of the ray in `C` be a point of `C₂` not on `C₁`.  Then the initial part of
the ray lies in a region `V` of `S₂` (model of `C₂`), and `V` is a label of `G`. -/
theorem query_right (hP : J.P.Simple) {S₂ : Set (Set Point)}
    (hS₂ : S₂ ⊆ J.right.augChords) (hS₂f : S₂.Finite) {G : Set Point}
    (hG : G ∈ J.whole.model.regions (J.F₂plus S₂)) {z : Point}
    (hz : z.2 ≤ J.right.top.2) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hini : ∀ᶠ s in 𝓝[>] 0, rayPt z σ s ∈ G)
    (hw2 : rayPt z σ (J.whole.hitParam z σ) ∈ J.right.set)
    (hw1 : rayPt z σ (J.whole.hitParam z σ) ∉ J.left.set) :
    ∃ V ∈ J.right.model.regions S₂, (∀ᶠ s in 𝓝[>] 0, rayPt z σ s ∈ V) ∧
      J.RLabel S₂ G V := by
  have hCorr := auto corr_right0 J
  have hM := hCorr.hM
  have hFf := F₂plus_finite J hS₂f
  have hz' : z.2 ≤ J.whole.top.2 := hz.trans J.right_top_le
  obtain ⟨hT, hwD, hdom⟩ := Merge.hit_of_freeAt J.whole hz' hσ (hini.mono fun t ht => ((Chazelle.Chain.regionsIn_subset hG) ht).1)
  set T := J.whole.hitParam z σ with hTdef
  set w := rayPt z σ T with hwdef
  have hray := ray_subset_region J.whole (F₂plus_subset J hS₂) hG hσ hT hdom hini
  have_hnσ
  have hback : ∀ s, rayPt w (-σ) s = rayPt z σ (T - s) := by
    grind
  have hwy : w.2 = z.2 := by grind
  have hbackG : ∀ s, 0 < s → s < T → rayPt w (-σ) s ∈ G := by grind
  have hbackD : ∀ s, 0 < s → s < T → rayPt w (-σ) s ∈ J.right.dom := by grind [dom_right]
  -- the hit point is neither the shared vertex nor the top of `C₂`
  have hwv : w ≠ J.shared := fun h => hw1 (h ▸ J.shared_mem_left)
  have hwt : w ≠ J.right.top := by
    intro hwt
    have hkt : J.m₁ + J.right.topIdx ≤ J.whole.m := by
      grind [Merge.Junction.right, Merge.Junction.whole, Chain.topIdx]
    have hvert : J.whole.vertex (J.m₁ + J.right.topIdx) = J.right.top :=
      Merge.Junction.whole_vertex_add J _
    have hdf : J.whole.DirFree (J.m₁ + J.right.topIdx) (-σ) := by
      filter_upwards_Ioo_mem_nhdsGT
      grind
    have he : J.whole.chordSet (J.m₁ + J.right.topIdx) (-σ) ∈ J.F₂plus S₂ :=
      Or.inr ⟨-σ, hnσ, hdf, rfl⟩
    obtain ⟨hpar, -⟩ := Merge.hit_of_freeAt J.whole (J.whole.vertex_snd_le_top hkt) hnσ hdf
    have hpar' : 0 < J.whole.chordParam (J.m₁ + J.right.topIdx) (-σ) := hpar
    set s := min (T / 2) (J.whole.chordParam (J.m₁ + J.right.topIdx) (-σ) / 2) with hs
    have hsP : s < J.whole.chordParam (J.m₁ + J.right.topIdx) (-σ) :=
      lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hmem : rayPt w (-σ) s ∈ J.whole.chordSet (J.m₁ + J.right.topIdx) (-σ) := by
      rw [auto J.whole.chordSet_eq_openChordSet_union]
      grind [Chain.openChordSet]
    exact auto ((Chazelle.Chain.regionsIn_subset hG) (hbackG s (lt_min (by linarith) (by linarith)) (lt_of_le_of_lt (min_le_left _ _) (by linarith)))).2
  -- a position of the walk of `C₂` at the hit point, whose sector contains the backward ray
  obtain ⟨p₂, t₂, hp₂, ht₂, ht₂1, hpt₂, hl₂⟩ :=
    auto J.right.sideSees_chordEnd hP J.right.sideBeta (show w ≠ rayPt w (-σ) (T / 2) by
      grind) _ (by
      intro s hs
      rw [show lerp w (rayPt w (-σ) (T / 2)) s = rayPt w (-σ) (s * (T / 2)) by
          grind]
      exact hbackD _ (by nlinarith [hs.1]) (by nlinarith [hs.2])) (Or.inl hw2)
  obtain ⟨i, hi, rfl⟩ := auto pos_tour_of_mem_set J.right J.right.sideBeta
  -- the corresponding position of the walk of `C`
  obtain ⟨d, hd, hdq⟩ := right_cover₂ J hi
  have hn₂ := cm_n J.right
  have hpos₂ : (6 + J.right.tpos 0 + dq J.rL1 J.rδ d) % J.right.model.W.n = i + 6 := by
    rw [hdq, show i + 6 = 6 + i by ring]
    exact auto add_dOf hCorr.hg'
  have hpt₂' : J.right.model.W.sidePt (i + 6) t₂ = w := hpt₂
  set_P_2
  have hPn : P < J.whole.model.W.n := Nat.mod_lt _ hCorr.n_pos
  have hptW : J.whole.model.W.sidePt P t₂ = w := by
    rw [hPdef, hCorr.sidePt_eq hd t₂, hpos₂]; omega
  have hL1pos : 0 < J.rL1 := by
    have := tpos_lt J.right 0
    have_hm2_2
    unfold Merge.Junction.rL1; split_ifs <;> omega
  have hsecd : t₂ = 0 → d ≠ 0 ∧ d ≠ J.rL1 := by
    intro h0
    refine ⟨fun hd0 => hwv ?_, fun hdL => hwt ?_⟩
    · rw [← hpt₂', h0, Chazelle.Chain.sidePt_zero, ← hpos₂, hd0,
        show dq J.rL1 J.rδ 0 = 0 by grind, add_zero,
        Nat.mod_eq_of_lt hCorr.hg']
      exact right_vtx0 J
    · rw [← hpt₂', h0, Chazelle.Chain.sidePt_zero, ← hpos₂, hdL,
        show dq J.rL1 J.rδ J.rL1 = J.rL1 + J.rδ by grind]
      exact right_split_top J (by
          by_contra hδ0
          have := auto hCorr.hδ
          omega)
  have hsec₂ : ∀ s > 0, sideLeft J.right.model.W (i + 6) t₂
      (rayPt (J.right.model.W.sidePt (i + 6) t₂) (-σ) s) := by
    intro s hs
    exact (sideLeft_rayPt_iff _ _ t₂ (-σ) (by linarith) hs).1 (show sideLeft J.right.model.W (i + 6) t₂
        (rayPt (J.right.model.W.sidePt (i + 6) t₂) (-σ) (T / 2)) by
        rwa [hpt₂'])
  have hsecW : ∀ s > 0, sideLeft J.whole.model.W P t₂
      (rayPt (J.whole.model.W.sidePt P t₂) (-σ) s) := by
    intro s hs
    rw [show sideLeft J.whole.model.W P t₂ =
      sideLeft J.right.model.W (i + 6) t₂ by
        rw [hPdef, hCorr.sideLeft_eq hd hsecd, hpos₂], hptW, ← hpt₂']
    exact hsec₂ s hs
  have happW : ∀ᶠ s in 𝓝[>] 0,
      rayPt (J.whole.model.W.sidePt P t₂) (-σ) s ∈ G := by
    exact (by
                   filter_upwards_Ioo_mem_nhdsGT
                   grind)
  -- the region of `S₂` of the backward ray
  obtain ⟨ε₀, hε₀, hε₀sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (show ∀ᶠ s in 𝓝[>] 0, rayPt w (-σ) s ∈ freeIn J.right.dom S₂ by
      filter_upwards [((hS₂f.eventually_all).2 (show ∀ c ∈ S₂, ∀ᶠ s in 𝓝[>] 0, rayPt w (-σ) s ∉ c by
            intro c hc
            obtain_hL
            by_cases hwc : w ∈ Visibility.hseg y a b
            · have hwend : w = (a, y) ∨ w = (b, y) := by
                obtain ⟨hq2, hqa, hqb⟩ := hwc
                rcases hqa.lt_or_eq with h1 | h1
                · rcases hqb.lt_or_eq with h2 | h2
                  · exact absurd (show w ∈ J.right.dom by
                      rw [show w = (w.1, y) from Prod.ext rfl hq2]
                      exact hH.open_mem w.1 h1 h2) fun h => J.right.not_mem_set_of_mem_dom h hw2
                  grind
                grind
              obtain ⟨e, he, hwe, hec⟩ : ∃ e ∈ J.fusion ∅ S₂, w ∈ e ∧ e ⊆ Visibility.hseg y a b := by
                grind
              obtain ⟨y', a', b', hH', -, rfl⟩ := F₂plus_subset J hS₂ (Or.inl he)
              obtain ⟨ε, hε, hsub⟩ := auto ray_sub_hseg hH'.lt
              filter_upwards [Ioo_mem_nhdsGT (lt_min hε hT)] with s hs hsc
              exact ((Chazelle.Chain.regionsIn_subset hG) (hbackG s hs.1 (lt_of_lt_of_le hs.2 (min_le_right _ _)))).2 ⟨_, Or.inl he, hsub s hs.1 (lt_of_lt_of_le hs.2 (min_le_left _ _)) hsc⟩
            · have hcont : Tendsto (rayPt w (-σ)) (𝓝[>] 0) (𝓝 w) := by
                have := ((Chazelle.Visibility.continuous_rayPt w (-σ)).tendsto 0).mono_left
                  (nhdsWithin_le_nhds (s := Ioi 0))
                grind
              exact hcont ((Chazelle.Chain.isClosed_hseg y a b).isOpen_compl.mem_nhds hwc))), Ioo_mem_nhdsGT hT] with s hs hsT
      refine ⟨hbackD s hsT.1 hsT.2, ?_⟩
      rintro ⟨c, hc, hxc⟩
      exact hs c hc hxc)
  have hε₀' : 0 < ε₀ := hε₀
  set V := connectedComponentIn (freeIn J.right.dom S₂) (rayPt w (-σ) (ε₀ / 2)) with hVdef
  have hV : V ∈ J.right.model.regions S₂ := Chazelle.Chain.mem_regionsIn (hε₀sub ⟨by linarith, by linarith⟩)
  have hsubV : rayPt w (-σ) '' Ioo 0 ε₀ ⊆ V := by
    refine subset_region hV (isPreconnected_Ioo.image _
      (Chazelle.Visibility.continuous_rayPt w (-σ)).continuousOn) ?_
      ⟨ε₀ / 2, ⟨by linarith, by linarith⟩, rfl⟩ (mem_connectedComponentIn (hε₀sub ⟨by linarith, by linarith⟩))
    rintro _ ⟨s, hs, rfl⟩
    exact hε₀sub hs
  have happV : ∀ᶠ s in 𝓝[>] 0, rayPt w (-σ) s ∈ V := by
    filter_upwards [Ioo_mem_nhdsGT hε₀'] with s hs
    exact hsubV ⟨s, hs, rfl⟩
  refine ⟨V, hV, by
      filter_upwards_Ioo_mem_nhdsGT
      have := auto (ray_subset_region J.right hS₂ hV hnσ hT hbackD happV) (T - s)
      grind, ?_⟩
  have happV' : ∀ᶠ s in 𝓝[>] 0,
      rayPt (J.right.model.W.sidePt (i + 6) t₂) (-σ) s ∈ V := by
    rwa [hpt₂']
  have hFs' : J.F₂plus S₂ ⊆ J.whole.model.Adm := F₂plus_subset J hS₂
  rcases ht₂.lt_or_eq with htpos | ht0
  · -- inside a walk edge: the position itself
    obtain ⟨hcutW, hfW⟩ := auto approach_edge hM hFs' hFf hG hPn _ hnσ hsecW happW
    obtain ⟨-, hfV⟩ := auto approach_edge hCorr.hM₂ hS₂ hS₂f hV hp₂ _ hnσ hsec₂ happV'
    exact ⟨d, hd, t₂, by grind, hcutW, hfW, by grind⟩
  -- at a walk vertex: a side where both walks face the regions
  subst ht0
  obtain ⟨hd0⟩ := hsecd rfl
  have hP1 : 1 ≤ P := by
    by_contra hP0
    have hy := congrArg Prod.snd (hptW.symm.trans (show J.whole.model.W.sidePt P 0 =
        (J.whole.top.1 + 0 * (-J.whole.radius - J.whole.top.1), J.whole.radius) by
        rw [show P = 0 by omega]; try exact (J.whole.sidePt_box J.whole.sideBeta 0).1))
    have := J.whole.top_snd_lt_radius
    grind
  obtain ⟨hWnc, hWc⟩ := auto approach_vertex
  obtain ⟨hVnc, hVc⟩ := auto approach_vertex hCorr.hM₂
  rw [show J.whole.model.W.vtx ((P + 1) % J.whole.model.W.n) =
      J.right.model.W.vtx ((i + 6 + 1) % J.right.model.W.n) by
      have := hCorr.sideNext_eq hd
      rw [hpos₂] at this
      exact this, show J.whole.model.W.vtx ((P + J.whole.model.W.n - 1) %
      J.whole.model.W.n) = J.right.model.W.vtx ((i + 6 + J.right.model.W.n - 1) %
      J.right.model.W.n) by
      have := hCorr.sidePrev_eq hd hsecd
      rw [hpos₂] at this
      unfold Polygon.sidePrev at this
      grind, show J.whole.model.W.vtx P = J.right.model.W.vtx (i + 6) by
      rw [← Chazelle.Chain.sidePt_zero, ← Chazelle.Chain.sidePt_zero, hptW, hpt₂']] at hWc
  have key : (∀ᶠ s in 𝓝[>] 0, J.whole.model.Faces P s G ∧
        J.right.model.Faces (i + 6) s V) ∨
      (∀ᶠ s in 𝓝[>] 0, J.whole.model.Faces (P - 1) (1 - s) G ∧
        J.right.model.Faces (i + 6 - 1) (1 - s) V) := by
    by_cases hcW : J.whole.model.IsCut (J.F₂plus S₂) (P + 0)
    · obtain ⟨hd1, hA, hB⟩ := hWc hcW
      rcases hd1 with h | h
      · left
        exact (hA h).and (by
            by_cases_hc2
            · exact by grind
            · exact by grind)
      · right
        exact (hB h).and (by
            by_cases_hc2
            · exact by grind
            · exact by grind)
    · by_cases_hc2
      · obtain ⟨hd2, hA2, hB2⟩ := hVc hc2
        rcases hd2 with h | h
        · left; exact (hWnc hcW).1.and (hA2 h)
        · right; exact (hWnc hcW).2.and (hB2 h)
      · left; exact auto (hWnc hcW).1.and
  rcases key with key | key
  · obtain ⟨s, ⟨⟨hfW, hfV⟩, hnc⟩, hs⟩ := ((key.and
      (eventually_not_cut_after hM hFs' hFf P)).and (Ioo_mem_nhdsGT one_pos)).exists
    exact ⟨d, hd, s, hs, hnc, hfW, by grind⟩
  · obtain ⟨s, ⟨⟨hfW⟩, hnc⟩, hs⟩ := ((key.and
      (eventually_not_cut_before hM hFs' hFf P)).and (Ioo_mem_nhdsGT one_pos)).exists
    have hPm : (6 + J.whole.tpos J.m₁ + (d - 1)) % J.whole.model.W.n = P - 1 := by
      rwd [← mod_pred_mod]
      exact prev_mod hPn hP1
    have hPm₂ : (6 + J.right.tpos 0 + dq J.rL1 J.rδ (d - 1)) % J.right.model.W.n =
        i + 6 - 1 := by
      rw [show dq J.rL1 J.rδ (d - 1) = dq J.rL1 J.rδ d - 1 by
          unfold dq; split_ifs <;> omega, ← mod_pred_mod hCorr.n₂_pos _ (by unfold dq; split_ifs <;> omega), hpos₂]
      exact auto prev_mod
    refine ⟨d - 1, by omega, 1 - s, ⟨by grind, by grind⟩, ?_, ?_, ?_⟩
    · rw [hPm, Nat.cast_sub hP1]
      grind
    all_goals grind

end Query

/-! ## Answering a query from the label -/

section Answer

variable (J : Merge.Junction)

/-- Points of the domain of `C` not above the top of `C₁` are in the domain of `C₁`. -/
theorem dom_left {x : Point} (hx : x ∈ J.whole.dom) (hx2 : x.2 ≤ J.left.top.2) :
    x ∈ J.left.dom := by
  by_contra h
  rcases (Merge.not_mem_dom_iff J.left hx2).1 h with h1 | h1
  · apply h1
    exact J.whole.dom_subset_box hx
  · exact J.whole.not_mem_set_of_mem_dom hx (J.left_set_subset h1)
