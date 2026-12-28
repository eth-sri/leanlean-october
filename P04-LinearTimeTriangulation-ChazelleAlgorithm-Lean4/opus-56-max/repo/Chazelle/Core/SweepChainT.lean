module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepChain

/-!
# The sweep (WP-D), part 8b: chains of chords without `TopStrict` (F2)

With ties at the top of `C₂` (other points of `C₂` at the height `h` of its top `u`), two
things change in the walk along a chain of collinear chords (`SweepChain`):

* a chord of `F₂⁺` in a tie may be a top chord of `C` at `u` ending on `C₂`: it is then an
  augmented chord of `C₂` itself, and the walk tracks it through the family
  `S₂x = S₂ ∪ (F₂⁺ ∩ augChords C₂)` of the model of `C₂` (`local_step2`);
* in case G the chain may reach the split vertex (the copy of `u` in the right stretch), where the
  model of `C₂` has its slit: there the tracked region of `S₂` may switch to the region on the
  other side of the slit, and both are the gap labels (`split_step`).

The walk (`half_walk2`, `end_bound2`) concludes a label, a bound, or a pair of gap labels, and
lemma (E) holds in the weakened form of (K3) (`label_side_gen2`).

* `shared_eq_top_of_snd`: the shared vertex at the height of the top is the top (least index).
* `S₂x`, `corr_right0x`: the enlarged family and its correspondence.
* `OffOut`, `partner_cases`: a chord of `F₂⁺` attached in the stretch is an augmented chord of
  `C₂`, or its other end is off the stretch.
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (sideInArc sideLeft sideLeftOf sideCcw sideCross sideDot freeIn regionsIn)
open Chazelle.Visibility (rayPt rayPt_fst rayPt_snd)
open Chazelle.Geometry (lerp)
open WalkEmbed

namespace Sweep

/-! ## Generic helpers -/

section Generic

variable {a b x t ρ dir : ℝ} {M : Model} {p : ℕ} {U V c : Set Point} {F F' : Set (Set Point)}

/-- A property eventually true just after `0` holds on an interval `(0, δ)`. -/
theorem exists_of_eventually_gt {P : ℝ → Prop} (h : ∀ᶠ s in 𝓝[>] 0, P s) :
    ∃ δ > 0, ∀ s, 0 < s → s < δ → P s := by
  obtain_u_4
  exact ⟨u, hu, fun s h0 h1 => hsub (by grind)⟩

/-- Keys just before a key inside an open cyclic interval are inside it. -/
theorem sideInArc_eventually_sub (h : sideInArc a b x) :
    ∀ᶠ s in 𝓝[>] 0, sideInArc a b (x - s) := by
  unfold_sideInArc
  · filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (show 0 < x - a by linarith [h.1])]
      with s hs hs'
    grind
  · rcases h with h | h
    · filter_upwards [Ioo_mem_nhdsGT (show 0 < x - a by linarith)] with s hs
      grind
    · filter_upwards [self_mem_nhdsWithin] with s hs
      grind

theorem faces_mono (h : M.Faces p t U)
    (hUV : U ⊆ V) : M.Faces p t V :=
  auto h.mono

theorem afterFaces_mono (h : AfterFaces M p t U)
    (hUV : U ⊆ V) : AfterFaces M p t V := by
  grind [AfterFaces, faces_mono]

theorem beforeFaces_mono
    (h : BeforeFaces M p t U) (hUV : U ⊆ V) : BeforeFaces M p t V := by
  grind [BeforeFaces, faces_mono]

theorem facedSide_mono
    (h : FacedSide M p t ρ dir U) (hUV : U ⊆ V) : FacedSide M p t ρ dir V :=
  ⟨fun h' => afterFaces_mono (h.1 h') hUV, fun h' => beforeFaces_mono (h.2 h') hUV⟩

theorem sideOf_mono (h : M.SideOf ρ c U)
    (hUV : U ⊆ V) : M.SideOf ρ c V :=
  fun z hz hzD => auto (h z hz hzD).mono

section
variable (hM : WalkAx M)
include hM

/-- An admissible chord has a point in the domain. -/
theorem adm_mem_dom (hc : c ∈ M.Adm) :
    ∃ z ∈ c, z ∈ M.D := by
  obtain ⟨a, b, -, hcab, -, hopen, -⟩ := hM.ends c hc
  refine ⟨lerp a b (1 / 2), ?_, by grind⟩
  grind [segment]

/-- Every chord of a finite admissible family has a region on each side. -/
theorem side_region_exists' (hF : F ⊆ M.Adm)
    (hfin : F.Finite) (hc : c ∈ F) (hρ : ρ = 1 ∨ ρ = -1) :
    ∃ U ∈ M.regions F, M.SideOf ρ c U := by
  obtain_Up
  · exact ⟨Up, hUp, fun z hz hzD => auto (hside z hz hzD).mono⟩
  · exact_Dn

end

/-- A region of a finer family lies in a region of a coarser one. -/
theorem super_region (hFF : F ⊆ F')
    (hU : U ∈ M.regions F') : ∃ V ∈ M.regions F, U ⊆ V := by
  obtain ⟨z, hz, rfl⟩ := hU
  refine ⟨connectedComponentIn (freeIn M.D F) z, ⟨z, (sdiff_subset_sdiff_right (Set.sUnion_mono hFF)) hz, rfl⟩, ?_⟩
  exact (isPreconnected_connectedComponentIn).subset_connectedComponentIn
    (mem_connectedComponentIn hz) ((connectedComponentIn_subset _ _).trans (sdiff_subset_sdiff_right (Set.sUnion_mono hFF)))

/-- **The region of a finer family on a side of a chord** lies in the region of the coarser
family on that side. -/
theorem sub_region_side (hM : WalkAx M) (hFF : F ⊆ F')
    (hF' : F' ⊆ M.Adm) (hfin : F'.Finite) (hc : c ∈ F')
    (hρ : ρ = 1 ∨ ρ = -1) (hV : V ∈ M.regions F) (hVs : M.SideOf ρ c V) :
    ∃ U ∈ M.regions F', U ⊆ V ∧ M.SideOf ρ c U := by
  obtain ⟨U, hU, hUs⟩ := auto side_region_exists'
  refine ⟨U, hU, ?_, hUs⟩
  obtain ⟨z, hz, hzD⟩ := adm_mem_dom hM (hF' hc)
  obtain ⟨δ, h1, h2⟩ := ((hUs z hz hzD).and (hVs z hz hzD)).exists
  obtain ⟨w, -, rfl⟩ := hU
  exact subset_region hV isPreconnected_connectedComponentIn
    ((connectedComponentIn_subset _ _).trans (sdiff_subset_sdiff_right (Set.sUnion_mono hFF))) h1 h2

end Generic

/-! ## The shared vertex at the top height -/

set_option hygiene false

local macro "obtain_f" : tactic => `(tactic| (
    obtain ⟨f', hf', hne, hA'⟩ := htie
    obtain ⟨-, hhor, hdn, -⟩ := auto FW2 f'))

local macro "by_cases_htie" : tactic => `(tactic| (
    by_cases htie : ∃ f' ∈ J.F₂plus S₂, f' ≠ f ∧ W.SideAttach f' Pu 0))

local macro "rcases_hf" : tactic => `(tactic| (
    rcases hf with ((⟨c₀, hc₀, -, rfl⟩ | ⟨c₀, hc₀, -, rfl⟩) | ⟨σ, -, -, rfl⟩) | ⟨σ, -, -, rfl⟩))

local macro "exfalso_h2" : tactic => `(tactic| (
    exfalso
    subst h2
    rcases h with ⟨h3, h4, h5⟩ | ⟨h3, h4 | h4⟩ | ⟨h3, h4, h5⟩ | ⟨h3, h4, h5 | h5⟩))

local macro "obtain_y_5" : tactic => `(tactic| (
    obtain ⟨y, a, b, -, hy, rfl, -⟩ := Merge.augChords_spec (hS₂ (show c₀ ∈ S₂ by grind))
    rw [hz'.1]; omega))

local macro "obtain_U_3" : tactic => `(tactic| (
    obtain ⟨U', hU', hU's⟩ := side_region_exists' hC.hM₂ hSs hSx.1 hc'x (Or.inl rfl)
    obtain ⟨V', hV', hU'V'⟩ := super_region (subset_S₂x J S₂) hU'))

local macro "set_P_3" : tactic => `(tactic| (
    set P := (6 + J.whole.tpos J.m₁ + d) % W.n with hPdef
    set P₂ := (6 + J.right.tpos 0 + dq J.rL1 J.rδ d) % W₂.n with hP₂def))

local macro "refine_inr_2" : tactic => `(tactic| (
    refine Or.inr ⟨hgapV, f', hf', hne, hA', by grind, ?_⟩
    rcases hpart f' hf' hA' with ⟨c', hc'x, hfc'⟩ | hoff))

section Basic

variable (J : Merge.Junction)

/-- **The shared vertex at the height of the top of `C₂` is the top** (`topIdx` is the least
index of a topmost vertex, and the shared vertex is vertex `0` of `C₂`). -/
theorem shared_eq_top_of_snd (h : J.right.top.2 ≤ J.shared.2) : J.shared = J.right.top := by
  show J.shared = J.right.vertex J.right.topIdx
  rw [show J.right.topIdx = 0 by
      apply Nat.le_zero.1
      refine J.right.topIdx_min (Nat.zero_le _) fun i hi => ?_
      exact (J.right.vertex_snd_le_top hi).trans h, J.right_vertex_zero]

/-- **The chords of `F₂⁺` are not above the top of `C₂`.** -/
theorem F₂plus_snd_le {S₂ : Set (Set Point)} (hS₂ : S₂ ⊆ J.right.augChords)
    {f : Set Point} (hf : f ∈ J.F₂plus S₂) {z : Point} (hz : z ∈ f) : z.2 ≤ J.right.top.2 := by
  rcases_hf
  · have hz' := auto J.shoot_lend_subset _ hz
    obtain_y_5
  · have hz' := auto J.shoot_rend_subset _ hz
    obtain_y_5
  · rw [Chain.chordSet_eq_hseg] at hz
    rw [hz.1, Merge.Junction.whole_vertex_m₁]
    exact J.right.snd_le_top_of_mem_set J.shared_mem_right
  · rw [Chain.chordSet_eq_hseg] at hz
    rw [hz.1, Merge.Junction.whole_vertex_add]
    exact J.right.vertex_snd_le_top J.right.topIdx_le

/-- **The kinds of chords of `F₂⁺`**: inside a chord of `S₂`, through the shared vertex, or
through the top of `C₂`. -/
theorem F₂plus_kind {S₂ : Set (Set Point)} (hS₂ : S₂ ⊆ J.right.augChords)
    {f : Set Point} (hf : f ∈ J.F₂plus S₂) :
    (∃ c ∈ S₂, f ⊆ c) ∨ J.shared ∈ f ∨ J.right.top ∈ f := by
  rcases_hf
  · exact Or.inl ⟨c₀, by grind, auto J.shoot_lend_subset⟩
  · exact Or.inl ⟨c₀, by grind, auto J.shoot_rend_subset⟩
  · right; left
    exact Geometry.left_mem_segment _ _
  · right; right
    show J.right.vertex J.right.topIdx ∈ _
    rw [← Merge.Junction.whole_vertex_add]
    exact Geometry.left_mem_segment _ _

end Basic

/-! ## The enlarged family of `C₂` -/

section Family

variable (J : Merge.Junction)

/-- **The family of `C₂` along the stretch**: `S₂` together with the chords of `F₂⁺` that are
augmented chords of `C₂` (such as a top chord of `C` at the top of `C₂` ending on `C₂`). -/
def S₂x (S₂ : Set (Set Point)) : Set (Set Point) :=
  S₂ ∪ {e | e ∈ J.F₂plus S₂ ∧ e ∈ J.right.augChords}

theorem subset_S₂x (S₂ : Set (Set Point)) : S₂ ⊆ S₂x J S₂ := subset_union_left

theorem S₂x_subset {S₂ : Set (Set Point)} (hS₂ : S₂ ⊆ J.right.augChords) :
    S₂x J S₂ ⊆ J.right.augChords := by
  grind [S₂x]

theorem S₂x_finite {S₂ : Set (Set Point)} (hS₂f : S₂.Finite) : (S₂x J S₂).Finite :=
  hS₂f.union (auto (F₂plus_finite J hS₂f).subset)

theorem S₂x_family {Q : Polygon} {S₂ : Set (Set Point)}
    (hS₂ : J.right.model.ChordFamily Q S₂)
    (hF : J.whole.model.ChordFamily Q (J.F₂plus S₂)) :
    J.right.model.ChordFamily Q (S₂x J S₂) := by
  grind [Model.ChordFamily, S₂x, Chain.model, S₂x_finite]

/-- **The right correspondence with the enlarged family.** -/
theorem corr_right0x (hP : J.P.Simple) {S₂ : Set (Set Point)}
    (hS₂ : S₂ ⊆ J.right.augChords) (hS₂f : S₂.Finite) :
    Corr0 J.whole.model J.right.model (J.F₂plus S₂) (S₂x J S₂)
      (6 + J.whole.tpos J.m₁) (6 + J.right.tpos 0) J.rL1 J.rL2 J.rδ := by
  have hC := auto corr_right0 J
  refine { hC with hS := S₂x_subset J hS₂, hSfin := S₂x_finite J hS₂f, trans := ?_ }
  rintro c (hc | ⟨hcF, -⟩) q hq hqD hqv
  · exact auto hC.trans c hc q
  grind

/-- The other attachments of a chord of `F₂⁺` are off the open right stretch. -/
def OffOut (f : Set Point) (P : ℕ) (t : ℝ) : Prop :=
  ∀ p' t', J.whole.model.W.SideAttach f p' t' →
    J.whole.model.W.sidePt p' t' ≠ J.whole.model.W.sidePt P t →
    ¬ (0 < off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (p' + t') ∧
      off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (p' + t') <
        ((J.rL1 + J.rL2 : ℕ)))

/-- **The points of the stretch are not in the domain of `C₂`.** -/
theorem stretch_not_dom₂ (hP : J.P.Simple) {S₂ : Set (Set Point)}
    (hS₂ : S₂ ⊆ J.right.augChords) (hS₂f : S₂.Finite) {p : ℕ}
    (hp : p < J.whole.model.W.n) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hin : 0 < off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (p + t) ∧
      off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (p + t) <
        ((J.rL1 + J.rL2 : ℕ))) :
    J.whole.model.W.sidePt p t ∉ J.right.dom := by
  have hC := auto corr_right0 J
  obtain ⟨hpd, hoff⟩ := auto hC.decomp
  set d := dOf J.whole.model.W.n (6 + J.whole.tpos J.m₁) p
  rw [← hpd, hC.sidePt_eq (by
      have_d_2
      exact_mod_cast this) t]
  exact hC.hM₂.trace _ (Nat.mod_lt _ hC.n₂_pos) t ht0 ht1.le

/-- **A chord of `F₂⁺` attached in the right stretch is an augmented chord of `C₂`, or its other
end is off the stretch.** -/
theorem partner_cases (hP : J.P.Simple) {S₂ : Set (Set Point)}
    (hS₂ : S₂ ⊆ J.right.augChords) (hS₂f : S₂.Finite) {f : Set Point}
    (hf : f ∈ J.F₂plus S₂) {p : ℕ} {t : ℝ} (hA : J.whole.model.W.SideAttach f p t)
    (hin : 0 < off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (p + t) ∧
      off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (p + t) <
        ((J.rL1 + J.rL2 : ℕ))) :
    f ∈ J.right.augChords ∨ OffOut J f p t := by
  by_cases hfA : f ∈ J.right.augChords
  · grind
  right
  intro p' t' hB hne hin'
  obtain ⟨y, a, b, hH, -, rfl, -⟩ := Merge.augChords_spec (F₂plus_subset J hS₂ hf)
  have hw := stretch_not_dom₂ J hP hS₂ hS₂f hA.1 hA.2.1 hA.2.2.1 hin
  have hw' := stretch_not_dom₂ J hP hS₂ hS₂f hB.1 hB.2.1 hB.2.2.1 hin'
  have hyh : y ≤ J.right.top.2 := by
    have := F₂plus_snd_le J hS₂ hf hA.2.2.2.1
    rwa [hA.2.2.2.1.1] at this
  -- an end of a point of the chord off the domain
  have hend : ∀ z ∈ Visibility.hseg y a b, z ∉ J.whole.model.D → z.1 = a ∨ z.1 = b := by
    rintro z ⟨hzy, hza, hzb⟩ hzD
    rcases hza.lt_or_eq with h1 | h1
    · rcases hzb.lt_or_eq with h2 | h2
      · exact absurd (show z ∈ J.whole.model.D by
          rw [show z = (z.1, y) from Prod.ext rfl hzy]; exact hH.open_mem z.1 h1 h2) hzD
      grind
    grind
  have hpt : ∀ z ∈ Visibility.hseg y a b, z.1 = a ∨ z.1 = b → z = (a, y) ∨ z = (b, y) := by
    grind [Visibility.hseg]
  apply hfA
  refine ⟨y, a, b, ⟨hH.lt, ?_, ?_, fun x h1 h2 => ?_⟩, hyh, rfl⟩
  rotate_right
  · exact auto dom_right J (hH.open_mem x h1 h2)
  all_goals
    intro hD
    have e1 := hpt _ hA.2.2.2.1 (hend _ hA.2.2.2.1 ((auto corr_right0 J).hM.trace _ hA.1 t hA.2.1 hA.2.2.1.le))
    have e2 := hpt _ hB.2.2.2.1 (hend _ hB.2.2.2.1 ((auto corr_right0 J).hM.trace _ hB.1 t' hB.2.1 hB.2.2.1.le))
    grind

end Family

/-! ## Junction facts without `TopStrict` -/

section JunctionFacts2

variable (J : Merge.Junction)

/-- **`RLabel` from the positions just after a position of the right stretch.** -/
theorem rlabel_after2 (hP : J.P.Simple) {S₂ : Set (Set Point)}
    (hS₂ : S₂ ⊆ J.right.augChords) (hS₂f : S₂.Finite) {d : ℕ} (hd : d < J.rL1 + J.rL2)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) {G V : Set Point}
    (hW : AfterFaces J.whole.model
      ((6 + J.whole.tpos J.m₁ + d) % J.whole.model.W.n) t G)
    (hW₂ : AfterFaces J.right.model
      ((6 + J.right.tpos 0 + dq J.rL1 J.rδ d) % J.right.model.W.n) t V) :
    J.RLabel S₂ G V := by
  have_hC_2
  have hs1 : s < δ := lt_of_lt_of_le hs.2 ((min_le_left _ _).trans (min_le_left _ _))
  refine ⟨d, hd, t + s, ⟨by grind, by grind⟩, ?_, by grind, auto h2 s hs.1 (lt_of_lt_of_le hs.2 ((min_le_left _ _).trans (min_le_right _ _)))⟩
  grind

/-- **`RLabel` from the positions just before a position of the right stretch.** -/
theorem rlabel_before2 (hP : J.P.Simple) {S₂ : Set (Set Point)}
    (hS₂ : S₂ ⊆ J.right.augChords) (hS₂f : S₂.Finite) {d : ℕ} (hd : d < J.rL1 + J.rL2)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (hsec : t = 0 → d ≠ 0 ∧ d ≠ J.rL1) {G V : Set Point}
    (hW : BeforeFaces J.whole.model
      ((6 + J.whole.tpos J.m₁ + d) % J.whole.model.W.n) t G)
    (hW₂ : BeforeFaces J.right.model
      ((6 + J.right.tpos 0 + dq J.rL1 J.rδ d) % J.right.model.W.n) t V) :
    J.RLabel S₂ G V := by
  have hC := auto corr_right0 J
  obtain ⟨δ, hδ, h1a⟩ := hW
  obtain ⟨δ₂, hδ₂, h2a⟩ := hW₂
  rcases ht0.lt_or_eq with htpos | ht00
  · obtain ⟨s⟩ := ((eventually_not_cut_before hC.hM hC.hF hC.hfin
      ((((6 + J.whole.tpos J.m₁ + d) % J.whole.model.W.n : ℕ)) + t)).and
      (Ioo_mem_nhdsGT (show 0 < min (min δ δ₂) t from
        lt_min (lt_min hδ hδ₂) htpos))).exists
    grind [Merge.Junction.RLabel]
  · subst ht00
    set_P_2
    set P' := (P + J.whole.model.W.n - 1) % J.whole.model.W.n with hP'def
    have hPm : (6 + J.whole.tpos J.m₁ + (d - 1)) % J.whole.model.W.n = P' := by
      rw [hP'def, hPdef, auto mod_pred_mod hC.n_pos]
    have hPm₂ : (6 + J.right.tpos 0 + dq J.rL1 J.rδ (d - 1)) % J.right.model.W.n =
        ((6 + J.right.tpos 0 + dq J.rL1 J.rδ d) % J.right.model.W.n +
          J.right.model.W.n - 1) % J.right.model.W.n := by
      rw [show dq J.rL1 J.rδ (d - 1) = dq J.rL1 J.rδ d - 1 by
          grind, auto mod_pred_mod hC.n₂_pos]
    obtain ⟨s⟩ := ((eventually_not_cut_before hC.hM hC.hF hC.hfin
      (((P' : ℕ)) + 1)).and
      (Ioo_mem_nhdsGT (show 0 < min (min δ δ₂) 1 from
        lt_min (lt_min hδ hδ₂) one_pos))).exists
    grind [Merge.Junction.RLabel]

/-- **A chord of `S₂` containing a chord of `F₂⁺` attached at a position of the right stretch is
attached at the corresponding position of the walk of `C₂`.** -/
theorem attach_counterpart2 (hP : J.P.Simple) {S₂ : Set (Set Point)}
    (hS₂ : S₂ ⊆ J.right.augChords) (hS₂f : S₂.Finite) {d : ℕ} (hd : d < J.rL1 + J.rL2)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (hsec : t = 0 → d ≠ 0 ∧ d ≠ J.rL1)
    {f c : Set Point} (hf : f ∈ J.F₂plus S₂) (hc : c ∈ J.right.augChords) (hfc : f ⊆ c)
    (hfA : J.whole.model.W.SideAttach f
      ((6 + J.whole.tpos J.m₁ + d) % J.whole.model.W.n) t) :
    J.right.model.W.SideAttach c
      ((6 + J.right.tpos 0 + dq J.rL1 J.rδ d) % J.right.model.W.n) t := by
  have hC := auto corr_right0 J
  set w := J.whole.model.W.sidePt ((6 + J.whole.tpos J.m₁ + d) %
    J.whole.model.W.n) t with hwdef
  have hw₂ := (hC.sidePt_eq hd t).symm
  rw [← hwdef] at hw₂
  obtain ⟨y, a, b, hH, -, hcdef, -⟩ := Merge.augChords_spec hc
  obtain ⟨y₁, a₁, b₁, hH₁, -, hfdef⟩ := F₂plus_subset J hS₂ hf
  have hwf : w ∈ f := hfA.2.2.2.1
  have hwc := hfc hwf
  obtain ⟨rf, hrf, hlf⟩ := hfA.2.2.2.2
  have hab₁ := hH₁.lt
  refine ⟨Nat.mod_lt _ hC.n₂_pos, ht0, ht1, by grind, min rf (b₁ - a₁),
    lt_min hrf (by linarith), fun x hx hxne hxd => ?_⟩
  rw [hw₂] at hxne hxd
  rw [← hC.sideLeft_eq hd hsec]
  refine hlf x ?_ hxne (lt_of_lt_of_le hxd (min_le_left _ _))
  have hxd' : dist x w < b₁ - a₁ := lt_of_lt_of_le hxd (min_le_right _ _)
  have hx1 : |x.1 - w.1| < b₁ - a₁ := by
    have := auto (le_max_left _ _).trans_lt
    omega
  rw [hfdef] at hwf hfc ⊢
  rw [hcdef] at hwc hfc hx
  obtain ⟨hwy₁⟩ := hwf
  obtain ⟨hwy, hwa, hwb⟩ := hwc
  obtain ⟨hxy⟩ := hx
  obtain ⟨hy1, ha1, -⟩ : ((a₁, y₁) : Point) ∈ Visibility.hseg y a b := hfc ⟨rfl, le_rfl, hab₁.le⟩
  obtain ⟨-, -, hb1⟩ : ((b₁, y₁) : Point) ∈ Visibility.hseg y a b := hfc ⟨rfl, hab₁.le, le_rfl⟩
  have hwend : w.1 = a ∨ w.1 = b := by
    rcases hwa.lt_or_eq with h1 | h1
    · rcases hwb.lt_or_eq with h2 | h2
      · exact absurd (show w ∈ J.right.dom by
          rw [show w = (w.1, y) from Prod.ext rfl hwy]; exact hH.open_mem w.1 h1 h2) (by rw [← hw₂]; exact hC.hM₂.trace _ (Nat.mod_lt _ hC.n₂_pos) t ht0 ht1.le)
      grind
    grind
  refine ⟨by grind, ?_, ?_⟩ <;> grind <;>
    grind <;> grind

/-- **No tie at the top of `C₂`** on the right stretch: two chords of `F₂⁺` are never attached at
one position of the right stretch whose point is the top of `C₂` (the corresponding position of
the walk of `C₂` is next to the slit). -/
theorem no_tie_at_top2 (hP : J.P.Simple) {S₂ : Set (Set Point)}
    (hS₂ : S₂ ⊆ J.right.augChords) (hS₂f : S₂.Finite) {d : ℕ} (hd : d < J.rL1 + J.rL2)
    (hsec : d ≠ 0 ∧ d ≠ J.rL1) {e e' : Set Point} (he : e ∈ J.F₂plus S₂)
    (he' : e' ∈ J.F₂plus S₂) (hne : e ≠ e')
    (hA : J.whole.model.W.SideAttach e
      ((6 + J.whole.tpos J.m₁ + d) % J.whole.model.W.n) 0)
    (hA' : J.whole.model.W.SideAttach e'
      ((6 + J.whole.tpos J.m₁ + d) % J.whole.model.W.n) 0)
    (htop : J.whole.model.W.sidePt
      ((6 + J.whole.tpos J.m₁ + d) % J.whole.model.W.n) 0 = J.right.top) : False := by
  have hC := auto corr_right0 J
  have hF := hC.hF
  set_W_3
  set_P_3
  have hsec' : (0 : ℝ) = 0 → d ≠ 0 ∧ d ≠ J.rL1 := fun _ => hsec
  -- east and west chords
  obtain ⟨ce, cw, hce, hcw, hAe, hAw, hE, hW⟩ : ∃ ce cw, ce ∈ J.F₂plus S₂ ∧ cw ∈ J.F₂plus S₂ ∧
      W.SideAttach ce P 0 ∧ W.SideAttach cw P 0 ∧ (∀ z ∈ ce, (W.sidePt P 0).1 ≤ z.1) ∧
      (∀ z ∈ cw, z.1 ≤ (W.sidePt P 0).1) := by
    rcases hC.hM.tie_pair hF he he' hne hA hA' with ⟨h1⟩ | ⟨h1⟩
    all_goals grind
  obtain ⟨-, s₁, s₂, hs₁, hs₂, hsE, hsW⟩ := auto hC.hM.tie_setup (hF hce) (hF hcw)
  obtain ⟨-, hhor, -⟩ := hC.hM.tie_shape hF hce hcw hAe hAw hE hW
  have hv : J.whole.model.wa P = J.right.top := by
    grind [Model.wa, Polygon.sidePt]
  have hv₂ : W₂.vtx P₂ = J.right.top := by
    have := hC.sidePt_eq hd 0
    rw [Chazelle.Chain.sidePt_zero, Chazelle.Chain.sidePt_zero] at this
    rw [← this, ← htop, Chazelle.Chain.sidePt_zero]
  have hP₂n : P₂ < W₂.n := Nat.mod_lt _ hC.n₂_pos
  obtain ⟨-, i, hi, hP₂i, -⟩ := pos_eq_vertex J.right hP J.right.sideBeta hP₂n le_rfl
    zero_lt_one J.right.topIdx_le (by rwa [Chazelle.Chain.sidePt_zero])
  have hn₂ : W₂.n = 2 * J.right.m + 7 := cm_n J.right
  have hm1 := J.right.one_le
  rcases lt_or_gt_of_ne hhor with hdown | hup
  · -- the leaving edge goes down: the upward direction is in the sector
    obtain ⟨-, hX⟩ := Tie.ccw_down hs₂ (by simp only [Prod.snd_sub]; linarith) hsW
    obtain ⟨r, hr, hsf⟩ := sector_free hC.hM₂ hC.hS hC.hSfin hP₂n le_rfl zero_lt_one
    rw [Chazelle.Chain.sidePt_zero, hv₂] at hsf
    have hR := J.right.top_snd_lt_radius
    set ε := min (r / 2) ((J.right.radius - J.right.top.2) / 2) with hε
    have_hε0_3
    apply ((hsf _ (by
        rw [mem_ball, Prod.dist_eq]
        simp only [Real.dist_eq, sub_self, abs_zero, add_sub_cancel_left, abs_of_pos hε0]
        rw [max_eq_right hε0.le]
        exact lt_of_le_of_lt (min_le_left _ _) (by linarith)) ((show ∀ ε > 0, sideLeft W₂ P₂ 0 ((J.right.top.1, J.right.top.2 + ε) : Point) by
          intro ε hε
          rw [← hC.sideLeft_eq hd hsec', Chazelle.Chain.sideLeft_zero]
          unfold Chazelle.Chain.sideLeftOf
          have key := hX (((J.right.top.1, J.right.top.2 + ε) : Point) - J.whole.model.wa P)
            (Or.inr (Or.inl (by rw [hv]; simp only [Prod.snd_sub]; linarith)))
          rw [hv] at key
          rwa [show J.whole.model.W.vtx
          ((6 + J.whole.tpos J.m₁ + d) % J.whole.model.W.n) = J.right.top from hv]) ε hε0)).1).2
    right
    show _ ∈ Chazelle.segment _ _
    rw [Geometry.mem_segment_iff_lerp]
    refine ⟨ε / (J.right.radius - J.right.top.2), by positivity, ?_, ?_⟩
    · rw [div_le_one (by linarith)]; linarith [min_le_right (r / 2) ((J.right.radius - J.right.top.2) / 2)]
    · apply Geometry.point_ext
      · simp [Geometry.lerp, Chain.slitTop]
      · simp only [Geometry.lerp_snd, Chain.slitTop]
        rw [div_mul_cancel₀ _ (by linarith)]
  · -- the leaving edge goes up: both neighbours would be above the top
    have hB2 : 0 < (J.whole.model.wb P - J.whole.model.wa P).2 := by
      simp only [Prod.snd_sub]; linarith
    obtain ⟨hA2, -⟩ := Tie.ccw_up hs₁ hB2 hsE
    rw [show J.whole.model.wb P = W₂.vtx ((P₂ + 1) % W₂.n) from hC.sideNext_eq hd, hv] at hB2
    rw [show W.vtx ((P + W.n - 1) % W.n) = W₂.vtx ((P₂ + W₂.n - 1) % W₂.n) by
        have := hC.sidePrev_eq hd hsec'
        unfold Polygon.sidePrev at this
        grind, show J.whole.model.wa P = W.vtx P from rfl] at hA2
    rw [show W.vtx P = J.right.top from hv] at hA2
    simp only [Prod.snd_sub] at hB2 hA2
    rw [hP₂i] at hB2 hA2
    rcases lt_or_eq_of_le hi with hi' | hi'
    · rwd [show (i + 6 + 1) % W₂.n = (i + 1) + 6 by
          exact auto Nat.mod_eq_of_lt, hW₂def, cm_W, J.right.sideWalk_vtx_tour] at hB2
      have := J.right.vertex_snd_le_top (J.right.sideIdx_le J.right.sideBeta (i + 1))
      unfold Chain.sideTour at hB2
      linarith
    · rwd [show (i + 6 + W₂.n - 1) % W₂.n = (i - 1) + 6 by
          rwd [hn₂, show i + 6 + (2 * J.right.m + 7) - 1 = (i - 1 + 6) + (2 * J.right.m + 7) by
            omega, Nat.add_mod_right, Nat.mod_eq_of_lt], hW₂def, cm_W, J.right.sideWalk_vtx_tour] at hA2
      have := J.right.vertex_snd_le_top (J.right.sideIdx_le J.right.sideBeta (i - 1))
      unfold Chain.sideTour at hA2
      linarith

/-- **`RLabel` from the positions just before a vertex position of the stretch** (offset
`1 ≤ d ≤ rL1 + rL2`): the corresponding positions of the walk of `C₂` are those just before the
position following the counterpart of `d - 1`.  This covers the split vertex (`d = rL1`, case G)
and the end of the stretch (`d = rL1 + rL2`). -/
theorem rlabel_before0_2 (hP : J.P.Simple) {S₂ : Set (Set Point)}
    (hS₂ : S₂ ⊆ J.right.augChords) (hS₂f : S₂.Finite) {d : ℕ} (hd1 : 1 ≤ d)
    (hd : d ≤ J.rL1 + J.rL2) {G V : Set Point}
    (hW : BeforeFaces J.whole.model
      ((6 + J.whole.tpos J.m₁ + d) % J.whole.model.W.n) 0 G)
    (hW₂ : BeforeFaces J.right.model
      ((6 + J.right.tpos 0 + (dq J.rL1 J.rδ (d - 1) + 1)) % J.right.model.W.n) 0 V) :
    J.RLabel S₂ G V := by
  have_hC_3
  set_P_2
  set_P
  grind [Merge.Junction.RLabel]

end JunctionFacts2

/-! ## The local step with the enlarged family -/

section Local2

variable (J : Merge.Junction)

/-- **The local step without `TopStrict`.**  As `local_step`, with the chord `c ⊇ f` of the
model of `C₂` taken in the enlarged family `S₂x`; the partner at a tie is inside a chord of
`S₂x` with `V` on its side `ρ`, or its other end is off the stretch. -/
theorem local_step2 (hP : J.P.Simple) {Q : Polygon}
    {S₂ : Set (Set Point)} (hS₂ : J.right.model.ChordFamily Q S₂)
    (hF : J.whole.model.ChordFamily Q (J.F₂plus S₂)) {d : ℕ} (hd : d < J.rL1 + J.rL2)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (hsec : t = 0 → d ≠ 0 ∧ d ≠ J.rL1)
    {f c : Set Point} (hf : f ∈ J.F₂plus S₂) (hc : c ∈ S₂x J S₂) (hfc : f ⊆ c)
    (hfA : J.whole.model.W.SideAttach f
      ((6 + J.whole.tpos J.m₁ + d) % J.whole.model.W.n) t)
    {ρ : ℝ} (hρ : ρ = 1 ∨ ρ = -1) {G V : Set Point}
    (hG : G ∈ J.whole.model.regions (J.F₂plus S₂))
    (hV : V ∈ J.right.model.regions S₂) (hGs : J.whole.model.SideOf ρ f G)
    (hVs : J.right.model.SideOf ρ c V) :
    J.RLabel S₂ G V ∨ (t = 0 ∧ ∃ f' ∈ J.F₂plus S₂, f' ≠ f ∧
      J.whole.model.W.SideAttach f' ((6 + J.whole.tpos J.m₁ + d) %
        J.whole.model.W.n) 0 ∧ J.whole.model.SideOf ρ f' G ∧
      ((∃ c' ∈ S₂x J S₂, f' ⊆ c' ∧ J.right.model.SideOf ρ c' V) ∨
        ((J.shared ∈ f' ∨ J.right.top ∈ f') ∧
          OffOut J f' ((6 + J.whole.tpos J.m₁ + d) % J.whole.model.W.n) 0))) := by
  have_hC
  have hCx := corr_right0x J hP hS₂.2.1 hS₂.1
  have hSx := S₂x_family J hS₂ hF
  have hM₂ := hC.hM₂
  have hSs := hCx.hS
  obtain ⟨U, hU, hUV, hUs⟩ := auto sub_region_side hM₂ (subset_S₂x J S₂) hSs hSx.1
  set_W_3
  set_P_3
  have hcA : W₂.SideAttach c P₂ t :=
    attach_counterpart2 J hP hS₂.2.1 hS₂.1 hd ht0 ht1 hsec hf (S₂x_subset J hS₂.2.1 hc) hfc hfA
  have hw₂ : W₂.sidePt P₂ t = W.sidePt P t := (hC.sidePt_eq hd t).symm
  have_hGM
  have hGM₂ : J.right.model.GoodModel := Or.inl ⟨J.right, hP, rfl⟩
  -- the common direction of `f` and `c`
  obtain ⟨dir, hdirF, hdirC⟩ : ∃ dir : ℝ,
      ((dir = 1 ∧ ∀ z ∈ f, (W.sidePt P t).1 ≤ z.1) ∨ (dir = -1 ∧ ∀ z ∈ f, z.1 ≤ (W.sidePt P t).1)) ∧
      ((dir = 1 ∧ ∀ z ∈ c, (W₂.sidePt P₂ t).1 ≤ z.1) ∨
        (dir = -1 ∧ ∀ z ∈ c, z.1 ≤ (W₂.sidePt P₂ t).1)) := by
    rw [hw₂]
    rcases hM₂.attach_dir (hSs hc) hcA with h | h <;> rw [hw₂] at h
    · exact ⟨1, Or.inl ⟨rfl, fun z hz => h z (hfc hz)⟩, by grind⟩
    · exact ⟨-1, Or.inr ⟨rfl, fun z hz => h z (hfc hz)⟩, by grind⟩
  obtain ⟨FW1, FW2⟩ := faced_or_middle hGM hF hf hfA hρ hG hGs hdirF
  obtain ⟨FV1, FV2⟩ := auto faced_or_middle
  -- facing on the same side gives the label
  have hRL : FacedSide J.whole.model P t ρ dir G →
      FacedSide J.right.model P₂ t ρ dir U → J.RLabel S₂ G V := by
    intro h1 h2
    have h2' := facedSide_mono h2 hUV
    have hρd : ρ * dir = -1 ∨ ρ * dir = 1 := by
      rcases hρ with rfl | rfl <;> rcases hdirF with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num
    rcases hρd with h | h
    · exact rlabel_after2 J hP hS₂.2.1 hS₂.1 hd ht0 ht1 (h1.1 h) (h2'.1 h)
    · exact rlabel_before2 J hP hS₂.2.1 hS₂.1 hd ht0 ht1 hsec (h1.2 h) (h2'.2 h)
  by_cases htie : ∃ f' ∈ J.F₂plus S₂, f' ≠ f ∧ W.SideAttach f' P t
  swap
  · -- no tie
    push Not at htie
    have huW : ∀ e' ∈ J.F₂plus S₂, W.SideAttach e' P t → e' = f := by
      intro e' he' hA'
      by_contra hne
      exact auto htie e'
    exact Or.inl (hRL (FW1 huW) (FV1 (by
        intro c' hc' hA'
        obtain ⟨e'', he'', hec'', -, hA''⟩ := auto hCx.transfer
        have := huW e'' he'' hA''
        subst this
        exact s2_eq_of_sub J (S₂x_subset J hS₂.2.1) hc' hc (F₂plus_subset J hS₂.2.1 he'') hec''
          hfc)))
  -- a tie
  obtain ⟨f', hf', hne, hA'⟩ := htie
  obtain ⟨ht00, hhor⟩ := auto FW2 f'
  subst ht00
  have hsec0 := hsec rfl
  have hwa : J.right.model.wa P₂ = J.whole.model.wa P := by
    have := hC.sidePt_eq hd 0
    rw [Chazelle.Chain.sidePt_zero, Chazelle.Chain.sidePt_zero] at this
    exact this.symm
  have hwb : J.right.model.wb P₂ = J.whole.model.wb P := (hC.sideNext_eq hd).symm
  -- the faced case in `W₂`
  have hfaced₂ : (J.whole.model.wb P).2 < (J.whole.model.wa P).2 → ρ = -1 →
      FacedSide J.right.model P₂ 0 ρ dir U := by
    grind
  have hfaced₂' : (J.whole.model.wa P).2 < (J.whole.model.wb P).2 → ρ = 1 →
      FacedSide J.right.model P₂ 0 ρ dir U := by
    grind
  -- the middle case in `W₂`, for a partner inside a chord of `S₂x`
  have hmid₂ : ∀ c' ∈ S₂x J S₂, f' ⊆ c' →
      ((J.whole.model.wb P).2 < (J.whole.model.wa P).2 → ρ = 1 →
        J.right.model.SideOf ρ c' V) ∧
      ((J.whole.model.wa P).2 < (J.whole.model.wb P).2 → ρ = -1 →
        J.right.model.SideOf ρ c' V) := by
    intro c' hc' hfc'
    have hc'A : W₂.SideAttach c' P₂ 0 :=
      attach_counterpart2 J hP hS₂.2.1 hS₂.1 hd le_rfl zero_lt_one hsec hf'
        (S₂x_subset J hS₂.2.1 hc') hfc' hA'
    grind [sideOf_mono]
  -- the partner: an augmented chord of `C₂`, or its other end is off the stretch
  have hpartner : (∃ c' ∈ S₂x J S₂, f' ⊆ c') ∨
      ((J.shared ∈ f' ∨ J.right.top ∈ f') ∧ OffOut J f' P 0) := by
    rcases F₂plus_kind J hS₂.2.1 hf' with ⟨c₀, hc₀, hfc₀⟩ | hkind
    · exact Or.inl ⟨c₀, subset_S₂x J S₂ hc₀, hfc₀⟩
    rcases partner_cases J hP hS₂.2.1 hS₂.1 hf' hA' (by
        rw [auto hC.off_M]
        have h1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hsec0.1
        have h2 : d < ((J.rL1 + J.rL2 : ℕ) : ℝ) := by exact_mod_cast hd
        grind) with h | h
    · exact Or.inl ⟨f', Or.inr ⟨hf', h⟩, subset_rfl⟩
    grind
  grind

end Local2

/-! ## Horizontal directions at the split vertex -/

section SplitGeo

/-- **A west direction of a corner below the horizontal** lies in the corner from the upward
slit (converse of `ccw_lower_left`). -/
theorem ccw_corner_west {a x : ℝ} {A B : Point} (ha : 0 < a) (hA : A.2 ≤ 0) (hB : B.2 ≤ 0)
    (h : sideCcw B ((x, 0)) A) (hx : x < 0) :
    sideCcw ((0, a)) ((x, 0)) A := by
  obtain_b1
  simp only [sideCcw, sideCross, sideDot] at h ⊢
  have hxa : 0 < -(a * x) := by nlinarith
  rcases lt_trichotomy a1 0 with h1 | h1 | h1
  · rcases hA.lt_or_eq with h2 | h2
    · left
      exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
    · exfalso_h2
      · nlinarith
      · nlinarith
      · nlinarith
      · nlinarith
      · grind
      · nlinarith
  · subst h1
    rcases hA.lt_or_eq with h2 | h2
    · right; right; left
      exact ⟨by ring, by nlinarith, by nlinarith⟩
    · exfalso
      subst h2
      grind
  · right; left
    exact ⟨by nlinarith, by grind⟩

/-- **An east direction of a corner below the horizontal** lies in the corner to the upward
slit (converse of `ccw_lower_right`). -/
theorem ccw_corner_east {a x : ℝ} {A B : Point} (ha : 0 < a) (hA : A.2 ≤ 0) (hB : B.2 ≤ 0)
    (h : sideCcw B ((x, 0)) A) (hx : 0 < x) :
    sideCcw B ((x, 0)) ((0, a)) := by
  obtain_b1
  simp only [sideCcw, sideCross, sideDot] at h ⊢
  have hxa : 0 < x * a := by nlinarith
  rcases lt_trichotomy b1 0 with h1 | h1 | h1
  · right; left
    exact ⟨by nlinarith, by grind⟩
  · subst h1
    rcases hB.lt_or_eq with h2 | h2
    · right; right; left
      exact ⟨by ring, by nlinarith, by nlinarith⟩
    grind
  · rcases hB.lt_or_eq with h2 | h2
    · left
      exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
    · exfalso_h2
      · nlinarith
      · nlinarith
      · nlinarith
      · nlinarith
      · grind
      · nlinarith

/-- **An admissible chord through a point off the domain** is a horizontal segment from it. -/
theorem seg_of_end {M : Model} (hM : WalkAx M) {c : Set Point} (hc : c ∈ M.Adm) {u : Point}
    (hu : u ∈ c) (huD : u ∉ M.D) : ∃ w, w ≠ u ∧ w.2 = u.2 ∧ c = Chazelle.segment u w := by
  obtain ⟨a, b, hab, heq, hy, hopen, -⟩ := hM.ends c hc
  have hue' := hu
  rw_heq

/-- The direction of a horizontal segment attached at a vertex position lies in its left
sector. -/
theorem sideLeft_of_attach_seg {W : Polygon} {c : Set Point} {p : ℕ} {u w : Point}
    (hpu : W.sidePt p 0 = u) (hA : W.SideAttach c p 0) (hcw : c = Chazelle.segment u w)
    {σ T : ℝ} (hσ : σ = 1 ∨ σ = -1) (hT : 0 < T)
    (hray : ∀ s, 0 ≤ s → s ≤ T → rayPt u σ s ∈ Chazelle.segment u w) :
    sideLeft W p 0 (rayPt u σ 1) := by
  obtain ⟨-, -, -, -, r, hr, hl⟩ := hA
  set ε := min (r / 2) T with hε
  have hε0 : 0 < ε := by grind
  have hz := auto hl (rayPt u σ ε) _
    _
    (by
      rw [hpu, dist_rayPt _ hσ hε0.le]
      grind)
  rw [← hpu] at hz ⊢
  exact (FuseMath.sideLeft_rayPt hε0).1 hz

/-- A horizontal segment from the point of a vertex position, with its direction in the left
sector, is attached there. -/
theorem attach_of_sideLeft_seg {W : Polygon} {c : Set Point} {p : ℕ} (hp : p < W.n)
    {u w : Point} (hpu : W.sidePt p 0 = u) {σ T : ℝ} (hsl : sideLeft W p 0 (rayPt u σ 1))
    (hcw : c = Chazelle.segment u w)
    (hseg : ∀ z ∈ Chazelle.segment u w, ∃ s, 0 ≤ s ∧ s ≤ T ∧ z = rayPt u σ s) :
    W.SideAttach c p 0 := by
  refine ⟨hp, le_rfl, zero_lt_one, by rw [hpu, hcw]; exact Geometry.left_mem_segment _ _, 1,
    one_pos, fun z hz hzu _ => ?_⟩
  rw [hcw] at hz
  obtain_s_5
  have hs : 0 < s := by
    grind
  rw [← hpu] at hsl ⊢
  exact (FuseMath.sideLeft_rayPt hs).2 hsl

/-- Two horizontal segments from `u` sharing a point other than `u` have the same direction. -/
theorem ray_dir_eq {u : Point} {σ σ' T T' : ℝ} (hσ : σ = 1 ∨ σ = -1) (hσ' : σ' = 1 ∨ σ' = -1)
    (hT : 0 < T) (hmem : ∃ s, 0 ≤ s ∧ s ≤ T' ∧ rayPt u σ T = rayPt u σ' s) : σ = σ' := by
  obtain ⟨s, hs0, -, h⟩ := hmem
  have h1 := congrArg Prod.fst h
  simp only [rayPt] at h1
  rcases_hσ_2
  all_goals grind

end SplitGeo

/-! ## The split vertex of the right stretch (case G) -/

section Split

/-- **The regions around a vertex position that is not a cut**: one region is faced just before
and just after it. -/
theorem faces_around_vertex {M : Model} (hGM : M.GoodModel) {Q : Polygon} {F : Set (Set Point)}
    (hFam : M.ChordFamily Q F) {p : ℕ} (hp : p < M.W.n) (hp0 : 0 < p)
    (hcut : ¬ M.IsCut F p) :
    ∃ X ∈ M.regions F, AfterFaces M p 0 X ∧ BeforeFaces M p 0 X := by
  obtain ⟨X, hX, l, r, harc, hin⟩ := WalkEmbed.exists_arc_around hGM hFam (by exact_mod_cast hp0) hcut
  obtain ⟨δ₁, hδ₁, h1⟩ := exists_of_eventually_gt (sideInArc_eventually_add hin)
  obtain ⟨δ₂, hδ₂, h2⟩ := exists_of_eventually_gt (sideInArc_eventually_sub hin)
  refine ⟨X, hX, ⟨δ₁, hδ₁, fun s h0 h1' h2' => ?_⟩,
    ⟨min δ₂ 1, lt_min hδ₂ one_pos, by grind, fun _ s h0 h1' => ?_⟩⟩
  · rw [zero_add] at h2' ⊢
    exact harc.2.2.2.2.2.2 p s hp h0 h2' (h1 s h0 h1')
  · have hs1 : s < 1 := by grind
    rw [prev_mod hp hp0]
    refine_2
    have : ((p - 1 : ℕ)) + (1 - s) = p - s := by
      rw [Nat.cast_sub hp0]; grind
    grind

variable (J : Merge.Junction)

/-- The two copies of the top of `C₂` next to the slit, in the walk of `C₂` (case G). -/
theorem copy_facts (hδ : 0 < J.rδ) :
    (6 + J.right.tpos 0 + J.rL1) % J.right.model.W.n = 2 * J.right.m + 6 ∧
    (6 + J.right.tpos 0 + J.rL1 + J.rδ) % J.right.model.W.n = 6 ∧
    J.right.model.W.sidePt ((6 + J.right.tpos 0 + J.rL1) % J.right.model.W.n) 0 =
      J.right.top ∧
    J.right.model.W.sidePt
      ((6 + J.right.tpos 0 + J.rL1 + J.rδ) % J.right.model.W.n) 0 = J.right.top ∧
    (∀ x, sideLeft J.right.model.W
        ((6 + J.right.tpos 0 + J.rL1) % J.right.model.W.n) 0 x ↔
      sideLeftOf (J.right.sideTour J.right.sideBeta (2 * J.right.m - 1)) J.right.top
        J.right.slitTop x) ∧
    (∀ x, sideLeft J.right.model.W
        ((6 + J.right.tpos 0 + J.rL1 + J.rδ) % J.right.model.W.n) 0 x ↔
      sideLeftOf J.right.slitTop J.right.top (J.right.sideTour J.right.sideBeta 1) x) := by
  obtain ⟨g1, g2, v26, v0, v25, v6, v5⟩ := gap_walk J hδ
  have hn₂ := cm_n J.right
  have hm := J.right.one_le
  have g2' : (6 + J.right.tpos 0 + J.rL1 + J.rδ) % J.right.model.W.n = 6 := by
    grind
  refine ⟨g1, g2', by rw [g1, Chazelle.Chain.sidePt_zero, v26],
    by rw [g2', Chazelle.Chain.sidePt_zero, v6], fun x => ?_, fun x => ?_⟩
  · rw [g1, Chazelle.Chain.sideLeft_zero]
    have e1 : (2 * J.right.m + 6 + 1) % J.right.model.W.n = 0 := by
      rw [hn₂, show 2 * J.right.m + 6 + 1 = 2 * J.right.m + 7 by ring, Nat.mod_self]
    have e2 : (2 * J.right.m + 6 + J.right.model.W.n - 1) % J.right.model.W.n =
        2 * J.right.m + 5 := by
      rw_hn₂
    grind
  · rw [g2', Chazelle.Chain.sideLeft_zero]
    have e1 : (6 + 1) % J.right.model.W.n = 7 := by
      exact auto Nat.mod_eq_of_lt
    have_e2
    grind

/-- **The direction of a chord at a copy of the split vertex**: a chord of `C₂` attached at the
copy before the slit goes west, at the copy after it east. -/
theorem copy_dir (hP : J.P.Simple) (hδ : 0 < J.rδ) {c : Set Point}
    (hc : c ∈ J.right.augChords) :
    (J.right.model.W.SideAttach c
        ((6 + J.right.tpos 0 + J.rL1) % J.right.model.W.n) 0 →
      ∀ z ∈ c, z.1 ≤ J.right.top.1) ∧
    (J.right.model.W.SideAttach c
        ((6 + J.right.tpos 0 + J.rL1 + J.rδ) % J.right.model.W.n) 0 →
      ∀ z ∈ c, J.right.top.1 ≤ z.1) := by
  have hM₂ := walkAx_chainModel (C := J.right) hP
  obtain ⟨-, -, hp1, hp2, hs1, hs2⟩ := copy_facts J hδ
  have hRt := J.right.top_snd_lt_radius
  have shape : ∀ P : ℕ, J.right.model.W.sidePt P 0 = J.right.top →
      J.right.model.W.SideAttach c P 0 → ∃ σ T : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 < T ∧
        sideLeft J.right.model.W P 0 (rayPt J.right.top σ 1) ∧
        ∀ z ∈ c, ∃ s, 0 ≤ s ∧ s ≤ T ∧ z = rayPt J.right.top σ s := by
    intro P hpu hA
    obtain ⟨w, hwu, hwy, hcw⟩ := seg_of_end hM₂ hc (hpu ▸ hA.2.2.2.1) (by rw [← hpu]; exact hM₂.trace _ hA.1 0 le_rfl zero_le_one)
    obtain ⟨σ, T, hσ, hT, hray, hseg⟩ := seg_ray hwu hwy
    exact ⟨σ, T, hσ, hT, auto sideLeft_of_attach_seg,
      by grind⟩
  constructor
  · intro hA
    obtain ⟨σ, T, hσ, -, hsl, hseg⟩ := shape _ hp1 hA
    rw [hs1] at hsl
    unfold sideLeftOf at hsl
    rw [rayPt_sub_self, slitTop_sub_top] at hsl
    have hneg := ccw_up_left (by linarith) (sideTour_sub_top_snd J.right J.right.sideBeta (2 * J.right.m - 1)) hsl
    intro z hz
    obtain_s_5
    simp only [rayPt]
    nlinarith
  · intro hA
    obtain ⟨σ, T, hσ, -, hsl, hseg⟩ := auto shape
    rw [hs2] at hsl
    unfold sideLeftOf at hsl
    rw [rayPt_sub_self, slitTop_sub_top] at hsl
    have hpos := ccw_up_right (by linarith) (sideTour_sub_top_snd J.right J.right.sideBeta 1) hsl
    intro z hz
    obtain_s_5
    simp only [rayPt]
    nlinarith

/-- **The copy of a chord at the split vertex**: a chord of `C` attached at the split vertex of
the right stretch, inside an augmented chord `c` of `C₂`, goes west and `c` is attached at the
copy before the slit, or it goes east and `c` is attached at the copy after the slit. -/
theorem split_copy (hP : J.P.Simple) (hδ : 0 < J.rδ) {f c : Set Point}
    (hf : f ∈ J.whole.augChords) (hc : c ∈ J.right.augChords) (hfc : f ⊆ c)
    (hfA : J.whole.model.W.SideAttach f
      ((6 + J.whole.tpos J.m₁ + J.rL1) % J.whole.model.W.n) 0) :
    ((∀ z ∈ c, z.1 ≤ J.right.top.1) ∧ J.right.model.W.SideAttach c
        ((6 + J.right.tpos 0 + J.rL1) % J.right.model.W.n) 0) ∨
      ((∀ z ∈ c, J.right.top.1 ≤ z.1) ∧ J.right.model.W.SideAttach c
        ((6 + J.right.tpos 0 + J.rL1 + J.rδ) % J.right.model.W.n) 0) := by
  have hM := walkAx_chainModel (C := J.whole) hP
  obtain ⟨hpt, hsec⟩ := split_facts J hδ
  obtain ⟨-, -, hp1, hp2, hs1, hs2⟩ := copy_facts J hδ
  have hRt := J.right.top_snd_lt_radius
  have hA0 := sideTour_sub_top_snd J.right J.right.sideBeta (2 * J.right.m - 1)
  have hB0 := sideTour_sub_top_snd J.right J.right.sideBeta 1
  set u := J.right.top with hu_def
  have huf := hpt ▸ hfA.2.2.2.1
  obtain ⟨w, hwu, hwy, hfw⟩ := seg_of_end hM hf huf (by rw [← hpt]; exact hM.trace _ hfA.1 0 le_rfl zero_le_one)
  obtain ⟨σ, T, hσ, hT, hray, -⟩ := seg_ray hwu hwy
  have hslM := sideLeft_of_attach_seg hpt hfA hfw hσ hT hray
  rw [hsec] at hslM
  unfold sideLeftOf at hslM
  rw [rayPt_sub_self] at hslM
  -- the shape of `c`
  obtain ⟨w', hwu', hwy', hcw⟩ := seg_of_end (walkAx_chainModel (C := J.right) hP) hc (hfc huf) fun h =>
      J.right.not_mem_set_of_mem_dom h J.right.top_mem_set
  obtain ⟨σ', T', hσ', -, -, hseg'⟩ := seg_ray hwu' hwy'
  have hσσ : σ = σ' := by
    refine ray_dir_eq (u := u) (T' := T') hσ hσ' hT ?_
    grind
  subst hσσ
  rcases hσ with rfl | rfl
  · right
    refine ⟨fun z hz => ?_, attach_of_sideLeft_seg (Nat.mod_lt _ (by rw [cm_n]; omega)) hp2 ?_ hcw hseg'⟩
    · grind
    · rw [hs2]
      unfold sideLeftOf
      rw [rayPt_sub_self, slitTop_sub_top]
      exact ccw_corner_east (by linarith) hA0 hB0 hslM one_pos
  · left
    refine ⟨fun z hz => ?_, attach_of_sideLeft_seg (Nat.mod_lt _ (by rw [cm_n]; omega)) hp1 ?_ hcw hseg'⟩
    · grind
    · rw [hs1]
      unfold sideLeftOf
      rw [rayPt_sub_self, slitTop_sub_top]
      exact auto ccw_corner_west (by linarith)

end Split

/-! ## The split step -/

section SplitStep

variable (J : Merge.Junction)

/-- **No chord of `S₂` at the other copy of the split vertex** when a single chord of `F₂⁺` is
attached at the split vertex of the right stretch (case G): its piece at the top of `C₂` would be
attached there too. -/
theorem other_copy_not_cut (hP : J.P.Simple) {S₂ : Set (Set Point)}
    (hS₂ : S₂ ⊆ J.right.augChords) (hS₂f : S₂.Finite) (hδ : 0 < J.rδ) {f c : Set Point}
    (hf : f ∈ J.F₂plus S₂) (hc : c ∈ J.right.augChords) (hfc : f ⊆ c)
    (hfA : J.whole.model.W.SideAttach f
      ((6 + J.whole.tpos J.m₁ + J.rL1) % J.whole.model.W.n) 0)
    (huniq : ∀ e' ∈ J.F₂plus S₂, J.whole.model.W.SideAttach e'
      ((6 + J.whole.tpos J.m₁ + J.rL1) % J.whole.model.W.n) 0 → e' = f) :
    ((∀ z ∈ c, z.1 ≤ J.right.top.1) → ¬ J.right.model.IsCut S₂
      (((6 + J.right.tpos 0 + J.rL1 + J.rδ) % J.right.model.W.n : ℕ))) ∧
    ((∀ z ∈ c, J.right.top.1 ≤ z.1) → ¬ J.right.model.IsCut S₂
      (((6 + J.right.tpos 0 + J.rL1) % J.right.model.W.n : ℕ))) := by
  have hC := auto corr_right0 J
  obtain ⟨hpt, -⟩ := split_facts J hδ
  obtain ⟨-, -, hp1, hp2, -⟩ := copy_facts J hδ
  obtain ⟨hL1, -⟩ := caseG_consts J hδ
  have hτ' := tpos_lt J.right 0
  have hn₂ := cm_n J.right
  have huD₂ : J.right.top ∉ J.right.model.D := fun h =>
    J.right.not_mem_set_of_mem_dom h J.right.top_mem_set
  have hsame : ∀ k : ℕ, (k = J.rL1 ∨ k = J.rL1 + J.rδ) → ∀ c'' ∈ S₂,
      J.right.model.W.SideAttach c'' ((6 + J.right.tpos 0 + k) %
        J.right.model.W.n) 0 →
      J.right.model.W.sidePt ((6 + J.right.tpos 0 + k) % J.right.model.W.n) 0 =
        J.right.top → c'' = c := by
    intro k hk c'' hc'' hA'' hpk
    obtain ⟨e'', he'', hue'', hec''⟩ := hC.trans c'' hc'' _ (hpk ▸ hA''.2.2.2.1) huD₂ (by
        rw [← hp1]
        have hoff := off_key hC.hg' (show J.rL1 < J.right.model.W.n by omega) le_rfl
          zero_lt_one
        have h1 : (1 : ℝ) ≤ J.rL1 := by exact_mod_cast (by omega)
        have hL := hC.hfull hδ
        have h2 : J.rL1 + 1 ≤ ((J.rL1 + J.rδ + J.rL2 : ℕ) : ℝ) := by
          exact_mod_cast (by omega)
        refine hC.noV _ (Nat.mod_lt _ hC.n₂_pos) 0 le_rfl zero_lt_one ?_ ?_
        all_goals grind)
    have := huniq e'' he'' (auto splitAttach_right J hP hS₂ hδ k hk c'' hc'' hA'' e'')
    subst this
    exact s2_eq_of_sub J subset_rfl (hS₂ hc'') hc
      (F₂plus_subset J hS₂ he'') hec'' hfc
  -- `c` does not go both ways
  have hboth : (∀ z ∈ c, z.1 ≤ J.right.top.1) → (∀ z ∈ c, J.right.top.1 ≤ z.1) → False := by
    intro hW hE
    obtain ⟨w, hwu, hwy, hcw⟩ := seg_of_end hC.hM₂ hc (hfc (hpt ▸ hfA.2.2.2.1)) huD₂
    have hw : w ∈ c := by rw [hcw]; exact Geometry.right_mem_segment _ _
    grind
  constructor
  · rintro hW ⟨c'', hc'', p, t, hA'', hkey⟩
    obtain ⟨hp, ht⟩ := Chazelle.Chain.sideKey_inj le_rfl zero_lt_one hA''.2.1 hA''.2.2.1
      (show (((6 + J.right.tpos 0 + J.rL1 + J.rδ) % J.right.model.W.n : ℕ)) + 0 =
        p + t by rwa [add_zero])
    subst hp; subst ht
    have hcc := auto hsame _ (Or.inr rfl) c'' hc'' _ (by rwa [← add_assoc])
    subst hcc
    exact hboth hW ((auto copy_dir J).2 hA'')
  · rintro hE ⟨c'', hc'', p, t, hA'', hkey⟩
    obtain ⟨hp, ht⟩ := Chazelle.Chain.sideKey_inj le_rfl zero_lt_one hA''.2.1 hA''.2.2.1
      (show (((6 + J.right.tpos 0 + J.rL1) % J.right.model.W.n : ℕ)) + 0 =
        p + t by rwa [add_zero])
    subst hp; subst ht
    have hcc := auto hsame _ (Or.inl rfl) c''
    subst hcc
    exact hboth ((auto copy_dir J).1 hA'') hE

end SplitStep

section SplitStep2

variable (J : Merge.Junction)

/-- **The split step** (case G).  Let `f ∈ F₂⁺`, inside a chord `c` of `S₂x`, be attached at the
split vertex of the right stretch, with `G` on its side `ρ` and `V` on the side `ρ` of `c`.
Then `V` is a label of `G`; or `V` is a gap label and `G` has a gap label; or `V` is a gap label
and the split vertex is a tie whose other chord `f'` (with `G` on its side `ρ` too) lies in a
chord of `S₂x` whose side `ρ` is a gap label, or has its other end off the stretch. -/
theorem split_step (hP : J.P.Simple) {Q : Polygon} {S₂ : Set (Set Point)}
    (hS₂ : J.right.model.ChordFamily Q S₂)
    (hF : J.whole.model.ChordFamily Q (J.F₂plus S₂)) (hδ : 0 < J.rδ)
    {f c : Set Point} (hf : f ∈ J.F₂plus S₂) (hc : c ∈ S₂x J S₂) (hfc : f ⊆ c)
    (hfA : J.whole.model.W.SideAttach f
      ((6 + J.whole.tpos J.m₁ + J.rL1) % J.whole.model.W.n) 0)
    {ρ : ℝ} (hρ : ρ = 1 ∨ ρ = -1) {G V : Set Point}
    (hG : G ∈ J.whole.model.regions (J.F₂plus S₂))
    (hV : V ∈ J.right.model.regions S₂) (hGs : J.whole.model.SideOf ρ f G)
    (hVs : J.right.model.SideOf ρ c V) :
    J.RLabel S₂ G V ∨ (J.GapLab S₂ V ∧ ∃ Vg, J.GapLab S₂ Vg ∧ J.RLabel S₂ G Vg) ∨
      (J.GapLab S₂ V ∧ ∃ f' ∈ J.F₂plus S₂, f' ≠ f ∧ J.whole.model.W.SideAttach f'
        ((6 + J.whole.tpos J.m₁ + J.rL1) % J.whole.model.W.n) 0 ∧
        J.whole.model.SideOf ρ f' G ∧
        ((∃ c' ∈ S₂x J S₂, f' ⊆ c' ∧ ∃ V' ∈ J.right.model.regions S₂,
            J.right.model.SideOf ρ c' V' ∧ J.GapLab S₂ V') ∨
          ((J.shared ∈ f' ∨ J.right.top ∈ f') ∧
            OffOut J f' ((6 + J.whole.tpos J.m₁ + J.rL1) % J.whole.model.W.n) 0))) := by
  have_hC
  have hSx := S₂x_family J hS₂ hF
  have hSs : S₂x J S₂ ⊆ J.right.model.Adm := S₂x_subset J hS₂.2.1
  have_hGM
  have_hGM₂
  obtain ⟨hpt, -⟩ := split_facts J hδ
  obtain ⟨hk1, hk2, hp1, hp2, -⟩ := copy_facts J hδ
  have hn₂ := cm_n J.right
  set_W_3
  set Pu := (6 + J.whole.tpos J.m₁ + J.rL1) % W.n with hPudef
  set k₁ := (6 + J.right.tpos 0 + J.rL1) % W₂.n with hk₁def
  set k₂ := (6 + J.right.tpos 0 + J.rL1 + J.rδ) % W₂.n with hk₂def
  set u := J.right.top with hudef
  have hk1n : k₁ < W₂.n := Nat.mod_lt _ hC.n₂_pos
  have hk2n : k₂ < W₂.n := Nat.mod_lt _ hC.n₂_pos
  -- the region of `S₂x` on the side `ρ` of `c`
  obtain ⟨U, hU, hUV, hUs⟩ := auto sub_region_side hC.hM₂ (subset_S₂x J S₂) hSs hSx.1
  -- labels from the positions around the split vertex
  have hRLa : ∀ X, AfterFaces J.whole.model Pu 0 G →
      AfterFaces J.right.model k₂ 0 X → J.RLabel S₂ G X := by
    intro X h1 h2
    refine rlabel_after2 J hP hS₂.2.1 hS₂.1 hd le_rfl zero_lt_one h1 ?_
    grind
  have hRLb : ∀ X, BeforeFaces J.whole.model Pu 0 G →
      BeforeFaces J.right.model k₁ 0 X → J.RLabel S₂ G X := by
    intro X h1 h2
    refine rlabel_before0_2 J hP hS₂.2.1 hS₂.1 (by omega) hd.le h1 ?_
    grind
  -- the leaving edge at the split vertex is not above it
  have hwa : J.whole.model.wa Pu = u := by
    grind [Model.wa, Polygon.sidePt]
  have hwb : (J.whole.model.wb Pu).2 ≤ u.2 := by
    have e := hC.sideNext_eq hd
    obtain ⟨-, g2, -, -, -, -, -, v7⟩ := gap_walk J hδ
    rw [show dq J.rL1 J.rδ J.rL1 = J.rL1 + J.rδ by
        grind, g2] at e
    show (W.sideNext Pu).2 ≤ u.2
    rw [e, show W₂.sideNext 6 = J.right.sideTour J.right.sideBeta 1 by
        unfold Polygon.sideNext; rw [hn₂, auto Nat.mod_eq_of_lt]; omega]
    have := sideTour_sub_top_snd J.right J.right.sideBeta 1
    simp only [Prod.snd_sub] at this
    linarith
  have hpart : ∀ f' ∈ J.F₂plus S₂, W.SideAttach f' Pu 0 → (∃ c' ∈ S₂x J S₂, f' ⊆ c') ∨
      ((J.shared ∈ f' ∨ J.right.top ∈ f') ∧ OffOut J f' Pu 0) := by
    intro f' hf' hA'
    rcases F₂plus_kind J hS₂.2.1 hf' with ⟨c₀⟩ | hkind
    · grind [subset_S₂x]
    rcases partner_cases J hP hS₂.2.1 hS₂.1 hf' hA' (by
        rw [auto hC.off_M]
        have_h1_4
        grind) with h | h
    · exact Or.inl ⟨f', Or.inr ⟨hf', h⟩, subset_rfl⟩
    grind
  rcases split_copy J hP hδ (F₂plus_subset J hS₂.2.1 hf) (hSs hc) hfc hfA with
    ⟨hcW, hAk⟩ | ⟨hcE, hAk⟩
  · -- `c` goes west, attached at the copy before the slit
    obtain ⟨FW1, FW2⟩ := faced_or_middle hGM hF hf hfA hρ hG hGs (show ((-1 : ℝ) = 1 ∧ ∀ z ∈ f, (W.sidePt Pu 0).1 ≤ z.1) ∨
        ((-1 : ℝ) = -1 ∧ ∀ z ∈ f, z.1 ≤ (W.sidePt Pu 0).1) by grind)
    have hFV := (faced_or_middle hGM₂ hSx hc hAk hρ hU hUs (Or.inr ⟨rfl, fun z hz => by grind⟩)).1 fun c'' hc'' hA'' =>
      auto oneAt_right J hP (S₂x_subset J hS₂.2.1) hδ J.rL1 (Or.inl rfl) c'' hc'' c
    rcases hρ with rfl | rfl
    · -- above `c`: the west side of the slit
      have hgapV : J.GapLab S₂ V :=
        ⟨hδ, hV, Or.inl (afterFaces_mono (auto hFV.1) hUV)⟩
      right
      by_cases_htie
      · obtain_f
        refine_inr_2
        · left
          rcases split_copy J hP hδ (F₂plus_subset J hS₂.2.1 hf') (hSs hc'x) hfc' hA' with
            ⟨hW', -⟩ | ⟨hE', hAk'⟩
          · exact absurd (hC.hM.attach_west_unique hC.hF hf' hf hA' hfA
              (fun z hz => by rw [hpt]; exact hW' z (hfc' hz))
              fun z hz => by rw [hpt]; exact hcW z (hfc hz)) hne
          · obtain_U_3
            exact ⟨c', hc'x, hfc', V', hV', sideOf_mono hU's hU'V', hδ, hV',
              Or.inr (beforeFaces_mono (((faced_or_middle hGM₂ hSx hc'x hAk' (Or.inl rfl) hU' hU's (Or.inl ⟨rfl, fun z hz => by rw [hp2]; exact hE' z hz⟩)).1
                fun c'' hc'' hA'' => auto oneAt_right J hP (S₂x_subset J hS₂.2.1) hδ (J.rL1 + J.rδ)
                  (Or.inr rfl) c'' hc'' c').2 (by norm_num)) hU'V')⟩
        grind
      · push Not at htie
        obtain ⟨X, hX, hXa, hXb⟩ := auto faces_around_vertex hGM₂ hS₂ hk2n _
          ((other_copy_not_cut J hP hS₂.2.1 hS₂.1 hδ hf (hSs hc) hfc hfA fun e' he' hA' => by_contra fun h => auto htie e').1 hcW)
        exact Or.inl ⟨hgapV, X, ⟨hδ, hX, Or.inr hXb⟩, hRLa X (auto (FW1 fun e' he' hA' => by_contra fun h => auto htie e').1) hXa⟩
    · -- below `c`: faced before the split vertex in both walks
      left
      exact hRLb V (by
          by_cases_htie
          · obtain_f
            exact auto ((auto hdn).2 rfl).2
          · push Not at htie
            exact auto (FW1 fun e' he' hA' => by_contra fun h => auto htie e').2) (beforeFaces_mono (auto hFV.2) hUV)
  · -- `c` goes east, attached at the copy after the slit
    obtain ⟨FW1, FW2⟩ := faced_or_middle hGM hF hf hfA hρ hG hGs (show ((1 : ℝ) = 1 ∧ ∀ z ∈ f, (W.sidePt Pu 0).1 ≤ z.1) ∨
        ((1 : ℝ) = -1 ∧ ∀ z ∈ f, z.1 ≤ (W.sidePt Pu 0).1) by grind)
    have hFV := (faced_or_middle hGM₂ hSx hc hAk hρ hU hUs (Or.inl ⟨rfl, fun z hz => by grind⟩)).1 fun c'' hc'' hA'' =>
      auto oneAt_right J hP (S₂x_subset J hS₂.2.1) hδ (J.rL1 + J.rδ) (Or.inr rfl) c'' hc'' c
    rcases hρ with rfl | rfl
    · -- above `c`: the east side of the slit
      have hgapV : J.GapLab S₂ V :=
        ⟨hδ, hV, Or.inr (beforeFaces_mono (auto hFV.2) hUV)⟩
      right
      by_cases_htie
      · obtain_f
        refine_inr_2
        · left
          rcases split_copy J hP hδ (F₂plus_subset J hS₂.2.1 hf') (hSs hc'x) hfc' hA' with
            ⟨hW', hAk'⟩ | ⟨hE', -⟩
          · obtain_U_3
            exact ⟨c', hc'x, hfc', V', hV', sideOf_mono hU's hU'V', hδ, hV',
              Or.inl (afterFaces_mono (((faced_or_middle hGM₂ hSx hc'x hAk' (Or.inl rfl) hU' hU's (Or.inr ⟨rfl, fun z hz => by rw [hp1]; exact hW' z hz⟩)).1
                fun c'' hc'' hA'' => auto oneAt_right J hP (S₂x_subset J hS₂.2.1) hδ J.rL1
                  (Or.inl rfl) c'' hc'' c').1 (by norm_num)) hU'V')⟩
          · exact absurd (hC.hM.attach_east_unique hC.hF hf' hf hA' hfA
              (fun z hz => by rw [hpt]; exact hE' z (hfc' hz))
              fun z hz => by rw [hpt]; exact hcE z (hfc hz)) hne
        grind
      · push Not at htie
        obtain ⟨X, hX, hXa, hXb⟩ := auto faces_around_vertex hGM₂ hS₂ hk1n _
          ((other_copy_not_cut J hP hS₂.2.1 hS₂.1 hδ hf (hSs hc) hfc hfA fun e' he' hA' => by_contra fun h => auto htie e').2 hcE)
        exact Or.inl ⟨hgapV, X, ⟨hδ, hX, Or.inl hXa⟩, hRLb X (auto (FW1 fun e' he' hA' => by_contra fun h => auto htie e').2) hXb⟩
    · -- below `c`: faced after the split vertex in both walks
      left
      exact hRLa V (by
          by_cases_htie
          · obtain_f
            exact auto ((auto hdn).2 rfl).1
          · push Not at htie
            exact auto (FW1 fun e' he' hA' => by_contra fun h => auto htie e').1) (afterFaces_mono (auto hFV.1) hUV)
