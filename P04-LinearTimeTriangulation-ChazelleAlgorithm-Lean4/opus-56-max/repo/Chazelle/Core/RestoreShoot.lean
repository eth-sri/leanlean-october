module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepLocal

/-!
# WP-E, Lemma 3.2 part 2: local shooting in any good model

The search of Lemma 3.2 shoots horizontal rays from points of the walk of a good model `M` (a
chain model or the interior model of `Q`) into a region `R` of a chord family, and must know
that the first hit of the ray on the (sub)arcs of `R` is the first point where the ray leaves the
domain.  The sweep (`Sweep.local_shoot`) proves this for chain models; here it is proved for any
good model, from the walk axioms.

* `hit_mem_arcSet'`: `Sweep.hit_mem_arcSet` without the restriction to positive keys (the walk
  vertex `0` of an interior model can be hit), with `arc_of_attach_before'` and
  `arc_of_faces_after'` for the wrap-around at key `0`.
* `adm_hchord`, `hchord_adm`: the admissible chords of a good model are its horizontal chords
  (below the top of the chain, for a chain model).
* `ray_open_subset`: a ray whose initial part is in a region stays in it while it is in the
  domain (`Sweep.ray_subset_region` for any good model).
* `exit_exists`: a ray that starts in the domain and reaches a point outside has a first exit.
* `chordOf`, `mem_chordOf`, `attach_start`, `attach_end`: the segment from the origin to the exit
  and its attachments.
* `local_exit`: **local shooting** — the exit point lies on an arc of the region, and the segment
  is an admissible chord inside the region.
-/

namespace Chazelle.Core.Restore

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (sideInArc sideLeft sideLeftOf sideCcw sideCross sideDot freeIn regionsIn sideLeft_edge sideLeft_zero sideLeft_not_self sideKey_inj sideCcw_smul IsHChordIn)
open Chazelle.Visibility (rayPt rayPt_fst rayPt_snd)
open Chazelle.Geometry (lerp lerp_fst lerp_snd point_ext)
open Chazelle.Jordan (offset SectorSide)
open Sweep

section Wrap

variable {n p : ℕ} {l t : ℝ} {F : Set (Set Point)} {c U : Set Point} {Q : Polygon}

variable {M : Model}

/-- Keys just before the key `p` (read on the previous walk edge, wrapping around at `p = 0`)
are inside every cyclic interval ending at `p`. -/
theorem before_eventually (hp : p < n) (hl0 : 0 ≤ l) (hln : l < n)
    (hlp : l ≠ p + 0) :
    ∀ᶠ s in 𝓝[>] 0, sideInArc l (p + 0) ((((p + n - 1) % n : ℕ)) + (1 - s)) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp0
  · rw [show (0 + n - 1) % n = n - 1 by
        rw [auto Nat.mod_eq_of_lt]; omega]
    have hcast : ((n - 1 : ℕ)) = (n : ℝ) - 1 := by
      rwd [Nat.cast_sub]; simp
    filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (show 0 < n - l by linarith)]
      with s hs hs'
    grind [sideInArc]
  · rw [auto prev_mod]
    have hcast : ((p - 1 : ℕ)) + (1 - 0) = (p : ℝ) + 0 := by
      rwd [Nat.cast_sub]; grind
    filter_upwards [sideInArc_before_end hlp] with s hs
    grind

/-- **A cut walk vertex whose previous positions face `U`** ends an arc of `U` (any key; the
previous walk edge of vertex `0` is the last one). -/
theorem arc_of_attach_before' (hM : WalkAx M) (hF : F ⊆ M.Adm)
    (hfin : F.Finite) (hc : c ∈ F) (hA : M.W.SideAttach c p 0)
 (hU : U ∈ M.regions F)
    (hf : ∀ᶠ s in 𝓝[>] 0, M.Faces ((p + M.W.n - 1) % M.W.n) (1 - s) U) :
    ∃ a b, M.IsArc F U a b ∧ (sideInArc a b (p + 0) ∨ p + 0 = a ∨ p + 0 = b) := by
  obtain_V
  obtain ⟨s, ⟨hs1, hs2⟩, hs3⟩ :=
    ((hf.and (before_eventually hA.1 harcV.1 harcV.2.1 hlk)).and (Ioo_mem_nhdsGT one_pos)).exists
  have hVV := WalkAx.faces_unique hV' hU (auto harcV.2.2.2.2.2.2 _ (1 - s) (Nat.mod_lt _ (by have := hA.1; omega))) hs1
  grind

section
variable (hGM : M.GoodModel) (hFam : M.ChordFamily Q F)
include hGM hFam

/-- A non-cut walk vertex lies in the closure of an arc whose interior contains the keys just
after it (any key: for the empty family, the arc of the whole walk starts at key `0`). -/
theorem arc_after_key
    (hcut : ¬ M.IsCut F p) :
    ∃ X ∈ M.regions F, ∃ l r, M.IsArc F X l r ∧ (sideInArc l r p ∨ p = l) ∧
      ∀ᶠ s in 𝓝[>] 0, sideInArc l r (p + s) := by
  rcases F.eq_empty_or_nonempty with rfl | hne
  · obtain ⟨⟨U, hU, a, b, harc⟩, -⟩ := arcCover M Q ∅ hGM hFam
    rcases harc.2.2.2.2.1 with ⟨⟨c, hc, -⟩, -⟩ | ⟨-, rfl, rfl⟩
    · grind
    refine ⟨U, hU, 0, 0, harc, ?_, ?_⟩
    · grind [sideInArc]
    · filter_upwards [self_mem_nhdsWithin] with s hs
      grind [sideInArc]
  · obtain ⟨X, hX, l, r, harc, hin⟩ :=
      (walkAx_of_goodModel hGM).arc_around hFam.2.1 hFam.1 hne hcut
    exact ⟨X, hX, l, r, harc, Or.inl hin, sideInArc_eventually_add hin⟩

/-- **A non-cut walk vertex whose next positions face `U`** is on an arc of `U` (any key). -/
theorem arc_of_faces_after'
    (hU : U ∈ M.regions F) (hp : p < M.W.n)
    (hcut : ¬ M.IsCut F p) (hf : ∀ᶠ s in 𝓝[>] 0, M.Faces p s U) :
    ∃ a b, M.IsArc F U a b ∧ (sideInArc a b (p + 0) ∨ p + 0 = a ∨ p + 0 = b) := by
  obtain ⟨X, hX, l, r, harc, hin, hev⟩ := auto arc_after_key
  obtain ⟨s, ⟨hs1, hs2⟩, hs3⟩ := ((hf.and hev).and (Ioo_mem_nhdsGT one_pos)).exists
  have hXU := WalkAx.faces_unique hX hU (harc.2.2.2.2.2.2 p s hp hs3.1 hs3.2 hs2) hs1
  grind

end

/-- `Sweep.arc_of_attach_after` with the key in the closed arc. -/
theorem arc_of_attach_afterK (hM : WalkAx M) (hF : F ⊆ M.Adm)
    (hfin : F.Finite) (hc : c ∈ F) (hA : M.W.SideAttach c p 0)
 (hU : U ∈ M.regions F) (hf : ∀ᶠ s in 𝓝[>] 0, M.Faces p s U) :
    ∃ a b, M.IsArc F U a b ∧ (sideInArc a b (p + 0) ∨ p + 0 = a ∨ p + 0 = b) := by
  obtain_U
  grind

/-- `Sweep.arc_of_faces_edge` with the key in the arc. -/
theorem arc_of_faces_edgeK (hGM : M.GoodModel)
    (hFam : M.ChordFamily Q F) (hU : U ∈ M.regions F) (hp : p < M.W.n)
 (ht : t ∈ Ioo 0 1) (hcut : ¬ M.IsCut F (p + t)) (hf : M.Faces p t U) :
    ∃ a b, M.IsArc F U a b ∧ (sideInArc a b (p + t) ∨ p + t = a ∨ p + t = b) := by
  obtain_X_2
  grind

end Wrap

/-! ## The hit point lies on an arc of the region (any key) -/

section Hit

variable {M : Model}

/-- **The first-hit point lies on an arc of the region**, for any good model and any key
(`Sweep.hit_mem_arcSet` without `0 < p + t`). -/
theorem hit_key_arc (hGM : M.GoodModel) {Q : Polygon} {F : Set (Set Point)}
    (hFam : M.ChordFamily Q F) {U : Set Point} (hU : U ∈ M.regions F) {p : ℕ} (hp : p < M.W.n)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) {τ : ℝ} (hτ : τ = 1 ∨ τ = -1)
    (hsec : ∀ s > 0, sideLeft M.W p t (rayPt (M.W.sidePt p t) τ s))
    (happ : ∀ᶠ s in 𝓝[>] 0, rayPt (M.W.sidePt p t) τ s ∈ U) :
    ∃ a b, M.IsArc F U a b ∧
      (sideInArc a b (p + t) ∨ p + t = a ∨ p + t = b) := by
  have hM := walkAx_of_goodModel hGM
  have_hF
  obtain ⟨r, hr, hsf⟩ := auto sector_free
  have hUfree := Chazelle.Chain.regionsIn_subset hU
  have hne := hM.nd p hp
  have_hball
  by_cases hcut : M.IsCut F (p + t)
  · -- a chord is attached at the position
    obtain_c_10
    obtain ⟨hpp, htt⟩ := sideKey_inj ht ht1 hA'.2.1 hA'.2.2.1 hk
    rw_hpp
    -- a point of the chord near `w`
    set_s₂
    have hx₂ : sideLeft M.W p t (rayPt (M.W.sidePt p t) (-τ) s₂) := by
      refine hcl _ (hcmem s₂ hs₂0 hs₂d) ?_ ?_
      · intro_h_2
      · rw [dist_rayPt _ (by rcases hτ with rfl | rfl <;> norm_num) hs₂0.le]; omega
    -- the position is a walk vertex
    have ht0 : t = 0 := by
      by_contra_ht0
      have_hw0
    subst ht0
    have_hn0
    have_hwv
    have_hbv
    have_hB0
    have_hsecv
    have_hττ
    have_hdm0
    have_hdp
    -- chord points through the sector are on the chord's ray
    have_hchord
    have_hs₁B
    rcases hdich with h | h
    · -- the ray is between the edge after the vertex and the chord
      obtain_hHc_2
      have_hHU
      exact auto arc_of_attach_afterK
    · -- the ray is between the chord and the edge before the vertex
      obtain_hHc
      have hHU := auto subset_region
      have hf : ∀ᶠ s in 𝓝[>] (0 : ℝ), M.Faces ((p + M.W.n - 1) % M.W.n) (1 - s) U := by
        filter_upwards_hoff
        show Jordan.offset (M.W.vtx ((p + M.W.n - 1) % M.W.n))
          (M.W.vtx (((p + M.W.n - 1) % M.W.n + 1) % M.W.n)) (1 - s) δ ∈ U
        rw [prev_succ_mod hp]
        grind
      exact arc_of_attach_before' hM hF hfin hcF hA' hU hf
  · -- no chord is attached at the position
    have hfreeS : ∀ x ∈ ball (M.W.sidePt p t) r, sideLeft M.W p t x → x ∈ freeIn M.D F := by
      intro_x
      exact hcut ⟨c, hcF, p, t, hxc c hcF hxc', rfl⟩
    rcases ht.lt_or_eq with ht0 | ht0
    · -- inside a walk edge
      have_ht
      have_hHU_2
      exact auto arc_of_faces_edgeK
    · -- at a walk vertex
      subst ht0
      have_hn0
      have_hwv
      have_hbv
      obtain_hHc_3
      have_hHU
      exact auto arc_of_faces_after'

/-- **The first-hit point lies on an arc of the region**, for any good model and any key. -/
theorem hit_mem_arcSet' (hGM : M.GoodModel) {Q : Polygon} {F : Set (Set Point)}
    (hFam : M.ChordFamily Q F) {U : Set Point} (hU : U ∈ M.regions F) {p : ℕ} (hp : p < M.W.n)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) {τ : ℝ} (hτ : τ = 1 ∨ τ = -1)
    (hsec : ∀ s > 0, sideLeft M.W p t (rayPt (M.W.sidePt p t) τ s))
    (happ : ∀ᶠ s in 𝓝[>] 0, rayPt (M.W.sidePt p t) τ s ∈ U) :
    ∃ a b, M.IsArc F U a b ∧ M.W.sidePt p t ∈ M.arcSet a b := by
  obtain ⟨a, b, h1, h2⟩ := auto hit_key_arc
  exact ⟨a, b, h1, mem_arcSet_of_key hp ht ht1.le h2⟩

end Hit

/-! ## Rays in a good model -/

section Ray

variable {M : Model}

/-- The admissible chords of a good model are horizontal chords of its domain. -/
theorem adm_hchord (hGM : M.GoodModel) {c : Set Point} (hc : c ∈ M.Adm) :
    ∃ y a b, IsHChordIn M.D y a b ∧ c = Visibility.hseg y a b := by
  rcases_hGM
  · obtain ⟨y, a, b, h, -, rfl, -⟩ := Merge.augChords_spec hc
    grind [Chain.model]
  grind [Polygon.interiorModel]

/-- A horizontal chord of the domain of a good model is admissible (for a chain model, if it is
not above the top of the chain). -/
theorem hchord_adm (hGM : M.GoodModel) {y a b : ℝ} (h : IsHChordIn M.D y a b)
    (htop : ∀ C : Chain, M = C.model → y ≤ C.top.2) : Visibility.hseg y a b ∈ M.Adm := by
  rcases_hGM
  · exact ⟨y, a, b, h, htop C rfl, rfl⟩
  · exact ⟨y, a, b, h, rfl⟩

/-- **Regions are closed under visibility, along a ray** (any good model): if the open stretch
`(0, T)` of a horizontal ray is in the domain and its initial part is in the region `U` of an
admissible family, the whole stretch is in `U`. -/
theorem ray_open_subset (hGM : M.GoodModel) {F : Set (Set Point)} (hF : F ⊆ M.Adm)
    {U : Set Point} (hU : U ∈ regionsIn M.D F) {z : Point} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {T : ℝ} (hT : 0 < T) (hdom : ∀ t, 0 < t → t < T → rayPt z σ t ∈ M.D)
    (hini : ∀ᶠ t in 𝓝[>] 0, rayPt z σ t ∈ U) :
    ∀ t, 0 < t → t < T → rayPt z σ t ∈ U := by
  have_hIc
  have hsub := auto subset_region hU hIc (by
      rintro _ ⟨t₀, ht₀, rfl⟩
      refine ⟨hdom t₀ ht₀.1 ht₀.2, ?_⟩
      rintro ⟨c, hcF, hxc⟩
      obtain ⟨y, a, b, h, rfl⟩ := adm_hchord hGM (hF hcF)
      obtain_hy
      exact auto ((Chazelle.Chain.regionsIn_subset hU) htU).2) _ ht₁U
  grind

/-- **The first exit of a ray**: a ray starting in an open set `D` and reaching a point outside
leaves `D` at a first parameter `T`. -/
theorem exit_exists {D : Set Point} (hD : IsOpen D) {z : Point} {σ : ℝ}
    (hini : ∀ᶠ t in 𝓝[>] 0, rayPt z σ t ∈ D) {t₁ : ℝ} (ht₁ : 0 < t₁)
    (hout : rayPt z σ t₁ ∉ D) :
    ∃ T, 0 < T ∧ T ≤ t₁ ∧ rayPt z σ T ∉ D ∧ ∀ t, 0 < t → t < T → rayPt z σ t ∈ D := by
  set S := {t : ℝ | 0 < t ∧ rayPt z σ t ∉ D} with hS
  have hne : S.Nonempty := ⟨t₁, ht₁, hout⟩
  have hbdd : BddBelow S := ⟨0, fun t ht => ht.1.le⟩
  obtain ⟨ε, hε, hεD⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hini)
  have hTε : ε ≤ sInf S := by
    refine le_csInf hne fun t ht => ?_
    by_contra h
    push Not at h
    exact ht.2 (hεD (by rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; omega) ht.1)
  have hbelow : ∀ t, 0 < t → t < sInf S → rayPt z σ t ∈ D := fun t ht htT => by
    by_contra h
    exact absurd (auto csInf_le) (not_le.2 htT)
  refine ⟨sInf S, by linarith, auto csInf_le, fun hTD => ?_, hbelow⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hD.preimage (Chazelle.Visibility.continuous_rayPt z σ)) (sInf S) hTD
  obtain ⟨s, hsS, hs⟩ := exists_lt_of_csInf_lt hne (show sInf S < sInf S + δ by linarith)
  exact hsS.2 (hball (by rw [mem_ball, Real.dist_eq, abs_lt]; grind))

/-- The horizontal segment from `z` to the point of the ray in direction `σ` at parameter `T`. -/
noncomputable def chordOf (z : Point) (σ T : ℝ) : Set Point :=
  Visibility.hseg z.2 (min z.1 (z.1 + σ * T)) (max z.1 (z.1 + σ * T))

/-- The points of `chordOf z σ T` are the ray points up to `T`. -/
theorem mem_chordOf {z : Point} {σ T : ℝ} (hσ : σ = 1 ∨ σ = -1) (hT : 0 ≤ T) {x : Point} :
    x ∈ chordOf z σ T ↔ ∃ s, 0 ≤ s ∧ s ≤ T ∧ x = rayPt z σ s := by
  unfold chordOf Visibility.hseg
  simp only [mem_ofPred_eq]
  rcases hσ with rfl | rfl
  · rw [min_eq_left (by linarith), max_eq_right (by linarith)]
    constructor
    · rintro ⟨hy, h1, h2⟩
      exact ⟨x.1 - z.1, by linarith, by linarith, by grind⟩
    grind
  · rw [min_eq_right (by linarith), max_eq_left (by linarith)]
    constructor
    · rintro ⟨hy, h1, h2⟩
      exact ⟨z.1 - x.1, by linarith, by linarith, by grind⟩
    grind

theorem rayPt_zero' (z : Point) (σ : ℝ) : rayPt z σ 0 = z := by grind

/-- The ray back from the point at parameter `T`. -/
theorem rayPt_back (z : Point) (σ T s : ℝ) : rayPt (rayPt z σ T) (-σ) s = rayPt z σ (T - s) :=
  by grind

/-- **The chord is attached at its origin** when the ray leaves the origin's position into its
left sector. -/
theorem attach_start {W : Polygon} {p : ℕ} {t : ℝ} (hp : p < W.n) (ht0 : 0 ≤ t) (ht1 : t < 1)
    {σ T : ℝ} (hσ : σ = 1 ∨ σ = -1) (hT : 0 < T)
    (hsec : sideLeft W p t (rayPt (W.sidePt p t) σ 1)) :
    W.SideAttach (chordOf (W.sidePt p t) σ T) p t := by
  refine ⟨hp, ht0, ht1, (mem_chordOf hσ hT.le).2 ⟨0, le_rfl, hT.le, by grind⟩,
    1, one_pos, fun x hx hxz _ => ?_⟩
  obtain ⟨s, hs0, -, rfl⟩ := (mem_chordOf hσ hT.le).1 hx
  exact (sideLeft_rayPt_iff W p t σ one_pos (by grind [rayPt_zero'])).1 hsec

/-- **The chord is attached at its far end** when the ray back from it enters the left sector of
the far end's position. -/
theorem attach_end {W : Polygon} {p : ℕ} {t : ℝ} (hp : p < W.n) (ht0 : 0 ≤ t) (ht1 : t < 1)
    {z : Point} {σ T : ℝ} (hσ : σ = 1 ∨ σ = -1) (hT : 0 < T)
    (hw : W.sidePt p t = rayPt z σ T) (hsec : sideLeft W p t (rayPt (W.sidePt p t) (-σ) 1)) :
    W.SideAttach (chordOf z σ T) p t := by
  refine ⟨hp, ht0, ht1, by grind [mem_chordOf],
    1, one_pos, fun x hx hxz _ => ?_⟩
  obtain ⟨s, -, hsT, rfl⟩ := (mem_chordOf hσ hT.le).1 hx
  have hs : s < T := by
    grind
  rw [show rayPt z σ s = rayPt (W.sidePt p t) (-σ) (T - s) by grind]
  exact (sideLeft_rayPt_iff W p t (-σ) one_pos (by linarith)).1 hsec

/-- A point of the chord off the domain is one of its ends, when its open part is in the
domain. -/
theorem chordOf_end {D : Set Point} {z : Point} {σ T : ℝ} (hσ : σ = 1 ∨ σ = -1) (hT : 0 ≤ T)
    (hdom : ∀ t, 0 < t → t < T → rayPt z σ t ∈ D) {x : Point} (hx : x ∈ chordOf z σ T)
    (hxD : x ∉ D) : x = z ∨ x = rayPt z σ T := by
  grind [mem_chordOf]

/-- **Local shooting in a good model.**  Let the ray from the point `z` off the domain start in
the region `U` of a chord family and reach a point off the domain at parameter `t₁`.  Then it
leaves the domain first at some `T ≤ t₁`; the open stretch before `T` is in `U`; the segment
`chordOf z σ T` is an admissible chord (for a chain model, if `z` is not above the top); it is
attached at a walk position of its far end; and the far end lies on an arc of `U`. -/
theorem local_exit (hGM : M.GoodModel) {Q : Polygon} {F : Set (Set Point)}
    (hFam : M.ChordFamily Q F) {U : Set Point} (hU : U ∈ M.regions F) {z : Point} {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hzD : z ∉ M.D) (hini : ∀ᶠ t in 𝓝[>] (0 : ℝ), rayPt z σ t ∈ U)
    {t₁ : ℝ} (ht₁ : 0 < t₁) (hout : rayPt z σ t₁ ∉ M.D)
    (htop : ∀ C : Chain, M = C.model → z.2 ≤ C.top.2) :
    ∃ T, 0 < T ∧ T ≤ t₁ ∧ rayPt z σ T ∉ M.D ∧ (∀ t, 0 < t → t < T → rayPt z σ t ∈ U) ∧
      chordOf z σ T ∈ M.Adm ∧
      (∃ p t, M.W.SideAttach (chordOf z σ T) p t ∧ M.W.sidePt p t = rayPt z σ T) ∧
      ∃ a b, M.IsArc F U a b ∧ rayPt z σ T ∈ M.arcSet a b := by
  have hM := walkAx_of_goodModel hGM
  obtain ⟨T, hT, hTt, hTD, hdom⟩ := exit_exists hM.isOpen (hini.mono fun t h => ((Chazelle.Chain.regionsIn_subset hU) h).1) ht₁ hout
  have hray := ray_open_subset hGM hFam.2.1 hU hσ hT hdom hini
  -- the segment is a horizontal chord of the domain
  have hadm : chordOf z σ T ∈ M.Adm := hchord_adm hGM (by
      rcases hσ with rfl | rfl
      · rw [min_eq_left (by linarith), max_eq_right (by linarith)]
        refine ⟨by linarith, by omega, by grind, fun x h1 h2 => ?_⟩
        simpa [rayPt] using (hdom (x - z.1) (by linarith) (by linarith))
      · rw [min_eq_right (by linarith), max_eq_left (by linarith)]
        refine ⟨by linarith, by grind, by omega, fun x h1 h2 => ?_⟩
        simpa [rayPt] using (hdom (z.1 - x) (by linarith) (by linarith))) htop
  -- a walk position at the far end
  obtain ⟨a, b, hab, -, -, -, ⟨⟨pa, ta, hAa, hpa⟩, -⟩, ⟨⟨pb, tb, hAb, hpb⟩, -⟩⟩ := hM.ends _ hadm
  have hend : ∃ p t, M.W.SideAttach (chordOf z σ T) p t ∧ M.W.sidePt p t = rayPt z σ T := by
    have ca := chordOf_end hσ hT.le hdom hAa.2.2.2.1 (hM.trace pa hAa.1 ta hAa.2.1 hAa.2.2.1.le)
    have cb := chordOf_end hσ hT.le hdom hAb.2.2.2.1 (hM.trace pb hAb.1 tb hAb.2.1 hAb.2.2.1.le)
    grind
  obtain ⟨p, t, hA, hpt⟩ := hend
  refine ⟨T, hT, hTt, hTD, hray, hadm, by grind, ?_⟩
  -- the far end lies on an arc of `U`
  obtain ⟨r, hr, hcl⟩ := hA.2.2.2.2
  set s₀ := min T r / 2 with hs₀
  have hs₀0 : 0 < s₀ := by grind
  have hs₀T : s₀ < T := by grind
  obtain ⟨a'⟩ :=
    auto hit_mem_arcSet' hGM hFam hU hA.1 hA.2.1 hA.2.2.1 _ (fun s hs =>
      (sideLeft_rayPt_iff M.W p t (-σ) hs₀0 hs).1 (by
        rw [hpt, rayPt_back]
        refine hcl _ (auto (mem_chordOf hσ hT.le).2) ?_ ?_
        · grind
        · rw [hpt, ← rayPt_back, auto dist_rayPt _ _ hs₀0.le]; grind)) (by
      filter_upwards_self_mem_nhdsWithin
      grind [rayPt_back])
  grind
