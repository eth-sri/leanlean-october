module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.RestoreDescent
public import Chazelle.Core.RestoreComplete

/-!
# WP-E, Lemma 3.2 part 17: rays from inside an arc

The descent tests positions strictly inside the arc `Aᵢ` of the region `R` (the ends of node
chords of a piece's canonical normal form).  For the completeness clause of the test, the ray
from such a position into its left sector must give an admissible chord outside `S` whose domain
part lies in `R`.

* `sector_sub_region`: near the point of a position strictly inside an arc of `R`, its left
  sector lies in `R`;
* `ray_avoids`: a ray into the left sector of a non-cut position meets no chord of `S` before it
  leaves the domain (such a chord would be attached at the position);
* `ray_in_region`: the ray's chord is not in `S` and its domain part lies in `R`;
* `ray_adm`: the ray's chord is admissible (chain models: at a height not above the chain top).
-/

namespace Chazelle.Core.Restore

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (sideLeft sideLeftOf sideCcw sideInArc freeIn regionsIn TouchesIn sideKey_inj)
open Chazelle.Visibility (rayPt rayPt_fst rayPt_snd)
open Chazelle.Geometry (lerp lerp_fst lerp_snd point_ext)
open Chazelle.Jordan (offset)

variable {S F : Set (Set Point)} {R D c : Set Point} {l r t σ T s L₀ : ℝ} {p g g' L d : ℕ}
  {w x z a o : Point} {C Cα : Chain} {Q W : Polygon}

variable {M : Model}

/-- **The left sector at a position strictly inside an arc of `R` lies in `R`** near its
point. -/
theorem sector_sub_region (hM : WalkAx M) (hS : S ⊆ M.Adm)
    (hfin : S.Finite) (hR : R ∈ M.regions S) (harc : M.IsArc S R l r)
 (hp : p < M.W.n) (ht0 : 0 ≤ t) (ht1 : t < 1) (hin : sideInArc l r (p + t)) :
    ∃ r₁ > 0, ∀ x ∈ ball (M.W.sidePt p t) r₁, sideLeft M.W p t x → x ∈ R := by
  have hB : ∀ c ∈ S, ¬ M.W.SideAttach c p t := fun c hc hA => (harc.2.2.2.2.2.1 _ hin) ⟨c, hc, p, t, hA, rfl⟩
  obtain ⟨r₁, hr₁, hfree⟩ := auto Sweep.sector_free
  obtain ⟨-, hpre, hoff⟩ := Chazelle.Chain.sideSector (S := (freeIn M.D S)ᶜ) (sidePrev_ne hM hp ht0) (Chazelle.Chain.sideNext_ne_pt (hM.nd p hp) ht1) hr₁ (by
    intro x hx hxS hxl
    apply hxS
    obtain ⟨hxD, hxc⟩ := hfree x hx hxl
    exact ⟨hxD, by grind⟩)
  set_L
  have_hscale
  obtain ⟨s, hs1, hs2⟩ := (hoff.and (show ∀ᶠ s in 𝓝[>] 0, s < 1 ∧ M.Faces p (t + s * (1 - t)) R by
      filter_upwards [Ioo_mem_nhdsGT one_pos, hscale.eventually (cyc_open hin)] with s hs hk
      have hs0 : 0 < s := hs.1
      refine ⟨hs.2, harc.2.2.2.2.2.2 p _ hp (by nlinarith)
        (by nlinarith [mul_pos (sub_pos.2 hs.2) (sub_pos.2 ht1)]) ?_⟩
      grind)).exists
  obtain ⟨δ, hδ1, hδ2⟩ := (hs1.and (hscale.eventually hs2.2)).exists
  have hLR :=
    Chazelle.Chain.subset_regionsIn_of_inter hR hpre (by
      intro x hx
      obtain ⟨hxD, hxc⟩ := hfree x hx.1 hx.2
      exact ⟨hxD, by grind⟩) ⟨_, hδ1.2, (show offset (M.W.sidePt p t) (M.W.sideNext p) s (1 * δ) =
      offset (M.wa p) (M.wb p) (t + s * (1 - t)) (δ * (1 - t)) by
      rw [one_mul]; exact Chazelle.Chain.offset_lerp_left _ _ _ _ _) ▸ hδ2⟩
  grind [sideLeft]

/-- A point level with `w` whose signed offset `σ (x.1 - w.1)` is `s` is the ray point at `s`. -/
theorem eq_rayPt (hσ : σ = 1 ∨ σ = -1) (hx : x.2 = w.2) :
    x = rayPt w σ (σ * (x.1 - w.1)) := by
  grind

/-- The signed offset is affine along a level segment. -/
theorem off_lerp (w u v : Point) (σ μ : ℝ) :
    σ * ((lerp u v μ).1 - w.1) = (1 - μ) * (σ * (u.1 - w.1)) + μ * (σ * (v.1 - w.1)) := by
  grind

section
variable (hM : WalkAx M) (hS : S ⊆ M.Adm)
include hM hS

/-- **A ray into the left sector of a non-cut position meets no chord of `S`** before it leaves
the domain. -/
theorem ray_avoids
    (hp : p < M.W.n) (ht0 : 0 ≤ t) (ht1 : t < 1) (hcut : ¬ M.IsCut S (p + t))
    (hσ : σ = 1 ∨ σ = -1) (hsec : sideLeft M.W p t (rayPt (M.W.sidePt p t) σ 1))
    (hdom : ∀ s, 0 < s → s < T → rayPt (M.W.sidePt p t) σ s ∈ M.D) :
    ∀ c ∈ S, ∀ s, 0 < s → s < T → rayPt (M.W.sidePt p t) σ s ∉ c := by
  intro c hc s₀ hs₀ hs₀T hz
  set_w
  have hwD : w ∉ M.D := hM.trace p hp t ht0 ht1.le
  obtain ⟨u, v, huv, hcuv, hy, hopen, hu, hv⟩ := hM.ends c (hS hc)
  have_hout
  have huD := hout u hu
  have hvD := hout v hv
  rw [hcuv] at hz
  obtain ⟨μ₀, hμ0, hμ1, hz⟩ := Geometry.mem_segment_iff_lerp.1 hz
  -- the chord is level with `w`
  have hu2 : u.2 = w.2 := by
    grind
  have hv2 := hy ▸ hu2
  set f : Point → ℝ := fun x => σ * (x.1 - w.1) with hf
  -- the ends are not ray points before the exit
  have hnot : ∀ x, x.2 = w.2 → x ∉ M.D → f x ≤ 0 ∨ T ≤ f x := by
    intro x hx hxD
    by_contra hh
    push Not at hh
    grind
  have hlin : s₀ = (1 - μ₀) * f u + μ₀ * f v := by
    grind
  -- the key step, for the end `a` before the ray and `b` after it
  have key : ∀ a b : Point, c = Chazelle.segment a b → a.2 = w.2 → b.2 = w.2 →
      (∀ s ∈ Ioo 0 1, lerp a b s ∈ M.D) → f a ≤ 0 → T ≤ f b → False := by
    intro a b hcab ha2 hb2 hab hfa hfb
    have hfa0 : f a = 0 := by
      by_contra hne
      have hneg : f a < 0 := lt_of_le_of_ne hfa hne
      set μ := - f a / (f b - f a) with hμ
      have hden : 0 < f b - f a := by linarith
      have hμ0 : 0 < μ := div_pos (by linarith) hden
      have hμ1 : μ < 1 := (div_lt_one hden).2 (by linarith)
      have hwl : lerp a b μ = w := by
        have hf0 : f (lerp a b μ) = 0 := by
          show σ * ((lerp a b μ).1 - w.1) = 0
          rw [off_lerp]
          show (1 - μ) * f a + μ * f b = 0
          rw [hμ]; field_simp; ring
        grind
      grind
    have haw : a = w := by
      rw [eq_rayPt hσ ha2]
      grind
    -- so the chord is attached at the position: a cut
    apply hcut
    refine ⟨c, hc, p, t, ⟨hp, ht0, ht1, ?_, 1, one_pos, ?_⟩, rfl⟩
    · grind [segment]
    · intro x hx hxw _
      rw [hcab] at hx
      obtain ⟨l₁, hl0, hl1, rfl⟩ := Geometry.mem_segment_iff_lerp.1 hx
      have hl : 0 < l₁ := by
        grind
      rw [eq_rayPt hσ (show (lerp a b l₁).2 = w.2 by grind)]
      exact (Sweep.sideLeft_rayPt_iff M.W p t σ (by
          rw [off_lerp]
          show 0 < (1 - l₁) * f a + l₁ * f b
          nlinarith) one_pos).2 hsec
  rcases hnot u hu2 huD with hfu | hfu
  · have hfv : T ≤ f v := by
      rcases hnot v hv2 hvD with hfv | hfv
      · nlinarith
      omega
    grind
  · refine key v u (by rw [hcuv, Geometry.segment_comm]) hv2 hu2 (fun s hs => ?_) (by
        rcases hnot v hv2 hvD with hfv | hfv
        · omega
        · nlinarith) hfu
    rw [Geometry.lerp_symm]
    grind

/-- **The chord of a ray from a position strictly inside an arc of `R`** is not in `S` and its
domain part lies in `R`. -/
theorem ray_in_region (hfin : S.Finite)
 (hR : R ∈ M.regions S) (harc : M.IsArc S R l r)
    (hp : p < M.W.n) (ht0 : 0 ≤ t) (ht1 : t < 1) (hin : sideInArc l r (p + t))
    (hσ : σ = 1 ∨ σ = -1) (hT : 0 < T) (hsec : sideLeft M.W p t (rayPt (M.W.sidePt p t) σ 1))
    (hdom : ∀ s, 0 < s → s < T → rayPt (M.W.sidePt p t) σ s ∈ M.D)
    (hout : rayPt (M.W.sidePt p t) σ T ∉ M.D) :
    chordOf (M.W.sidePt p t) σ T ∉ S ∧ chordOf (M.W.sidePt p t) σ T ∩ M.D ⊆ R := by
  set_w
  have hav := ray_avoids hM hS hp ht0 ht1 (harc.2.2.2.2.2.1 _ hin) hσ hsec hdom
  constructor
  · intro hmem
    exact hav _ hmem (T / 2) (by linarith) (by linarith)
      (auto (mem_chordOf hσ hT.le).2)
  · -- the open ray is connected, free, and starts in `R`
    set I := (rayPt w σ) '' Ioo 0 T with hI
    have hIc : IsPreconnected I := by
      refine isPreconnected_Ioo.image _ (Continuous.continuousOn ?_)
      unfold rayPt; fun_prop
    have hIf : I ⊆ freeIn M.D S := by
      grind [freeIn]
    obtain ⟨r₁, hr₁, hsub⟩ := auto sector_sub_region
    set s₁ := min (T / 2) (r₁ / 2) with hs₁
    have hs₁T : s₁ < T := by grind
    have hIR := Chazelle.Chain.subset_regionsIn_of_inter hR hIc hIf (by
        refine ⟨rayPt w σ s₁, by grind, hsub _ ?_ ?_⟩
        · rw [mem_ball, Prod.dist_eq, rayPt_fst, rayPt_snd, dist_self, Real.dist_eq,
            add_sub_cancel_left]
          rcases_hσ
        · exact (Sweep.sideLeft_rayPt_iff M.W p t σ (by grind) one_pos).2 hsec)
    rintro x ⟨hx, hxD⟩
    obtain ⟨s, hs0, hsT, rfl⟩ := (mem_chordOf hσ hT.le).1 hx
    have hs0' : 0 < s := by
      rcases hs0.lt_or_eq with h | h
      · omega
      · exfalso; rw [← h, rayPt_zero'] at hxD
        exact hM.trace p hp t ht0 ht1.le hxD
    grind

end

/-! ## Arrival on the piece's chain (M2') -/

/-- The point of a level segment is the ray point at the proportional offset. -/
theorem lerp_rayPt (a : Point) (σ L μ : ℝ) : lerp a (rayPt a σ L) μ = rayPt a σ (μ * L) := by
  grind

/-- The chord of a ray up to `T` is the segment to the ray point at `T`. -/
theorem chordOf_eq_segment (hσ : σ = 1 ∨ σ = -1) (hT : 0 < T) :
    chordOf z σ T = Chazelle.segment z (rayPt z σ T) := by
  ext x
  rw [mem_chordOf hσ hT.le, Geometry.mem_segment_iff_lerp]
  constructor
  · rintro ⟨s, hs0, hsT, rfl⟩
    refine ⟨s / T, div_nonneg hs0 hT.le, (div_le_one hT).2 hsT, ?_⟩
    grind
  · rintro ⟨μ, hμ0, hμ1, rfl⟩
    exact ⟨μ * T, by positivity, by nlinarith, by grind⟩

/-- The chain avoids the domain of its model. -/
theorem set_not_dom (hx : x ∈ C.set) : x ∉ C.dom :=
  fun h => h.2 (Or.inl hx)

/-- **Arrival on the chain (M2').**  Let `k = [a, o]` be a level chord of the chain model of `Cα`
from the chain point `a`, and let a ray from `a` in the direction of `o` stay in the domain of a
model `M` (in which the chain points are outside the domain) up to `T`, where it reaches a chain
point.  Then it reaches `o`: before `o` it is in `Cα`'s domain, and beyond `o` it would leave the
box of `Cα`'s model (`o` is not on the slit: the slit is above the chain). -/
theorem arrive_other (hsetD : ∀ x ∈ Cα.set, x ∉ D)
 (hoy : o.2 = a.2) (haC : a ∈ Cα.set)
    (hkopen : ∀ s ∈ Ioo 0 1, lerp a o s ∈ Cα.dom) (hoD : o ∉ Cα.dom)
 (hσ : σ = 1 ∨ σ = -1) (hdir : 0 < σ * (o.1 - a.1)) (hT : 0 < T)
    (hdom : ∀ s, 0 < s → s < T → rayPt a σ s ∈ D) (hfar : rayPt a σ T ∈ Cα.set) :
    rayPt a σ T = o := by
  set L₀ := σ * (o.1 - a.1) with hL₀
  have ho : o = rayPt a σ L₀ := eq_rayPt hσ hoy
  rcases lt_trichotomy T L₀ with h | h | h
  · exfalso
    have hin := hkopen (T / L₀) ⟨div_pos hT hdir, (div_lt_one hdir).2 h⟩
    grind [set_not_dom]
  · grind
  · exfalso
    have hoC : o ∉ Cα.set := by grind
    -- `o` is not on the slit
    have hob : o ∉ Chazelle.Chain.box Cα.radius := fun hb =>
      hoD ⟨hb, fun hh => hh.elim hoC (by
        intro hs
        obtain ⟨h1, h2, -⟩ := Cα.mem_slit_iff.1 hs
        have h3 := hoy ▸ Cα.snd_le_top_of_mem_set haC
        exact hoC (by
          rw [show o = Cα.top by grind]; exact Cα.top_mem_set))⟩
    have hab := Cα.set_subset_box haC
    have hfb := Cα.set_subset_box hfar
    rw [Chazelle.Chain.mem_box_iff] at hab hfb
    rw [Chazelle.Chain.mem_box_iff, hoy] at hob
    push Not at hob
    have ho1 : Cα.radius ≤ |o.1| := by
      grind
    have e1 : o.1 = a.1 + σ * L₀ := by grind
    rw [rayPt_fst] at hfb
    rcases_hσ

/-! ## Choosing the child (cyclic order in offsets) -/

/-! ## The arc just after a walk vertex (the leaf) -/

/-- A key interval containing `x` and no end in `(p, x]` contains `(p, x]`, and `p` is its start
or inside it. -/
theorem cyc_after_vertex {a b p x : ℝ} (hin : sideInArc a b x) (ha : ¬ (p < a ∧ a ≤ x))
    (hb : ¬ (p < b ∧ b ≤ x)) (hpx : p < x) :
    ClosedArc a b p ∧ ∀ y, p < y → y ≤ x → sideInArc a b y := by
  grind [sideInArc, ClosedArc]

section
variable (hGM : M.GoodModel)
include hGM

/-- **The arc just after a walk vertex**: the keys just after the vertex `p` are inside an arc
of a region `U` of `F`, and `p` is on the closed arc. -/
theorem arc_after
    (hFam : M.ChordFamily Q F) (hp : p < M.W.n) :
    ∃ U ∈ M.regions F, ∃ a b, M.IsArc F U a b ∧ ClosedArc a b p ∧
      ∀ᶠ ε in 𝓝[>] 0, sideInArc a b (p + ε) := by
  obtain ⟨t', ht', hno⟩ := (walkAx_of_goodModel hGM).exists_after hFam.2.1 hFam.1 hp zero_lt_one
  obtain ⟨U, hU, a, b, harc, hin⟩ := auto WalkEmbed.exists_arc_around hGM hFam (show 0 < p + t' by grind)
  refine ⟨U, hU, a, b, harc, ?_⟩
  rcases F.eq_empty_or_nonempty with hF | hne
  · -- the arc of the empty family is the whole walk
    rcases harc.2.2.2.2.1 with ⟨⟨c, hc, -⟩, -⟩ | ⟨-, rfl, rfl⟩
    · grind
    · refine ⟨?_, ?_⟩
      · grind [sideInArc, ClosedArc]
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        grind [sideInArc]
  · obtain ⟨hca, hcb, -⟩ := WalkAx.arc_cuts hne harc
    obtain ⟨h1, h2⟩ := auto cyc_after_vertex hin _ _ (show p < p + t' by grind)
    refine ⟨h1, ?_⟩
    filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT ht'.1] with ε hε hε'
    grind

/-! ## The test at a node end is valid and hits (M1) -/

/-- The domain of a good model is bounded in abscissa. -/
theorem goodModel_bounded : ∃ B, ∀ x ∈ M.D, |x.1| < B := by
  rcases_hGM
  · exact ⟨C.radius, fun x hx => hx.1.1⟩
  · refine ⟨Q.coordBound + 1, fun x hx => ?_⟩
    have := (Chazelle.Jordan.filled_subset_square Q hx.1).1
    linarith

/-- A horizontal ray leaves a good model's domain. -/
theorem ray_leaves (z : Point) (hσ : σ = 1 ∨ σ = -1) :
    ∃ t₁ > 0, rayPt z σ t₁ ∉ M.D := by
  obtain ⟨B, hB⟩ := goodModel_bounded hGM
  refine ⟨|B| + |z.1| + 1, by positivity, fun h => ?_⟩
  have h1 := hB _ h
  rcases hσ with rfl | rfl <;> grind

/-- **The test at a position strictly inside an arc of `R`, in a direction of its left sector,
finds an exit** whose chord is admissible, not in `S`, with its domain part in `R` (the
hypotheses of the test's completeness clause). -/
theorem inner_exit
    (hFam : M.ChordFamily Q S) (hR : R ∈ M.regions S)
    (harc : M.IsArc S R l r) (hp : p < M.W.n) (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hin : sideInArc l r (p + t)) (hσ : σ = 1 ∨ σ = -1)
    (hsec : sideLeft M.W p t (rayPt (M.W.sidePt p t) σ 1))
    (htop : ∀ C : Chain, M = C.model → (M.W.sidePt p t).2 ≤ C.top.2) :
    ∃ T > (0 : ℝ), (∀ s, 0 < s → s < T → rayPt (M.W.sidePt p t) σ s ∈ M.D) ∧
      rayPt (M.W.sidePt p t) σ T ∉ M.D ∧ chordOf (M.W.sidePt p t) σ T ∈ M.Adm ∧
      chordOf (M.W.sidePt p t) σ T ∉ S ∧ chordOf (M.W.sidePt p t) σ T ∩ M.D ⊆ R := by
  have hM := walkAx_of_goodModel hGM
  set_w
  obtain ⟨r₁, hr₁, hsub⟩ := auto sector_sub_region hM hFam.2.1 hFam.1
  obtain ⟨t₁, ht₁, hout₁⟩ := ray_leaves hGM w hσ
  obtain ⟨T, hT, -, hTD, hRT, hadm, -⟩ := auto local_exit hGM hFam hR hσ
    (hM.trace p hp t ht0 ht1.le) (by
      filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT hr₁] with s hs hs'
      refine hsub _ ?_ ((Sweep.sideLeft_rayPt_iff M.W p t σ hs one_pos).2 hsec)
      rw [mem_ball, Prod.dist_eq, rayPt_fst, rayPt_snd, dist_self, Real.dist_eq,
        add_sub_cancel_left]
      grind)
  have hdom : ∀ s, 0 < s → s < T → rayPt w σ s ∈ M.D := fun s h1 h2 =>
    (Chazelle.Chain.regionsIn_subset hR (hRT s h1 h2)).1
  obtain ⟨h1⟩ := auto ray_in_region hM hFam.2.1 hFam.1
  grind

end

/-! ## Agreeing stretches: positions -/

/-- Positions at the same offset of agreeing stretches have the same parameter. -/
theorem param_agree {M M' : Model}
    (hA : WalkEmbed.Agree M.W M'.W g g' L) (hd : d < L) (h : ℕ) :
    M.param Q ⟨(g + d) % M.W.n, h⟩ = M'.param Q ⟨(g' + d) % M'.W.n, h⟩ := by
  unfold Model.param Model.wa Model.wb
  rw [WalkEmbed.mod_succ_mod, WalkEmbed.mod_succ_mod, hA d hd.le, hA (d + 1) hd]

/-- Positions at the same offset of agreeing stretches have the same point. -/
theorem pos_agree {M M' : Model}
    (hA : WalkEmbed.Agree M.W M'.W g g' L) (hd : d < L) (h : ℕ) :
    M.pos Q ⟨(g + d) % M.W.n, h⟩ = M'.pos Q ⟨(g' + d) % M'.W.n, h⟩ := by
  unfold Model.pos
  rw [param_agree hA hd h]
  unfold Model.wa Model.wb
  rw [WalkEmbed.mod_succ_mod, WalkEmbed.mod_succ_mod, hA d hd.le, hA (d + 1) hd]

/-- The point of a position is the walk point at its edge and parameter. -/
theorem pos_eq_sidePt (M : Model) (Q : Polygon) (x : WPos) :
    M.pos Q x = M.W.sidePt x.edge (M.param Q x) := rfl

/-- The distance from `w` of a ray point. -/
theorem dist_rayPt (w : Point) (hσ : σ = 1 ∨ σ = -1) (hs : 0 ≤ s) :
    dist (rayPt w σ s) w = s := by
  rw [Prod.dist_eq, rayPt_fst, rayPt_snd, dist_self, Real.dist_eq, add_sub_cancel_left]
  grind

/-- **An attached level segment leaves into the left sector**: the ray towards its other end is
in the left sector of the attachment. -/
theorem attach_ray_left (hA : W.SideAttach c p t)
 (hσ : σ = 1 ∨ σ = -1) (hL₀ : 0 < L₀)
    (hc : c = Chazelle.segment (W.sidePt p t) (rayPt (W.sidePt p t) σ L₀)) :
    sideLeft W p t (rayPt (W.sidePt p t) σ 1) := by
  obtain ⟨-, -, -, -, r, hr, hleft⟩ := hA
  set w := W.sidePt p t
  set s := min (L₀ / 2) (r / 2) with hs
  have_hs0
  have hsL : s < L₀ := by grind
  have hsr : s < r := by grind
  have hmem : rayPt w σ s ∈ c := by
    rw [hc, Geometry.mem_segment_iff_lerp]
    refine ⟨s / L₀, by positivity, (div_le_one hL₀).2 hsL.le, ?_⟩
    grind
  have hd := dist_rayPt w hσ hs0.le
  exact auto (Sweep.sideLeft_rayPt_iff W p t σ hs0 one_pos).1
