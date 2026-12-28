module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.RestoreSearchGood
public import Chazelle.Core.FactsAttach
public import Chazelle.Core.FactsTree
public import Chazelle.Core.SweepLocal

/-!
# WP-E, Lemma 3.2 part 15: the ends of a new chord lie on closed arcs of its region

The pruning lemma of the search needs the two ends of the good candidate's chord `e` (a chord
not in `S`, inside the region `R`) on closed arcs of `R`.

* `ccw_half`: a sector containing both horizontal directions contains all directions of an open
  half-plane (above or below);
* `vertex_half`: at a walk vertex whose left sector contains both horizontal rays, the left
  sector contains a half-disk (all points above, or all points below, the vertex);
* `attach_closedArc`: an admissible chord `e ∉ S` with `e ∩ D ⊆ R`, attached at a position, has
  the position's key on a closed arc of `R`.
-/

namespace Chazelle.Core.Restore

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (sideLeft sideLeftOf sideCcw sideCross sideDot sideInArc freeIn regionsIn TouchesIn halfDisk mem_halfDisk_iff isPreconnected_halfDisk sideKey_inj)
open Chazelle.Visibility (rayPt rayPt_fst rayPt_snd)
open Chazelle.Geometry (lerp lerp_fst lerp_snd point_ext)
open Chazelle.Jordan (offset)

set_option hygiene false

variable {B A w o o' z : Point} {c D R e : Set Point} {p : ℕ} {t r τ : ℝ}

local macro "right_key" : tactic => `(tactic| (
    right
    have key : (B.1 * X.1 + B.2 * X.2) * X.2 = B.2 * (X.1 ^ 2 + X.2 ^ 2) := by
      grind))

/-- **A sector containing both horizontal directions contains an open half-plane.** -/
theorem ccw_half (hB : B ≠ 0) (hA : A ≠ 0)
    (hE : sideCcw B ((1, 0)) A) (hW : sideCcw B ((-1, 0)) A) :
    (∀ X, 0 < X.2 → sideCcw B X A) ∨ (∀ X, X.2 < 0 → sideCcw B X A) := by
  unfold sideCcw sideCross sideDot at *
  rcases lt_trichotomy (B.1 * A.2 - B.2 * A.1) 0 with hc | hc | hc
  · -- a reflex sector
    have e1 : B.2 < 0 ∨ 0 < A.2 := by
      grind
    have e2 : 0 < B.2 ∨ A.2 < 0 := by
      grind
    rcases e1 with h1 | h1 <;> rcases e2 with h2 | h2
    · linarith
    · -- both edges point down: the upper half-plane is in the sector
      left
      intro X hX
      right; left
      refine ⟨hc, ?_⟩
      by_contra hn
      push Not at hn
      nlinarith [hn.1, hn.2]
    · -- both edges point up: the lower half-plane is in the sector
      right
      intro X hX
      right; left
      refine ⟨hc, ?_⟩
      by_contra hn
      push Not at hn
      nlinarith [hn.1, hn.2]
    grind
  · -- a straight or full sector
    rcases lt_trichotomy (B.1 * A.1 + B.2 * A.2) 0 with hd | hd | hd
    · grind
    · grind
    · -- `A`, `B` in the same direction: every direction but theirs is in the sector
      rcases le_or_gt B.2 0 with hb | hb
      · left
        intro X hX
        right; right; right
        refine ⟨hc, hd, ?_⟩
        by_cases hx : B.1 * X.2 - B.2 * X.1 = 0
        · right_key
          rcases hb.lt_or_eq with hb | hb
          · have : B.2 * (X.1 ^ 2 + X.2 ^ 2) < 0 :=
              mul_neg_of_neg_of_pos hb (by positivity)
            by_contra hn; nlinarith
          grind
        grind
      · right
        intro X hX
        right; right; right
        refine ⟨hc, hd, ?_⟩
        by_cases hx : B.1 * X.2 - B.2 * X.1 = 0
        · right_key
          have : 0 < B.2 * (X.1 ^ 2 + X.2 ^ 2) :=
            mul_pos hb (by nlinarith [sq_nonneg X.1, mul_pos (neg_pos.2 hX) (neg_pos.2 hX)])
          by_contra hn; nlinarith
        grind
  grind

variable {M : Model}

/-- **An attached admissible chord is a horizontal segment from the attachment point**, whose
other end `o` is a walk point (outside the domain) and whose open part is in the domain. -/
theorem attach_ray (hM : WalkAx M) (hc : c ∈ M.Adm)
    (hA : M.W.SideAttach c p t) :
    ∃ o, o ≠ M.W.sidePt p t ∧ o.2 = (M.W.sidePt p t).2 ∧
      c = Chazelle.segment (M.W.sidePt p t) o ∧ o ∉ M.D ∧
      ∀ s ∈ Ioo 0 1, lerp (M.W.sidePt p t) o s ∈ M.D := by
  obtain ⟨a, b, hab, hcab, hy, hopen, ha, hb⟩ := hM.ends c hc
  have hA' := hA
  rw [hcab] at hA'
  have_hout
  rcases hM.attach_endpoint hopen hA' with h | h
  · grind
  · refine ⟨a, by grind, by grind, by rw [hcab, h, Geometry.segment_comm],
      hout a ha, ?_⟩
    intro s hs
    rw [h, Geometry.lerp_symm]
    grind

/-- **Two horizontal segments from `w` in the same direction, with open parts in `D` and far ends
outside `D`, are equal.** -/
theorem ray_eq (ho : o.2 = w.2) (ho' : o'.2 = w.2)
    (hsame : 0 < (o.1 - w.1) * (o'.1 - w.1)) (hoD : o ∉ D) (ho'D : o' ∉ D)
    (hopen : ∀ s ∈ Ioo 0 1, lerp w o s ∈ D)
    (hopen' : ∀ s ∈ Ioo 0 1, lerp w o' s ∈ D) : o = o' := by
  rcases lt_trichotomy o.1 o'.1 with h | h | h
  · exfalso
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos hsame with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · -- `o` inside `[w, o']`
      have hs : (o.1 - w.1) / (o'.1 - w.1) ∈ Ioo 0 1 :=
        ⟨div_pos h1 h2, (div_lt_one h2).2 (by linarith)⟩
      grind
    · -- `o'` inside `[w, o]`
      have hs : (o'.1 - w.1) / (o.1 - w.1) ∈ Ioo 0 1 :=
        ⟨div_pos_of_neg_of_neg h2 h1, (div_lt_one_of_neg h1).2 (by linarith)⟩
      grind
  · grind
  · exfalso
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos hsame with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hs : (o'.1 - w.1) / (o.1 - w.1) ∈ Ioo 0 1 :=
        ⟨div_pos h2 h1, (div_lt_one h1).2 (by linarith)⟩
      grind
    · have hs : (o.1 - w.1) / (o'.1 - w.1) ∈ Ioo 0 1 :=
        ⟨div_pos_of_neg_of_neg h1 h2, (div_lt_one_of_neg h2).2 (by linarith)⟩
      grind

/-- The points of a segment from `w` eventually approach `w`. -/
theorem lerp_near (w o : Point) (hr : 0 < r) :
    ∀ᶠ s in 𝓝[>] 0, s < 1 ∧ dist (lerp w o s) w < r := by
  filter_upwards [Ioo_mem_nhdsGT one_pos, (show Tendsto (fun s : ℝ => lerp w o s) (𝓝[>] 0) (𝓝 w) by
      have := (show Continuous (fun s : ℝ => lerp w o s) by
          unfold lerp; fun_prop).tendsto 0
      rw [Geometry.lerp_zero] at this
      exact this.mono_left nhdsWithin_le_nhds).eventually (ball_mem_nhds w hr)] with s hs hd
  grind

/-- **The direction of an attached chord is in the left sector at its attachment.** -/
theorem attach_ccw
    (hA : M.W.SideAttach c p t) (ho : o ≠ M.W.sidePt p t)
    (hco : c = Chazelle.segment (M.W.sidePt p t) o) :
    sideCcw (M.W.sideNext p - M.W.sidePt p t) (o - M.W.sidePt p t)
      (M.W.sidePrev p t - M.W.sidePt p t) := by
  obtain ⟨-, -, -, -, r, hr, hleft⟩ := hA
  obtain ⟨s, ⟨hs1, hd⟩, hs0⟩ := ((lerp_near (M.W.sidePt p t) o hr).and self_mem_nhdsWithin).exists
  have hl := hleft _ (by grind [segment]) (Chazelle.Jordan.lerp_ne_left (Ne.symm ho) hs0) hd
  unfold sideLeft sideLeftOf at hl
  rw [show lerp (M.W.sidePt p t) o s - M.W.sidePt p t = s • (o - M.W.sidePt p t) by
      apply point_ext <;> simp [lerp_fst, lerp_snd], Chazelle.Chain.sideCcw_smul hs0] at hl
  omega

/-- A horizontal direction vector is a positive multiple of `(1, 0)` or `(-1, 0)`. -/
theorem ccw_unit (h : sideCcw B (o - w) A) (ho : o.2 = w.2) :
    (0 < o.1 - w.1 → sideCcw B ((1, 0)) A) ∧
      (o.1 - w.1 < 0 → sideCcw B ((-1, 0)) A) := by
  constructor
  · intro hpos
    rw [show o - w = (o.1 - w.1) • ((1, 0) : Point) by
        apply point_ext <;> simp [ho], Chazelle.Chain.sideCcw_smul hpos] at h
    omega
  · intro hneg
    rw [show o - w = (w.1 - o.1) • ((-1, 0) : Point) by
        apply point_ext <;> simp [ho], Chazelle.Chain.sideCcw_smul (by linarith)] at h
    omega

/-- Points level with the centre of a half-disk and inside its square are in its closure. -/
theorem mem_closure_halfDisk' (hτ : τ = 1 ∨ τ = -1) (hr : 0 < r)
    (hz : z.2 = w.2) (hz1 : |z.1 - w.1| < r) : z ∈ closure (halfDisk w r τ) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  set δ := min ε r / 2 with hδ
  have hδ0 : 0 < δ := by grind
  have habs : |τ * δ| = δ := by
    rcases_hτ
  refine ⟨(z.1, w.2 + τ * δ), ?_, ?_⟩
  · rw [mem_halfDisk_iff]
    refine ⟨⟨hz1, ?_⟩, ?_⟩
    · grind
    · rcases hτ with rfl | rfl <;> norm_num <;> omega
  · rw [Prod.dist_eq, dist_self, Real.dist_eq, hz, sub_add_cancel_left, abs_neg, habs,
      max_eq_right hδ0.le]
    grind

section
variable (hM : WalkAx M)
include hM

/-- The point before a position is not its point. -/
theorem sidePrev_ne (hp : p < M.W.n) (ht0 : 0 ≤ t) :
    M.W.sidePrev p t ≠ M.W.sidePt p t := by
  have hnd := hM.nd p hp
  unfold Polygon.sidePrev
  split_ifs with ht
  · subst ht
    rw [Chazelle.Chain.sidePt_zero]
    have hq := hM.nd ((p + M.W.n - 1) % M.W.n) (auto Nat.mod_lt)
    rw [Sweep.prev_succ_mod hp] at hq
    omega
  grind [Polygon.sidePt]

/-- **The ends of a new chord lie on closed arcs of its region.**  An admissible chord `e ∉ S`
whose domain part lies in the region `R` of `S`, attached at `(p, t)`, has the key `p + t` on the
closed key interval of an arc of `R`. -/
theorem attach_closedArc {S : Set (Set Point)} (hS : S ⊆ M.Adm)
    (hfin : S.Finite) (hne : S.Nonempty) (hR : R ∈ M.regions S)
 (he : e ∈ M.Adm) (heS : e ∉ S) (heR : e ∩ M.D ⊆ R)
    (hA : M.W.SideAttach e p t) :
    ∃ a b, M.IsArc S R a b ∧ ClosedArc a b (p + t) := by
  obtain ⟨hp, ht0, ht1, -, rA, hrA, hleftA⟩ := id hA
  have hsys := hM.sys S hS hfin
  obtain ⟨oe, hoe, hoe2, hes, hoeD, hoeo⟩ := attach_ray hM he hA
  obtain ⟨r₁, hr₁, hfree⟩ := Sweep.sector_free hM hS hfin hp ht0 ht1
  have hav := sidePrev_ne hM hp ht0
  have hbv := Chazelle.Chain.sideNext_ne_pt (hM.nd p hp) ht1
  -- a point of `e` near the attachment, in `R`
  obtain ⟨se, ⟨hse1, hsed⟩, hse0⟩ := ((lerp_near (M.W.sidePt p t) oe (lt_min hr₁ hrA)).and
    self_mem_nhdsWithin).exists
  set ze := lerp (M.W.sidePt p t) oe se with hze
  have hzeD : ze ∈ M.D := by grind
  have hzee : ze ∈ e := by
    grind [segment]
  have hzel :=
    hleftA ze hzee (Chazelle.Jordan.lerp_ne_left (Ne.symm hoe) hse0)
      (by grind)
  replace hsed : dist ze (M.W.sidePt p t) < r₁ := by grind
  by_cases hB : ∃ c ∈ S, M.W.SideAttach c p t
  · -- **a chord `c` of `S` is attached at the same position**
    obtain ⟨c, hc, hAc⟩ := hB
    obtain ⟨oc, hoc, hoc2, hcs, hocD, hoco⟩ := attach_ray hM (hS hc) hAc
    set_w
    have hdx : ∀ o : Point, o ≠ w → o.2 = w.2 → o.1 - w.1 ≠ 0 := by
      grind
    -- `e` and `c` leave in opposite directions
    have hopp : (oe.1 - w.1) * (oc.1 - w.1) < 0 := by
      rcases lt_trichotomy ((oe.1 - w.1) * (oc.1 - w.1)) 0 with h | h | h
      · omega
      · grind
      · have := ray_eq hoe2 hoc2 h hoeD hocD hoeo hoco
        grind
    -- so `c` is the only chord of `S` attached there
    have hsole : ∀ c' ∈ S, M.W.SideAttach c' p t → c' = c := by
      intro c' hc' hA'
      obtain ⟨o', ho', ho'2, hc's, ho'D, ho'o⟩ := attach_ray hM (hS hc') hA'
      rcases lt_trichotomy ((oe.1 - w.1) * (o'.1 - w.1)) 0 with h | h | h
      · rw [hc's, hcs, auto ray_eq hoc2 ho'2 (by
            have h3 := mul_pos_of_neg_of_neg hopp h
            rw [show (oe.1 - w.1) * (oc.1 - w.1) * ((oe.1 - w.1) * (o'.1 - w.1)) =
              (oe.1 - w.1) ^ 2 * ((oc.1 - w.1) * (o'.1 - w.1)) by ring] at h3
            exact pos_of_mul_pos_right h3 (sq_nonneg _))]
      · grind
      · exact auto absurd (by rw [hes, hc's, ray_eq hoe2 ho'2 h hoeD ho'D hoeo ho'o] : e = c')
    -- the sector contains both horizontal directions, hence a half-plane
    have hse := ccw_unit (attach_ccw hA hoe hes) hoe2
    have hsc := ccw_unit (auto attach_ccw) hoc2
    obtain ⟨τ, hτ, hhalf⟩ : ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧ ∀ X : Point, 0 < τ * X.2 →
        sideCcw (M.W.sideNext p - w) X (M.W.sidePrev p t - w) := by
      rcases ccw_half (sub_ne_zero_of_ne hbv) (sub_ne_zero_of_ne hav) (by
          rcases mul_neg_iff.1 hopp with ⟨h1⟩ | ⟨h1⟩
          all_goals grind) (by
          rcases mul_neg_iff.1 hopp with ⟨h1⟩ | ⟨h1⟩
          all_goals grind) with h | h
      · exact ⟨1, Or.inl rfl, by grind⟩
      · exact ⟨-1, Or.inr rfl, by grind⟩
    -- the half-disk is free
    have hx1 : ∀ s : ℝ, ∀ o : Point, o.2 = w.2 → dist (lerp w o s) w < r₁ →
        |(lerp w o s).1 - w.1| < r₁ := by
      intro s o _ hd
      refine lt_of_le_of_lt ?_ hd
      exact le_max_left _ _
    have hy2 : ∀ s : ℝ, ∀ o : Point, o.2 = w.2 → (lerp w o s).2 = w.2 := by
      grind
    -- the half-disk is in `R`
    obtain ⟨sc, ⟨hsc1⟩, hsc0⟩ := ((lerp_near w oc hr₁).and
      self_mem_nhdsWithin).exists
    obtain ⟨U, V, l, r, hU, hV, hUV, harcU, harcV, htouch⟩ := auto hM.attach_face
    obtain ⟨tU, tV⟩ := htouch hsole
    obtain ⟨U₀, V₀, -, -, -, -, hiff⟩ := chordSides_of_system hsys hc
    have h1 := (hiff R hR).1 (by
        refine ⟨lerp w oc sc, ⟨?_, by grind⟩, closure_mono (by
            refine Chazelle.Chain.subset_regionsIn_of_inter hR (isPreconnected_halfDisk _ _ _) (by
                intro x hx
                obtain ⟨hxD, hxc⟩ := hfree x hx.1 (by exact hhalf _ (by simpa using hx.2))
                refine ⟨hxD, ?_⟩
                rintro ⟨c', hc', hxc'⟩
                rw [hsole c' hc' (hxc c' hc' hxc'), hcs] at hxc'
                obtain ⟨s, -, -, rfl⟩ := Geometry.mem_segment_iff_lerp.1 hxc'
                have := hx.2
                grind) ?_
            obtain ⟨y, hyR, hyH⟩ := mem_closure_iff_nhds.1 (mem_closure_halfDisk' hτ hr₁ (hy2 se oe hoe2) (by grind)) R (auto (hsys.regionsIn_open subset_rfl hR).mem_nhds)
            exact ⟨y, hyH, hyR⟩)
          (mem_closure_halfDisk' hτ hr₁ (hy2 sc oc hoc2) (by grind))⟩
        grind [segment])
    have h2 := (hiff U hU).1 tU
    have h3 := (hiff V hV).1 tV
    have hRUV : R = U ∨ R = V := by
      grind
    rcases hRUV with rfl | rfl
    all_goals grind [ClosedArc]
  · -- **no chord of `S` is attached there: the key is inside an arc of `R`**
    push Not at hB
    obtain ⟨-, hpre, hoff⟩ := Chazelle.Chain.sideSector (S := (freeIn M.D S)ᶜ) hav hbv hr₁ (by
      intro x hx hxS hxl
      apply hxS
      obtain ⟨hxD, hxc⟩ := hfree x hx hxl
      exact ⟨hxD, by grind⟩)
    set_L
    have hLR :=
      Chazelle.Chain.subset_regionsIn_of_inter hR hpre (by
        intro x hx
        obtain ⟨hxD, hxc⟩ := hfree x hx.1 hx.2
        exact ⟨hxD, fun ⟨c, hc, hxc'⟩ => (by grind)⟩) ⟨ze, ⟨hsed, hzel⟩, by grind⟩
    -- the arc around the key
    obtain ⟨X, hX, l, r, harc, hin⟩ := hM.arc_around hS hfin hne (show ¬ M.IsCut S (p + t) by
        rintro ⟨c, hc, p', t', hA', hk⟩
        obtain ⟨rfl, rfl⟩ := sideKey_inj ht0 ht1 hA'.2.1 hA'.2.2.1 hk
        grind)
    have_hscale
    obtain ⟨s, hs1, hs2⟩ := (hoff.and (show ∀ᶠ s in 𝓝[>] 0, s < 1 ∧ M.Faces p (t + s * (1 - t)) X by
        filter_upwards [Ioo_mem_nhdsGT one_pos, hscale.eventually (cyc_open hin)] with s hs hk
        have hs0 : 0 < s := hs.1
        refine ⟨hs.2, harc.2.2.2.2.2.2 p _ hp (by nlinarith) (by nlinarith [mul_pos (sub_pos.2 hs.2) (sub_pos.2 ht1)]) ?_⟩
        grind)).exists
    obtain ⟨δ, hδ1⟩ := (hs1.and (hscale.eventually hs2.2)).exists
    have e : offset (M.W.sidePt p t) (M.W.sideNext p) s (1 * δ) =
        offset (M.wa p) (M.wb p) (t + s * (1 - t)) (δ * (1 - t)) := by
      rw [one_mul]; exact Chazelle.Chain.offset_lerp_left _ _ _ _ _
    rw [show X = R by
        rcases Chazelle.Chain.regionsIn_eq_or_disjoint hX hR with h | h
        all_goals grind] at harc
    grind [ClosedArc]
