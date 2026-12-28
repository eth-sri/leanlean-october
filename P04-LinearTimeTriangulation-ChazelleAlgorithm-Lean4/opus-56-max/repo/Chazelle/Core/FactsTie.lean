module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.Facts2

/-!
# WP-C (BuildNF): two chords attached at one walk position (the tie fact)

`BuildNF` sorts the `2K` attachment positions of the chords along the walk and runs a stack over
them (parenthesis structure).  Two chords of one family can be attached at the **same** walk
position (review finding B2): a walk vertex `v` whose left sector contains both horizontal
directions, with one chord leaving `v` eastward and one westward.  Their keys tie, and
`AttachFaceSpec`/`UpSideSpec` do not apply.  This file settles the tie.

## Results (for every walk-axiom model, hence every good model)

* `WalkAx.no_cross`: two distinct chords of an admissible family never cross on the walk (the
  attachment keys of one chord lie in one closed arc of the other), which makes the sorted
  attachment sequence a parenthesis word.
* `WalkAx.tie_pair`, `WalkAx.tie_shape`, `WalkAx.attach_east_unique`, `WalkAx.attach_west_unique`:
  if two distinct chords of `F` are attached at the same position `(p, t)`, they leave its point
  `v` in opposite horizontal directions, `t = 0` (a walk vertex), the walk edge `p` leaving it is
  not horizontal, and every chord of `F` attached there is one of the two (two chords attached at
  one position with the same direction are equal).  Hence at most two chords are attached at one
  position.
* `WalkAx.tie_down` / `WalkAx.tie_up`: the **nesting order and the facing regions** at a tie.
  Let `ce` (east) and `cw` (west) be attached at the walk vertex `v = W p`, with other ends at the
  keys `ke`, `kw`, and `k = p`.
  - If the walk edge `p` goes **down** from `v`: going along the walk from `k`, the key `ke` comes
    before `kw` (`sideInArc k kw ke`); the walk faces the region **below `ce`** just after `v` and
    the region **below `cw`** just before `v`, and one region lies **above both** chords.
  - If it goes **up**: `kw` comes before `ke` (`sideInArc k ke kw`); just after `v` the walk
    faces the region **above `cw`**, just before `v` the region **above `ce`**, and one region lies
    **below both**.
* `TieSpec` and `tieFact : TieSpec`, `NoCrossSpec` and `noCross : NoCrossSpec`: the good-model
  forms of the above.

**Use in `BuildNF`** (secondary sort key).  At a tie at key `k`, the event of the chord whose other
end comes *later* along the walk after `k` must come first in the sorted sequence (it is the outer
parenthesis).  So at a walk vertex whose leaving edge goes down (direction code `2`), the event of
the west chord (the chord whose *right* endpoint is `v`, i.e. its `rpos` event) comes first; when
the edge goes up (code `1`), the event of the east chord (its `lpos` event) comes first.  One
height test of the leaving edge (`WalkKey.dirCode`) decides it.  In the region assignment, the
zero-length gap between the two events is the region above both chords (down) or below both (up);
for each of the two chords the `up`/`dn` assignment is the one of `UpSideSpec` (the region faced
just before a left endpoint and just after a right endpoint is `up`).
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (sideInArc sideLeft sideLeftOf sideCcw sideCross sideDot SideClean ChordSystem freeIn regionsIn TouchesIn sideKey_inj)
open Chazelle.Jordan (offset nrm)
open Chazelle.Geometry (lerp point_ext lerp_mem_segment)

namespace Tie

/-! ## Directions in the left sector of a walk vertex -/

variable {B A : Point} {s s' a b c y : ℝ}

theorem sideCcw_neg (B X A : Point) : sideCcw (-B) (-X) (-A) ↔ sideCcw B X A := by
  have h1 : ∀ u v : Point, sideCross (-u) (-v) = sideCross u v := by
    intro u v; simp only [sideCross, Prod.fst_neg, Prod.snd_neg]; ring
  have h2 : ∀ u v : Point, sideDot (-u) (-v) = sideDot u v := by
    intro u v; simp only [sideDot, Prod.fst_neg, Prod.snd_neg]; ring
  grind [sideCcw]

section
variable (hs : 0 < s)
include hs

/-- Both horizontal directions in the left sector of a corner: the leaving direction `B` is not
horizontal, and the corner is not a straight angle. -/
theorem ccw_ew (hs' : 0 < s')
    (hE : sideCcw B (s, 0) A) (hW : sideCcw B (-s', 0) A) :
    B.2 ≠ 0 ∧ ¬ (sideCross B A = 0 ∧ sideDot B A < 0) := by
  unfold sideCcw at hE hW
  simp only [sideCross, sideDot] at hE hW ⊢
  constructor
  · intro hB
    rw [hB] at hE hW
    rcases hE with ⟨-, h, -⟩ | ⟨h1, h | h⟩ | ⟨-, -, h⟩ | ⟨h1, -, h | h⟩ <;>
      rcases hW with ⟨-, h', -⟩ | ⟨h1', h' | h'⟩ | ⟨-, -, h'⟩ | ⟨h1', -, h' | h'⟩ <;>
      first
        | (simp at h; done)
        | (simp at h'; done)
        | nlinarith
  · rintro ⟨h1, h2⟩
    rcases hE with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, h⟩ | ⟨-, h, -⟩ <;>
      rcases hW with ⟨h', -⟩ | ⟨h', -⟩ | ⟨-, -, h'⟩ | ⟨-, h', -⟩ <;> nlinarith

/-- **Leaving edge going down** (`B.2 < 0`) with the west direction in the sector: the arriving
direction `A` also points down, and the sector contains every direction `X` that is strictly left
of `B`, or points up, or is strictly right of `A`. -/
theorem ccw_down (hB : B.2 < 0) (hW : sideCcw B (-s, 0) A) :
    A.2 < 0 ∧ ∀ X, (0 < sideCross B X ∨ 0 < X.2 ∨ 0 < sideCross X A) → sideCcw B X A := by
  unfold sideCcw at hW
  simp only [sideCross, sideDot] at hW
  rcases hW with ⟨-, h, -⟩ | ⟨h1, h | h⟩ | ⟨-, -, h⟩ | ⟨h1, h2, -⟩
  · nlinarith
  · nlinarith
  · -- reflex corner, `A` points down
    have hA : A.2 < 0 := by nlinarith
    refine ⟨hA, fun X hX => Or.inr (Or.inl ⟨by grind [sideCross], ?_⟩)⟩
    simp only [sideCross]
    rcases hX with hX | hX | hX
    · grind [sideCross]
    · by_contra hno
      push Not at hno
      nlinarith [mul_pos hX (neg_pos.2 hA), mul_pos hX (neg_pos.2 hB),
        mul_nonneg (neg_nonneg.2 hA.le) (sub_nonneg.2 hno.1),
        mul_nonneg (neg_nonneg.2 hB.le) (sub_nonneg.2 hno.2)]
    grind [sideCross]
  · nlinarith
  · -- full turn: `A` has the direction of `B`
    refine ⟨by
        by_contra hA
        push Not at hA
        have e : B.2 * (B.1 * A.1 + B.2 * A.2) = (B.1 ^ 2 + B.2 ^ 2) * A.2 := by
          grind
        nlinarith [mul_nonneg (add_nonneg (sq_nonneg B.1) (sq_nonneg B.2)) hA], fun X hX => Or.inr (Or.inr (Or.inr ⟨by grind [sideCross],
      by grind [sideDot], ?_⟩))⟩
    simp only [sideCross, sideDot]
    rcases hX with hX | hX | hX
    · left; simp only [sideCross] at hX; linarith
    · by_cases hc : B.1 * X.2 - B.2 * X.1 = 0
      · right
        have e : B.2 * (B.1 * X.1 + B.2 * X.2) = (B.1 ^ 2 + B.2 ^ 2) * X.2 := by
          grind
        have h3 : 0 < (B.1 ^ 2 + B.2 ^ 2) * X.2 :=
          mul_pos (by nlinarith [sq_nonneg B.1, sq_pos_of_neg hB]) hX
        by_contra h4
        push Not at h4
        nlinarith [mul_nonpos_of_nonpos_of_nonneg hB.le h4]
      grind
    · left
      intro hc
      simp only [sideCross] at hX
      have e : B.2 * (X.1 * A.2 - X.2 * A.1) = 0 := by
        grind
      have := mul_neg_of_neg_of_pos hB hX
      linarith

/-- **Leaving edge going up** (`0 < B.2`) with the east direction in the sector (mirror of
`ccw_down` by the half-turn). -/
theorem ccw_up (hB : 0 < B.2) (hE : sideCcw B (s, 0) A) :
    0 < A.2 ∧ ∀ X, (0 < sideCross B X ∨ X.2 < 0 ∨ 0 < sideCross X A) → sideCcw B X A := by
  obtain ⟨hA, hX⟩ := ccw_down hs (by simp only [Prod.snd_neg]; linarith) (show sideCcw (-B) (-s, 0) (-A) by
      have : ((-s, 0) : Point) = -((s, 0) : Point) := by ext <;> simp
      grind [sideCcw_neg])
  refine ⟨by simp only [Prod.snd_neg] at hA; linarith, fun X h => ?_⟩
  rw [← sideCcw_neg]
  apply hX
  rw [show sideCross (-B) (-X) = sideCross B X by simp only [sideCross]; simp, show sideCross (-X) (-A) = sideCross X A by simp only [sideCross]; simp, Prod.snd_neg]
  grind

end

/-! ## A cyclic fact -/

/-- If `y ≠ a` is neither strictly between `a` and `b` nor strictly between `c` and `a` (all
cyclically, three distinct keys), then `b` is strictly between `a` and `c`. -/
theorem cyc_cover (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hya : y ≠ a)
    (h1 : ¬ sideInArc a b y) (h2 : ¬ sideInArc c a y) : sideInArc a c b := by
  grind [sideInArc]

end Tie

/-! ## The conclusions at a tie -/

/-- **The tie at a vertex whose leaving edge goes down.**  For the east chord `ce` and the west
chord `cw` attached at the walk vertex `v = W p` (position `(p, 0)`): the walk faces the region
below `ce` just after `v` (on edge `p`) and the region below `cw` just before `v` (on the arriving
edge `(p + n - 1) mod n`, near its end), one region lies above both chords, and going along the
walk from the key `p` the other end of `ce` comes before the other end of `cw`. -/
def Model.TieDown (M : Model) (F : Set (Set Point)) (ce cw : Set Point) (p : ℕ) : Prop :=
  ∃ U V R, U ∈ M.regions F ∧ V ∈ M.regions F ∧ R ∈ M.regions F ∧
    M.BelowOf ce U ∧ M.BelowOf cw V ∧ M.AboveOf ce R ∧ M.AboveOf cw R ∧
    (∃ δ > 0, ∀ t', 0 < t' → t' < δ → M.Faces p t' U) ∧
    (∃ δ > 0, ∀ t', 1 - δ < t' → t' < 1 → M.Faces ((p + M.W.n - 1) % M.W.n) t' V) ∧
    ∀ pe pw te tw, M.W.SideAttach ce pe te → M.W.sidePt pe te ≠ M.W.vtx p →
      M.W.SideAttach cw pw tw → M.W.sidePt pw tw ≠ M.W.vtx p →
        sideInArc p (pw + tw) (pe + te)

/-- **The tie at a vertex whose leaving edge goes up** (the mirror of `Model.TieDown`): the walk
faces the region above `cw` just after `v` and the region above `ce` just before `v`, one region
lies below both chords, and going along the walk from the key `p` the other end of `cw` comes
before the other end of `ce`. -/
def Model.TieUp (M : Model) (F : Set (Set Point)) (ce cw : Set Point) (p : ℕ) : Prop :=
  ∃ U V R, U ∈ M.regions F ∧ V ∈ M.regions F ∧ R ∈ M.regions F ∧
    M.AboveOf cw U ∧ M.AboveOf ce V ∧ M.BelowOf ce R ∧ M.BelowOf cw R ∧
    (∃ δ > 0, ∀ t', 0 < t' → t' < δ → M.Faces p t' U) ∧
    (∃ δ > 0, ∀ t', 1 - δ < t' → t' < 1 → M.Faces ((p + M.W.n - 1) % M.W.n) t' V) ∧
    ∀ pe pw te tw, M.W.SideAttach ce pe te → M.W.sidePt pe te ≠ M.W.vtx p →
      M.W.SideAttach cw pw tw → M.W.sidePt pw tw ≠ M.W.vtx p →
        sideInArc p (pe + te) (pw + tw)

/-! ## Chords at a walk position -/

namespace WalkAx

variable {M : Model}

/-- **The other end of an attached admissible chord**: the chord is the segment from the point
`v` of the attachment to a point `e ≠ v` at the same height, off the domain, whose open part is in
the domain; every attachment of the chord at a point other than `v` is at `e`. -/
theorem attach_other_end (hM : WalkAx M) {c : Set Point} (hc : c ∈ M.Adm) {p : ℕ} {t : ℝ}
    (hA : M.W.SideAttach c p t) :
    ∃ e, e ≠ M.W.sidePt p t ∧ e.2 = (M.W.sidePt p t).2 ∧
      c = Chazelle.segment (M.W.sidePt p t) e ∧
      (∀ s ∈ Ioo 0 1, lerp (M.W.sidePt p t) e s ∈ M.D) ∧ e ∉ M.D ∧
      ∀ p' t', M.W.SideAttach c p' t' → M.W.sidePt p' t' ≠ M.W.sidePt p t →
        M.W.sidePt p' t' = e := by
  obtain ⟨a, b, hab, hcab, hy, hopen, ha, hb⟩ := hM.ends c hc
  have hnotD : ∀ q, WalkEnd M.W c q → q ∉ M.D := by
    rintro q ⟨⟨p', t', h', rfl⟩, -⟩
    exact hM.trace p' h'.1 t' h'.2.1 h'.2.2.1.le
  have hA' := hA
  rw [hcab] at hA'
  have hother : ∀ e, (M.W.sidePt p t = a ∧ e = b ∨ M.W.sidePt p t = b ∧ e = a) →
      ∀ p' t', M.W.SideAttach c p' t' → M.W.sidePt p' t' ≠ M.W.sidePt p t →
        M.W.sidePt p' t' = e := by
    intro e he p' t' hA2 hne
    have hA2' := hA2
    rw [hcab] at hA2'
    rcases he with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;>
      rcases hM.attach_endpoint hopen hA2' with h2 | h2
    all_goals grind
  rcases hM.attach_endpoint hopen hA' with h | h
  · refine ⟨b, by grind, by grind, by grind,
      by grind, hnotD b hb, hother b (by grind)⟩
  · refine ⟨a, by grind, by grind, by rw [h, Geometry.segment_comm]; omega, by rw [h]; exact open_rev hopen, hnotD a ha, hother a (by grind)⟩

/-- Distance from the start of a segment to a point of it. -/
theorem dist_lerp_left (v e : Point) {s : ℝ} (hs : 0 ≤ s) : dist (lerp v e s) v = s * dist v e := by
  rw [dist_comm, dist_eq_norm, dist_eq_norm, show v - lerp v e s = s • (v - e) by
      apply point_ext <;> simp [lerp] <;> ring, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs]

/-- Points of an attached chord close to its attachment are in the left sector there. -/
theorem exists_left_on_chord {c : Set Point} {p : ℕ} {t : ℝ} (hA : M.W.SideAttach c p t)
    {e : Point} (hce : c = Chazelle.segment (M.W.sidePt p t) e) (he : e ≠ M.W.sidePt p t)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ s, 0 < s ∧ s < 1 ∧ dist (lerp (M.W.sidePt p t) e s) (M.W.sidePt p t) < ρ ∧
      sideLeft M.W p t (lerp (M.W.sidePt p t) e s) := by
  obtain ⟨-, -, -, -, r₀, hr₀, hatt⟩ := hA
  set v := M.W.sidePt p t
  set r := min r₀ ρ with hr
  have hn : 0 < dist v e + 1 := by positivity
  set s := min (r / (dist v e + 1)) (1 / 2) with hs
  have hs0 : 0 < s := auto lt_min (div_pos (lt_min hr₀ hρ) hn)
  have hs1 : s < 1 := auto lt_of_le_of_lt (min_le_right _ _)
  have hd : dist (lerp v e s) v < r := by
    rw [dist_lerp_left v e hs0.le]
    calc s * dist v e < s * (dist v e + 1) := by nlinarith
      _ ≤ r / (dist v e + 1) * (dist v e + 1) := mul_le_mul_of_nonneg_right (min_le_left _ _) hn.le
      _ = r := div_mul_cancel₀ _ hn.ne'
  refine ⟨s, hs0, hs1, by grind,
    auto hatt _ (by grind [segment])
    (Chazelle.Jordan.lerp_ne_left (Ne.symm he) hs0)⟩

/-- **Every chord attached at a position leaves it horizontally, east or west.** -/
theorem attach_dir (hM : WalkAx M) {c : Set Point} (hc : c ∈ M.Adm) {p : ℕ} {t : ℝ}
    (hA : M.W.SideAttach c p t) :
    (∀ z ∈ c, (M.W.sidePt p t).1 ≤ z.1) ∨ (∀ z ∈ c, z.1 ≤ (M.W.sidePt p t).1) := by
  obtain ⟨e, -, -, hce, -⟩ := hM.attach_other_end hc hA
  rcases le_total (M.W.sidePt p t).1 e.1 with h | h
  · left
    rw [hce]
    rintro z ⟨s, hs0, hs1, rfl⟩
    nlinarith
  · right
    rw [hce]
    rintro z ⟨s, hs0, hs1, rfl⟩
    nlinarith

set_option hygiene false

local macro "refine_rfl_4" : tactic => `(tactic| (
    refine ⟨rfl, ?_⟩
    have hv0 := Chazelle.Chain.sidePt_zero M.W p
    obtain ⟨r, hr, hfree⟩ := hM.local_free hF hfin hAe.1
    obtain ⟨we, uw, ze, zw, hwey, huwy, hlte, hltw, hceq, hcwq, hopene, hopenw, hothe, hothw,
      hzec, hzeD, hzey, hzex, hzed, hzwc, hzwD, hzwy, hzwx, hzwd⟩ :=
      auto hM.tie_ends (hF hce) (hF hcw)
    set v := M.W.vtx p with hv
    have hwa : M.wa p = v := rfl
    set B := M.wb p - v with hB))

local macro "have_hcrossB" : tactic => `(tactic| (
    have hcrossB : ∀ x : Point, sideCross B (x - v) = det v (M.wb p) x :=
      (Chazelle.Chain.sideCross_out v (M.wb p))
    have hcrossA : ∀ x : Point, sideCross (x - v) A = det a v x :=
      (Chazelle.Chain.sideCross_in a v)))

local macro "obtain_e" : tactic => `(tactic| (
    obtain ⟨e, hev, hey, hce, hopen, heD, -⟩ := hM.attach_other_end (hF hc) hA
    obtain ⟨e', hev', hey', hce', hopen', heD', -⟩ := hM.attach_other_end (hF hc') hA'
    set v := M.W.sidePt p t))

local macro "set_q" : tactic => `(tactic| (
    set q := (p + M.W.n - 1) % M.W.n
    have hwbq : M.wb q = v := by
      show M.W.vtx ((q + 1) % M.W.n) = M.W.vtx p
      rw [prev_succ hAe.1]
    have hwaq : M.wa q = a := rfl))

local macro "have_hK0" : tactic => `(tactic| (
    have hK0 : 0 < K := by positivity
    refine ⟨r / (2 * K), by positivity, fun t' ht0 ht1 => ?_⟩))

local macro "simp_mem_ofPred_eq" : tactic => `(tactic| (
    simp only [mem_ofPred_eq, one_mul]
    rw [← hcrossB]
    simp only [sideCross, Prod.fst_sub, Prod.snd_sub, hzey, sub_self, mul_zero, zero_sub]))

local macro "simp_mem_ofPred_eq_2" : tactic => `(tactic| (
    simp only [mem_ofPred_eq, one_mul]
    rw [← hcrossA]
    simp only [sideCross, Prod.fst_sub, Prod.snd_sub, hzwy, sub_self, zero_mul, sub_zero]))

/-- **Two chords of `F` attached at one position in the same direction are equal** (east). -/
theorem attach_east_unique (hM : WalkAx M) {F : Set (Set Point)} (hF : F ⊆ M.Adm)
    {c c' : Set Point} (hc : c ∈ F) (hc' : c' ∈ F) {p : ℕ} {t : ℝ} (hA : M.W.SideAttach c p t)
    (hA' : M.W.SideAttach c' p t) (hE : ∀ z ∈ c, (M.W.sidePt p t).1 ≤ z.1)
    (hE' : ∀ z ∈ c', (M.W.sidePt p t).1 ≤ z.1) : c = c' := by
  obtain_e
  have h1 : v.1 < e.1 := auto lt_of_le_of_ne (hE e (by rw [hce]; exact Geometry.right_mem_segment _ _))
  have h1' : v.1 < e'.1 := auto lt_of_le_of_ne
    (hE' e' (by rw [hce']; exact Geometry.right_mem_segment _ _))
  rcases lt_trichotomy e.1 e'.1 with h | h | h
  · exfalso
    apply heD
    rw [show e = lerp v e' ((e.1 - v.1) / (e'.1 - v.1)) by
        grind]
    exact hopen' _ ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩
  · grind
  · exfalso
    apply heD'
    rw [show e' = lerp v e ((e'.1 - v.1) / (e.1 - v.1)) by
        grind]
    exact hopen _ ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩

/-- **Two chords of `F` attached at one position in the same direction are equal** (west). -/
theorem attach_west_unique (hM : WalkAx M) {F : Set (Set Point)} (hF : F ⊆ M.Adm)
    {c c' : Set Point} (hc : c ∈ F) (hc' : c' ∈ F) {p : ℕ} {t : ℝ} (hA : M.W.SideAttach c p t)
    (hA' : M.W.SideAttach c' p t) (hW : ∀ z ∈ c, z.1 ≤ (M.W.sidePt p t).1)
    (hW' : ∀ z ∈ c', z.1 ≤ (M.W.sidePt p t).1) : c = c' := by
  obtain_e
  have h1 : e.1 < v.1 := auto lt_of_le_of_ne (hW e (by rw [hce]; exact Geometry.right_mem_segment _ _))
  have h1' : e'.1 < v.1 := auto lt_of_le_of_ne
    (hW' e' (by rw [hce']; exact Geometry.right_mem_segment _ _))
  rcases lt_trichotomy e.1 e'.1 with h | h | h
  · exfalso
    apply heD'
    rw [show e' = lerp v e ((v.1 - e'.1) / (v.1 - e.1)) by
        grind]
    exact hopen _ ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩
  · grind
  · exfalso
    apply heD
    rw [show e = lerp v e' ((v.1 - e.1) / (v.1 - e'.1)) by
        grind]
    exact hopen' _ ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩

/-! ## Non-crossing -/

/-- **Two distinct chords of an admissible family do not cross on the walk**: if an attachment
key of `d` is strictly inside the arc from `A` to `B` of `c`, no attachment key of `d` is strictly
inside the arc from `B` to `A`. -/
theorem no_cross (hM : WalkAx M) {F : Set (Set Point)} (hF : F ⊆ M.Adm) (hfin : F.Finite)
    {c d : Set Point} (hc : c ∈ F) (hd : d ∈ F) (hcd : c ≠ d) {pa pb pc pd : ℕ}
    {ta tb tc td : ℝ} (hA : M.W.SideAttach c pa ta) (hB : M.W.SideAttach c pb tb)
    (hAB : M.W.sidePt pa ta ≠ M.W.sidePt pb tb) (hC : M.W.SideAttach d pc tc)
    (hD : M.W.SideAttach d pd td) :
    ¬ (sideInArc (pa + ta) (pb + tb) (pc + tc) ∧ sideInArc (pb + tb) (pa + ta) (pd + td)) := by
  rintro ⟨h1, h2⟩
  have hsys := hM.sys F hF hfin
  obtain ⟨K₁, K₂, hne, ⟨k₁, rfl⟩, ⟨k₂, rfl⟩, hK₁, hK₂⟩ := hM.split (hF hc) hA hB hAB
  -- a point of `d ∩ D` in a component, near an attachment of `d`
  have hpt : ∀ {q : ℕ} {τ : ℝ} {k : Point}, M.W.SideAttach d q τ →
      Chazelle.Chain.SideSectorIn M.W (connectedComponentIn (M.D \ c) k) q τ →
      ∃ x ∈ d ∩ M.D, x ∈ connectedComponentIn (M.D \ c) k := by
    intro q τ k hQ hsec
    obtain ⟨r, hr, hsecr⟩ := hsec
    obtain ⟨e, hev, -, hde, hopen, -⟩ := hM.attach_other_end (hF hd) hQ
    obtain ⟨s, hs0, hs1, hdist, hleft⟩ := auto exists_left_on_chord
    refine ⟨_, ⟨by grind [segment], by grind⟩,
      hsecr _ (by rw [mem_ball]; omega) hleft⟩
  obtain ⟨x₁, hx₁d, hx₁K⟩ := hpt hC (hK₁ pc hC.1 tc hC.2.1 hC.2.2.1 h1)
  obtain ⟨x₂, hx₂d, hx₂K⟩ := hpt hD (hK₂ pd hD.1 td hD.2.1 hD.2.2.1 h2)
  have hsub : d ∩ M.D ⊆ M.D \ c := fun x hx =>
    ⟨hx.2, fun hxc => auto hsys.inter_subset_compl hd hc (Ne.symm hcd) _ hx.2⟩
  apply hne
  rw [connectedComponentIn_eq hx₁K, connectedComponentIn_eq hx₂K,
    connectedComponentIn_eq (((hsys.chord_inter_nonempty_isPreconnected hd).2.subset_connectedComponentIn
      hx₁d hsub) hx₂d)]

/-! ## The setup of a tie -/

/-- **At a tie the position is a walk vertex, and both horizontal directions lie in its left
sector.**  For chords `ce` (east) and `cw` (west) of the admissible set attached at the same
position `(p, t)`: `t = 0`, and with `B` the direction of the leaving walk edge and `A` that of the
arriving one, both `(s₁, 0)` and `(-s₂, 0)` (for some `s₁, s₂ > 0`) are strictly inside the
counterclockwise sector from `B` to `A`. -/
theorem tie_setup (hM : WalkAx M) {ce cw : Set Point} (hce : ce ∈ M.Adm) (hcw : cw ∈ M.Adm)
    {p : ℕ} {t : ℝ} (hAe : M.W.SideAttach ce p t) (hAw : M.W.SideAttach cw p t)
    (hE : ∀ z ∈ ce, (M.W.sidePt p t).1 ≤ z.1) (hW : ∀ z ∈ cw, z.1 ≤ (M.W.sidePt p t).1) :
    t = 0 ∧ ∃ s₁ s₂, 0 < s₁ ∧ 0 < s₂ ∧
      sideCcw (M.wb p - M.wa p) (s₁, 0) (M.W.vtx ((p + M.W.n - 1) % M.W.n) - M.wa p) ∧
      sideCcw (M.wb p - M.wa p) (-s₂, 0) (M.W.vtx ((p + M.W.n - 1) % M.W.n) - M.wa p) := by
  obtain ⟨we, hwev, hwey, hceq, -⟩ := hM.attach_other_end hce hAe
  obtain ⟨uw, huwv, huwy, hcwq, -⟩ := hM.attach_other_end hcw hAw
  set v := M.W.sidePt p t with hv
  have hlte : v.1 < we.1 := lt_of_le_of_ne
    (hE we (by rw [hceq]; exact Geometry.right_mem_segment _ _))
    fun h => hwev (point_ext h.symm hwey)
  have hltw : uw.1 < v.1 := lt_of_le_of_ne
    (hW uw (by rw [hcwq]; exact Geometry.right_mem_segment _ _))
    fun h => huwv (point_ext h huwy)
  obtain ⟨s, hs0, hs1, -, hL⟩ := exists_left_on_chord hAe hceq hwev one_pos
  obtain ⟨s', hs0', hs1', -, hL'⟩ := exists_left_on_chord hAw hcwq huwv one_pos
  have hsnd : ∀ e σ, e.2 = v.2 → (lerp v e σ).2 = v.2 := by
    intro e σ he; simp only [Geometry.lerp_snd, he]; ring
  have ht0 : t = 0 := by
    by_contra ht
    rw [Chazelle.Chain.sideLeft_edge (hM.nd p hAe.1) ⟨lt_of_le_of_ne hAe.2.1 (Ne.symm ht), hAe.2.2.1⟩] at hL hL'
    set a := M.W.vtx p
    set b := M.W.vtx ((p + 1) % M.W.n)
    have key : ∀ e σ, e.2 = v.2 →
        det a b (lerp v e σ) = -(σ * (e.1 - v.1)) * (b.2 - a.2) := by
      intro e σ he
      unfold det
      rw [hsnd e σ he]
      simp only [Geometry.lerp_fst, show v = lerp a b t from rfl, Geometry.lerp_snd]
      ring
    rw [key we s hwey] at hL
    rw [key uw s' huwy] at hL'
    have h1 : 0 < s * (we.1 - v.1) := mul_pos hs0 (by linarith)
    have h2 : 0 < s' * (v.1 - uw.1) := mul_pos hs0' (by linarith)
    nlinarith
  subst ht0
  have hv0 : v = M.W.vtx p := Chazelle.Chain.sidePt_zero M.W p
  refine ⟨rfl, s * (we.1 - v.1), s' * (v.1 - uw.1), mul_pos hs0 (by linarith),
    mul_pos hs0' (by linarith), ?_, ?_⟩
  · rw [Chazelle.Chain.sideLeft_zero] at hL
    unfold sideLeftOf at hL
    rw [show lerp v we s - M.W.vtx p = (s * (we.1 - v.1), 0) by
        rw [← hv0]
        apply point_ext
        · simp [Geometry.lerp_fst]
        · simp only [Prod.snd_sub, hsnd we s hwey, sub_self]] at hL
    exact hL
  · rw [Chazelle.Chain.sideLeft_zero] at hL'
    unfold sideLeftOf at hL'
    rw [show lerp v uw s' - M.W.vtx p = (-(s' * (v.1 - uw.1)), 0) by
        rw [← hv0]
        apply point_ext
        · simp [Geometry.lerp_fst]; ring
        · simp only [Prod.snd_sub, hsnd uw s' huwy, sub_self]] at hL'
    exact hL'

/-! ## Local regions at a walk vertex -/

/-- **Near a walk vertex, the left sector off the vertex height is free**: there is `r > 0` such
that every point of the ball of radius `r` around the vertex `W p` that lies in the left sector
of the position `(p, 0)` and not at the height of the vertex is in the free set of `F`. -/
theorem local_free (hM : WalkAx M) {F : Set (Set Point)} (hF : F ⊆ M.Adm) (hfin : F.Finite)
    {p : ℕ} (hp : p < M.W.n) :
    ∃ r > 0, ∀ x ∈ ball (M.W.vtx p) r, sideLeft M.W p 0 x → x.2 ≠ (M.W.vtx p).2 →
      x ∈ freeIn M.D F := by
  have hsys := hM.sys F hF hfin
  obtain ⟨r₁, hr₁, hcl⟩ := hM.clean p hp 0 le_rfl zero_lt_one
  rw [Chazelle.Chain.sidePt_zero] at hcl
  set G := {c ∈ F | M.W.vtx p ∉ c} with hG
  obtain ⟨r₂, hr₂, hb₂⟩ := Metric.isOpen_iff.1 (hsys.isClosed_sUnion (by grind)).isOpen_compl _ (show M.W.vtx p ∉ ⋃₀ G by grind)
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun x hx hL hy => ⟨?_, ?_⟩⟩
  · by_contra hxD
    exact hcl x (ball_subset_ball (min_le_left _ _) hx) hxD hL
  · rintro ⟨c, hc, hxc⟩
    by_cases hvc : M.W.vtx p ∈ c
    · exact hy (auto hsys.snd_eq)
    · exact auto hb₂ (ball_subset_ball (min_le_right _ _) hx)

/-- A nonempty preconnected subset of the free set lies in one region. -/
theorem exists_region_of_free {F : Set (Set Point)} {S : Set Point} (hS : IsPreconnected S)
    (hne : S.Nonempty) (hSF : S ⊆ freeIn M.D F) : ∃ U ∈ M.regions F, S ⊆ U := by
  obtain ⟨x, hx⟩ := hne
  exact ⟨_, ⟨x, hSF hx, rfl⟩, hS.subset_connectedComponentIn hx hSF⟩

/-- A region containing the points just below one point of a chord is the region below it. -/
theorem below_of_meets (hM : WalkAx M) {F : Set (Set Point)} (hF : F ⊆ M.Adm) (hfin : F.Finite)
    {c : Set Point} (hc : c ∈ F) {U : Set Point} (hU : U ∈ M.regions F) {z : Point} (hz : z ∈ c)
    (hzD : z ∈ M.D) (h : ∀ᶠ δ in 𝓝[>] 0, ((z.1, z.2 - δ)) ∈ U) : M.BelowOf c U := by
  obtain ⟨Up, Dn, -, hDn, -, hside, -⟩ := chordSides_of_system (hM.sys F hF hfin) hc
  obtain ⟨δ, h1, -, h2⟩ := (h.and (hside z hz hzD)).exists
  rw [show U = Dn by
      rcases Chazelle.Chain.regionsIn_eq_or_disjoint hU hDn with h' | h'
      all_goals grind]
  exact fun z hz hzD => auto (hside z hz hzD).mono

/-- A region containing the points just above one point of a chord is the region above it. -/
theorem above_of_meets (hM : WalkAx M) {F : Set (Set Point)} (hF : F ⊆ M.Adm) (hfin : F.Finite)
    {c : Set Point} (hc : c ∈ F) {U : Set Point} (hU : U ∈ M.regions F) {z : Point} (hz : z ∈ c)
    (hzD : z ∈ M.D) (h : ∀ᶠ δ in 𝓝[>] 0, ((z.1, z.2 + δ)) ∈ U) : M.AboveOf c U := by
  obtain ⟨Up, Dn, hUp, -, -, hside, -⟩ := chordSides_of_system (hM.sys F hF hfin) hc
  obtain ⟨δ, h1, h2, -⟩ := (h.and (hside z hz hzD)).exists
  rw [show U = Up by
      rcases Chazelle.Chain.regionsIn_eq_or_disjoint hU hUp with h' | h'
      all_goals grind]
  exact fun z hz hzD => auto (hside z hz hzD).mono

/-- Vertical displacements of a point of an open set stay in it for small displacements. -/
theorem eventually_vert {O : Set Point} (hO : IsOpen O) {z : Point} (hz : z ∈ O) (σ : ℝ) :
    ∀ᶠ δ in 𝓝[>] 0, ((z.1, z.2 + σ * δ)) ∈ O := by
  have := (show Continuous fun δ : ℝ => ((z.1, z.2 + σ * δ) : Point) by fun_prop).tendsto 0
  rw [show ((z.1, z.2 + σ * 0) : Point) = z by simp] at this
  exact (this.eventually (hO.mem_nhds hz)).filter_mono nhdsWithin_le_nhds

/-- **A local region piece at a walk vertex.**  Let `O` be an open convex set inside the free
radius `r` of the vertex `v = W p` (`local_free`), such that the points of `O` strictly on the
`σ`-side of the height of `v` (`σ = ±1`) are in the left sector of `(p, 0)`.  Then those points
lie in one region `U`, which contains the vertical displacements `(z.1, z.2 + σ δ)` (small
`δ > 0`) of every point `z ∈ O` at the height of `v`. -/
theorem region_of_piece {F : Set (Set Point)} {p : ℕ} {r : ℝ}
    (hfree : ∀ x ∈ ball (M.W.vtx p) r, sideLeft M.W p 0 x → x.2 ≠ (M.W.vtx p).2 →
      x ∈ freeIn M.D F)
    {O : Set Point} (hOo : IsOpen O) (hOc : Convex ℝ O) (hOb : O ⊆ ball (M.W.vtx p) r)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hsec : ∀ x ∈ O, 0 < σ * (x.2 - (M.W.vtx p).2) → sideLeft M.W p 0 x)
    {z : Point} (hz : z ∈ O) (hzv : z.2 = (M.W.vtx p).2) :
    ∃ U ∈ M.regions F, (∀ x ∈ O, 0 < σ * (x.2 - (M.W.vtx p).2) → x ∈ U) ∧
      ∀ z' ∈ O, z'.2 = (M.W.vtx p).2 → ∀ᶠ δ in 𝓝[>] 0, ((z'.1, z'.2 + σ * δ)) ∈ U := by
  set v := M.W.vtx p
  set S := O ∩ {x : Point | 0 < σ * det v (v.1 + 1, v.2) x} with hS
  have hdet : ∀ x : Point, det v (v.1 + 1, v.2) x = x.2 - v.2 := by
    grind
  have hSc : Convex ℝ S := hOc.inter (Chazelle.Jordan.convex_det_pos _ _ σ)
  have hev : ∀ z' ∈ O, z'.2 = v.2 → ∀ᶠ δ in 𝓝[>] 0, ((z'.1, z'.2 + σ * δ) : Point) ∈ S := by
    intro z' hz' hz'v
    filter_upwards [eventually_vert hOo hz' σ, self_mem_nhdsWithin] with δ h1 h2
    refine ⟨h1, ?_⟩
    simp only [mem_ofPred_eq, hdet, hz'v]
    have : σ * (v.2 + σ * δ - v.2) = δ := by grind
    grind
  obtain ⟨δ₀, hδ₀⟩ := (hev z hz hzv).exists
  obtain ⟨U, hU, hSU⟩ := exists_region_of_free hSc.isPreconnected ⟨_, hδ₀⟩ (show S ⊆ freeIn M.D F by
      grind)
  refine ⟨U, hU, fun x hx h => hSU ⟨hx, ?_⟩, fun z' hz' hz'v => auto (hev z' hz' hz'v).mono⟩
  simp only [mem_ofPred_eq, hdet]; exact h

/-- **The walk just after a vertex** faces the region containing the points of the ball around
the vertex that are left of the leaving edge and strictly on its side (`σ = ±1`) of the vertex
height. -/
theorem faces_after_of {p : ℕ} {U : Set Point} {r σ : ℝ} (hr : 0 < r) (hσ : σ = 1 ∨ σ = -1)
    (hB : 0 < σ * ((M.wb p).2 - (M.wa p).2))
    (hU : ∀ x ∈ ball (M.wa p) r, 0 < sideCross (M.wb p - M.wa p) (x - M.wa p) →
      0 < σ * (x.2 - (M.wa p).2) → x ∈ U) :
    ∃ δ₁ > 0, ∀ t', 0 < t' → t' < δ₁ → M.Faces p t' U := by
  set v := M.wa p
  set B := M.wb p - v with hBdef
  have hB1 : B.1 = (M.wb p).1 - v.1 := rfl
  have hB2 : B.2 = (M.wb p).2 - v.2 := rfl
  rw [← hB2] at hB
  have hσB : -|B.1| ≤ σ * B.1 := by
    rcases_hσ
  have hB2ne : B.2 ≠ 0 := by grind
  set K := |B.1| + |B.2| + 1 with hK
  have_hK0
  have hpos : 0 < min t' (t' * (σ * B.2) / K) := lt_min ht0 (by positivity)
  filter_upwards [Ioo_mem_nhdsGT hpos] with δ hδ
  have hδ0 := hδ.1
  have hδ1 : δ < t' := by grind
  have hδ2 : δ * K < t' * (σ * B.2) := by
    have := hδ.2.trans_le (min_le_right _ _)
    rwa [lt_div_iff₀ hK0] at this
  set x := offset (M.wa p) (M.wb p) t' δ
  have hx1 : x.1 - v.1 = t' * B.1 - δ * B.2 := by
    simp only [x, offset, nrm, Geometry.add_fst, Geometry.smul_fst, Geometry.lerp_fst, hB1, hB2]
    ring
  have hx2 : x.2 - v.2 = t' * B.2 + δ * B.1 := by
    simp only [x, offset, nrm, Geometry.add_snd, Geometry.smul_snd, Geometry.lerp_snd, hB1, hB2]
    ring
  have hK2 : (t' + δ) * K < r := by
    have h1 := ht1
    rw [lt_div_iff₀ (by positivity)] at h1
    nlinarith
  have a1 := le_abs_self B.1
  have a2 := neg_abs_le B.1
  have a3 := le_abs_self B.2
  have a4 := neg_abs_le B.2
  have p1 := mul_le_mul_of_nonneg_left a1 ht0.le
  have p2 := mul_le_mul_of_nonneg_left a2 ht0.le
  have p3 := mul_le_mul_of_nonneg_left a3 ht0.le
  have p4 := mul_le_mul_of_nonneg_left a4 ht0.le
  have q1 := mul_le_mul_of_nonneg_left a1 hδ0.le
  have q2 := mul_le_mul_of_nonneg_left a2 hδ0.le
  have q3 := mul_le_mul_of_nonneg_left a3 hδ0.le
  have q4 := mul_le_mul_of_nonneg_left a4 hδ0.le
  apply hU
  · rw [mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff, abs_lt, abs_lt, hx1, hx2]
    grind
  · rw [show sideCross B (x - v) = δ * (B.1 ^ 2 + B.2 ^ 2) by
        simp only [sideCross, Prod.fst_sub, Prod.snd_sub, hx1, hx2]; ring]
    exact mul_pos hδ0 (by positivity)
  · rw [hx2]
    have h3 : -(δ * |B.1|) ≤ δ * (σ * B.1) := by nlinarith
    nlinarith

/-- **The walk just before a vertex** (on the arriving edge `q`, near its end) faces the region
containing the points of the ball around the vertex that are right of the arriving direction and
strictly on its side (`σ = ±1`) of the vertex height. -/
theorem faces_before_of {q : ℕ} {V : Set Point} {r σ : ℝ} (hr : 0 < r) (hσ : σ = 1 ∨ σ = -1)
    (hA : 0 < σ * ((M.wa q).2 - (M.wb q).2))
    (hV : ∀ x ∈ ball (M.wb q) r, 0 < sideCross (x - M.wb q) (M.wa q - M.wb q) →
      0 < σ * (x.2 - (M.wb q).2) → x ∈ V) :
    ∃ δ₁ > 0, ∀ t', 1 - δ₁ < t' → t' < 1 → M.Faces q t' V := by
  set v := M.wb q
  set A := M.wa q - v with hAdef
  have hA1 : A.1 = (M.wa q).1 - v.1 := rfl
  have hA2 : A.2 = (M.wa q).2 - v.2 := rfl
  rw [← hA2] at hA
  have hA2ne : A.2 ≠ 0 := by grind
  set K := |A.1| + |A.2| + 1 with hK
  have_hK0
  set u := 1 - t' with hu
  have hu0 : 0 < u := by grind
  have hu1 : u < r / (2 * K) := by grind
  have hpos : 0 < min u (u * (σ * A.2) / K) := lt_min hu0 (by positivity)
  filter_upwards [Ioo_mem_nhdsGT hpos] with δ hδ
  have hδ0 := hδ.1
  have hδ1 : δ < u := by grind
  have hδ2 : δ * K < u * (σ * A.2) := by
    have := hδ.2.trans_le (min_le_right _ _)
    rwa [lt_div_iff₀ hK0] at this
  set x := offset (M.wa q) (M.wb q) t' δ
  have hx1 : x.1 - v.1 = u * A.1 + δ * A.2 := by
    simp only [x, offset, nrm, Geometry.add_fst, Geometry.smul_fst, Geometry.lerp_fst, hA1, hA2, hu]
    ring
  have hx2 : x.2 - v.2 = u * A.2 - δ * A.1 := by
    simp only [x, offset, nrm, Geometry.add_snd, Geometry.smul_snd, Geometry.lerp_snd, hA1, hA2, hu]
    ring
  have hK2 : (u + δ) * K < r := by
    rw [lt_div_iff₀ (by positivity)] at hu1
    nlinarith
  have a1 := le_abs_self A.1
  have a2 := neg_abs_le A.1
  have a3 := le_abs_self A.2
  have a4 := neg_abs_le A.2
  have p1 := mul_le_mul_of_nonneg_left a1 hu0.le
  have p2 := mul_le_mul_of_nonneg_left a2 hu0.le
  have p3 := mul_le_mul_of_nonneg_left a3 hu0.le
  have p4 := mul_le_mul_of_nonneg_left a4 hu0.le
  have q1 := mul_le_mul_of_nonneg_left a1 hδ0.le
  have q2 := mul_le_mul_of_nonneg_left a2 hδ0.le
  have q3 := mul_le_mul_of_nonneg_left a3 hδ0.le
  have q4 := mul_le_mul_of_nonneg_left a4 hδ0.le
  apply hV
  · rw [mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff, abs_lt, abs_lt, hx1, hx2]
    grind
  · rw [show sideCross (x - v) A = δ * (A.1 ^ 2 + A.2 ^ 2) by
        simp only [sideCross, Prod.fst_sub, Prod.snd_sub, hx1, hx2]; ring]
    exact mul_pos hδ0 (by positivity)
  · rw [hx2]
    have h3 : δ * (σ * A.1) ≤ δ * |A.1| := mul_le_mul_of_nonneg_left (by
        rcases hσ with rfl | rfl
        all_goals grind) hδ0.le
    grind

/-- The arriving edge of a walk vertex ends at it. -/
theorem prev_succ {p n : ℕ} (hp : p < n) : ((p + n - 1) % n + 1) % n = p := by
  rcases p with _ | k
  · rwd [Nat.zero_add, Nat.mod_eq_of_lt (show n - 1 < n by omega), Nat.sub_add_cancel, Nat.mod_self]
  · rw [show (k + 1 + n - 1) % n = k by
        rw [show k + 1 + n - 1 = k + n by omega, Nat.add_mod_right]; exact auto Nat.mod_eq_of_lt]; exact Nat.mod_eq_of_lt hp

/-- Common data of a tie at a vertex: the other ends of the two chords and points of the chords
near the vertex, in the domain, within a given distance. -/
theorem tie_ends (hM : WalkAx M) {ce cw : Set Point} (hce : ce ∈ M.Adm) (hcw : cw ∈ M.Adm)
    {p : ℕ} (hAe : M.W.SideAttach ce p 0) (hAw : M.W.SideAttach cw p 0)
    (hE : ∀ z ∈ ce, (M.W.sidePt p 0).1 ≤ z.1) (hW : ∀ z ∈ cw, z.1 ≤ (M.W.sidePt p 0).1)
    {r : ℝ} (hr : 0 < r) :
    ∃ we uw ze zw, we.2 = (M.W.vtx p).2 ∧ uw.2 = (M.W.vtx p).2 ∧
      (M.W.vtx p).1 < we.1 ∧ uw.1 < (M.W.vtx p).1 ∧
      ce = Chazelle.segment (M.W.vtx p) we ∧ cw = Chazelle.segment (M.W.vtx p) uw ∧
      (∀ s ∈ Ioo 0 1, lerp (M.W.vtx p) we s ∈ M.D) ∧
      (∀ s ∈ Ioo 0 1, lerp (M.W.vtx p) uw s ∈ M.D) ∧
      (∀ p' t', M.W.SideAttach ce p' t' → M.W.sidePt p' t' ≠ M.W.vtx p →
        M.W.sidePt p' t' = we) ∧
      (∀ p' t', M.W.SideAttach cw p' t' → M.W.sidePt p' t' ≠ M.W.vtx p →
        M.W.sidePt p' t' = uw) ∧
      ze ∈ ce ∧ ze ∈ M.D ∧ ze.2 = (M.W.vtx p).2 ∧ (M.W.vtx p).1 < ze.1 ∧
        dist ze (M.W.vtx p) < r ∧
      zw ∈ cw ∧ zw ∈ M.D ∧ zw.2 = (M.W.vtx p).2 ∧ zw.1 < (M.W.vtx p).1 ∧
        dist zw (M.W.vtx p) < r := by
  obtain ⟨we, hwev, hwey, hceq, hopene, -, hothe⟩ := hM.attach_other_end hce hAe
  obtain ⟨uw, huwv, huwy, hcwq, hopenw, -, hothw⟩ := hM.attach_other_end hcw hAw
  obtain ⟨se, hse0, hse1, hsed, -⟩ := exists_left_on_chord hAe hceq hwev hr
  obtain ⟨sw, hsw0, hsw1, hswd, -⟩ := exists_left_on_chord hAw hcwq huwv hr
  rw [Chazelle.Chain.sidePt_zero M.W p] at hE hW hwev hwey hceq hopene hothe huwv huwy hcwq hopenw hothw hsed hswd
  set v := M.W.vtx p
  have hlte : v.1 < we.1 := auto lt_of_le_of_ne
    (hE we (by rw [hceq]; exact Geometry.right_mem_segment _ _))
  have hltw : uw.1 < v.1 := auto lt_of_le_of_ne
    (hW uw (by rw [hcwq]; exact Geometry.right_mem_segment _ _))
  refine ⟨we, uw, lerp v we se, lerp v uw sw, hwey, huwy, hlte, hltw, hceq, hcwq, hopene, hopenw,
    hothe, hothw, by grind [segment],
    by grind, by grind,
    by simp only [Geometry.lerp_fst]; nlinarith, hsed,
    by grind [segment],
    by grind, by grind,
    by simp only [Geometry.lerp_fst]; nlinarith, hswd⟩

/-- An open half-plane `{0 < det a b x}` is open. -/
theorem isOpen_det_pos (a b : Point) : IsOpen {x : Point | 0 < 1 * det a b x} :=
  isOpen_lt continuous_const (by unfold det; fun_prop)

/-- **The tie, leaving edge down.** -/
theorem tie_down (hM : WalkAx M) {F : Set (Set Point)} (hF : F ⊆ M.Adm) (hfin : F.Finite)
    {ce cw : Set Point} (hce : ce ∈ F) (hcw : cw ∈ F) {p : ℕ} {t : ℝ}
    (hAe : M.W.SideAttach ce p t) (hAw : M.W.SideAttach cw p t)
    (hE : ∀ z ∈ ce, (M.W.sidePt p t).1 ≤ z.1) (hW : ∀ z ∈ cw, z.1 ≤ (M.W.sidePt p t).1)
    (hdown : (M.wb p).2 < (M.wa p).2) :
    t = 0 ∧ M.TieDown F ce cw p := by
  obtain ⟨rfl, s₁, s₂, hs₁, hs₂, -, hsW⟩ := auto hM.tie_setup (hF hce) (hF hcw)
  refine_rfl_4
  set_a_2
  set A := a - v with hA
  have hB2 : B.2 < 0 := by simp only [hB, Prod.snd_sub]; grind
  obtain ⟨hA2, hsec⟩ := Tie.ccw_down hs₂ hB2 hsW
  have hA2' : A.2 < 0 := hA2
  have hleft : ∀ x : Point, (0 < sideCross B (x - v) ∨ 0 < (x - v).2 ∨ 0 < sideCross (x - v) A) →
      sideLeft M.W p 0 x := by
    intro x hx
    rw [Chazelle.Chain.sideLeft_zero]
    exact hsec _ hx
  have_hcrossB
  -- the region below `ce` (after `v`)
  obtain ⟨U, hU, hUin, hUev⟩ := region_of_piece hfree
    ((isOpen_ball).inter (isOpen_det_pos v (M.wb p)))
    ((convex_ball _ _).inter (Chazelle.Jordan.convex_det_pos _ _ 1)) inter_subset_left
    (Or.inr rfl) (fun x hx hy => hleft x (auto Or.inl)) ⟨by rw [mem_ball]; omega, by
      simp_mem_ofPred_eq
      nlinarith⟩ hzey
  obtain ⟨V, hV, hVin, hVev⟩ := region_of_piece hfree
    ((isOpen_ball).inter (isOpen_det_pos a v))
    ((convex_ball _ _).inter (Chazelle.Jordan.convex_det_pos _ _ 1)) inter_subset_left
    (Or.inr rfl) (fun x hx hy => hleft x (Or.inr (auto Or.inr))) ⟨by rw [mem_ball]; omega, by
      simp_mem_ofPred_eq_2
      exact mul_pos_of_neg_of_neg (by linarith) hA2'⟩ hzwy
  obtain ⟨R, hR, -, hRev⟩ := region_of_piece hfree isOpen_ball (convex_ball _ _)
    subset_rfl (Or.inl rfl) (fun x hx hy => hleft x (Or.inr (Or.inl (by
      simp only [Prod.snd_sub]; linarith)))) (by rw [mem_ball]; omega) hzey
  have hRe := hM.above_of_meets hF hfin hce hR hzec hzeD
    (auto (hRev ze (by rw [mem_ball]; omega) hzey).mono)
  have hRw := hM.above_of_meets hF hfin hcw hR hzwc hzwD
    (auto (hRev zw (by rw [mem_ball]; omega) hzwy).mono)
  refine ⟨U, V, R, hU, hV, hR, hM.below_of_meets hF hfin hce hU hzec hzeD
      ((hUev ze ⟨by rw [mem_ball]; omega, by
        simp_mem_ofPred_eq
        nlinarith⟩ hzey).mono (by grind)), hM.below_of_meets hF hfin hcw hV hzwc hzwD
      ((hVev zw ⟨by rw [mem_ball]; omega, by
        simp_mem_ofPred_eq_2
        exact mul_pos_of_neg_of_neg (by linarith) hA2'⟩ hzwy).mono (by grind)), hRe, hRw, ?_, ?_, ?_⟩
  · -- just after `v`
    refine faces_after_of hr (Or.inr rfl) (by linarith) fun x hx h1 h2 => hUin x
      ⟨hx, ?_⟩ h2
    grind
  · -- just before `v`
    set_q
    refine faces_before_of hr (Or.inr rfl) (by rw [hwbq, hwaq]; have : A.2 = a.2 - v.2 := rfl; linarith) fun x hx h1 h2 => hVin x ⟨by grind, ?_⟩ (by grind)
    grind
  · -- the nesting order
    intro pe pw te tw hBe hBe' hBw hBw'
    obtain ⟨py, ty, hpy, hty0, hty1, hRf⟩ := auto hM.exists_faces
    refine Tie.cyc_cover (by
        have := key_ne_of_pt_ne hAe hBe (by grind); grind) (by
        have := key_ne_of_pt_ne hAw hBw (Ne.symm (by grind)); grind) (key_ne_of_pt_ne hBe hBw (by
        grind)) (show py + ty ≠ p by
        intro h
        have := (sideKey_inj hty0.le hty1 le_rfl zero_lt_one (by rw [add_zero]; omega)).2
        linarith) (fun hin => ?_) fun hin => ?_
    · refine hM.not_left_of_after hF hce hAe hBe (by grind) hR hpy (by grind)
        (by grind) hRf ?_
      rw [hv0, show M.W.sidePt pe te = we by grind]
      refine (eventually_mul_pos (hRe _ (show lerp v we (1 / 2) ∈ ce by
          rw [hceq]; exact auto lerp_mem_segment) (hopene _ ⟨by norm_num, by norm_num⟩))
        (sub_pos.2 hlte)).mono fun δ h => ?_
      rw [Chazelle.Core.offset_mid_ab hwey.symm]; omega
    · refine hM.not_left_of_after hF hcw hBw hAw (by grind) hR hpy (by grind)
        (by grind) hRf ?_
      rw [hv0, show M.W.sidePt pw tw = uw by grind]
      refine (eventually_mul_pos (hRw _ (show lerp uw v (1 / 2) ∈ cw by
          rw [hcwq, Geometry.segment_comm]; exact auto lerp_mem_segment) (open_rev hopenw _ ⟨by norm_num, by norm_num⟩))
        (sub_pos.2 hltw)).mono fun δ h => ?_
      rw [Chazelle.Core.offset_mid_ab huwy]; omega

/-- **The tie, leaving edge up.** -/
theorem tie_up (hM : WalkAx M) {F : Set (Set Point)} (hF : F ⊆ M.Adm) (hfin : F.Finite)
    {ce cw : Set Point} (hce : ce ∈ F) (hcw : cw ∈ F) {p : ℕ} {t : ℝ}
    (hAe : M.W.SideAttach ce p t) (hAw : M.W.SideAttach cw p t)
    (hE : ∀ z ∈ ce, (M.W.sidePt p t).1 ≤ z.1) (hW : ∀ z ∈ cw, z.1 ≤ (M.W.sidePt p t).1)
    (hup : (M.wa p).2 < (M.wb p).2) :
    t = 0 ∧ M.TieUp F ce cw p := by
  obtain ⟨rfl, s₁, s₂, hs₁, hs₂, hsE, -⟩ := auto hM.tie_setup (hF hce) (hF hcw)
  refine_rfl_4
  set_a_2
  set A := a - v with hA
  have hB2 : 0 < B.2 := by simp only [hB, Prod.snd_sub]; grind
  obtain ⟨hA2, hsec⟩ := Tie.ccw_up hs₁ hB2 hsE
  have hA2' : 0 < A.2 := hA2
  have hleft : ∀ x : Point, (0 < sideCross B (x - v) ∨ (x - v).2 < 0 ∨ 0 < sideCross (x - v) A) →
      sideLeft M.W p 0 x := by
    intro x hx
    rw [Chazelle.Chain.sideLeft_zero]
    exact hsec _ hx
  have_hcrossB
  have hzwB : zw ∈ ball v r ∩ {x | 0 < 1 * det v (M.wb p) x} := ⟨by rw [mem_ball]; omega, by
      simp only [mem_ofPred_eq, one_mul]
      rw [← hcrossB]
      simp only [sideCross, Prod.fst_sub, Prod.snd_sub, hzwy, sub_self, mul_zero, zero_sub]
      nlinarith⟩
  have hzeA : ze ∈ ball v r ∩ {x | 0 < 1 * det a v x} := ⟨by rw [mem_ball]; omega, by
      simp only [mem_ofPred_eq, one_mul]
      rw [← hcrossA]
      simp only [sideCross, Prod.fst_sub, Prod.snd_sub, hzey, sub_self, zero_mul, sub_zero]
      exact mul_pos (by linarith) hA2'⟩
  -- the region above `cw` (after `v`)
  obtain ⟨U, hU, hUin, hUev⟩ := region_of_piece hfree
    ((isOpen_ball).inter (isOpen_det_pos v (M.wb p)))
    ((convex_ball _ _).inter (Chazelle.Jordan.convex_det_pos _ _ 1)) inter_subset_left
    (Or.inl rfl) (fun x hx hy => hleft x (auto Or.inl))
    hzwB hzwy
  obtain ⟨V, hV, hVin, hVev⟩ := region_of_piece hfree
    ((isOpen_ball).inter (isOpen_det_pos a v))
    ((convex_ball _ _).inter (Chazelle.Jordan.convex_det_pos _ _ 1)) inter_subset_left
    (Or.inl rfl) (fun x hx hy => hleft x (Or.inr (auto Or.inr)))
    hzeA hzey
  obtain ⟨R, hR, -, hRev⟩ := auto region_of_piece hfree isOpen_ball (convex_ball _ _)
    subset_rfl (Or.inr rfl) fun x hx hy => hleft x (Or.inr (Or.inl (by
      simp only [Prod.snd_sub]; linarith)))
  have hRe := hM.below_of_meets hF hfin hce hR hzec hzeD
    (auto (auto hRev ze).mono)
  have hRw := hM.below_of_meets hF hfin hcw hR hzwc hzwD
    (auto (auto hRev zw).mono)
  refine ⟨U, V, R, hU, hV, hR, by grind [above_of_meets], hM.above_of_meets hF hfin hce hV hzec hzeD
      (auto (hVev ze hzeA hzey).mono), hRe, hRw, ?_, ?_, ?_⟩
  · -- just after `v`
    refine faces_after_of hr (Or.inl rfl) (by linarith) fun x hx h1 h2 => hUin x
      ⟨hx, ?_⟩ h2
    grind
  · -- just before `v`
    set_q
    refine faces_before_of hr (Or.inl rfl) (by rw [hwbq, hwaq]; have : A.2 = a.2 - v.2 := rfl; linarith) fun x hx h1 h2 =>
      hVin x ⟨by grind, ?_⟩ (by grind)
    grind
  · -- the nesting order
    intro pe pw te tw hBe hBe' hBw hBw'
    obtain ⟨py, ty, hpy, hty0, hty1, hRf⟩ := auto hM.exists_faces
    refine Tie.cyc_cover (by
        have := key_ne_of_pt_ne hAw hBw (by grind); grind) (by
        have := key_ne_of_pt_ne hAe hBe (Ne.symm (by grind)); grind) (key_ne_of_pt_ne hBw hBe (by
        grind)) (show py + ty ≠ p by
        intro h
        have := (sideKey_inj hty0.le hty1 le_rfl zero_lt_one (by rw [add_zero]; omega)).2
        linarith) (fun hin => ?_) fun hin => ?_
    · refine hM.not_left_of_after hF hcw hAw hBw (by grind) hR hpy (by grind)
        (by grind) hRf ?_
      rw [hv0, show M.W.sidePt pw tw = uw by grind]
      refine (eventually_mul_pos (hRw _ (show lerp v uw (1 / 2) ∈ cw by
          rw [hcwq]; exact auto lerp_mem_segment) (hopenw _ ⟨by norm_num, by norm_num⟩))
        (sub_pos.2 hltw)).mono fun δ h => ?_
      rw [Chazelle.Core.offset_mid_ab huwy.symm]
      grind
    · refine hM.not_left_of_after hF hce hBe hAe (by grind) hR hpy (by grind)
        (by grind) hRf ?_
      rw [hv0, show M.W.sidePt pe te = we by grind]
      refine (eventually_mul_pos (hRe _ (show lerp we v (1 / 2) ∈ ce by
          rw [hceq, Geometry.segment_comm]; exact auto lerp_mem_segment) (open_rev hopene _ ⟨by norm_num, by norm_num⟩))
        (sub_pos.2 hlte)).mono fun δ h => ?_
      rw [Chazelle.Core.offset_mid_ab hwey]
      grind

/-- **Two distinct chords of `F` at one position go opposite ways.** -/
theorem tie_pair (hM : WalkAx M) {F : Set (Set Point)} (hF : F ⊆ M.Adm) {c c' : Set Point}
    (hc : c ∈ F) (hc' : c' ∈ F) (hne : c ≠ c') {p : ℕ} {t : ℝ} (hA : M.W.SideAttach c p t)
    (hA' : M.W.SideAttach c' p t) :
    ((∀ z ∈ c, (M.W.sidePt p t).1 ≤ z.1) ∧ (∀ z ∈ c', z.1 ≤ (M.W.sidePt p t).1)) ∨
      ((∀ z ∈ c, z.1 ≤ (M.W.sidePt p t).1) ∧ (∀ z ∈ c', (M.W.sidePt p t).1 ≤ z.1)) := by
  grind [attach_east_unique, attach_west_unique, attach_dir]

/-- **The shape of a tie**: for an east chord `ce` and a west chord `cw` of `F` attached at the
same position `(p, t)`, `t = 0`, the leaving walk edge is not horizontal, and every chord of `F`
attached at that position is `ce` or `cw` (so at most two chords are attached at one
position). -/
theorem tie_shape (hM : WalkAx M) {F : Set (Set Point)} (hF : F ⊆ M.Adm) {ce cw : Set Point}
    (hce : ce ∈ F) (hcw : cw ∈ F) {p : ℕ} {t : ℝ} (hAe : M.W.SideAttach ce p t)
    (hAw : M.W.SideAttach cw p t) (hE : ∀ z ∈ ce, (M.W.sidePt p t).1 ≤ z.1)
    (hW : ∀ z ∈ cw, z.1 ≤ (M.W.sidePt p t).1) :
    t = 0 ∧ (M.wb p).2 ≠ (M.wa p).2 ∧ ∀ c ∈ F, M.W.SideAttach c p t → c = ce ∨ c = cw := by
  obtain ⟨ht, s₁, s₂, hs₁, hs₂, hsE, hsW⟩ := auto hM.tie_setup (hF hce) (hF hcw)
  refine ⟨ht, fun h => (Tie.ccw_ew hs₁ hs₂ hsE hsW).1 (by simp only [Prod.snd_sub, h, sub_self]),
    fun c hc hA => ?_⟩
  rcases hM.attach_dir (hF hc) hA with h | h
  · grind [attach_east_unique]
  grind [attach_west_unique]
