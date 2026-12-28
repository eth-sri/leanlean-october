module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseBoxPos
public import Chazelle.Merge.Augmented

/-!
# WP-M (B3′, part 4): chords of twin chains

For twin chains `C`, `C'` and a chord record whose height and walk positions lie in the fixed
band of the box stretch:

* the walk edges are horizontal, vertical, or between two chain vertices (`edge_kind`);
* the points of band positions correspond (`pos_eq`);
* the chord of the record in the model of `C'` is the stretched chord (`toSet_eq`), and
  admissibility transfers (`augChords_transfer`).
-/

namespace Chazelle.Core.BoxT

@[expose] public section

open Set Chazelle.Chain Chazelle.Visibility

variable {j p : ℕ} {c t y a b : ℝ} {Q : Polygon}

variable {C C' : Chain}

/-! ## The walk of a chain model -/

theorem tour_mem (C : Chain) (hj6 : 6 ≤ j) (hj : j ≤ 2 * C.m + 6) :
    (C.sideWalk C.sideBeta).vtx j ∈ C.set := by
  rwd [show j = (j - 6) + 6 by omega, C.sideWalk_vtx_tour]
  exact C.vertex_mem_set (C.sideIdx_le _ _)

theorem walk_last (C : Chain) : (C.sideWalk C.sideBeta).vtx (2 * C.m + 6) = C.top := by
  have := C.sideWalk_vtx_tour C.sideBeta le_rfl
  rwa [C.sideTour_two_m] at this

/-- **The kinds of walk edges**: horizontal, vertical, or between two chain vertices. -/
theorem edge_kind (C : Chain) (hp : p < (C.sideWalk C.sideBeta).n) :
    ((C.sideWalk C.sideBeta).vtx p).2 =
        ((C.sideWalk C.sideBeta).vtx ((p + 1) % (C.sideWalk C.sideBeta).n)).2 ∨
      ((C.sideWalk C.sideBeta).vtx p).1 =
        ((C.sideWalk C.sideBeta).vtx ((p + 1) % (C.sideWalk C.sideBeta).n)).1 ∨
      ((C.sideWalk C.sideBeta).vtx p ∈ C.set ∧
        (C.sideWalk C.sideBeta).vtx ((p + 1) % (C.sideWalk C.sideBeta).n) ∈ C.set) := by
  have_hn_7
  rw [hn] at hp
  rcases Nat.lt_or_ge p 6 with h6 | h6
  · have hmod : (p + 1) % (C.sideWalk C.sideBeta).n = p + 1 := by
      exact auto Nat.mod_eq_of_lt
    rw [hmod]
    interval_cases p
    · left; rfl
    · right; left; rw [C.sideWalk_vtx_one, C.sideWalk_vtx_two]
    · left; rw [C.sideWalk_vtx_two, C.sideWalk_vtx_three]
    · right; left; rw [C.sideWalk_vtx_three, C.sideWalk_vtx_four]
    · left; rfl
    · right; left; rw [C.sideWalk_vtx_five, C.sideWalk_vtx_six]; rfl
  · rcases Nat.lt_or_ge p (2 * C.m + 6) with h' | h'
    · right; right
      have hmod : (p + 1) % (C.sideWalk C.sideBeta).n = p + 1 := by
        exact auto Nat.mod_eq_of_lt
      grind [tour_mem]
    · right; left
      have_hp_2
      rw [C.sideWalk_vtx_wrap, walk_last]; rfl

/-! ## Points of band positions -/

/-- Points of a segment between two points of the fixed band stay in it. -/
theorem abs_lerp_le {u v : Point} (hu : |u.1| ≤ c ∧ |u.2| ≤ c) (hv : |v.1| ≤ c ∧ |v.2| ≤ c)
 (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |(Geometry.lerp u v t).1| ≤ c ∧ |(Geometry.lerp u v t).2| ≤ c := by
  simp only [Geometry.lerp]
  have key : ∀ a b : ℝ, |a| ≤ c → |b| ≤ c → |a + t * (b - a)| ≤ c := by
    intro a b ha hb
    rw [abs_le] at *
    constructor <;> nlinarith [ha.1, ha.2, hb.1, hb.2]
  grind

namespace Twin

variable (h : Twin C C')
include h

/-- **Band positions correspond under the stretch.** -/
theorem pos_eq {x : WPos} (hxn : x.edge < C.model.W.n)
    (hx : BandPos C C' Q x) (hm : 0 ≤ C.model.param Q x ∧ C.model.param Q x < 1) :
    C'.model.pos Q x = phi C C' (C.model.pos Q x) := by
  unfold Model.pos
  rw [h.wa_eq, h.wb_eq]
  set u := C.model.wa x.edge with hu
  set v := C.model.wb x.edge with hv
  rcases hx with h0 | ⟨k, hk, hy⟩
  · simp [Model.param, h0, Geometry.lerp_zero]
  rw [h.param'_eq hk hy, param_eq _ Q x k hk]
  rw [param_eq _ Q x k hk] at hm
  by_cases hh : u.2 = v.2
  · grind
  simp only [← hu, ← hv, hh, ↓reduceIte] at hm ⊢
  rcases edge_kind C hxn with hk2 | hk1 | ⟨hua, hvb⟩
  · exact absurd hk2 hh
  · -- a vertical edge
    apply Prod.ext
    · simp only [Geometry.lerp, phi, stretchPt, ← show u.1 = v.1 from hk1, sub_self, mul_zero, add_zero]
    · have hne2 : stretch (bnd C C') (kk C C') v.2 - stretch (bnd C C') (kk C C') u.2 ≠ 0 :=
        (by exact sub_ne_zero.2 fun e => hh (sig_inj.1 e).symm)
      have e2 : stretch (bnd C C') (kk C C') u.2 + ratio (stretch (bnd C C') (kk C C') u.2)
          (stretch (bnd C C') (kk C C') v.2) (stretch (bnd C C') (kk C C') (Q.vtx k).2) *
          (stretch (bnd C C') (kk C C') v.2 - stretch (bnd C C') (kk C C') u.2) =
          stretch (bnd C C') (kk C C') (Q.vtx k).2 := by
        unfold ratio; grind
      simp only [Geometry.lerp, phi, stretchPt]
      grind [ratio]
  · -- an edge between two chain vertices: nothing moves
    have hu' : phi C C' u = u := h.phi_fix hua
    have hv' : phi C C' v = v := h.phi_fix hvb
    rw [hu', hv']
    rw [show stretch (bnd C C') (kk C C') u.2 = u.2 by
        simpa [phi, stretchPt] using (congrArg Prod.snd hu'), show stretch (bnd C C') (kk C C') v.2 = v.2 by
        simpa [phi, stretchPt] using (congrArg Prod.snd hv'), sig_band hy]
    have hb := abs_lerp_le (u := u) (v := v) (h.abs_le_of_mem hua) (h.abs_le_of_mem hvb) hm.1
      hm.2.le
    exact (stretchPt_of_le bnd_nonneg (by grind) (by grind)).symm

/-! ## Chords -/

omit h in
/-- The stretch of a horizontal segment at a band height. -/
theorem image_hseg (hy : |y| < bnd C C') :
    phi C C' '' hseg y a b = hseg y (stretch (bnd C C') (kk C C') a)
      (stretch (bnd C C') (kk C C') b) := by
  have hy' := sig_band hy
  ext z
  constructor
  · rintro ⟨w, ⟨hw1, hw2, hw3⟩, rfl⟩
    refine ⟨?_, sig_le_iff.2 hw2, sig_le_iff.2 hw3⟩
    simp only [phi, stretchPt]; grind
  · rintro ⟨hz1⟩
    set w : Point := (stretch (bnd C C') (kk C C')⁻¹ z.1, y)
    have hinv : stretch (bnd C C') (kk C C') (stretch (bnd C C') (kk C C')⁻¹ z.1) = z.1 := by
      have := stretch_inv (B := bnd C C') (k := (kk C C')⁻¹) bnd_nonneg
        (inv_pos.2 kk_pos) z.1
      grind
    refine ⟨w, ⟨rfl, ?_, ?_⟩, ?_⟩
    · rw [← sig_le_iff (C := C) (C' := C')]; grind
    · rw [← sig_le_iff (C := C) (C' := C')]; grind
    · apply Prod.ext
      · simp only [phi, stretchPt, w]; omega
      · simp only [phi, stretchPt, w]; grind

/-- **The chord of a band record in the model of `C'` is the stretched chord.** -/
theorem toSet_eq {r : CRec} (hy : |(Q.vtx r.h).2| < bnd C C')
    (hl : r.lp < C.model.W.n) (hr : r.rp < C.model.W.n)
    (hml : 0 ≤ C.model.param Q r.lpos ∧ C.model.param Q r.lpos < 1)
    (hmr : 0 ≤ C.model.param Q r.rpos ∧ C.model.param Q r.rpos < 1) :
    r.toSet C'.model Q = phi C C' '' r.toSet C.model Q := by
  unfold CRec.toSet
  rw [image_hseg hy, h.pos_eq hl (Or.inr ⟨r.h, rfl, hy⟩) hml, h.pos_eq hr (Or.inr ⟨r.h, rfl, hy⟩) hmr]
  rfl

/-- **Admissibility transfers**: the stretch of an augmented chord of `C` at a band height is an
augmented chord of `C'`. -/
theorem augChords_transfer (hy : |y| < bnd C C')
    (hc : hseg y a b ∈ C.augChords) :
    hseg y (stretch (bnd C C') (kk C C') a) (stretch (bnd C C') (kk C C') b) ∈
      C'.augChords := by
  obtain ⟨y', a', b', hh, hy'', he⟩ := hc
  -- the representation is unique: `hseg y a b = hseg y' a' b'` with `a' < b'`
  have hne : (hseg y' a' b').Nonempty := ⟨(a', y'), rfl, le_rfl, hh.lt.le⟩
  rw [← he] at hne
  obtain ⟨z, hz⟩ := hne
  have hyy := hz.1.symm.trans (he ▸ hz).1
  subst hyy
  have hab : a = a' ∧ b = b' := by
    exact ⟨le_antisymm (show ((a', y) : Point) ∈ hseg y a b by grind [hseg]).2.1 (show ((a, y) : Point) ∈ hseg y a' b' by
        grind [hseg]).2.1, le_antisymm (show ((b, y) : Point) ∈ hseg y a' b' by
        grind [hseg]).2.2 (show ((b', y) : Point) ∈ hseg y a b by grind [hseg]).2.2⟩
  obtain ⟨rfl, rfl⟩ := hab
  refine ⟨y, _, _, ⟨sig_lt_iff.2 hh.lt, ?_, ?_, ?_⟩, ?_, rfl⟩
  · intro hm
    exact hh.left_not ((h.phi_mem_dom_iff _).1 (by simp only [phi, stretchPt, sig_band hy]; omega))
  · intro hm
    exact hh.right_not ((h.phi_mem_dom_iff _).1 (by simp only [phi, stretchPt, sig_band hy]; omega))
  · intro x hx1 hx2
    set w := stretch (bnd C C') (kk C C')⁻¹ x
    have hinv : stretch (bnd C C') (kk C C') w = x := by
      have := stretch_inv (B := bnd C C') (k := (kk C C')⁻¹) bnd_nonneg (inv_pos.2 kk_pos) x
      grind
    simpa only [phi, stretchPt, hinv, sig_band hy] using ((h.phi_mem_dom_iff (w, y)).2 (hh.open_mem w (by rw [← sig_lt_iff, hinv]; omega)
        (by rw [← sig_lt_iff, hinv]; omega)))
  · rw [← h.top_eq]; omega
