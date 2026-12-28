module

public import Chazelle.Auto
public import Chazelle.Core.DownPhaseBoxChord

/-!
# WP-M (B3′, part 6): attachment of twin chords

The side-aware attachment (`Chazelle.Chain.SideAttach`) of a horizontal chord transfers from the
walk of a chain `C` to the walk of a twin chain `C'` under the box stretch `φ`:

* the sector test `sideCcw` is invariant under positive scalings of its three vectors
  (`sideCcw_smul`);
* `φ` maps every walk edge of `C` to a positive multiple of itself (`edge_scale`: walk edges are
  horizontal, vertical, or between fixed chain vertices), so the corner vectors of a walk position
  scale positively (`sector_scale`);
* `φ` moves the points of a horizontal line monotonically (`scale_pt`).
-/

namespace Chazelle.Core.BoxT

@[expose] public section

open Set Chazelle.Chain

/-! ## Scaling the sector test -/

variable {p n q : ℕ} {l k m t t' y : ℝ}

theorem pos_mul_iff {p c : ℝ} (hp : 0 < p) :
    (0 < p * c ↔ 0 < c) ∧ (p * c < 0 ↔ c < 0) ∧ (p * c = 0 ↔ c = 0) := by
  refine ⟨⟨fun h => ?_, mul_pos hp⟩,
    ⟨fun h => ?_, mul_neg_of_pos_of_neg hp⟩, ⟨fun h => ?_, fun h => by rw [h, mul_zero]⟩⟩
  · by_contra h'; nlinarith
  · by_contra h'; nlinarith
  · rcases mul_eq_zero.1 h with h | h
    · linarith
    · exact h

section
variable (a b : ℝ) (u v : Point)

theorem sideCross_smul :
    sideCross (a • u) (b • v) = (a * b) * sideCross u v := by
  unfold sideCross; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

theorem sideDot_smul :
    sideDot (a • u) (b • v) = (a * b) * sideDot u v := by
  unfold sideDot; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

end

/-- **The sector test is invariant under positive scalings.** -/
theorem sideCcw_smul (hl : 0 < l) (hk : 0 < k) (hm : 0 < m) (B X A : Point) :
    sideCcw (l • B) (k • X) (m • A) ↔ sideCcw B X A := by
  unfold sideCcw
  rw [sideCross_smul, sideCross_smul, sideCross_smul, sideDot_smul, sideDot_smul]
  obtain ⟨a1⟩ := pos_mul_iff (c := sideCross B A) (mul_pos hl hm)
  obtain ⟨b1, -, b3⟩ := pos_mul_iff (c := sideCross B X) (mul_pos hl hk)
  obtain ⟨c1, -⟩ := pos_mul_iff (c := sideCross X A) (mul_pos hk hm)
  obtain ⟨d1, d2, -⟩ := pos_mul_iff (c := sideDot B A) (mul_pos hl hm)
  obtain ⟨-, e2, -⟩ := pos_mul_iff (c := sideDot B X) (mul_pos hl hk)
  grind

section
variable (W : Polygon)

/-- The left sector test at a walk position, in terms of the corner vectors. -/
theorem sideLeft_eq (p : ℕ) (t : ℝ) (x : Point) :
    sideLeft W p t x ↔ sideCcw (W.sideNext p - W.sidePt p t) (x - W.sidePt p t)
      (W.sidePrev p t - W.sidePt p t) := Iff.rfl

theorem next_sub_pt (p : ℕ) (t : ℝ) :
    W.sideNext p - W.sidePt p t = (1 - t) • (W.vtx ((p + 1) % W.n) - W.vtx p) := by
  unfold Polygon.sideNext Polygon.sidePt
  apply Prod.ext <;> simp [Geometry.lerp] <;> ring

theorem prev_sub_pt (p : ℕ) (ht : t ≠ 0) :
    W.sidePrev p t - W.sidePt p t = (-t) • (W.vtx ((p + 1) % W.n) - W.vtx p) := by
  unfold Polygon.sidePrev Polygon.sidePt
  rw [ite_eq_right ht]
  apply Prod.ext <;> simp [Geometry.lerp]

theorem prev_sub_pt_zero (p : ℕ) :
    W.sidePrev p 0 - W.sidePt p 0 =
      (-1 : ℝ) • (W.vtx p - W.vtx ((p + W.n - 1) % W.n)) := by
  unfold Polygon.sidePrev Polygon.sidePt
  apply Prod.ext <;> simp [Geometry.lerp]

end

theorem prev_succ (hp : p < n) : ((p + n - 1) % n + 1) % n = p := by
  rcases Nat.eq_zero_or_pos p with h0 | h0
  · subst h0
    rw [show (0 + n - 1) % n = n - 1 by rw [Nat.zero_add]; exact auto Nat.mod_eq_of_lt, Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.mod_self]
  · rw [show (p + n - 1) % n = p - 1 by
        rwd [show p + n - 1 = (p - 1) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt], Nat.sub_add_cancel h0, Nat.mod_eq_of_lt hp]

/-! ## Twin chains -/

variable {C C' : Chain}

/-- The stretch has positive slopes. -/
theorem sig_slope (a b : ℝ) :
    ∃ l, 0 < l ∧ stretch (bnd C C') (kk C C') b - stretch (bnd C C') (kk C C') a = l * (b - a) := by
  rcases lt_trichotomy a b with hab | rfl | hab
  · have h1 : stretch (bnd C C') (kk C C') a < stretch (bnd C C') (kk C C') b := sig_lt_iff.2 hab
    refine ⟨(stretch (bnd C C') (kk C C') b - stretch (bnd C C') (kk C C') a) / (b - a),
      div_pos (by linarith) (by linarith), ?_⟩
    grind
  · exact ⟨1, one_pos, by ring⟩
  · have h1 : stretch (bnd C C') (kk C C') b < stretch (bnd C C') (kk C C') a := sig_lt_iff.2 hab
    refine ⟨(stretch (bnd C C') (kk C C') b - stretch (bnd C C') (kk C C') a) / (b - a),
      div_pos_of_neg_of_neg (by linarith) (by linarith), ?_⟩
    grind

namespace Twin

variable (h : Twin C C')
include h

/-- **The stretch scales horizontal, vertical and chain segments positively.** -/
theorem scale_pt {u v : Point} (hk : u.2 = v.2 ∨ u.1 = v.1 ∨ (u ∈ C.set ∧ v ∈ C.set)) :
    ∃ l : ℝ, 0 < l ∧ phi C C' v - phi C C' u = l • (v - u) := by
  rcases hk with hk | hk | ⟨hu, hv⟩
  · obtain ⟨l, hl, e⟩ := sig_slope (C := C) (C' := C') u.1 v.1
    refine ⟨l, hl, Prod.ext ?_ ?_⟩
    · simpa [phi, stretchPt] using e
    · simp [phi, stretchPt, hk]
  · obtain ⟨l, hl, e⟩ := sig_slope (C := C) (C' := C') u.2 v.2
    refine ⟨l, hl, Prod.ext ?_ ?_⟩
    · simp [phi, stretchPt, hk]
    · simpa [phi, stretchPt] using e
  · exact ⟨1, one_pos, by rw [h.phi_fix hu, h.phi_fix hv, one_smul]⟩

/-- **Walk edges scale positively.** -/
theorem edge_scale (hq : q < (C.sideWalk C.sideBeta).n) :
    ∃ l : ℝ, 0 < l ∧ (C'.sideWalk C'.sideBeta).vtx ((q + 1) % (C.sideWalk C.sideBeta).n) -
        (C'.sideWalk C'.sideBeta).vtx q =
      l • ((C.sideWalk C.sideBeta).vtx ((q + 1) % (C.sideWalk C.sideBeta).n) -
        (C.sideWalk C.sideBeta).vtx q) := by
  rw [h.phi_walk_vtx, h.phi_walk_vtx]
  exact h.scale_pt (edge_kind C hq)

/-- **The corner vectors of corresponding walk positions scale positively.** -/
theorem sector_scale (hp : p < (C.sideWalk C.sideBeta).n)
    (ht : 0 ≤ t ∧ t < 1) (ht' : 0 ≤ t' ∧ t' < 1) (h0 : t = 0 ↔ t' = 0) :
    ∃ α : ℝ, 0 < α ∧ ∃ β : ℝ, 0 < β ∧
      (C'.sideWalk C'.sideBeta).sideNext p - (C'.sideWalk C'.sideBeta).sidePt p t' =
          α • ((C.sideWalk C.sideBeta).sideNext p - (C.sideWalk C.sideBeta).sidePt p t) ∧
        (C'.sideWalk C'.sideBeta).sidePrev p t' - (C'.sideWalk C'.sideBeta).sidePt p t' =
          β • ((C.sideWalk C.sideBeta).sidePrev p t - (C.sideWalk C.sideBeta).sidePt p t) := by
  set W := C.sideWalk C.sideBeta
  set W' := C'.sideWalk C'.sideBeta
  obtain ⟨l, hl, e⟩ := h.edge_scale hp
  have hα : 0 < (1 - t') * l / (1 - t) := div_pos (mul_pos (by linarith) hl) (by linarith)
  have eN : W'.sideNext p - W'.sidePt p t' =
      ((1 - t') * l / (1 - t)) • (W.sideNext p - W.sidePt p t) := by
    rw [next_sub_pt, next_sub_pt, h.walk_n, e, smul_smul, smul_smul]
    grind
  refine ⟨_, hα, ?_⟩
  by_cases ht0 : t = 0
  · have ht0' := h0.1 ht0
    subst ht0 ht0'
    set q := (p + W.n - 1) % W.n
    have hq : q < W.n := auto Nat.mod_lt
    obtain ⟨l', hl', e'⟩ := h.edge_scale hq
    rw [prev_succ hp] at e'
    refine ⟨l', hl', eN, ?_⟩
    rw [prev_sub_pt_zero, prev_sub_pt_zero, h.walk_n, e', smul_smul, smul_smul, mul_comm]
  · refine ⟨t' * l / t, auto div_pos (auto mul_pos), eN, ?_⟩
    rw [auto prev_sub_pt, auto prev_sub_pt, h.walk_n, e, smul_smul, smul_smul]
    grind

/-- **Attachment transfers.**  A set on a horizontal line attached to the walk of `C` at `(p, t)`
has its stretch attached to the walk of `C'` at the corresponding position `(p, t')`. -/
theorem attach_transfer {d : Set Point} (hdy : ∀ z ∈ d, z.2 = y)
    (hpt : (C'.sideWalk C'.sideBeta).sidePt p t' = phi C C' ((C.sideWalk C.sideBeta).sidePt p t))
    (ht' : 0 ≤ t' ∧ t' < 1) (h0 : t = 0 ↔ t' = 0)
    (hA : (C.sideWalk C.sideBeta).SideAttach d p t) :
    (C'.sideWalk C'.sideBeta).SideAttach (phi C C' '' d) p t' := by
  obtain ⟨hp, ht0, ht1, hmem, r, hr, hnear⟩ := hA
  refine ⟨h.walk_n ▸ hp, ht'.1, ht'.2, by grind, ?_⟩
  obtain ⟨α⟩ := auto h.sector_scale hp _ ht' h0
  set ψ := (stretchHomeo (bnd_nonneg (C := C) (C' := C')) (kk_pos (C := C) (C' := C'))).symm
  have hψ : ∀ z, ψ (phi C C' z) = z := fun z =>
    (stretchHomeo (bnd_nonneg) (kk_pos)).symm_apply_apply z
  obtain ⟨r', hr', hball⟩ := Metric.continuous_iff.1 ψ.continuous
    ((C'.sideWalk C'.sideBeta).sidePt p t') r hr
  refine ⟨r', hr', ?_⟩
  rintro x' ⟨z, hz, rfl⟩ hne hdist
  set s := (C.sideWalk C.sideBeta).sidePt p t
  obtain ⟨κ⟩ := h.scale_pt (Or.inl (show s.2 = z.2 by grind))
  grind [sideLeft_eq, sideCcw_smul]
