module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepLabelGap
public import Chazelle.Core.FuseMath

/-!
# The sweep (WP-D), part 5: label consistency for a junction

The generic lemma (K) (`Sweep.Corr.label_gen`) instantiated for the right side of a junction:
the walk of `C = J.whole`, read from the copy of the shared vertex left towards `C₂`, and the
walk of `C₂`, read from the shared vertex, with the families

  `F₂⁺ = J.fusion ∅ S₂`   (in the model of `C`)   and   `S₂`   (in the model of
  `C₂`).

* `pos_eq_vertex`: a walk position of a chain model whose point is a chain vertex is a tour
  vertex visiting it.
* `topChords₂`, `F₂plus`: the families.
* `TopStrict`: the top of `C₂` is the only point of `C₂` at its height (no longer assumed since
  F2; kept only for the side-1 mirror until it is regenerated).
* `rL1`, `rL2`, `rδ`: the constants of the correspondence for the right side, in the three cases
  of `FuseMath.side_pieces` (Sh: one piece with the box; N: one piece; G: two pieces around the
  box of `C₂`); the correspondence itself is `SweepLabelJG.corr_right0`.
* `RLabel`: the labels of a region of `F₂⁺` (the regions of `S₂` faced by the counterparts of the
  non-cut positions of the right stretch facing it); lemma (K3) is `SweepLabelJG.label_right3`.
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology
open Chazelle.Chain (sideInArc sideLeft sideLeftOf sideE)
open Chazelle.Visibility (rayPt)
open WalkEmbed

namespace Sweep

/-! ## Walk positions at chain vertices -/

section Vertex

variable {p k m b i : ℕ} {t : ℝ}

variable (C : Chain)

/-- **A walk position at a chain vertex** is a tour vertex visiting it (the box, the slit and the
open tour edges contain no chain vertex). -/
theorem pos_eq_vertex (hP : C.P.Simple) (β : Bool) (hp : p < (C.sideWalk β).n)
    (ht : 0 ≤ t) (ht1 : t < 1) (hk : k ≤ C.m)
    (h : (C.sideWalk β).sidePt p t = C.vertex k) :
    t = 0 ∧ ∃ i, i ≤ 2 * C.m ∧ p = i + 6 ∧ C.sideIdx β i = k := by
  have hR := C.radius_pos
  have hb := C.abs_le_coordBound_of_mem_set (C.vertex_mem_set hk)
  have hcb := C.coordBound_lt_radius
  have hvtop := C.vertex_snd_le_top hk
  have_htopR
  · exfalso
    interval_cases p
    · grind
    · grind
    · grind
    · grind
    · grind
    · rw [h5] at h; have := congrArg Prod.snd h; nlinarith
  · exfalso
    rw [h6] at h; have := congrArg Prod.snd h; nlinarith
  · rcases ht.lt_or_eq with htp | rfl
    · exfalso
      rw [C.sidePt_tour β (by grind)] at h
      unfold Chain.sideTour at h
      rcases C.sideTour_step β i with hs | hs
      · rw [hs] at h
        exact auto C.sideOpen_ne_vertex hP _ h
      · rw [← hs, show Geometry.lerp (C.vertex (C.sideIdx β (i + 1) + 1)) (C.vertex (C.sideIdx β (i + 1)))
            t = Geometry.lerp (C.vertex (C.sideIdx β (i + 1))) (C.vertex (C.sideIdx β (i + 1) + 1))
            (1 - t) by
            grind] at h
        exact auto C.sideOpen_ne_vertex hP _ h
    · refine ⟨rfl, i, hi, rfl, ?_⟩
      rw [Chazelle.Chain.sidePt_zero, C.sideWalk_vtx_tour β hi] at h
      exact C.sideVertex_inj hP (C.sideIdx_le β i) hk h

/-- Arithmetic of the tour positions at vertex `0`: offset `0`, or `2m` when the tour starts at
the box. -/
theorem vertex0_arith (hm : 0 < m) (hb : b ≤ 2 * m) (hi : i ≤ 2 * m)
    (h : (b + i) % (2 * m) = 0) :
    (i + 6 + (2 * m + 7) - (6 + (0 + 2 * m - b) % (2 * m))) % (2 * m + 7) = 0 ∨
      ((0 + 2 * m - b) % (2 * m) = 0 ∧
        (i + 6 + (2 * m + 7) - (6 + (0 + 2 * m - b) % (2 * m))) % (2 * m + 7) = 2 * m) := by
  obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero h
  have hq2 : q ≤ 2 := by
    by_contra hc; nlinarith
  rw [show (0 + 2 * m - b) % (2 * m) = if b = 0 then 0 else 2 * m - b by
      split_ifs with hb0
      · subst hb0; simp
      · rw [auto Nat.mod_eq_of_lt]; omega]
  interval_cases q <;> split_ifs with hb0 <;> rw [(show ∀ x, x < 2 * (2 * m + 7) →
      x % (2 * m + 7) = if x < 2 * m + 7 then x else x - (2 * m + 7) by
                                                  intro x hx; split_ifs with h
                                                  · exact Nat.mod_eq_of_lt h
                                                  · rw [auto Nat.mod_eq_sub_mod, auto Nat.mod_eq_of_lt]) _ (by omega)] <;> split_ifs <;> omega

/-- **The positions at vertex `0`** of the walk of a chain model, read from the tour position `0`:
offset `0`, or offset `2m` when the tour position `0` is the box. -/
theorem off_vertex0 (hP : C.P.Simple) (hp : p < C.model.W.n) (ht : 0 ≤ t)
    (ht1 : t < 1) (h : C.model.W.sidePt p t = C.vertex 0) :
    off C.model.W.n ((6 + C.tpos 0 : ℕ)) (p + t) = 0 ∨
      (C.tpos 0 = 0 ∧ off C.model.W.n ((6 + C.tpos 0 : ℕ)) (p + t) = 2 * C.m) := by
  obtain ⟨rfl, i, hi, rfl, hidx⟩ := pos_eq_vertex C hP C.sideBeta hp ht ht1 (Nat.zero_le _) h
  have hn := cm_n C
  have hτ := tpos_lt C 0
  have hm := C.two_m_pos
  rwd [off_key', add_zero]
  have := auto vertex0_arith _ (bS_le C) hi (by
      rw [Chain.sideIdx_eq] at hidx
      have := Nat.mod_lt (C.sideS C.sideBeta + i) hm
      grind [bS])
  unfold dOf
  rw [hn]
  unfold Chain.tpos
  rcases this with h | ⟨h1, h2⟩
  · left; rw [h]; simp
  · right; exact ⟨h1, by rw [h2]; grind⟩

end Vertex

/-! ## The families -/

section Families

variable (J : Merge.Junction)

/-- **The top chords of `C` at the top of `C₂`** (the vertex chords of `C` at its vertex
`m₁ + topIdx C₂`). -/
def topChords₂ : Set (Set Point) :=
  {d | ∃ σ, (σ = 1 ∨ σ = -1) ∧ J.whole.DirFree (J.m₁ + J.right.topIdx) σ ∧
    d = J.whole.chordSet (J.m₁ + J.right.topIdx) σ}

/-- **The family `F₂⁺`** of the sweep, in the model of `C`: the fusion of `∅` and `S₂` (the chords
of `C` seen from the endpoints of the chords of `S₂`, and the shared chords) and the top chords
at the top of `C₂`. -/
def _root_.Chazelle.Merge.Junction.F₂plus (S₂ : Set (Set Point)) : Set (Set Point) := J.fusion ∅ S₂ ∪ topChords₂ J

theorem topChords₂_subset_chords : topChords₂ J ⊆ J.whole.chords := by
  grind [Merge.Junction.right, Chain.chords, Merge.Junction.whole, Chain.topIdx, topChords₂]

theorem F₂plus_subset {S₂ : Set (Set Point)} (hS₂ : S₂ ⊆ J.right.augChords) :
    J.F₂plus S₂ ⊆ J.whole.augChords := by
  rintro e (he | he)
  · exact J.fusion_subset_augChords (empty_subset _) hS₂ he
  · exact Merge.chords_subset_augChords _ (topChords₂_subset_chords J he)

theorem F₂plus_finite {S₂ : Set (Set Point)} (hS₂ : S₂.Finite) : (J.F₂plus S₂).Finite :=
  (J.fusion_finite finite_empty hS₂).union (J.whole.chords_finite.subset (topChords₂_subset_chords J))

/-- Distinct augmented chords are not nested. -/
theorem augChords_nest {C : Chain} {e e' : Set Point} (he : e ∈ C.augChords)
    (he' : e' ∈ C.augChords) (h : e ⊆ e') : e = e' := by
  obtain ⟨y, a, b, hh, -, rfl⟩ := he
  obtain ⟨y', a', b', hh', -, rfl⟩ := he'
  have hab := hh.lt
  have hp : (((a + b) / 2, y) : Point) ∈ Visibility.hseg y a b :=
    ⟨rfl, by grind⟩
  rcases Chain.hchordIn_inter hh hh' hp (h hp) with ⟨rfl, rfl, rfl⟩ | ⟨h1, -⟩
  all_goals grind

/-- **Endpoints of the chords of `S₂`** other than the shared vertex lie on chords of the fusion
inside them. -/
theorem trans_right (hP : J.P.Simple) {S₂ : Set (Set Point)} (hS₂ : S₂ ⊆ J.right.augChords) :
    ∀ c ∈ S₂, ∀ q ∈ c, q ∉ J.right.dom → q ≠ J.shared → ∃ e ∈ J.F₂plus S₂, q ∈ e ∧ e ⊆ c := by
  intro c hc q hq hqD hqv
  obtain_hL
  obtain ⟨hq2, hqa, hqb⟩ := hq
  rcases hqa.lt_or_eq with h1 | h1
  · rcases hqb.lt_or_eq with h2 | h2
    · exact absurd (by rw [show q = (q.1, y) from Prod.ext rfl hq2]; exact hH.open_mem q.1 h1 h2)
        hqD
    grind [Merge.Junction.F₂plus]
  grind [Merge.Junction.F₂plus]

end Families

/-! ## The correspondence for the right side of a junction -/

section CorrRight

variable (J : Merge.Junction)

/-- The length of the right stretch of the walk of `C` (read from the copy of the shared vertex
left towards `C₂`): the tour of `C₂`, and the box of `C` when it lies inside. -/
noncomputable def rlen : ℕ :=
  if 2 * J.whole.m - J.whole.tpos J.m₁ < 2 * J.m₂ then 2 * J.m₂ + 7 else 2 * J.m₂

/-- The length of the first agreeing piece of the right correspondence (`Sweep.Corr`): the whole
stretch (with the box of `C`) in case Sh, the tour of `C₂` in case N, up to the box of `C₂` in
case G. -/
noncomputable def _root_.Chazelle.Merge.Junction.rL1 : ℕ :=
  if 2 * J.whole.m - J.whole.tpos J.m₁ < 2 * J.m₂ then 2 * J.m₂ + 7
  else if 2 * J.m₂ ≤ 2 * J.right.m - J.right.tpos 0 then 2 * J.m₂
  else 2 * J.right.m - J.right.tpos 0

/-- The length of the second agreeing piece of the right correspondence (case G only). -/
noncomputable def _root_.Chazelle.Merge.Junction.rL2 : ℕ :=
  if 2 * J.whole.m - J.whole.tpos J.m₁ < 2 * J.m₂ then 0
  else if 2 * J.m₂ ≤ 2 * J.right.m - J.right.tpos 0 then 0
  else 2 * J.m₂ - (2 * J.right.m - J.right.tpos 0)

/-- The gap of the right correspondence: the box block of `C₂` in case G. -/
noncomputable def _root_.Chazelle.Merge.Junction.rδ : ℕ :=
  if 2 * J.whole.m - J.whole.tpos J.m₁ < 2 * J.m₂ then 0
  else if 2 * J.m₂ ≤ 2 * J.right.m - J.right.tpos 0 then 0
  else 7

theorem rL1_add_rL2 : J.rL1 + J.rL2 = rlen J := by
  grind [Merge.Junction.rL1, Merge.Junction.rL2, rlen]

end CorrRight

/-! ## Lemma (K) for a junction -/

section LabelRight

variable (J : Merge.Junction)

/-- **The label of a region of `F₂⁺`**: `RLabel J S₂ G V` says that some position inside a walk
edge of the right stretch of the walk of `C`, not a cut of `F₂⁺`, faces `G`, and the corresponding
position of the walk of `C₂` faces `V`. -/
def _root_.Chazelle.Merge.Junction.RLabel (S₂ : Set (Set Point)) (G V : Set Point) : Prop :=
  ∃ d < J.rL1 + J.rL2, ∃ t ∈ Ioo 0 1,
    ¬ J.whole.model.IsCut (J.F₂plus S₂)
        ((((6 + J.whole.tpos J.m₁) + d) % J.whole.model.W.n : ℕ) + t) ∧
      J.whole.model.Faces (((6 + J.whole.tpos J.m₁) + d) % J.whole.model.W.n) t G ∧
      J.right.model.Faces
        (((6 + J.right.tpos 0) + dq J.rL1 J.rδ d) % J.right.model.W.n) t V
