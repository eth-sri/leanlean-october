module

public import Chazelle.Auto
public import Chazelle.Core.GranArcs

/-!
# WP-F, part 2: removing one chord — arcs and weights

Let `S` be a finite admissible family of a model satisfying the walk axioms, `c ∈ S`, and
`S' = S \ {c}`.  Removing `c` merges the two regions `R₁ ≠ R₂` of `S` touched by `c` into the
region `P` of `S'` (the data `Merge.IsSplit M.D S' c P R₁ R₂`).  The keys that stop being cuts are
the **lost keys** (`lostKeys`): attachments of `c` at which no other chord of `S` is attached.

* `lost_attach`, `lost_sides`: at a lost key only `c` is attached, and the arcs of `S` starting
  and ending there belong to `R₁` or `R₂`;
* `arcs_other` (**locality**): a region of `S` other than `R₁`, `R₂` is a region of `S'` with the
  same arcs; hence `weight_other` (the weight is local, `weightLocal`);
* `arcs_merged_ge`: every arc of `R₁` (or `R₂`) lies inside an arc of `P`;
* `arcs_merged_cases`: an arc of `P` is an arc of `R₁` or `R₂`, or contains a lost key;
* `arc_around_lost`: an arc of `S'` containing a lost key is an arc of `P`;
* `weight_merged_le`, `le_weight_merged`: the weight of `P` is the largest of the weights of
  `R₁`, `R₂` and of the arcs of `S'` containing a lost key.
-/

namespace Chazelle.Core.Gran

@[expose] public section

open Set Filter Topology
open Chazelle.Chain (sideInArc ChordSystem freeIn regionsIn TouchesIn)

variable {X U Z : Set Point} {k l r a b : ℝ} {G F : Set (Set Point)}

variable {M : Model}

/-- The keys that are cuts of `S` but not of `S \ {c}`. -/
def lostKeys (M : Model) (S : Set (Set Point)) (c : Set Point) : Set ℝ :=
  {k | M.IsCut S k ∧ ¬ M.IsCut (S \ {c}) k}

/-- A gap of `G`: two distinct cut keys with no cut strictly between them. -/
def Gap (M : Model) (G : Set (Set Point)) (l r : ℝ) : Prop :=
  M.IsCut G l ∧ M.IsCut G r ∧ l ≠ r ∧ ∀ k, sideInArc l r k → ¬ M.IsCut G k

section Split

variable {S : Set (Set Point)} {c : Set Point} {P R₁ R₂ : Set Point}

theorem sdiff_sub : S \ {c} ⊆ S := sdiff_subset

theorem not_mem_sdiff_self : c ∉ S \ {c} := by grind

section
variable (hc : c ∈ S) (hs : Merge.IsSplit M.D (S \ {c}) c P R₁ R₂)
include hc hs

theorem split_mem₁ :
    R₁ ∈ M.regions S := by
  have := hs.mem₁; rwa [Merge.insert_sdiff_self hc] at this

theorem split_mem₂ :
    R₂ ∈ M.regions S := split_mem₁ hc hs.symm

/-- The regions of `S`: `R₁`, `R₂`, and regions of `S'` other than `P`. -/
theorem split_cases
    (hX : X ∈ M.regions S) : X = R₁ ∨ X = R₂ ∨ (X ∈ M.regions (S \ {c}) ∧ X ≠ P) := by
  rcases hs.mem_cases (by rwa [Merge.insert_sdiff_self hc]) with h | h | h
  all_goals grind [Model.regions]

/-- A region of `S'` other than `P` is a region of `S`. -/
theorem split_old
    (hX : X ∈ M.regions (S \ {c})) (hXP : X ≠ P) : X ∈ M.regions S := by
  have := hs.mem_of_ne hX hXP
  rwa [Merge.insert_sdiff_self hc] at this

end

/-- `c` touches exactly `R₁` and `R₂`. -/
theorem split_touches_iff (hM : WalkAx M) (hS : S ⊆ M.Adm) (hfin : S.Finite) (hc : c ∈ S)
    (hs : Merge.IsSplit M.D (S \ {c}) c P R₁ R₂) (hX : X ∈ M.regions S) :
    TouchesIn M.D c X ↔ X = R₁ ∨ X = R₂ := by
  exact hs.touches_iff (hM.sys S hS hfin) sdiff_sub hc not_mem_sdiff_self X (by rwa [Merge.insert_sdiff_self hc])

/-- If `S'` is empty, `S = {c}` and the two regions of `S` are `R₁` and `R₂`. -/
theorem split_sdiff_nonempty (hc : c ∈ S) (hM : WalkAx M)
    (hs : Merge.IsSplit M.D (S \ {c}) c P R₁ R₂) (hX : X ∈ M.regions S)
    (h1 : X ≠ R₁) (h2 : X ≠ R₂) : (S \ {c}).Nonempty := by
  rcases split_cases hc hs hX with h | h | ⟨hX', hXP⟩
  · exact absurd h h1
  · exact absurd h h2
  · by_contra he
    rw [not_nonempty_iff_eq_empty] at he
    have hD := Chazelle.Chain.regionsIn_empty hM.preconn hM.nonempty
    have hP := hs.mem
    have hX'' : X ∈ regionsIn M.D (S \ {c}) := hX'
    grind

/-! ## Lost keys -/

/-- **Only `c` is attached at a lost key.** -/
theorem lost_attach (hk : k ∈ lostKeys M S c) :
    ∃ p t, M.W.SideAttach c p t ∧ k = p + t ∧ ∀ c' ∈ S, M.W.SideAttach c' p t → c' = c := by
  grind [lostKeys, Model.IsCut]

/-- **The arcs of `S` at a lost key belong to `R₁` or `R₂`.** -/
theorem lost_sides (hM : WalkAx M) (hS : S ⊆ M.Adm) (hfin : S.Finite) (hc : c ∈ S)
    (hs : Merge.IsSplit M.D (S \ {c}) c P R₁ R₂) (hk : k ∈ lostKeys M S c) :
    ∃ U V l r, U ∈ M.regions S ∧ V ∈ M.regions S ∧ M.IsArc S U k r ∧ M.IsArc S V l k ∧
      (U = R₁ ∨ U = R₂) ∧ (V = R₁ ∨ V = R₂) := by
  obtain ⟨p, t, hA, rfl, hone⟩ := lost_attach hk
  obtain ⟨U, V, l, r, hU, hV, -, hUa⟩ := auto hM.attach_face
  grind [split_touches_iff]

theorem sub_P (hs : Merge.IsSplit M.D (S \ {c}) c P R₁ R₂)
    (h : U = R₁ ∨ U = R₂) : U ⊆ P := by
  rcases h with rfl | rfl
  · exact hs.sub₁
  · exact hs.sub₂

section
variable (hM : WalkAx M) (hS : S ⊆ M.Adm) (hfin : S.Finite) (hc : c ∈ S)
  (hs : Merge.IsSplit M.D (S \ {c}) c P R₁ R₂)
include hM hS hfin hc hs

/-- **Arcs of `S'` around a lost key belong to `P`.** -/
theorem arc_around_lost
    (hk : k ∈ lostKeys M S c)
 (hZ : Z ∈ M.regions (S \ {c})) (h : M.IsArc (S \ {c}) Z l r)
    (hin : sideInArc l r k) : Z = P := by
  obtain ⟨U, -, -, r', hU, -, hUa, -, hU12, -⟩ := auto lost_sides
  obtain ⟨p, t, hA, rfl, -⟩ := lost_attach hk
  obtain ⟨-, -, hkr⟩ := WalkAx.arc_cuts ⟨c, hc⟩ hUa
  obtain ⟨t', ht', h1, h2⟩ := exists_pos_after_both hA.2.1 hA.2.2.1 (eventually_in_of_mem hin)
    (WalkAx.eventually_after_start hkr)
  exact WalkAx.faces_unique hZ hs.mem (h.2.2.2.2.2.2 p t' hA.1 ht'.1 ht'.2 h1) (faces_mono (hUa.2.2.2.2.2.2 p t' hA.1 ht'.1 ht'.2 h2) (sub_P hs hU12))

/-- **Locality**: a region of `S` other than `R₁`, `R₂` is a region of `S'` with the same arcs. -/
theorem arcs_other
    (hX : X ∈ M.regions S)
    (h1 : X ≠ R₁) (h2 : X ≠ R₂) (a b : ℝ) :
    M.IsArc (S \ {c}) X a b ↔ M.IsArc S X a b := by
  have hne : S.Nonempty := ⟨c, hc⟩
  obtain ⟨hX', hXP⟩ := (split_cases hc hs hX).resolve_left h1 |>.resolve_left h2
  constructor
  · intro h
    obtain ⟨ha, hb, hab⟩ := WalkAx.arc_cuts (auto split_sdiff_nonempty) h
    obtain ⟨ha0, han, hb0, hbn, -, hfree, hfac⟩ := h
    refine ⟨ha0, han, hb0, hbn, Or.inl ⟨Model.isCut_mono M sdiff_sub ha,
      Model.isCut_mono M sdiff_sub hb, hab⟩, fun x hx hcut => ?_, hfac⟩
    have := arc_around_lost hM hS hfin hc hs ⟨hcut, hfree x hx⟩ hX' ⟨ha0, han, hb0, hbn,
      by grind, hfree, hfac⟩ hx
    grind
  · intro h
    obtain ⟨ha, hb, hab⟩ := WalkAx.arc_cuts hne h
    obtain ⟨ha0, han, hb0, hbn, -, hfree, hfac⟩ := h
    have harc : M.IsArc S X a b := ⟨ha0, han, hb0, hbn, by grind, hfree, hfac⟩
    have ha' : M.IsCut (S \ {c}) a := by
      by_contra hna
      obtain ⟨U, -, -, r, hU, -, hUa, -, hU12, -⟩ := lost_sides hM hS hfin hc hs ⟨ha, hna⟩
      have := (arc_start_unique hne hX hU harc hUa).2
      grind
    have hb' : M.IsCut (S \ {c}) b := by
      by_contra hnb
      obtain ⟨-, V, l, -, -, hV, -, hVa, -, hV12⟩ := lost_sides hM hS hfin hc hs ⟨hb, hnb⟩
      have := (arc_end_unique hne hX hV harc hVa).2
      grind
    grind [Model.IsArc, Model.IsCut]

/-- **The weight is local**: removing `c` does not change the weight of the regions it does not
touch. -/
theorem weight_other
    (hX : X ∈ M.regions S)
    (h1 : X ≠ R₁) (h2 : X ≠ R₂) : M.weight (S \ {c}) X = M.weight S X := by
  grind [arcs_other, Model.weight]

/-- **An arc of `R₁` lies inside an arc of `P`** (or `S'` is empty and `P` has the pinned arc,
which weighs the most). -/
theorem arcs_merged_ge
    (h : M.IsArc S R₁ a b) :
    ∃ a' b', M.IsArc (S \ {c}) P a' b' ∧ M.arcWt a b ≤ M.arcWt a' b' := by
  rcases (S \ {c}).eq_empty_or_nonempty with he | hne'
  · refine ⟨0, 0, ?_, arcWt_le_zero_zero a b⟩
    have hP := hs.mem
    rw [he] at hP ⊢
    exact auto (isArc_empty_iff hM hP).2
  · obtain ⟨p, hp, t, ht, hin, hncut, hf⟩ := WalkAx.exists_pos_in_arc ⟨c, hc⟩ h
    obtain ⟨k₁, k₂, hk₁, hk₂, hk⟩ := hM.two_cuts (sdiff_sub.trans hS) hne'
    obtain ⟨l, hl, r, hr, hlr, hxin, hno⟩ := Chazelle.Core.exists_gap (hM.finite_cuts (sdiff_sub.trans hS) (hfin.subset sdiff_sub)) hk₁
      hk₂ hk fun h' =>
        hncut (Model.isCut_mono M sdiff_sub h')
    obtain ⟨Z, hZ, hZa⟩ := auto hM.arc_of_gap (sdiff_sub.trans hS) (hfin.subset sdiff_sub) hl hr hlr
    have hZP := WalkAx.faces_unique hZ hs.mem (hZa.2.2.2.2.2.2 p t hp ht.1 ht.2 hxin) (faces_mono hf hs.sub₁)
    subst hZP
    refine ⟨l, r, hZa, M.arcWt_mono fun y hy => ?_⟩
    have hl' : ¬ sideInArc a b l := fun h' => h.2.2.2.2.2.1 l h' (Model.isCut_mono M sdiff_sub hl)
    have hr' : ¬ sideInArc a b r := fun h' => h.2.2.2.2.2.1 r h' (Model.isCut_mono M sdiff_sub hr)
    grind [sideInArc]

/-- **An arc of `P` is an arc of `R₁` or of `R₂`, or contains a lost key.** -/
theorem arcs_merged_cases
    (hne' : (S \ {c}).Nonempty)
    (h : M.IsArc (S \ {c}) P a b) :
    M.IsArc S R₁ a b ∨ M.IsArc S R₂ a b ∨ ∃ k ∈ lostKeys M S c, sideInArc a b k := by
  by_cases hk : ∃ k, M.IsCut S k ∧ sideInArc a b k
  · grind [Model.IsArc, lostKeys]
  obtain ⟨ha, hb, hab⟩ := WalkAx.arc_cuts hne' h
  obtain ⟨Y, hY, hYa⟩ := auto hM.arc_of_gap hS hfin (Model.isCut_mono M sdiff_sub ha)
    (Model.isCut_mono M sdiff_sub hb)
  rcases split_cases hc hs hY with rfl | rfl | ⟨hY', hYP⟩
  · grind
  · grind
  · exfalso
    obtain ⟨p, hp, t, ht, hin, -, hf⟩ := WalkAx.exists_pos_in_arc ⟨c, hc⟩ hYa
    exact hYP (WalkAx.faces_unique hY' hs.mem hf (h.2.2.2.2.2.2 p t hp ht.1 ht.2 hin))

/-- A gap of `S'` containing a lost key is an arc of `P`. -/
theorem gap_lost_arc
    (hk : k ∈ lostKeys M S c)
    (hg : Gap M (S \ {c}) l r) (hin : sideInArc l r k) : M.IsArc (S \ {c}) P l r := by
  obtain ⟨hl, hr, hlr, hfree⟩ := hg
  obtain ⟨Z⟩ := hM.arc_of_gap (sdiff_sub.trans hS) (hfin.subset sdiff_sub) hl hr hlr hfree
  grind [arc_around_lost]

end

/-- An arc of a nonempty family is a gap. -/
theorem gap_of_arc (hne : G.Nonempty)
    (h : M.IsArc G U a b) : Gap M G a b := by
  obtain ⟨ha, hb, hab⟩ := WalkAx.arc_cuts hne h
  exact ⟨ha, hb, hab, h.2.2.2.2.2.1⟩

section
variable (hM : WalkAx M) (hS : S ⊆ M.Adm) (hfin : S.Finite) (hc : c ∈ S)
  (hs : Merge.IsSplit M.D (S \ {c}) c P R₁ R₂)
include hM hS hfin hc hs

/-- **Upper bound for the merged weight** (`S'` nonempty). -/
theorem weight_merged_le
    (hne' : (S \ {c}).Nonempty) {w : ℕ}
    (h1 : M.weight S R₁ ≤ w) (h2 : M.weight S R₂ ≤ w)
    (hJ : ∀ l r, Gap M (S \ {c}) l r → (∃ k ∈ lostKeys M S c, sideInArc l r k) →
      M.arcWt l r ≤ w) : M.weight (S \ {c}) P ≤ w := by
  refine weight_le fun a b h => ?_
  rcases auto arcs_merged_cases with h' | h' | h'
  · exact (le_weight hM hS hfin (split_mem₁ hc hs) h').trans h1
  · exact (le_weight hM hS hfin (split_mem₂ hc hs) h').trans h2
  grind [gap_of_arc]

/-- The weights of `R₁` and `R₂` are at most the merged weight. -/
theorem weight_le_merged₁ :
    M.weight S R₁ ≤ M.weight (S \ {c}) P := by
  refine weight_le fun a b h => ?_
  obtain ⟨a', b', h', hle⟩ := auto arcs_merged_ge
  exact hle.trans (le_weight hM (sdiff_sub.trans hS) (hfin.subset sdiff_sub) hs.mem h')

theorem weight_le_merged₂ :
    M.weight S R₂ ≤ M.weight (S \ {c}) P :=
  weight_le_merged₁ hM hS hfin hc hs.symm

/-- A gap of `S'` around a lost key weighs at most the merged weight. -/
theorem gap_le_merged
    (hk : k ∈ lostKeys M S c)
    (hg : Gap M (S \ {c}) l r) (hin : sideInArc l r k) :
    M.arcWt l r ≤ M.weight (S \ {c}) P := by
  exact le_weight hM (sdiff_sub.trans hS) (hfin.subset sdiff_sub) hs.mem (auto gap_lost_arc)

end

/-- **The merged weight when `S'` is empty**: `size`. -/
theorem weight_merged_empty (hM : WalkAx M) (hs : Merge.IsSplit M.D (S \ {c}) c P R₁ R₂)
    (he : S \ {c} = ∅) : M.weight (S \ {c}) P = M.size := by
  have hP := hs.mem
  rw [he] at hP ⊢
  exact weight_empty hM hP

end Split

/-- **The model weight is local** (`Merge.WeightLocal` for `M.weight`), on the admissible
families of a model satisfying the walk axioms. -/
theorem weightLocal (hM : WalkAx M) (hF : F ⊆ M.Adm) (hfin : F.Finite) :
    Merge.WeightLocal M.D F M.weight := by
  intro S hSF c hc X hX hcX
  have hS : S ⊆ M.Adm := hSF.trans hF
  have hSfin := hfin.subset hSF
  obtain ⟨P, R₁, R₂, hs⟩ := Merge.exists_removal_split (hM.sys S hS hSfin) subset_rfl hc
  exact weight_other hM hS hSfin hc hs hX (by
      rintro rfl
      exact hcX ((auto split_touches_iff).2 (Or.inl rfl))) (by
      rintro rfl
      exact hcX ((auto split_touches_iff).2 (Or.inr rfl)))
