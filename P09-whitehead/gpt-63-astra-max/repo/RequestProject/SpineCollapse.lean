module

public import RequestProject.MarkedSurfaces

@[expose] public section

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical

namespace FiniteChains.Davis.Genus

section

open RACG Mirror Comb
variable (q : ℕ) [NeZero q]

/-! Homotopy reflection for deletion of an actual free face at a genus collapse stage. -/

theorem genus_top_cell_maximal t
    (ht : t.1.spx.card = 3) x
    (htx : (Sum.inl t : GenusTruncatedCell q) ≤ x) : x = Sum.inl t := by
  have hmax := genusTruncatedCell_dimension_le_three q x
  have hmono := truncatedCellDimension_monotone htx
  change t.1.spx.card ≤ truncatedCellDimension x at hmono
  have he : truncatedCellDimension (Sum.inl t) =
      truncatedCellDimension x := by
    change t.1.spx.card = truncatedCellDimension x
    omega
  exact (truncatedCell_eq_of_le_of_dimension_eq htx he).symm

/-- A top cube has a genuine old vertex on its boundary different from any deleted two-face.
Use the negative value on every free coordinate, so the removed positive vertex is avoided. -/
theorem genus_top_boundary_nonempty f
    (hf : truncatedCellDimension f = 2) t
    (ht : t.1.spx.card = 3) :
    ∃ x : GenusTruncatedCell q, x ≠ f ∧ x < Sum.inl t := by
  let v : QCube (cmpRel (GenusVertex q)) := {
    spx := ∅
    sgn := fun j => if j ∈ t.1.spx then 1 else t.1.sgn j
    isSimplex := isSimplex_empty
    sgn_eq_zero := by simp }
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < t.1.spx.card)
  have hv : ¬ (v.spx = ∅ ∧ v.sgn = 0) := by
    rintro ⟨_, hs⟩
    have hh := congrFun hs j
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    change (if j ∈ t.1.spx then 1 else t.1.sgn j) = 0 at hh
    rw [if_pos hj] at hh
    exact h10 hh
  let w : QOld (cmpRel (GenusVertex q)) := ⟨v, hv⟩
  have hw : (Sum.inl w : GenusTruncatedCell q) ≤ Sum.inl t := by
    refine ⟨Finset.empty_subset _, ?_⟩
    intro k hk
    simp [w, v, hk]
  have hdim : truncatedCellDimension (Sum.inl w : GenusTruncatedCell q) = 0 := rfl
  refine ⟨Sum.inl w, ?_, lt_of_le_of_ne hw ?_⟩
  · intro he
    have hh := congrArg truncatedCellDimension he
    omega
  · intro he
    have hh := congrArg truncatedCellDimension he
    change truncatedCellDimension (Sum.inl w) = t.1.spx.card at hh
    omega

/-- The boundary of a later cube contains no face deleted in the prefix of the actual
chosen collapse. This prevents earlier steps from puncturing the next cube's boundary. -/
theorem genus_later_top_boundary_avoids_prefix_faces
    left right
    (hl : genusChainCollapse q = left ++ right)
    (f : GenusTruncatedCell q) t
    (ht : qCubeToCoordinate t.1 ∈ right.map Prod.fst)
    (hft : f ≤ Sum.inl t) : truncatedFaceIndex f ∉ left.map Prod.snd := by
  intro hf
  obtain ⟨p, hp, hpf⟩ := List.mem_map.mp hf
  obtain ⟨r, hr, hrt⟩ := List.mem_map.mp ht
  have hfullf : truncatedFaceIndex f ∈ (genusChainCollapse q).map Prod.snd := by
    rw [hl]
    exact List.mem_map.mpr ⟨p, List.mem_append.mpr (Or.inl hp), hpf⟩
  have hfullt : qCubeToCoordinate t.1 ∈ (genusChainCollapse q).map Prod.fst := by
    rw [hl]
    exact List.mem_map.mpr ⟨r, List.mem_append.mpr (Or.inr hr), hrt⟩
  have hdimf := genus_removedFace_dimension q f hfullf
  have hdimt :=
    (genus_oldCell_removed_iff_dimension_three q t).mp hfullt
  have hL : t.1.spx ∈ (ASC.orderComplex (GenusVertex q)).faces := fun a ha b hb _ => (isSimplex_cmpRel_iff.mp t.1.isSimplex) a ha b hb
  have hi := truncatedCell_inc_of_le f t hft hdimf hdimt hL
  have hc := genusChainCollapse_isPairCollapse q
  rw [hl] at hc
  have hn := hc.prefix_faces_avoid_suffix_tops hp hr
  rw [hpf, hrt] at hn
  exact hn hi

/-! Actual intermediate cell sets of the chosen genus-block geometric collapse. -/

abbrev GenusCollapsePair := Cube (GenusVertex q) ×
  (Cube (GenusVertex q) ⊕ Finset (GenusVertex q))

def genusCollapseStage (left : List (GenusCollapsePair q)) (c : GenusTruncatedCell q) :=
  truncatedFaceIndex c ∉ left.map Prod.snd ∧
    match c with
    | .inl d => qCubeToCoordinate d.1 ∉ left.map Prod.fst
    | .inr _ => True

theorem genusCollapseStage_nil c : genusCollapseStage q [] c := by
  cases c <;> simp [genusCollapseStage]

theorem genusCollapseStage_final_iff c :
    genusCollapseStage q (genusChainCollapse q) c ↔ c ∈ genusSpineCellSet q :=
  (genusSpineCellSet_iff_survives q c).symm

theorem genusCollapseStage_active_top left
    t (hc : genusCollapseStage q left (Sum.inl t))
    (ht : t.1.spx.card = 3) :
    qCubeToCoordinate t.1 ∈ Collapse.remainingTops
      (topCubes (ASC.orderComplex (GenusVertex q))) left := by
  apply (Collapse.mem_remainingTops ..).mpr
  refine ⟨mem_topCubes.mpr ⟨?_, by simpa using ht⟩, hc.2⟩
  rw [freeSet_qCubeToCoordinate]
  intro a ha b hb _
  exact (isSimplex_cmpRel_iff.mp t.1.isSimplex) a ha b hb

/-- Every strict boundary cell of a remaining top cube is still present at that stage. -/
theorem genusCollapseStage_boundary_mem left right
    (hl : genusChainCollapse q = left ++ right)
    t
    (ht : qCubeToCoordinate t.1 ∈ right.map Prod.fst)
    c (hct : c < Sum.inl t) : genusCollapseStage q left c := by
  refine ⟨genus_later_top_boundary_avoids_prefix_faces q left right hl c t ht hct.le, ?_⟩
  cases c with
  | inr σ => trivial
  | inl d =>
    intro hm
    have hfull : qCubeToCoordinate d.1 ∈ (genusChainCollapse q).map Prod.fst := by
      rw [hl, List.map_append]
      exact List.mem_append.mpr (Or.inl hm)
    have hd := (genus_oldCell_removed_iff_dimension_three q d).mp hfull
    have hlt := truncatedCellDimension_strictMono hct
    have hmax := genusTruncatedCell_dimension_le_three q (Sum.inl t)
    omega

theorem genusCollapseStage_suffix_certificate left right
    (hl : genusChainCollapse q = left ++ right) :
    Collapse.IsPairCollapse (spineInc (ASC.orderComplex (GenusVertex q))) right
      (Collapse.remainingTops (topCubes (ASC.orderComplex (GenusVertex q))) left) := by
  have hc := genusChainCollapse_isPairCollapse q
  rw [hl] at hc
  exact hc.suffix

/-- Every admissible coordinate cube of positive dimension is an actual retained cell. -/
theorem exists_oldCell_of_coordinate c
    (hc : freeSet c ∈ (ASC.orderComplex (GenusVertex q)).faces)
    (hne : (freeSet c).Nonempty) :
    ∃ d : QOld (cmpRel (GenusVertex q)), qCubeToCoordinate d.1 = c := by
  have hs : IsSimplex (cmpRel (GenusVertex q)) (freeSet c) := by
    apply isSimplex_cmpRel_iff.mpr
    intro a ha b hb
    by_cases hab : a = b
    · simp_all
    · exact hc ha hb hab
  let d := coordinateToQCube ⟨c, hs⟩
  have hd : qCubeToCoordinate d = c := coordinateToQCube_toCoordinate _
  have hold : ¬ (d.spx = ∅ ∧ d.sgn = 0) := by
    rintro ⟨he, _⟩
    exact Finset.nonempty_iff_ne_empty.mp hne he
  exact ⟨⟨d, hold⟩, hd⟩

/-- Every coordinate pair in the certificate decodes to a genuine top and facet. -/
theorem genus_pair_cells p
    (hp : p ∈ genusChainCollapse q) :
    ∃ (t : QOld (cmpRel (GenusVertex q))) (f : GenusTruncatedCell q),
      qCubeToCoordinate t.1 = p.1 ∧ truncatedFaceIndex f = p.2 := by
  have hc := genusChainCollapse_isPairCollapse q
  have ht := mem_topCubes.mp (hc.top_mem hp)
  obtain ⟨t, htc⟩ := exists_oldCell_of_coordinate q p.1 ht.1
    (Finset.card_pos.mp (by have hh := ht.2; omega))
  have hi := hc.pair_inc hp
  cases hf : p.2 with
  | inl g =>
    rw [hf] at hi
    simp only [spineInc] at hi
    split at hi
    next hg =>
      obtain ⟨j, _, hjL, _⟩ := mem_cofaces.mp hi
      have hgL : freeSet g ∈ (ASC.orderComplex (GenusVertex q)).faces := fun a ha b hb hab => hjL (Finset.mem_insert_of_mem ha) (Finset.mem_insert_of_mem hb) hab
      obtain ⟨f, hfc⟩ := exists_oldCell_of_coordinate q g hgL
        (Finset.card_pos.mp (by omega))
      exact ⟨t, Sum.inl f, htc, by simp only [truncatedFaceIndex, hfc]⟩
    next => simp at hi
  | inr σ =>
    rw [hf] at hi
    simp only [spineInc] at hi
    split at hi
    next hσ =>
      have hs : IsSimplex (cmpRel (GenusVertex q)) σ := by
        apply isSimplex_cmpRel_iff.mpr
        intro a ha b hb
        by_cases hab : a = b
        · subst b
          exact Or.inl (le_refl _)
        · exact hσ.1 ha hb hab
      let f : CutCell (cmpRel (GenusVertex q)) :=
        ⟨σ, Finset.card_pos.mp (by have hh := hσ.2; omega), hs⟩
      exact ⟨t, Sum.inr f, htc, rfl⟩
    next => simp at hi

open Nerve

/-- In each step the only two cells lost are the indicated facet and its unique coface. -/
theorem genusCollapseStage_step left s t :
    genusCollapseStage q (left ++ [(qCubeToCoordinate t.1, truncatedFaceIndex s)]) =
      fun c => (genusCollapseStage q left c ∧ c ≠ s) ∧ c ≠ Sum.inl t := by
  have hinj : Function.Injective fun d : QOld (cmpRel (GenusVertex q)) => qCubeToCoordinate d.1 :=
    fun _ _ h => Subtype.ext (qCubeCoordinateEquiv.injective (Subtype.ext h))
  have hi : Function.Injective fun d : CutCell (cmpRel (GenusVertex q)) => d.1 :=
    Subtype.val_injective
  funext c
  cases c <;> cases s <;>
    simp [genusCollapseStage, truncatedFaceIndex, hinj.eq_iff, hi.eq_iff] <;> tauto

/-- Geometric input for a recorded pair. Once the facet is removed, the lower link
is connected and simply connected, and both degrees used by the homology comparison
fill on every isomorphic copy of that link. -/
theorem genus_pair_link (s : GenusTruncatedCell q) (t : QOld (cmpRel (GenusVertex q)))
    (ht : t.1.spx.card = 3)
    (hp : (qCubeToCoordinate t.1, truncatedFaceIndex s) ∈ genusChainCollapse q) :
    ConnectedIn (fun x => x ≠ s ∧ x < Sum.inl t) ∧
    SimplyConnectedIn (fun x => x ≠ s ∧ x < Sum.inl t) ∧
    ∀ {R : Type} [PartialOrder R], (R ≃o {x : GenusTruncatedCell q // x < Sum.inl t ∧ x ≠ s}) →
      (∀ c ∈ Inc R, lengthProjection 2 c = c → Nerve.bdry c = 0 → ∃ y ∈ Inc R, Nerve.bdry y = c) ∧
      (∀ c ∈ Inc R, lengthProjection 3 c = c → Nerve.bdry c = 0 → ∃ y ∈ Inc R, Nerve.bdry y = c) := by
  have hi : qCubeToCoordinate t.1 ∈ spineInc (ASC.orderComplex (GenusVertex q))
      (truncatedFaceIndex s) := (genusChainCollapse_isPairCollapse q).pair_inc hp
  cases s with
  | inl a =>
    have ho : t.1.sgn ≠ 0 := by
      intro he
      apply genusChainCollapse_old_face_nonpositive q _ _ hp
      simpa using qCubeToCoordinate_sgn_zero t.1 he
    refine ⟨ordinaryTruncatedBoundary_connectedIn ho hi,
      ordinaryTruncatedBoundary_simplyConnectedIn ho hi, ?_⟩
    intro R _ e
    have hid : IsPosetCover (id : R → R) :=
      ⟨monotone_id, Function.surjective_id,
        fun x y h => ⟨y, ⟨h, rfl⟩, fun z hz => hz.2⟩,
        fun x y h => ⟨y, ⟨h, rfl⟩, fun z hz => hz.2⟩⟩
    have h := ordinaryTruncatedBoundary_cover_fillings ho hi (hid.postcompose_orderIso e)
    exact ⟨nerve_oneCycle_filling_of_strict h.1, nerve_twoCycle_filling_of_strict h.2⟩
  | inr σ =>
    have he : qCubeToCoordinate t.1 = posCube σ.1 := by
      simp only [truncatedFaceIndex, spineInc] at hi
      split at hi <;> simpa using hi
    have hs : t.1.spx = σ.1 := by simpa using congrArg freeSet he
    have hz : t.1.sgn = 0 := by
      funext v
      have h := qCubeToCoordinate_parity t.1 v
      rw [he] at h
      by_cases hv : v ∈ σ.1 <;> simpa [posCube, hv] using h.symm
    have hne := hs.symm ▸ σ.2.1
    rw [show σ = fullCutCell t hne from Subtype.ext hs.symm]
    refine ⟨positiveCutPuncturedBoundary_connectedIn t hne hz ht,
      positiveCutPuncturedBoundary_simplyConnectedIn t hne hz ht, ?_⟩
    intro R _ e
    have h := exists_bdry_eq_of_cycle_of_orderIso e (positiveCutPuncturedBoundary_acyclic t hne hz ht)
    exact ⟨fun c hc _ => h c hc, fun c hc _ => h c hc⟩

/-- The same geometric collapse controls loops in both directions and homology
in every covering, so the comparison can be propagated in one induction. -/
structure SpineReduction (A B : GenusTruncatedCell q → Prop) : Prop where
  sub : ∀ x, B x → A x
  inj : InjIn A B
  loops : ∀ a p, B a →
    IsPath (orderCx (GenusTruncatedCell q)).src (orderCx (GenusTruncatedCell q)).tgt p a a →
    PathIn A p → ∃ l,
      IsPath (orderCx (GenusTruncatedCell q)).src (orderCx (GenusTruncatedCell q)).tgt l a a ∧
      PathIn B l ∧ Htpy (orderCx (GenusTruncatedCell q)) a a p l
  covers : ∀ {P : Type} [PartialOrder P] {f : P → GenusTruncatedCell q}, IsPosetCover f →
    GeneratesDegreeIn (fun x => A (f x)) (fun x => B (f x)) 3 ∧
    ReflectsBoundsIn (fun x => A (f x)) (fun x => B (f x)) 3

theorem SpineReduction.trans {q : ℕ} [NeZero q] {A B C}
    (r : SpineReduction q A B) (s : SpineReduction q B C) : SpineReduction q A C where
  sub x h := r.sub x (s.sub x h)
  inj := injIn_trans s.sub r.inj s.inj
  loops a p ha hp hA := by
    obtain ⟨l, hl, hB, hpl⟩ := r.loops a p (s.sub a ha) hp hA
    obtain ⟨m, hm, hC, hlm⟩ := s.loops a l ha hl hB
    exact ⟨m, hm, hC, hpl.trans hlm⟩
  covers hf :=
    ⟨generatesDegreeIn_trans (fun _ => r.sub _) (r.covers hf).1 (s.covers hf).1,
     reflectsBoundsIn_trans (fun _ => s.sub _) (r.covers hf).2 (s.covers hf).2⟩

set_option maxHeartbeats 800000 in
/-- Remove a free face, then its top cube. The rest of that cube's boundary
is still in this stage and supplies the required links in every sheet. -/
theorem genus_pair_reduction left right p
    (hsplit : genusChainCollapse q = left ++ p :: right) :
    SpineReduction q (genusCollapseStage q left) (genusCollapseStage q (left ++ [p])) := by
  have hp : p ∈ genusChainCollapse q := by simp [hsplit]
  obtain ⟨t, s, ht, hs⟩ := genus_pair_cells q p hp
  have he : p = (qCubeToCoordinate t.1, truncatedFaceIndex s) := Prod.ext ht.symm hs.symm
  have dt := (genus_oldCell_removed_iff_dimension_three q t).mp
    (List.mem_map.mpr ⟨p, hp, ht.symm⟩)
  have ds := genus_removedFace_dimension q s (List.mem_map.mpr ⟨p, hp, hs.symm⟩)
  have hpair := he ▸ hp
  have hle : s ≤ Sum.inl t := truncatedCell_le_of_inc s t
    ((genusChainCollapse_isPairCollapse q).pair_inc hpair)
  have hne : Sum.inl t ≠ s := by
    intro h
    have hdim := congrArg truncatedCellDimension h
    change t.1.spx.card = truncatedCellDimension s at hdim
    exact (by decide : (3:ℕ) ≠ 2) (dt.symm.trans (hdim.trans ds))
  have htail : qCubeToCoordinate t.1 ∈ (p :: right).map Prod.fst := by simp [ht]
  have hc := genusCollapseStage_suffix_certificate q left (p :: right) hsplit
  have htC : genusCollapseStage q left (Sum.inl t) :=
    ⟨genus_later_top_boundary_avoids_prefix_faces q left (p :: right) hsplit _ t htail le_rfl,
    ((Collapse.mem_remainingTops ..).mp (show qCubeToCoordinate t.1 ∈ _ by rw [ht]; exact hc.1)).2⟩
  have hfree : ∀ x, genusCollapseStage q left x → s ≤ x → x ≠ s → x = Sum.inl t := by
    intro x hx hsx hxs
    have hdim : truncatedCellDimension x = 3 := by
      have := truncatedCellDimension_strictMono (lt_of_le_of_ne hsx hxs.symm)
      have := genusTruncatedCell_dimension_le_three q x
      omega
    cases x with
    | inr σ => have := genus_cutCell_dimension_le_two q σ; omega
    | inl d =>
      have hinc := truncatedCell_inc_of_le s d hsx ds hdim
        (genus_simplex_mem_faces q d.1.isSimplex)
      have hm := Finset.mem_inter.mpr ⟨hinc, genusCollapseStage_active_top q left d hx hdim⟩
      rw [hs, hc.2.1, ← ht] at hm
      exact congrArg Sum.inl (Subtype.ext (qCubeCoordinateEquiv.injective
        (Subtype.ext (Finset.mem_singleton.mp hm))))
  have hmax := genus_top_cell_maximal q t dt
  let C := fun x => genusCollapseStage q left x ∧ x ≠ s
  have hbound := genusCollapseStage_boundary_mem q left (p :: right) hsplit t htail
  have hJ : (fun x => x ≠ s ∧ x < Sum.inl t) = (fun x => C x ∧ x < Sum.inl t) := by
    ext x
    exact ⟨fun h => ⟨⟨hbound x h.2, h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩
  obtain ⟨x, hxs, hxt⟩ := genus_top_boundary_nonempty q s ds t dt
  obtain ⟨conn, sc, fill⟩ := genus_pair_link q s t dt hpair
  rw [hJ] at conn sc
  rw [he, genusCollapseStage_step]
  refine ⟨fun _ h => h.1.1, ?_, ?_, ?_⟩
  · exact injIn_trans (fun _ h => h.1) (injIn_delete_free_face htC hle hne hfree)
      (injIn_delete_maximal (fun x _ => hmax x) ⟨x, ⟨hbound x hxt, hxs⟩, hxt⟩ conn sc)
  · intro a loop ha hpath hC
    obtain ⟨l, hl, hlf, hhl⟩ := loop_representative_delete_free_face htC hle hne hfree ha.1 hpath hC
    obtain ⟨r, hr, hrB, hhr⟩ := maximal_path_representative (fun x _ => hmax x) conn l ha ha hl hlf
    exact ⟨r, hr, hrB, hhl.trans hhr⟩
  · intro P _ f hf
    let T := fun p => f p = Sum.inl t
    have hTC : ∀ p, T p → C (f p) := fun p hp => hp.symm ▸ (show C (Sum.inl t) from ⟨htC, hne⟩)
    have hm : ∀ p, T p → ∀ y, C (f y) → p ≤ y → y = p := by
      intro p hp y _ hpy
      have hy := hmax (f y) (by rw [← hp]; exact hf.mono hpy)
      exact (hf.up_inj le_rfl hpy (hp.trans hy.symm)).symm
    have link v (hv : T v) :
        FillsDegreeIn (fun y => C (f y) ∧ y < v) 2 ∧
        FillsDegreeIn (fun y => C (f y) ∧ y < v) 3 := by
      have e := hf.puncturedLowerOrderIso v s
      rw [hv] at e
      have hnon : ∃ y : P, y < v ∧ f y ≠ s := ⟨_,(e.symm ⟨x, hxt, hxs⟩).2⟩
      have hu y : y < v ∧ f y ≠ s ↔ C (f y) ∧ y < v := by
        refine ⟨fun h => ⟨⟨hbound _ ?_, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩
        rw [← hv]
        exact hf.strictMono h.1
      exact ⟨fillsDegreeIn_congr hu (fillsDegreeIn_of_subtype hnon (fill e).1),
        fillsDegreeIn_congr hu (fillsDegreeIn_of_subtype hnon (fill e).2)⟩
    have top := maximalFamily_homology hTC hm (fun v h => (link v h).1) (fun v h => (link v h).2)
    have face := cover_freeFace_homology hf htC hle hne hfree
    exact ⟨generatesDegreeIn_trans (fun _ h => h.1) (generatesDegreeIn_of_acyclicRelIn face.1) top.1,
      reflectsBoundsIn_trans (fun _ h => h.1) (face.2 3) top.2⟩

/-- Follow the one chosen collapse list for all three comparisons. -/
theorem genus_spine_reduction : SpineReduction q (fun _ => True) (fun c => c ∈ genusSpineCellSet q) := by
  have suffix right left (hsplit : genusChainCollapse q = left ++ right) :
      SpineReduction q (genusCollapseStage q left) (genusCollapseStage q (left ++ right)) := by
    induction right generalizing left with
    | nil =>
      rw [List.append_nil]
      refine ⟨fun _ h => h, injIn_self _, fun _ p _ hp hc => ⟨p, hp, hc, Htpy.refl _⟩, ?_⟩
      intro P _ f hf
      exact ⟨fun z hz _ h => ⟨z, hz,0, AddSubgroup.zero_mem _, h, by simp⟩, fun _ _ _ h => h⟩
    | cons p right ih =>
      have tail := ih (left ++ [p]) (by simpa using hsplit)
      simpa using (genus_pair_reduction q left right p hsplit).trans tail
  have h := suffix (genusChainCollapse q) [] (by simp)
  have h₀ : genusCollapseStage q [] = fun _ => True := funext fun x => eq_true (genusCollapseStage_nil q x)
  have h₁ : genusCollapseStage q (genusChainCollapse q) = fun c => c ∈ genusSpineCellSet q :=
    funext fun x => propext (genusCollapseStage_final_iff q x)
  simpa only [List.nil_append, h₀, h₁] using h

theorem genusSpineToTruncated_pi1_factor_weak
    z :
    pi1Map (genusSpineToTruncated q) (spineBase q) z =
      pi1Map (orderCxMap (fun c : GenusSpineCell q => c.1) monotone_subtypeVal)
        (spineBase q) (strictOrderPi1Equiv (P := GenusSpineCell q) (spineBase q) z) := by
  induction z using Quotient.inductionOn with
  | h p =>
    apply congrArg Pi1.mk
    apply Subtype.ext <;> simp_all [genusSpineToTruncated, mapPath, Hom.comp]

theorem genusSpineToTruncated_pi1_injective :
    Function.Injective (pi1Map (genusSpineToTruncated q) (spineBase q)) := by
  have hincl : Function.Injective
      (pi1Map (orderCxMap (fun c : GenusSpineCell q => c.1) monotone_subtypeVal)
        (spineBase q)) :=
    pi1Map_injective_of_injIn (genus_spine_reduction q).inj monotone_subtypeVal
      (fun c => c.2) monotone_id (fun _ => rfl) (spineBase q)
  intro z w he
  apply (strictOrderPi1Equiv (P := GenusSpineCell q) (spineBase q)).injective
  apply hincl
  rwa [← genusSpineToTruncated_pi1_factor_weak, ← genusSpineToTruncated_pi1_factor_weak]

theorem genusSpineToOld_pi1_injective :
    Function.Injective (pi1Map (genusSpineToOld q) (spineBase q)) :=
  (genusSpine_pi1_injective_iff q).mpr (genusSpineToTruncated_pi1_injective q)

/-! The canonical surface relation fills in the actual surviving genus spine. -/

theorem spineMarkedLoop_hfilling :
    commWord (fun x : Fin q × Bool => Pi1.mk (spineMarkedLoop q x))
      (finitePairs q) = 1 := by
  apply genusSpineToOld_pi1_injective q
  rw [map_one, map_commWord]
  rw [commWord_congr (spineMarkedLoop_toOld_class q)]
  have h := congrArg (pi1Map (surfCx (cmpRel (GenusVertex q))) (gBase q))
    (finite_hfilling q)
  rw [map_one, map_commWord] at h
  exact h

/-! A finite presentation read from the actual connected marked genus spine. -/

theorem markedSpineLoop_hfilling :
    commWord (fun x : Fin q × Bool => Pi1.mk (markedSpineLoop q x))
      (finitePairs q) = 1 := by
  apply markedSpine_inclusion_pi1_injective q
  rw [map_one, map_commWord,
    commWord_congr (markedSpineLoop_inclusion_class q)]
  exact spineMarkedLoop_hfilling q

theorem markedSpineSurfacePath_nullhomotopic :
    Htpy (markedSpineCx q) (markedSpineBase q) (markedSpineBase q)
      (surfacePath (markedSpineLoop q) (finitePairs q)) [] :=
  surfacePath_nullhomotopic _ _ (markedSpineLoop_hfilling q)

def markedSpineTree :=
  Classical.choose (markedSpine_exists_tree q)

theorem markedSpineTree_root : (markedSpineTree q).root = markedSpineBase q :=
  Classical.choose_spec (markedSpine_exists_tree q)

abbrev SpinePresentationGen := SpanningTree.NonTree (markedSpineTree q)

abbrev SpinePresentationRel := (markedSpineCx q).F

instance : Finite (SpinePresentationGen q) := inferInstance

instance : Finite (SpinePresentationRel q) := inferInstance

def spinePresentation :=
  SpanningTree.treeRel (markedSpineTree q)

def spinePresentationPi1Equiv :=
  SpanningTree.pi1EquivPres (markedSpineTree q)

def spinePresentationMarkedWord x :=
  SpanningTree.pathWord (markedSpineTree q) (markedSpineLoop q x).1

/-- Reading a surface path in the genuine spanning-tree presentation preserves its word. -/
theorem pathWord_surfacePath {X : Complex2} {a : X.V} {ι : Type}
    T (f : ι → Loop X a) ps :
    SpanningTree.pathWord T (surfacePath f ps) =
      commWord (fun i => SpanningTree.pathWord T (f i).1) ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [surfacePath, SpanningTree.pathWord_append, SpanningTree.pathWord_revPath,
      ih, commWord_cons]

/-- The marked relation holds in this actual finite cell presentation. -/
theorem spinePresentationMarkedWord_hfilling :
    commWord (fun x => (QuotientGroup.mk' (relSub (spinePresentation q)))
      (spinePresentationMarkedWord q x)) (finitePairs q) = 1 := by
  have h := SpanningTree.wordClass_htpy (markedSpineTree q)
    (markedSpineSurfacePath_nullhomotopic q)
  change (QuotientGroup.mk' (relSub (spinePresentation q)))
      (SpanningTree.pathWord (markedSpineTree q)
        (surfacePath (markedSpineLoop q) (finitePairs q))) = 1 at h
  rw [pathWord_surfacePath, map_commWord] at h
  exact h

/-- Attach a disk along each of the genuine marked words. -/
def cappedSpinePresentation :
    SpinePresentationRel q ⊕ (Fin q × Bool) → FreeGroup (SpinePresentationGen q)
  | .inl f => spinePresentation q f
  | .inr x => spinePresentationMarkedWord q x

/-! The genuine finite complex obtained by capping the marked surviving spine. -/

def cappedSpineCx : Complex2 where
  V := (markedSpineCx q).V
  E := (markedSpineCx q).E
  F := (markedSpineCx q).F ⊕ (Fin q × Bool)
  src := (markedSpineCx q).src
  tgt := (markedSpineCx q).tgt
  base := Sum.elim (markedSpineCx q).base fun _ => markedSpineBase q
  att := Sum.elim (markedSpineCx q).att fun x => (markedSpineLoop q x).1
  att_isLoop := by
    rintro (f | x)
    · exact (markedSpineCx q).att_isLoop f
    · grind

def cappedSpineTree : SpanningTree (cappedSpineCx q) where
  root := (markedSpineTree q).root
  ht := (markedSpineTree q).ht
  isTree := (markedSpineTree q).isTree
  up := (markedSpineTree q).up
  ht_root := (markedSpineTree q).ht_root
  ht_eq_zero := (markedSpineTree q).ht_eq_zero
  up_src := (markedSpineTree q).up_src
  up_ht := (markedSpineTree q).up_ht
  isTree_iff := (markedSpineTree q).isTree_iff

/-- The capped presentation is precisely the cell presentation of the capped complex. -/
theorem cappedSpineTree_rel :
    SpanningTree.treeRel (cappedSpineTree q) = cappedSpinePresentation q := by
  funext f
  cases f <;> rfl

def cappedSpineIncl : Hom (markedSpineCx q) (cappedSpineCx q) where
  onV := id
  onE := id
  onF := Sum.inl
  src_onE _ := rfl
  tgt_onE _ := rfl
  base_onF _ := rfl
  att_onF f := by
    aesop

/-! The actual surviving-spine marking contracts in the full cube quotient. -/

def oldToFullCube :
    Hom (orderCx (QOld (cmpRel (GenusVertex q))))
      (orderCx (QCube (cmpRel (GenusVertex q)))) :=
  orderCxMap Subtype.val fun _ _ h => h

def markedSpineToFullCube :=
  Hom.comp (oldToFullCube q)
    (Hom.comp (genusSpineToOld q) (componentIncl (genusSpineCx q) (spineBase q)))

/-- The constructed map sends each actual capping loop to a null-homotopic loop. -/
theorem markedSpineToFullCube_mark_null x :
    Htpy (orderCx (QCube (cmpRel (GenusVertex q))))
      ((markedSpineToFullCube q).onV (markedSpineBase q))
      ((markedSpineToFullCube q).onV (markedSpineBase q))
      (mapPath (markedSpineToFullCube q) (markedSpineLoop q x).1) [] := by
  have h := mapPath_htpy (oldToFullCube q) (spineMarkedLoop_toOld_htpy q x)
  have hf := surfaceFullCube_loop_null (cmpRel (GenusVertex q))
    (isPath_gSig q (x.1.val, x.2))
  have he : mapPath (oldToFullCube q)
      (mapPath (surfCx (cmpRel (GenusVertex q))) (gSig q (x.1.val, x.2))) =
      mapPath (orderCxMap (surfaceFullCube (cmpRel (GenusVertex q)))
        (surfaceFullCube_monotone _)) (gSig q (x.1.val, x.2)) := rfl
  erw [he] at h
  have hh := h.trans hf
  unfold markedSpineToFullCube
  erw [← mapPath_comp, ← mapPath_comp, markedSpineLoop_inclusion]
  exact hh

def spineFreeToFullCube :=
  (pi1Map (markedSpineToFullCube q) (markedSpineTree q).root).comp
    (SpanningTree.freeToPi1 (markedSpineTree q))

/-- All actual capped presentation relators die in the full cube quotient. -/
theorem spineFreeToFullCube_capped_rel
    m :
    spineFreeToFullCube q (cappedSpinePresentation q m) = 1 := by
  cases m with
  | inl f =>
      change pi1Map (markedSpineToFullCube q) _
        (SpanningTree.freeToPi1 (markedSpineTree q)
          (SpanningTree.treeRel (markedSpineTree q) f)) = 1
      simp [SpanningTree.freeToPi1_treeRel]
  | inr x =>
      change pi1Map (markedSpineToFullCube q) _
        (SpanningTree.freeToPi1 (markedSpineTree q)
          (SpanningTree.pathWord (markedSpineTree q) (markedSpineLoop q x).1)) = 1
      erw [SpanningTree.freeToPi1_pathWord _ (markedSpineLoop q x).2]
      change pi1Map (markedSpineToFullCube q) _
        (pi1Conj ((markedSpineTree q).treePath_isPath (markedSpineBase q))
          (Pi1.mk (markedSpineLoop q x))) = 1
      erw [pi1Map_pi1Conj]
      have hz : pi1Map (markedSpineToFullCube q) (markedSpineBase q)
          (Pi1.mk (markedSpineLoop q x)) = 1 :=
        Quotient.sound (markedSpineToFullCube_mark_null q x)
      simp_all

/-- The genuine capped presentation maps to the full-cube fundamental group. -/
def cappedPresentationToFullCube :
    PresGroup (cappedSpinePresentation q) →*
      Pi1 (orderCx (QCube (cmpRel (GenusVertex q))))
        ((markedSpineToFullCube q).onV (markedSpineTree q).root) :=
  QuotientGroup.lift _ (spineFreeToFullCube q) (by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨m, rfl⟩
    exact spineFreeToFullCube_capped_rel q m)

@[simp] theorem cappedPresentationToFullCube_mk w :
    cappedPresentationToFullCube q (QuotientGroup.mk w) = spineFreeToFullCube q w := rfl

theorem genusSpineToTruncated_pi1_surjective :
    Function.Surjective (pi1Map (genusSpineToTruncated q) (spineBase q)) := by
  rintro ⟨p⟩
  obtain ⟨r, hr, hrB, hh⟩ := (genus_spine_reduction q).loops
    (spineBase q).1 p.1 (spineBase q).2 p.2 (fun _ _ => ⟨trivial, trivial⟩)
  let lifted : Loop (orderCx (GenusSpineCell q)) (spineBase q) :=
    ⟨liftPathIn r hrB, isPath_liftPathIn r hrB (spineBase q).2 (spineBase q).2 hr⟩
  refine ⟨(strictOrderPi1Equiv (P := GenusSpineCell q) (spineBase q)).symm (Pi1.mk lifted), ?_⟩
  rw [genusSpineToTruncated_pi1_factor_weak, MulEquiv.apply_symm_apply]
  apply Quotient.sound
  change Htpy (orderCx (GenusTruncatedCell q)) (spineBase q).1 (spineBase q).1
    (mapPath (subposetHom fun c => c ∈ genusSpineCellSet q) (liftPathIn r hrB)) p.1
  rw [mapPath_liftPathIn]
  exact hh.symm

theorem genusSpineToOld_pi1_surjective :
    Function.Surjective (pi1Map (genusSpineToOld q) (spineBase q)) := by
  intro z
  obtain ⟨v, hv⟩ := truncatedRetraction_pi1_surjective_at
    ((genusSpineToTruncated q).onV (spineBase q)) z
  obtain ⟨w, hw⟩ := genusSpineToTruncated_pi1_surjective q v
  exact ⟨w, by simp_all [genusSpine_pi1_factor]⟩

def genusSpineToOldPi1Equiv :=
  MulEquiv.ofBijective (pi1Map (genusSpineToOld q) (spineBase q))
    ⟨genusSpineToOld_pi1_injective q, genusSpineToOld_pi1_surjective q⟩

/-! Concrete cap fillings split into an old-block marking correction and a positive cone fan. -/

/-- Restoring the corner does not turn an old face's first vertex into that corner. -/
theorem oldToFullCube_face_ne_corner
    f :
    ((oldToFullCube q).onF f).1.1 ≠ positiveCorner (cmpRel (GenusVertex q)) := by
  intro h
  apply f.1.1.2
  exact ⟨congrArg QCube.spx h, congrArg QCube.sgn h⟩

/-! The actual old-spine chain image avoids the removed positive vertex. -/

theorem markedSpineToFullCube_face_avoids_origin f :
    ¬ (((markedSpineToFullCube q).onF f).1.1.spx = ∅ ∧
      ((markedSpineToFullCube q).onF f).1.1.sgn = 0) :=
  (genusSpineCellToOld q f.1.1.1).2

theorem markedSpineToFullCube_chain_avoids_origin d
    t
    (ht : t ∈ (chain2 (markedSpineToFullCube q) d).support) :
    ¬ (t.1.1.spx = ∅ ∧ t.1.1.sgn = 0) := by
  change t ∈ (Finsupp.mapDomain (markedSpineToFullCube q).onF d).support at ht
  obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support ht)
  exact markedSpineToFullCube_face_avoids_origin q f

/-- Normalization creates no coefficient at a flag through the removed positive vertex. -/
theorem markedSpineToFullCube_normalized_zero_at_origin d
    t
    (ht : t.1.1.spx = ∅ ∧ t.1.1.sgn = 0) :
    normalizeOrdChain2 (chain2 (markedSpineToFullCube q) d) t = 0 := by
  erw [normalizeOrdChain2, Finsupp.linearCombination_apply, Finsupp.sum_apply]
  apply Finset.sum_eq_zero
  intro a ha
  have hn : normalizeOrdTriangle a t = 0 := by
    unfold normalizeOrdTriangle
    split_ifs with h
    · by_cases he : ⟨a.1, h⟩ = t
      · have hfirst := congrArg (fun x : StrictOrdTri (QCube (cmpRel (GenusVertex q))) =>
          x.1.1) he
        change a.1.1 = t.1.1 at hfirst
        have hnot := markedSpineToFullCube_chain_avoids_origin q d a ha
        erw [hfirst] at hnot
        exact False.elim (hnot ht)
      · simp [he]
    · simp
  change (((chain2 (markedSpineToFullCube q) d) a) • normalizeOrdTriangle a) t = 0
  erw [Finsupp.smul_apply, hn, smul_zero]

end

open RACG Mirror Comb Nerve
variable (q : ℕ) [NeZero q] {P : Type} [PartialOrder P]

section
variable {f : P → GenusTruncatedCell q}

/-! A covered two-dimensional spine has no nonzero two-chain bounding in its block. -/

theorem genus_covered_spine_three_flags_empty (hf : IsPosetCover f) :
    IsEmpty (StrictOrdTet {p : P // f p ∈ genusSpineCellSet q}) := by
  refine ⟨fun t => ?_⟩
  have h01 := truncatedCellDimension_strictMono (hf.strictMono t.2.1)
  have h12 := truncatedCellDimension_strictMono (hf.strictMono t.2.2.1)
  have h23 := truncatedCellDimension_strictMono (hf.strictMono t.2.2.2)
  have hmax := genusSpineCell_dimension_le_two q ⟨f t.1.2.2.2.1, t.1.2.2.2.2⟩
  grind

/-- A filling in the entire covering block is reflected to its actual spine;
normalization then makes it zero because that spine has no three-flags.
The input is an actual boundary, with no asphericity or relative-homology premise. -/
theorem genus_covered_spine_chain_zero_of_boundary (hf : IsPosetCover f)
    (c : StrictOrdTri {p : P // f p ∈ genusSpineCellSet q} →₀ ℤ)
    (hbound : ∃ y ∈ Inc P, Nerve.bdry y =
      cmap (Subtype.val : {p : P // f p ∈ genusSpineCellSet q} → P)
        (ordNerveChain2 (ordStrictInclusion2 c))) : c = 0 := by
  let B := fun p : P => f p ∈ genusSpineCellSet q
  let z := ordNerveChain2 (ordStrictInclusion2 c)
  have hz : z ∈ Inc {p : P // B p} := ordNerveChain2_mem_inc _
  have hd : lengthProjection 3 (cmap Subtype.val z) =
      cmap Subtype.val z := by
    rw [lengthProjection_cmap, ordNerveChain2_lengthProjection]
  have hbound' : ∃ y ∈ IncOn fun _ : P => True, Nerve.bdry y = cmap Subtype.val z := by
    obtain ⟨y, hy, hdy⟩ := hbound
    refine ⟨y, ?_, hdy⟩
    simpa only [cmap_id] using
      cmap_mem_incOn_of_maps monotone_id (fun _ => True.intro) hy
  obtain ⟨y, hy, hdy⟩ := ((genus_spine_reduction q).covers hf).2
    _ (cmap_val_mem_incOn B hz) hd hbound'
  have hne : ∃ p : P, B p := by
    obtain ⟨p, hp⟩ := hf.surj (spineBase q).1
    refine ⟨p, ?_⟩
    change f p ∈ genusSpineCellSet q
    rw [hp]
    exact (spineBase q).2
  obtain ⟨b, hb, hby⟩ := exists_preimage_of_mem_incOn B hy
  have hdb : Nerve.bdry b = z := by
    apply cmap_val_injective B hne
    rw [cmap_bdry, hby]
    exact hdy
  have he : ordBoundary3 (decodeOrdNerve3 b) = ordStrictInclusion2 c := by
    apply ordNerveChain2_injective
    rw [ordNerveChain2_ordBoundary3, ordNerveChain3_decode hb,
      ← lengthProjection_bdry, hdb, ordNerveChain2_lengthProjection]
  haveI := genus_covered_spine_three_flags_empty q hf
  have hzero : normalizeOrdChain3 (decodeOrdNerve3 b) = 0 := by
    ext t
    exact isEmptyElim t
  have hn := congrArg normalizeOrdChain2 he
  rw [normalizeOrdChain2_ordBoundary3, hzero, map_zero] at hn
  have hi := normalizeOrdChain2_inclusion c
  exact (hn.trans hi).symm

end

variable (f : P → QOld (cmpRel (GenusVertex q)))

/-! Actual covered-spine cycles are detected in the old cubical block. -/

abbrev OldCoveredSpine :=
  {p : TruncatedCover f // truncatedCoverProjection f p ∈ genusSpineCellSet q}

def oldCoveredSpineToOld (p : OldCoveredSpine q f) : P := truncatedCoverRetraction f p.1

theorem oldCoveredSpineToOld_monotone : Monotone (oldCoveredSpineToOld q f) :=
  fun _ _ h => h.1

/-- The comparison is constructed in the pullback of the actual covering.
It detects a boundary after projecting to old cells, without assuming an
isomorphism of covered chain complexes. -/
theorem genus_old_cover_spine_chain_zero_of_boundary (hf : IsPosetCover f)
    (c : StrictOrdTri (OldCoveredSpine q f) →₀ ℤ)
    (hc : Comb.bdry2 (strictOrderCx (OldCoveredSpine q f)) c = 0)
    (hbound : ∃ y ∈ Inc P, Nerve.bdry y =
      cmap (oldCoveredSpineToOld q f) (ordNerveChain2 (ordStrictInclusion2 c))) : c = 0 := by
  have hp := truncatedCoverProjection_isPosetCover f hf
  refine genus_covered_spine_chain_zero_of_boundary q hp c ?_
  let z := cmap (Subtype.val : OldCoveredSpine q f → TruncatedCover f)
    (ordNerveChain2 (ordStrictInclusion2 c))
  have hz : z ∈ Inc (TruncatedCover f) :=
    cmap_mem_inc_of_monotone (f := (Subtype.val : OldCoveredSpine q f → TruncatedCover f))
      (fun _ _ h => h) (ordNerveChain2_mem_inc _)
  have hweak : Comb.bdry2 (orderCx (OldCoveredSpine q f)) (ordStrictInclusion2 c) = 0 := by
    change Comb.bdry2 _ (chain2 (strictOrderIncl _) c) = 0
    rw [bdry2_chain2, hc, map_zero]
  have hcyc : Nerve.bdry z = 0 := by
    rw [← cmap_bdry, (ordNerveChain2_cycle_iff _).mpr hweak, map_zero]
  apply truncatedCoverRetraction_reflects_boundaries f hf.mono z hz hcyc
  obtain ⟨y, hy, hb⟩ := hbound
  exact ⟨y, hy, hb.trans (cmap_comp Subtype.val (truncatedCoverRetraction f) _).symm⟩

/-! Actual chain generation and reference-filling adjustment in every old-cell
cover. -/

/-- Every homogeneous old-cover two-cycle is represented by an actual cycle on
the actual covered spine, modulo an actual increasing three-boundary. -/
theorem genus_old_cover_spine_nerve_generation (hf : IsPosetCover f)
    z (hz : z ∈ Inc P) (hd : lengthProjection 3 z = z)
    (hcyc : Nerve.bdry z = 0) :
    ∃ c ∈ Inc (OldCoveredSpine q f), lengthProjection 3 c = c ∧
      Nerve.bdry c = 0 ∧ ∃ y ∈ Inc P,
        z = cmap (oldCoveredSpineToOld q f) c + Nerve.bdry y := by
  let B := fun p : TruncatedCover f => truncatedCoverProjection f p ∈ genusSpineCellSet q
  let s := truncatedCoverSection f
  let r := truncatedCoverRetraction f
  let z' := cmap s z
  have hs := truncatedCoverSection_monotone f hf.mono
  have hr := posetPullbackOriginal_monotone f truncatedCellRetraction
  have hz' : z' ∈ IncOn fun _ : TruncatedCover f => True :=
    cmap_mem_incOn_of_maps hs (fun _ => True.intro) hz
  have hd' : lengthProjection 3 z' = z' := by
    erw [lengthProjection_cmap, hd]
  have hcyc' : Nerve.bdry z' = 0 := by
    erw [← cmap_bdry, hcyc, map_zero]
  obtain ⟨c₀, hc₀, y₀, hy₀, hcc₀, he₀⟩ :=
    ((genus_spine_reduction q).covers (truncatedCoverProjection_isPosetCover f hf)).1
      z' hz' hd' hcyc'
  let b := lengthProjection 3 c₀
  let y := lengthProjection 4 y₀
  have hb : b ∈ IncOn B := lengthProjection_mem_incOn _ hc₀
  have hy : y ∈ Inc (TruncatedCover f) :=
    lengthProjection_mem_inc _ (incOn_le_inc _ hy₀)
  have hbd : lengthProjection 3 b = b := lengthProjection_idempotent ..
  have hbc : Nerve.bdry b = 0 := by
    erw [← lengthProjection_bdry, hcc₀, map_zero]
  have he : z' = b + Nerve.bdry y := by
    erw [← hd', he₀, map_add, lengthProjection_bdry]
  have hne : ∃ p : TruncatedCover f, B p := by
    obtain ⟨p, hp⟩ := (truncatedCoverProjection_isPosetCover f hf).surj (spineBase q).1
    refine ⟨p, ?_⟩
    change truncatedCoverProjection f p ∈ genusSpineCellSet q
    erw [hp]
    exact (spineBase q).2
  obtain ⟨c, hc, hcb⟩ := exists_preimage_of_mem_incOn B hb
  have hcd : lengthProjection 3 c = c := by
    apply cmap_val_injective B hne
    erw [← lengthProjection_cmap, hcb, hbd]
  have hcc : Nerve.bdry c = 0 := by
    apply cmap_val_injective B hne
    erw [cmap_bdry, hcb, hbc, map_zero]
  refine ⟨c, hc, hcd, hcc, cmap r y, cmap_mem_inc_of_monotone hr hy, ?_⟩
  have hp := congrArg (cmap r) he
  have hreturn : cmap r z' = z := by
    erw [cmap_comp]
    change cmap id z = z
    exact cmap_id z
  erw [hreturn, map_add, cmap_bdry, ← hcb, cmap_comp] at hp
  exact hp

/-- The preceding geometric representative can be made strictly cellular.
Degenerate flags are removed with the explicit normalization three-chain. -/
theorem genus_old_cover_spine_cycle_generation (hf : IsPosetCover f)
    z (hz : z ∈ Inc P) (hd : lengthProjection 3 z = z)
    (hcyc : Nerve.bdry z = 0) :
    ∃ c : StrictOrdTri (OldCoveredSpine q f) →₀ ℤ,
      Comb.bdry2 (strictOrderCx (OldCoveredSpine q f)) c = 0 ∧
      ∃ y ∈ Inc P, z = cmap (oldCoveredSpineToOld q f)
        (ordNerveChain2 (ordStrictInclusion2 c)) + Nerve.bdry y := by
  obtain ⟨b, hb, hbd, hbc, y, hy, he⟩ :=
    genus_old_cover_spine_nerve_generation q f hf z hz hd hcyc
  let a := decodeOrdNerve2 b
  have ha : ordNerveChain2 a = b := by
    erw [ordNerveChain2_decode hb, hbd]
  have hac :=
    (ordNerveChain2_cycle_iff a).mp (by erw [ha]; exact hbc)
  let w := ordNerveChain3 (ordNormalizationHomotopy2 a)
  have hw : w ∈ Inc (OldCoveredSpine q f) := ordNerveChain3_mem_inc _
  have hwb : b - ordNerveChain2 (ordStrictInclusion2 (normalizeOrdChain2 a)) =
      Nerve.bdry w := by
    erw [← ha]
    exact ordNerve_normalization_cycle a hac
  let g := oldCoveredSpineToOld q f
  have hg := oldCoveredSpineToOld_monotone q f
  refine ⟨normalizeOrdChain2 a, normalizeOrdChain2_cycle a hac,
    cmap g w + y, (Inc _).add_mem (cmap_mem_inc_of_monotone hg hw) hy, ?_⟩
  erw [map_add, ← cmap_bdry, ← hwb, map_sub, he]
  abel

/-- Any spine filling can be adjusted by an actual spine cycle so that its
old-cover realization represents a prescribed geometric filling of the same
boundary. This is the normalization needed when choosing the marked reference
filling before arbitrary substitutions. -/
theorem genus_old_cover_spine_adjust_filling (hf : IsPosetCover f)
    d
    z (hz : z ∈ Inc P) (hd : lengthProjection 3 z = z)
    (hb : Nerve.bdry z = Nerve.bdry (cmap (oldCoveredSpineToOld q f)
      (ordNerveChain2 (ordStrictInclusion2 d)))) :
    ∃ d' : StrictOrdTri (OldCoveredSpine q f) →₀ ℤ,
      Comb.bdry2 (strictOrderCx (OldCoveredSpine q f)) d' =
        Comb.bdry2 (strictOrderCx (OldCoveredSpine q f)) d ∧
      ∃ y ∈ Inc P, z = cmap (oldCoveredSpineToOld q f)
        (ordNerveChain2 (ordStrictInclusion2 d')) + Nerve.bdry y := by
  let g := oldCoveredSpineToOld q f
  let b := cmap g (ordNerveChain2 (ordStrictInclusion2 d))
  have hbi : b ∈ Inc P := cmap_mem_inc_of_monotone
    (oldCoveredSpineToOld_monotone q f) (ordNerveChain2_mem_inc _)
  have hbd : lengthProjection 3 b = b := by
    erw [lengthProjection_cmap, ordNerveChain2_lengthProjection]
  have hzd : lengthProjection 3 (z - b) = z - b := by
    erw [map_sub, hd, hbd]
  have hzc : Nerve.bdry (z - b) = 0 := by
    erw [map_sub, hb, sub_self]
  obtain ⟨c, hc, y, hy, he⟩ := genus_old_cover_spine_cycle_generation q f hf
    (z - b) ((Inc _).sub_mem hz hbi) hzd hzc
  refine ⟨d + c, ?_, y, hy, ?_⟩
  · erw [map_add, hc, add_zero]
  · simp only [map_add]
    have he' := congrArg (fun x : Ch P => x + b) he
    simp only [sub_add_cancel] at he'
    erw [he']
    dsimp only [b]
    abel

end FiniteChains.Davis.Genus
