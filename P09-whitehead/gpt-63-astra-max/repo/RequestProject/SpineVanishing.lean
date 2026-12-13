module

public import RequestProject.CubicalChains
public import RequestProject.SpineCorrections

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

/-! Comparison of the controlled and chosen cap fillings modulo actual three-boundaries. -/

theorem rootedBaseCapFilling_hurewicz_eq x :
    hurewicz _ ((markedSpineToFullCube q).onV (markedSpineTree q).root)
      (rootedBaseCapFilling q x) =
    hurewicz _ (fullCubeMarkBase q) (fullCubeBaseCapChain q x) := by
  have haux a
      ha :
      hurewicz _ a (fullCubeCoverCapChain q x (UV.base (orderCx (QCube (cmpRel (GenusVertex q)))) a) ha) =
        hurewicz _ (fullCubeMarkBase q) (fullCubeBaseCapChain q x) := by
    have he : a = fullCubeMarkBase q := ha
    subst a
    rfl
  unfold rootedBaseCapFilling SpanningTree.mappedTreeReference
  simp only [← markedSpineTree_root, SpanningTree.treePath_root, mapPath,
    List.map_nil, extendList_nil]
  exact haux ..

theorem chosenCap_controlled_difference_boundary3 x :
    ∃ y : OrdTet (QCube (cmpRel (GenusVertex q))) →₀ ℤ,
      ordBoundary3 y = hurewicz _ (fullCubeMarkBase q) (fullCubeBaseCapChain q x) -
        hurewicz _ (fullCubeMarkBase q) (controlledCoverCap q x) := by
  apply projected_fillings_difference_boundary3
  erw [fullCubeBaseCapChain, fullCubeCoverCapChain_boundary, controlledCoverCap_boundary]

theorem rootedCap_controlled_difference_boundary3 x :
    ∃ y : OrdTet (QCube (cmpRel (GenusVertex q))) →₀ ℤ,
      ordBoundary3 y = rootedAugmentedFace q (.inr x) -
        hurewicz _ (fullCubeMarkBase q) (controlledCoverCap q x) := by
  change ∃ y, ordBoundary3 y =
    hurewicz _ ((markedSpineToFullCube q).onV (markedSpineTree q).root)
      (rootedBaseCapFilling q x) - _
  erw [rootedBaseCapFilling_hurewicz_eq]
  exact chosenCap_controlled_difference_boundary3 q x

def controlledAugmentedFace : (cappedSpineCx q).F →
    (orderCx (QCube (cmpRel (GenusVertex q)))).F →₀ ℤ
  | .inl f => Finsupp.single ((markedSpineToFullCube q).onF f) 1
  | .inr x => hurewicz _ (fullCubeMarkBase q) (controlledCoverCap q x)

def controlledAugmentedChain2 :=
  Finsupp.linearCombination ℤ (controlledAugmentedFace q)

/-- Replacing all chosen cap fillings by controlled fillings changes the comparison
only by an ordinary three-boundary. -/
theorem augmentedComparison_difference_boundary3 c :
    ∃ y : OrdTet (QCube (cmpRel (GenusVertex q))) →₀ ℤ,
      ordBoundary3 y = rootedAugmentedChain2 q c - controlledAugmentedChain2 q c := by
  induction c using Finsupp.induction_linear with
  | zero => exact ⟨0, by simp⟩
  | add c d hc hd =>
      obtain ⟨y, hy⟩ := hc
      obtain ⟨z, hz⟩ := hd
      refine ⟨y + z, ?_⟩
      erw [map_add, hy, hz, map_add, map_add]
      abel
  | single f n =>
      obtain f | x := f
      · refine ⟨0, ?_⟩
        simp [rootedAugmentedChain2, controlledAugmentedChain2,
          rootedAugmentedFace, controlledAugmentedFace]
      · obtain ⟨y, hy⟩ := rootedCap_controlled_difference_boundary3 q x
        refine ⟨n • y, ?_⟩
        erw [map_smul, hy, rootedAugmentedChain2, controlledAugmentedChain2,
          Finsupp.linearCombination_single, Finsupp.linearCombination_single, smul_sub]
        rfl

/-- The controlled comparison of every actual capped-cover cycle is a three-boundary. -/
theorem controlledAugmentedCycle_boundary3 c
    (hc : Comb.bdry2 (cappedTreeCover q) c = 0) :
    ∃ y : OrdTet (QCube (cmpRel (GenusVertex q))) →₀ ℤ,
      ordBoundary3 y = controlledAugmentedChain2 q (Finsupp.mapDomain Prod.snd c) := by
  obtain ⟨y, hy⟩ := rootedAugmentedCycle_boundary3 q c hc
  obtain ⟨z, hz⟩ := augmentedComparison_difference_boundary3 q
    (Finsupp.mapDomain Prod.snd c)
  refine ⟨y - z, ?_⟩
  simp_all

/-! Cap coefficients of actual capped-cover cycles bound on the actual genus surface. -/

theorem cornerSurfaceChain2_oldToFullCube
    c :
    cornerSurfaceChain2 (cmpRel (GenusVertex q)) (chain2 (oldToFullCube q) c) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp_all
  | single f n =>
      have hn := oldToFullCube_face_ne_corner q f
      change chain1 (cornerSurfaceMap _) (cornerChain2 (positiveCorner _)
        (Finsupp.mapDomain (oldToFullCube q).onF (Finsupp.single f n))) = 0
      simp_all [cornerChain2, cornerTriangleEdge]

theorem cornerSurfaceChain2_controlledCoverCap x :
    cornerSurfaceChain2 (cmpRel (GenusVertex q))
      (hurewicz _ (fullCubeMarkBase q) (controlledCoverCap q x)) =
        pathChain (gSig q (x.1.val, x.2)) := by
  simp [controlledCoverCap_hurewicz, cornerSurfaceChain2_oldToFullCube, cornerSurfaceChain2_surfaceCornerFan]

def capSurfaceFace : (cappedSpineCx q).F →
    (orderCx (NeSpx (cmpRel (GenusVertex q)))).E →₀ ℤ
  | .inl _ => 0
  | .inr x => pathChain (gSig q (x.1.val, x.2))

def capSurfaceChain2 :=
  Finsupp.linearCombination ℤ (capSurfaceFace q)

theorem cornerSurfaceChain2_controlledAugmentedChain2 c :
    cornerSurfaceChain2 (cmpRel (GenusVertex q)) (controlledAugmentedChain2 q c) =
      capSurfaceChain2 q c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => erw [map_add, map_add, map_add, hc, hd]
  | single f n =>
      erw [controlledAugmentedChain2, Finsupp.linearCombination_single, map_smul,
        capSurfaceChain2, Finsupp.linearCombination_single]
      apply congrArg (n • ·)
      obtain f | x := f
      · change cornerSurfaceChain2 _ (Finsupp.single ((markedSpineToFullCube q).onF f) 1) = 0
        have h := cornerSurfaceChain2_oldToFullCube q
          (Finsupp.single (((genusSpineToOld q).comp (componentIncl (genusSpineCx q) (spineBase q))).onF f) 1)
        change cornerSurfaceChain2 _ (Finsupp.mapDomain (oldToFullCube q).onF
          (Finsupp.single (((genusSpineToOld q).comp
            (componentIncl (genusSpineCx q) (spineBase q))).onF f) 1)) = 0 at h
        erw [Finsupp.mapDomain_single] at h
        exact h
      · exact cornerSurfaceChain2_controlledCoverCap q x

/-- The actual augmented capping loops of every capped-cover cycle form a surface boundary. -/
theorem capSurfaceCycle_boundary c
    (hc : Comb.bdry2 (cappedTreeCover q) c = 0) :
    ∃ d : (orderCx (NeSpx (cmpRel (GenusVertex q)))).F →₀ ℤ,
      Comb.bdry2 _ d = capSurfaceChain2 q (Finsupp.mapDomain Prod.snd c) := by
  obtain ⟨y, hy⟩ := controlledAugmentedCycle_boundary3 q c hc
  refine ⟨-cornerSurfaceChain3 _ y, ?_⟩
  erw [map_neg, ← cornerSurfaceChain2_ordBoundary3, hy,
    cornerSurfaceChain2_controlledAugmentedChain2]

end

section

open RACG Mirror Comb PresModel
variable (q : ℕ) [NeZero q]

/-! Explicit integral characters separating the actual genus marking loops. -/

def characterRel : Empty ⊕ PUnit → FreeGroup (ℕ × Bool) := fun _ => 1

def characterA (h : ℕ) := (h, false)

def characterB (h : ℕ) := (h, true)

def characterGen (x : ℕ × Bool) : Multiplicative ((ℕ × Bool) →₀ ℤ) :=
  Multiplicative.ofAdd (Finsupp.single x 1)

omit [NeZero q] in
theorem characterRel_read j :
    wordVal characterGen (genusW characterRel characterA characterB q j) = 1 := by
  obtain j | j := j
  · exact j.elim
  · erw [genusW_inr, wordVal, mk_surfWord, map_commWord]
    simp [commWord]

def surfaceCharacterCocycle :=
  (presCoc (genusW characterRel characterA characterB q) characterGen
    (characterRel_read q)).pullback
      (genusAtt characterRel characterA characterB q)
      (genusAtt characterRel characterA characterB q).monotone

/-- This explicit surface cocycle evaluates each actual marking to its distinct basis vector. -/
theorem surfaceCharacterCocycle_gSig (x : Fin q × Bool) :
    (surfaceCharacterCocycle q).readPath (gSig q (x.1.val, x.2)) =
      Multiplicative.ofAdd (Finsupp.single (x.1.val, x.2) (1 : ℤ)) := by
  erw [surfaceCharacterCocycle, OrdCocycle.pullback_readPath]
  have h := (presCoc (genusW characterRel characterA characterB q) characterGen
    (characterRel_read q)).readPath_htpy
      (genus_hread characterRel characterA characterB q PUnit.unit.{1} (x.1.val, x.2))
  simp only [List.nil_append, revPath_nil, List.append_nil] at h
  erw [h]
  have hl : genusLw characterA characterB q PUnit.unit.{1} (x.1.val, x.2) =
      [((x.1.val, x.2), true)] := by
    obtain ⟨i, b⟩ := x
    cases b <;>
      simp [genusLw, sLet, Nat.mod_eq_of_lt i.isLt, characterA, characterB,
        show (4 * i.val + 1) / 4 = i.val from by omega]
  erw [hl]
  change reading _ characterGen (characterRel_read q) (genClass _ (x.1.val, x.2)) = _
  exact reading_genClass _ _ _ _

/-- Evaluating this character extracts precisely the coefficient of each actual cap face. -/
theorem surfaceCharacter_capSurfaceChain2 c
    x :
    (surfaceCharacterCocycle q).chain1 (capSurfaceChain2 q c) (x.1.val, x.2) =
      c (.inr x) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd =>
      erw [map_add, map_add, Finsupp.add_apply, hc, hd, Finsupp.add_apply]
  | single f n =>
      erw [capSurfaceChain2, Finsupp.linearCombination_single, LinearMap.map_smul]
      obtain f | z := f
      · simp [capSurfaceFace]
      · change (n • (surfaceCharacterCocycle q).chain1
          (pathChain (gSig q (z.1.val, z.2)))) (x.1.val, x.2) = _
        erw [OrdCocycle.chain1_pathChain, surfaceCharacterCocycle_gSig]
        change (n • Finsupp.single (z.1.val, z.2) 1) (x.1.val, x.2) =
          (Finsupp.single (Sum.inr z) n) (Sum.inr x)
        simp [Finsupp.single_apply, Prod.ext_iff, Fin.ext_iff]

/-- Every actual capped-cover cycle has zero augmented coefficient on every cap face. -/
theorem cappedCoverCycle_cap_augmentation_zero c
    (hc : Comb.bdry2 (cappedTreeCover q) c = 0) x :
    Finsupp.mapDomain Prod.snd c (.inr x) = 0 := by
  obtain ⟨d, hd⟩ := capSurfaceCycle_boundary q c hc
  have h := (surfaceCharacterCocycle q).chain1_bdry2 d
  erw [hd] at h
  have he := congrArg (fun z : (ℕ × Bool) →₀ ℤ => z (x.1.val, x.2)) h
  simpa only [surfaceCharacter_capSurfaceChain2, Finsupp.zero_apply] using he

end

section

open RACG Mirror Comb
variable (q : ℕ) [NeZero q]

/-! Reduction of capped-cover augmentation to actual old spine faces. -/

theorem exists_oldFaceChain_of_caps_zero c
    (hc : ∀ x : Fin q × Bool, c (.inr x) = 0) :
    ∃ d : (markedSpineCx q).F →₀ ℤ, Finsupp.mapDomain Sum.inl d = c := by
  refine ⟨c.comapDomain Sum.inl Sum.inl_injective.injOn, ?_⟩
  apply Finsupp.mapDomain_comapDomain _ Sum.inl_injective
  intro f hf
  obtain f | x := f
  · simp
  · exact False.elim ((Finsupp.mem_support_iff.mp hf) (hc x))

theorem controlledAugmentedChain2_old d :
    controlledAugmentedChain2 q (Finsupp.mapDomain Sum.inl d) =
      chain2 (markedSpineToFullCube q) d := by
  induction d using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp_all [Finsupp.mapDomain_add, map_add]
  | single f n =>
      erw [Finsupp.mapDomain_single, controlledAugmentedChain2,
        Finsupp.linearCombination_single]
      change n • Finsupp.single ((markedSpineToFullCube q).onF f) 1 =
        Finsupp.mapDomain (markedSpineToFullCube q).onF (Finsupp.single f n)
      simp

/-- Every actual capped-cover cycle augments entirely into old spine faces, whose
full-cube image is an actual ordinary three-boundary. -/
theorem cappedCoverCycle_old_augmentation c
    (hc : Comb.bdry2 (cappedTreeCover q) c = 0) :
    ∃ d : (markedSpineCx q).F →₀ ℤ,
      Finsupp.mapDomain Sum.inl d = Finsupp.mapDomain Prod.snd c ∧
      ∃ y : OrdTet (QCube (cmpRel (GenusVertex q))) →₀ ℤ,
        ordBoundary3 y = chain2 (markedSpineToFullCube q) d := by
  obtain ⟨d, hd⟩ := exists_oldFaceChain_of_caps_zero q (Finsupp.mapDomain Prod.snd c)
    (cappedCoverCycle_cap_augmentation_zero q c hc)
  obtain ⟨y, hy⟩ := controlledAugmentedCycle_boundary3 q c hc
  refine ⟨d, hd, y, ?_⟩
  erw [← hd, controlledAugmentedChain2_old] at hy
  exact hy

theorem cappedCoverCycle_old_augmentation_cycle c
    (hc : Comb.bdry2 (cappedTreeCover q) c = 0) :
    ∃ d : (markedSpineCx q).F →₀ ℤ,
      Finsupp.mapDomain Sum.inl d = Finsupp.mapDomain Prod.snd c ∧
      Comb.bdry2 (markedSpineCx q) d = 0 ∧
      ∃ y : OrdTet (QCube (cmpRel (GenusVertex q))) →₀ ℤ,
        ordBoundary3 y = chain2 (markedSpineToFullCube q) d := by
  obtain ⟨d, hd, y, hy⟩ := cappedCoverCycle_old_augmentation q c hc
  have hp : Comb.bdry2 (cappedSpineCx q) (Finsupp.mapDomain Prod.snd c) = 0 := by
    let f : Hom (cappedTreeCover q) (cappedSpineCx q) :=
      SpanningTree.treeCoverProj (cappedSpineTree q) (relSub (cappedSpinePresentation q)) _
    change Comb.bdry2 (cappedSpineCx q) (chain2 f c) = 0
    erw [bdry2_chain2, hc, map_zero]
  erw [← hd] at hp
  change Comb.bdry2 (cappedSpineCx q) (chain2 (cappedSpineIncl q) d) = 0 at hp
  erw [bdry2_chain2] at hp
  have hzero : Comb.bdry2 (markedSpineCx q) d = 0 := by
    convert hp using 1 <;>
      simp only [chain1, cappedSpineIncl, Finsupp.lmapDomain_apply, Finsupp.mapDomain_id]
  exact ⟨d, hd, hzero, y, hy⟩

end

section

open RACG Mirror Comb ASC
variable (q : ℕ) [NeZero q]

/-! Actual genus cube boundaries vanish under the chosen geometric collapse. -/

theorem genus_threeCube_occurs_in_collapse
    (c : QThreeCube (cmpRel (GenusVertex q))) :
    ∃ f, (qCubeToCoordinate c.1, f) ∈ genusChainCollapse q := by
  apply (genusChainCollapse_isPairCollapse q).covers
  simpa [freeSet_qCubeToCoordinate] using ⟨genus_simplex_mem_faces q c.1.isSimplex, c.2⟩

theorem genus_truncated_three_boundary_collapse_zero
    (r : QThreeCube (cmpRel (GenusVertex q)) →₀ ℤ) :
    CollapseChain.cmap cubeBdry (genusChainCollapse q)
      (qThreeTruncatedCoordinateBoundary r) = 0 := by
  apply qThreeTruncatedBoundary_collapse_zero _ (genusChainCollapse_isChainCollapse q)
  intro c _
  exact genus_threeCube_occurs_in_collapse q c

/-- Every cut cell surviving the actual genus collapse has at most two vertices. -/
theorem genusSpine_cut_card_le_two σ
    (hσ : (Sum.inr σ) ∈ genusSpineCellSet q) : σ.1.card ≤ 2 := by
  have hmax := genus_chain_card_le_three q (genus_simplex_mem_faces q σ.2.2)
  by_contra hnot
  have hthree : σ.1.card = 3 := by omega
  have hremoved := genusChainCollapse_removes_cut_triangle q σ.1
    ⟨genus_simplex_mem_faces q σ.2.2, hthree⟩
  exact hσ.2 hremoved

/-- The actual surviving-spine comparison lands entirely in quotient cube dimension
at most two, including its retained cut cells. -/
theorem genusSpineCellToOld_dimension_le_two c :
    (genusSpineCellToOld q c).1.spx.card ≤ 2 := by
  cases hc : c.1 with
  | inl d =>
      have hd := c.2.1
      rw [hc] at hd
      simpa [genusSpineCellToOld, truncatedCellRetraction, hc, truncatedCellDimension] using hd
  | inr σ =>
      have hσ := c.2
      rw [hc] at hσ
      have hcard := genusSpine_cut_card_le_two q σ hσ
      simpa [genusSpineCellToOld, truncatedCellRetraction, hc, posQCube] using hcard

end

section

open RACG Mirror Comb
variable (q : ℕ) [NeZero q]

/-! The actual marked-spine image is supported in quotient cube dimension at most two. -/

theorem markedSpineToFullCube_face_dimension f :
    ((markedSpineToFullCube q).onF f).1.2.2.spx.card ≤ 2 :=
  genusSpineCellToOld_dimension_le_two q f.1.1.2.2

/-- Every actual finite old-spine face chain maps into full-cube triangles whose top
cube has dimension at most two. -/
theorem markedSpineToFullCube_chain_dimension d
    t
    (ht : t ∈ (chain2 (markedSpineToFullCube q) d).support) :
    t.1.2.2.spx.card ≤ 2 := by
  change t ∈ (Finsupp.mapDomain (markedSpineToFullCube q).onF d).support at ht
  obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support ht)
  exact markedSpineToFullCube_face_dimension q f

/-- Normalization preserves the actual maximum cube dimension of the marked-spine image. -/
theorem markedSpineToFullCube_normalized_dimension d
    t
    (ht : t ∈ (normalizeOrdChain2 (chain2 (markedSpineToFullCube q) d)).support) :
    t.1.2.2.spx.card ≤ 2 := by
  by_contra hdim
  have hzero : normalizeOrdChain2 (chain2 (markedSpineToFullCube q) d) t = 0 := by
    erw [normalizeOrdChain2, Finsupp.linearCombination_apply, Finsupp.sum_apply]
    apply Finset.sum_eq_zero
    intro a ha
    have hn : normalizeOrdTriangle a t = 0 := by
      unfold normalizeOrdTriangle
      split_ifs with h
      · by_cases he : ⟨a.1, h⟩ = t
        · have hd := markedSpineToFullCube_chain_dimension q d a ha
          have htop := congrArg (fun x : StrictOrdTri (QCube (cmpRel (GenusVertex q))) =>
            x.1.2.2) he
          change a.1.2.2 = t.1.2.2 at htop
          erw [htop] at hd
          exact False.elim (hdim hd)
        · simp [he]
      · simp
    change (((chain2 (markedSpineToFullCube q) d) a) • normalizeOrdTriangle a) t = 0
    erw [Finsupp.smul_apply, hn, smul_zero]
  exact Finsupp.mem_support_iff.mp ht hzero

/-! Recovered square coefficients occur only on actual surviving ordinary spine faces. -/

theorem markedSpineFace_top_dimension_two (f : (markedSpineCx q).F) :
    truncatedCellDimension f.1.1.2.2.1 = 2 := by
  have h01 := genusSpineCellDimension_strictMono q f.1.2.1
  have h12 := genusSpineCellDimension_strictMono q f.1.2.2
  change truncatedCellDimension f.1.1.1.1 < truncatedCellDimension f.1.1.2.1.1 at h01
  change truncatedCellDimension f.1.1.2.1.1 < truncatedCellDimension f.1.1.2.2.1 at h12
  have hmax := genusSpineCell_dimension_le_two q f.1.1.2.2
  omega

/-- Every genuine two-flag of the surviving spine ends at an ordinary retained square,
not at a cut cell (all cut triangles were removed). -/
theorem markedSpineFace_top_old (f : (markedSpineCx q).F) :
    ∃ a : QOld (cmpRel (GenusVertex q)), f.1.1.2.2.1 = Sum.inl a := by
  have hd := markedSpineFace_top_dimension_two q f
  cases hc : f.1.1.2.2.1 with
  | inl a => simp
  | inr σ =>
      have hs := f.1.1.2.2.2
      rw [hc] at hs
      have hcard := genusSpine_cut_card_le_two q σ hs
      rw [hc] at hd
      change σ.1.card - 1 = 2 at hd
      omega

/-- A nonzero recovered square coefficient comes from an actual ordinary two-cell
surviving the chosen genus collapse. -/
theorem markedSpine_square_coefficient_support d
    s
    (hs : qSquareCycleCoefficients
      (normalizeOrdChain2 (chain2 (markedSpineToFullCube q) d)) s ≠ 0) :
    ∃ a : QOld (cmpRel (GenusVertex q)),
      (Sum.inl a) ∈ genusSpineCellSet q ∧ a.1 = s.1 := by
  change normalizeOrdChain2 (chain2 (markedSpineToFullCube q) d)
    (squareFlag s.1 (qSquareLeft s) (qSquareRight s) (qSquare_directions_ne s)
      (qSquare_free_directions s) (false, 0, false)) ≠ 0 at hs
  obtain ⟨t, ht, he⟩ := normalizeOrdChain2_support _ _ (Finsupp.mem_support_iff.mpr hs)
  change t ∈ (Finsupp.mapDomain (markedSpineToFullCube q).onF d).support at ht
  obtain ⟨f, _, hf⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support ht)
  have htop := congrArg (fun t => t.2.2) he
  simp only [squareFlag_top] at htop
  rw [← hf] at htop
  obtain ⟨a, ha⟩ := markedSpineFace_top_old q f
  have hmem := f.1.1.2.2.2
  rw [ha] at hmem
  refine ⟨a, hmem, ?_⟩
  change (genusSpineCellToOld q f.1.1.2.2).1 = s.1 at htop
  simpa [genusSpineCellToOld, truncatedCellRetraction, ha] using htop

/-! Actual recovered coordinate chains are supported on the surviving genus spine. -/

def markedSpineSquareCoefficients :=
  qSquareCycleCoefficients.comp (normalizeOrdChain2.comp (chain2 (markedSpineToFullCube q)))

def markedSpineCoordinateChain :=
  (Finsupp.lmapDomain ℤ ℤ
    fun s : QSquare (cmpRel (GenusVertex q)) => qCubeToCoordinate s.1).comp
      (markedSpineSquareCoefficients q)

def markedSpineExtendedCoordinateChain : ((markedSpineCx q).F →₀ ℤ) →ₗ[ℤ]
    ((Cube (GenusVertex q) ⊕ Finset (GenusVertex q)) →₀ ℤ) :=
  (Finsupp.lmapDomain ℤ ℤ Sum.inl).comp (markedSpineCoordinateChain q)

theorem markedSpineCoordinateChain_zero_on_removed_square
    d g
    (hg : Sum.inl g ∈ (genusChainCollapse q).map Prod.snd) :
    markedSpineCoordinateChain q d g = 0 := by
  by_contra hn
  have hmem := Finsupp.mem_support_iff.mpr hn
  change g ∈ (Finsupp.mapDomain
    (fun s : QSquare (cmpRel (GenusVertex q)) => qCubeToCoordinate s.1)
    (markedSpineSquareCoefficients q d)).support at hmem
  obtain ⟨s, hs, he⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hmem)
  obtain ⟨a, ha, hae⟩ := markedSpine_square_coefficient_support q d s
    (Finsupp.mem_support_iff.mp hs)
  have hnot := ha.2
  change Sum.inl (qCubeToCoordinate a.1) ∉ (genusChainCollapse q).map Prod.snd at hnot
  rw [hae, he] at hnot
  exact hnot hg

theorem markedSpineExtendedCoordinateChain_zero_on_removed_face
    d f
    (hf : f ∈ (genusChainCollapse q).map Prod.snd) :
    markedSpineExtendedCoordinateChain q d f = 0 := by
  cases f with
  | inl g =>
      erw [Finsupp.mapDomain_apply_of_injective Sum.inl_injective]
      exact markedSpineCoordinateChain_zero_on_removed_square q d g hf
  | inr σ =>
      exact Finsupp.mapDomain_notin_range _ _ (by rintro ⟨g, he⟩; cases he)

/-- The actual recovered coordinate chain of every old-spine two-chain is fixed by the
chosen geometric collapse because it has no coefficient on a removed face. -/
theorem markedSpineExtendedCoordinateChain_fixed d :
    CollapseChain.cmap cubeBdry (genusChainCollapse q)
      (markedSpineExtendedCoordinateChain q d) = markedSpineExtendedCoordinateChain q d := by
  apply CollapseChain.cmap_of_forall_eq_zero
  intro p hp
  exact markedSpineExtendedCoordinateChain_zero_on_removed_face q d p.2
    (List.mem_map.mpr ⟨p, hp, rfl⟩)

/-! Positive-square coefficients vanish in actual normalized old-spine cycles. -/

theorem markedSpineCycle_positive_square_zero d
    (hd : Comb.bdry2 (markedSpineCx q) d = 0)
    s (hs : s.1.sgn = 0) :
    qSquareCycleCoefficients (normalizeOrdChain2 (chain2 (markedSpineToFullCube q) d)) s = 0 := by
  have hcycle : Comb.bdry2 (orderCx (QCube (cmpRel (GenusVertex q))))
      (chain2 (markedSpineToFullCube q) d) = 0 := by
    erw [bdry2_chain2, hd, map_zero]
  exact qSquareCycleCoefficients_positive_zero _
    (markedSpineToFullCube_normalized_dimension q d)
    (normalizeOrdChain2_cycle _ hcycle)
    (markedSpineToFullCube_normalized_zero_at_origin q d) s hs

/-! Actual recovered cut-face coefficients are cycles killed by the genus collapse. -/

theorem genus_cutFaceChain_cycle_of_old_boundary d
    (hd : Comb.bdry2 (markedSpineCx q) d = 0)
    r
    (he : Finsupp.lmapDomain ℤ ℤ
      (fun s : QSquare (cmpRel (GenusVertex q)) => qCubeToCoordinate s.1)
      (qSquareCycleCoefficients (normalizeOrdChain2 (chain2 (markedSpineToFullCube q) d))) =
      Finsupp.linearCombination ℤ
        (fun t : QThreeCube (cmpRel (GenusVertex q)) => qCubeCoordinateFacetChain t.1) r) :
    simpBdry (qThreeCutFaceChain r) = 0 := by
  apply qThreeCutFaceChain_cycle
  intro σ
  rw [← he]
  exact qSquareCoordinate_positive_zero _ (markedSpineCycle_positive_square_zero q d hd) σ

/-- The cut correction of an actual ordinary boundary of an old-spine cycle is killed
by the already constructed geometric genus collapse. -/
theorem genus_cutFaceChain_collapse_zero_of_old_boundary d
    (hd : Comb.bdry2 (markedSpineCx q) d = 0)
    r
    (he : Finsupp.lmapDomain ℤ ℤ
      (fun s : QSquare (cmpRel (GenusVertex q)) => qCubeToCoordinate s.1)
      (qSquareCycleCoefficients (normalizeOrdChain2 (chain2 (markedSpineToFullCube q) d))) =
      Finsupp.linearCombination ℤ
        (fun t : QThreeCube (cmpRel (GenusVertex q)) => qCubeCoordinateFacetChain t.1) r) :
    CollapseChain.cmap cubeBdry (genusChainCollapse q)
      (Sum.elim 0 fun σ => -qThreeCutFaceChain r σ) = 0 := by
  apply genusChainCollapse_cutSurface_eq_zero q (qThreeCutFaceChain r)
    (genus_cutFaceChain_cycle_of_old_boundary q d hd r he)
  · intro σ hnot
    by_contra hn
    exact hnot (qThreeCutFaceChain_support r σ hn).1
  · intro σ hnot
    by_contra hn
    exact hnot (genus_simplex_mem_faces q (qThreeCutFaceChain_support r σ hn).2)

end

section

open RACG Mirror Comb ASC
variable (q : ℕ) [NeZero q]

/-! The actual surviving spine is closed under the retained-cube retraction. -/

theorem genus_positive_old_cell_survives c
    (hsgn : c.1.sgn = 0) (hdim : c.1.spx.card ≤ 2) :
    (Sum.inl c) ∈ genusSpineCellSet q := by
  refine ⟨hdim, ?_⟩
  intro hremoved
  obtain ⟨⟨t, f⟩, hp, he⟩ := List.mem_map.mp hremoved
  change f = Sum.inl (qCubeToCoordinate c.1) at he
  subst f
  have hi := (genusChainCollapse_isPairCollapse q).pair_inc hp
  by_cases htwo : c.1.spx.card = 2
  · simp only [spineInc, freeSet_qCubeToCoordinate, htwo] at hi
    rw [qCubeToCoordinate_sgn_zero c.1 hsgn] at hi
    obtain ⟨j, _, _, ht⟩ := mem_cofaces.mp hi
    have hpos : t = posCube (freeSet t) := by
      rw [ht, update_posCube, freeSet_posCube]
    exact genusChainCollapse_old_face_nonpositive q t (qCubeToCoordinate c.1) hp hpos
  · simp [spineInc, freeSet_qCubeToCoordinate, htwo] at hi

theorem genusSpine_retraction_survives (c : GenusSpineCell q) :
    oldCellIncl (truncatedCellRetraction c.1) ∈ genusSpineCellSet q := by
  cases hc : c.1 with
  | inl a => simpa [oldCellIncl, truncatedCellRetraction, hc] using c.2
  | inr σ =>
      have hs := c.2
      rw [hc] at hs
      have hcard := genusSpine_cut_card_le_two q σ hs
      apply genus_positive_old_cell_survives q (posQCube ⟨σ.1, σ.2⟩) rfl hcard

/-- The retained-cube retraction is an actual endomorphism of the surviving spine. -/
def genusSpineRetraction (c : GenusSpineCell q) : GenusSpineCell q :=
  ⟨oldCellIncl (truncatedCellRetraction c.1), genusSpine_retraction_survives q c⟩

theorem genusSpineRetraction_monotone : Monotone (genusSpineRetraction q) :=
  fun _ _ h => oldCellIncl_monotone (truncatedCellRetraction_monotone h)

theorem genusSpine_le_retraction c : c ≤ genusSpineRetraction q c :=
  truncatedCell_le_retraction c.1

end

open RACG Mirror Comb
variable (q : ℕ) [NeZero q]

/-! The actual retained-cube retraction fixes spine two-cycles after normalization. -/

theorem genusSpine_strict_three_flags_empty : IsEmpty (StrictOrdTet (GenusSpineCell q)) := by
  refine ⟨fun t => ?_⟩
  have h01 := genusSpineCellDimension_strictMono q t.2.1
  have h12 := genusSpineCellDimension_strictMono q t.2.2.1
  have h23 := genusSpineCellDimension_strictMono q t.2.2.2
  change truncatedCellDimension t.1.1.1 < truncatedCellDimension t.1.2.1.1 at h01
  change truncatedCellDimension t.1.2.1.1 < truncatedCellDimension t.1.2.2.1.1 at h12
  change truncatedCellDimension t.1.2.2.1.1 < truncatedCellDimension t.1.2.2.2.1 at h23
  have hmax := genusSpineCell_dimension_le_two q t.1.2.2.2
  omega

/-- The actual pointwise order comparison supplies a finite full-nerve homotopy chain. -/
theorem genusSpine_cycle_retraction_boundary c
    (hc : Comb.bdry2 (orderCx (GenusSpineCell q)) c = 0) :
    ∃ y : OrdTet (GenusSpineCell q) →₀ ℤ, ordBoundary3 y =
      chain2 (orderCxMap (genusSpineRetraction q) (genusSpineRetraction_monotone q)) c - c := by
  let g := genusSpineRetraction q
  let p := Nerve.prism id g (ordNerveChain2 c)
  have hp :=
    Nerve.prism_mem_inc monotone_id (genusSpineRetraction_monotone q)
      (genusSpine_le_retraction q) (ordNerveChain2_mem_inc c)
  have hd := (ordNerveChain2_cycle_iff c).mpr hc
  have hb : Nerve.bdry p = Nerve.cmap g (ordNerveChain2 c) - ordNerveChain2 c := by
    simpa [p, hd] using Nerve.bdry_prism_add_prism_bdry id g (ordNerveChain2 c)
  let b := Nerve.lengthProjection 4 p
  have hbi : b ∈ Nerve.Inc (GenusSpineCell q) := Nerve.lengthProjection_mem_inc _ hp
  have hdeg : Nerve.lengthProjection 4 b = b := Nerve.lengthProjection_idempotent _ _
  have hbdry : Nerve.bdry b = Nerve.lengthProjection 3
      (Nerve.cmap g (ordNerveChain2 c)) - ordNerveChain2 c := by
    dsimp only [b]
    erw [← Nerve.lengthProjection_bdry, hb, map_sub, ordNerveChain2_lengthProjection]
  refine ⟨decodeOrdNerve3 b, ?_⟩
  apply ordNerveChain2_injective
  erw [ordNerveChain2_ordBoundary3, ordNerveChain3_decode hbi, hdeg, map_sub, hbdry]
  erw [← ordNerveChain2_chain2 g (genusSpineRetraction_monotone q),
    ordNerveChain2_lengthProjection]

/-- On the actual two-dimensional surviving spine, the retained-cube retraction fixes
normalized two-cycles exactly because there are no nondegenerate three-flags. -/
theorem genusSpine_normalized_retraction_cycle c
    (hc : Comb.bdry2 (orderCx (GenusSpineCell q)) c = 0) :
    normalizeOrdChain2
      (chain2 (orderCxMap (genusSpineRetraction q) (genusSpineRetraction_monotone q)) c) =
      normalizeOrdChain2 c := by
  obtain ⟨y, hy⟩ := genusSpine_cycle_retraction_boundary q c hc
  haveI := genusSpine_strict_three_flags_empty q
  have hzero : normalizeOrdChain3 y = 0 := by
    ext t
    exact isEmptyElim t
  have he := congrArg normalizeOrdChain2 hy
  erw [normalizeOrdChain2_ordBoundary3, hzero, map_zero, map_sub] at he
  exact sub_eq_zero.mp he.symm

/-! The actual normalized full-cube map reflects zero on surviving-spine two-cycles. -/

def genusSpineOrdinaryCells : Set (GenusSpineCell q) :=
  {c | ∃ a : QOld (cmpRel (GenusVertex q)), c.1 = Sum.inl a}

def genusSpineCellToFullCube c :=
  (genusSpineCellToOld q c).1

theorem genusSpineCellToFullCube_monotone : Monotone (genusSpineCellToFullCube q) :=
  fun _ _ h => genusSpineCellToOld_monotone q h

theorem genusSpineCellToFullCube_injOn_ordinary :
    Set.InjOn (genusSpineCellToFullCube q) (genusSpineOrdinaryCells q) := by
  rintro c ⟨a, ha⟩ d ⟨b, hb⟩ he
  have hab : a = b := Subtype.ext (by
    simp_all [genusSpineCellToFullCube, genusSpineCellToOld, truncatedCellRetraction])
  apply Subtype.ext <;> simp_all

theorem genusSpineRetraction_ordinary c :
    genusSpineRetraction q c ∈ genusSpineOrdinaryCells q :=
  ⟨truncatedCellRetraction c.1, rfl⟩

theorem genusSpine_normalized_retraction_support
    z
    t
    (ht : t ∈ (normalizeOrdChain2 (chain2
      (orderCxMap (genusSpineRetraction q) (genusSpineRetraction_monotone q)) z)).support) :
    t.1.1 ∈ genusSpineOrdinaryCells q ∧ t.1.2.1 ∈ genusSpineOrdinaryCells q ∧
      t.1.2.2 ∈ genusSpineOrdinaryCells q := by
  obtain ⟨a, ha, he⟩ := normalizeOrdChain2_support _ _ ht
  change a ∈ (Finsupp.mapDomain
    (orderCxMap (genusSpineRetraction q) (genusSpineRetraction_monotone q)).onF z).support at ha
  obtain ⟨b, _, hb⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support ha)
  erw [← he, ← hb]
  exact ⟨genusSpineRetraction_ordinary q b.1.1,
    genusSpineRetraction_ordinary q b.1.2.1, genusSpineRetraction_ordinary q b.1.2.2⟩

/-- Every actual strict two-cycle of the surviving spine is supported on retained
ordinary cells, by the proved dimension-two retraction homotopy. -/
theorem genusSpine_cycle_ordinary_support d
    (hd : Comb.bdry2 (genusSpineCx q) d = 0) t
    (ht : t ∈ d.support) :
    t.1.1 ∈ genusSpineOrdinaryCells q ∧ t.1.2.1 ∈ genusSpineOrdinaryCells q ∧
      t.1.2.2 ∈ genusSpineOrdinaryCells q := by
  change Comb.bdry2 (strictOrderCx (GenusSpineCell q)) d = 0 at hd
  let z := chain2 (strictOrderIncl (GenusSpineCell q)) d
  have hcycle : Comb.bdry2 (orderCx (GenusSpineCell q)) z = 0 := by
    erw [bdry2_chain2, hd, map_zero]
  have he := genusSpine_normalized_retraction_cycle q z hcycle
  have hnorm := normalizeOrdChain2_inclusion d
  erw [hnorm] at he
  apply genusSpine_normalized_retraction_support q z t
  rwa [he]

/-- The actual normalized map to full quotient cubes is faithful on surviving-spine
cycles; this is proved from ordinary-cell injectivity and the actual spine retraction. -/
theorem genusSpine_cycle_zero_of_normalized_full_image d
    (hd : Comb.bdry2 (genusSpineCx q) d = 0)
    (hz : normalizedStrictChain2 (genusSpineCellToFullCube q)
      (genusSpineCellToFullCube_monotone q) d = 0) : d = 0 :=
  normalizedStrictChain2_zero_of_injOn _ _ (genusSpineOrdinaryCells q)
    (genusSpineCellToFullCube_injOn_ordinary q) d
    (genusSpine_cycle_ordinary_support q d hd) hz

end FiniteChains.Davis.Genus

namespace FiniteChains.Davis

open RACG Mirror Comb
variable {V : Type} [DecidableEq V] [Fintype V] [LinearOrder V] {A : CommRel V}

/-! The six-face coefficient orientation agrees with the collapse's actual incidences. -/

theorem qThreeFace_coordinate_boundary_coefficient (c : QCube A) (u v w : V)
    huv (hvw : w < v) hs i :
    cubeBdry (qCubeToCoordinate c)
      (Sum.inl (qCubeToCoordinate
        (qThreeFaceSquare c u v w (Ne.symm huv.ne) (Ne.symm (hvw.trans huv).ne)
          (Ne.symm hvw.ne) hs i).1)) = threeFacetOrientation i := by
  change cubeBdry (qCubeToCoordinate c)
    (Sum.inl (qCubeToCoordinate (qCubeFacet c (qThreeDirection u v w i.1) i.2))) = _
  rw [cubeBdry_actual_facet c _ (qThreeDirection_mem c u v w hs i.1) i.2]
  obtain ⟨hw0, hv0, hu0⟩ := threeFacet_incidence_zero c huv hvw hs
  obtain ⟨hw1, hv1, hu1⟩ := threeFacet_incidence_one c huv hvw hs
  obtain ⟨e, s⟩ := i
  fin_cases e <;> fin_cases s <;>
    norm_num [qThreeDirection, threeFacetOrientation, fixedCoordinateSign, Fin.ext_iff] at * <;> assumption

/-- Every coefficient of the actual indexed oriented face chain is the collapse's
ordinary boundary coefficient. -/
theorem qThreeOrientedFaces_coordinate_apply (c : QCube A) u v w
    huv (hvw : w < v) hs g :
    Finsupp.mapDomain (fun i => qCubeToCoordinate
      (qThreeFaceSquare c u v w (Ne.symm huv.ne) (Ne.symm (hvw.trans huv).ne)
        (Ne.symm hvw.ne) hs i).1) threeOrientedFaces g =
      cubeBdry (qCubeToCoordinate c) (Sum.inl g) := by
  let f := fun i => qCubeToCoordinate
    (qThreeFaceSquare c u v w (Ne.symm huv.ne) (Ne.symm (hvw.trans huv).ne)
      (Ne.symm hvw.ne) hs i).1
  have hinj : Function.Injective f := by
    intro i j h
    apply qThreeFaceSquare_injective c u v w (Ne.symm huv.ne)
      (Ne.symm (hvw.trans huv).ne) (Ne.symm hvw.ne) hs
    exact Subtype.ext (qCubeToCoordinate_injective h)
  change Finsupp.mapDomain f threeOrientedFaces g = _
  by_cases hg : g ∈ Set.range f
  · obtain ⟨i, rfl⟩ := hg
    rw [Finsupp.mapDomain_apply_of_injective hinj, threeOrientedFaces_apply]
    exact (qThreeFace_coordinate_boundary_coefficient c u v w huv hvw hs i).symm
  · have hzero : cubeBdry (qCubeToCoordinate c) (Sum.inl g) = 0 := by
      apply cubeBdry_zero_off_actual_facets
      intro a ha s he
      rw [hs, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with ha | ha | ha
      · subst a
        exact hg ⟨(0, s), he.symm⟩
      · subst a
        exact hg ⟨(1, s), he.symm⟩
      · subst a
        exact hg ⟨(2, s), he.symm⟩
    rw [Finsupp.mapDomain_notin_range _ _ hg, hzero]

/-- Coordinate transport of the actual six-facet boundary is the finite ordinary
coordinate boundary used by the collapse. -/
theorem qThreeCubicalFaceBoundary_coordinate c :
    Finsupp.lmapDomain ℤ ℤ (fun s : QSquare A => qCubeToCoordinate s.1)
      (qThreeCubicalFaceBoundary c) = qCubeCoordinateFacetChain c.1 := by
  change Finsupp.mapDomain (fun s : QSquare A => qCubeToCoordinate s.1)
    (Finsupp.mapDomain _ threeOrientedFaces) = _
  rw [← Finsupp.mapDomain_comp]
  ext g
  rw [qCubeCoordinateFacetChain_apply]
  exact qThreeOrientedFaces_coordinate_apply c.1 _ _ _ (qThree_middle_lt_upper c)
    (qThree_lower_lt_middle c) (qThree_free_directions c) g

/-- Coordinate boundary naturality for all genuine finite cubical three-chains. -/
theorem qThreeCubicalBoundary_coordinate r :
    Finsupp.lmapDomain ℤ ℤ (fun s : QSquare A => qCubeToCoordinate s.1)
      (qThreeCubicalBoundary r) =
      Finsupp.linearCombination ℤ (fun c : QThreeCube A => qCubeCoordinateFacetChain c.1) r := by
  induction r using Finsupp.induction_linear with
  | zero => simp
  | add r s hr hs => grind
  | single c n =>
      rw [qThreeCubicalBoundary, Finsupp.linearCombination_single, map_smul,
        qThreeCubicalFaceBoundary_coordinate, Finsupp.linearCombination_single]

/-- Ordinary coordinate transport of every dimension-bounded strict three-boundary is
an actual finite combination of the cube boundaries used by the collapse. -/
theorem qCube_three_coordinate_boundary_reconstruction y
    (hy : ∀ t ∈ y.support, t.1.2.2.2.spx.card ≤ 3)
    (hb : ∀ s ∈ (strictOrdBoundary3 y).support, s.1.2.2.spx.card ≤ 2) :
    ∃ r : QThreeCube A →₀ ℤ,
      Finsupp.lmapDomain ℤ ℤ (fun s : QSquare A => qCubeToCoordinate s.1)
        (qSquareCycleCoefficients (strictOrdBoundary3 y)) =
      Finsupp.linearCombination ℤ (fun c : QThreeCube A => qCubeCoordinateFacetChain c.1) r := by
  obtain ⟨r, _, hr⟩ := qCube_three_cubical_boundary_reconstruction y hy hb
  refine ⟨r, ?_⟩
  rw [hr, qThreeCubicalBoundary_coordinate]

end FiniteChains.Davis

namespace FiniteChains.Davis.Genus

open RACG Mirror Comb
variable (q : ℕ) [NeZero q]

/-! Actual capped-cover cycles recover finite ordinary cubical boundaries on old spine images. -/

/-- The actual old spine image of every capped-cover cycle, after ordinary normalization
and square coefficient recovery, is a genuine finite coordinate three-boundary. -/
theorem cappedCoverCycle_old_coordinate_boundary c
    (hc : Comb.bdry2 (cappedTreeCover q) c = 0) :
    ∃ (d : (markedSpineCx q).F →₀ ℤ)
      (r : QThreeCube (cmpRel (GenusVertex q)) →₀ ℤ),
      Finsupp.mapDomain Sum.inl d = Finsupp.mapDomain Prod.snd c ∧
      Comb.bdry2 (markedSpineCx q) d = 0 ∧
      Finsupp.lmapDomain ℤ ℤ (fun s : QSquare (cmpRel (GenusVertex q)) => qCubeToCoordinate s.1)
        (qSquareCycleCoefficients (normalizeOrdChain2 (chain2 (markedSpineToFullCube q) d))) =
      Finsupp.linearCombination ℤ
        (fun t : QThreeCube (cmpRel (GenusVertex q)) => qCubeCoordinateFacetChain t.1) r := by
  obtain ⟨d, hd, hcycle, y, hy⟩ := cappedCoverCycle_old_augmentation_cycle q c hc
  obtain ⟨z, hz⟩ := normalized_boundary3 _ ⟨y, hy⟩
  have hdim : ∀ t ∈ z.support, t.1.2.2.2.spx.card ≤ 3 := fun t _ => genus_chain_card_le_three q (genus_simplex_mem_faces q t.1.2.2.2.isSimplex)
  have hb : ∀ s ∈ (strictOrdBoundary3 z).support, s.1.2.2.spx.card ≤ 2 := by
    intro s hs
    rw [hz] at hs
    exact markedSpineToFullCube_normalized_dimension q d s hs
  obtain ⟨r, hr⟩ := qCube_three_coordinate_boundary_reconstruction z hdim hb
  refine ⟨d, r, hd, hcycle, ?_⟩
  rwa [hz] at hr

/-! The actual recovered ordinary old-spine coefficients vanish under the genus collapse. -/

theorem genus_oldCoordinate_collapse_zero_of_boundary d
    (hd : Comb.bdry2 (markedSpineCx q) d = 0)
    r
    (he : Finsupp.lmapDomain ℤ ℤ
      (fun s : QSquare (cmpRel (GenusVertex q)) => qCubeToCoordinate s.1)
      (qSquareCycleCoefficients (normalizeOrdChain2 (chain2 (markedSpineToFullCube q) d))) =
      Finsupp.linearCombination ℤ
        (fun t : QThreeCube (cmpRel (GenusVertex q)) => qCubeCoordinateFacetChain t.1) r) :
    CollapseChain.cmap cubeBdry (genusChainCollapse q)
      (Finsupp.lmapDomain ℤ ℤ Sum.inl
        (Finsupp.lmapDomain ℤ ℤ
          (fun s : QSquare (cmpRel (GenusVertex q)) => qCubeToCoordinate s.1)
          (qSquareCycleCoefficients (normalizeOrdChain2 (chain2 (markedSpineToFullCube q) d))))) = 0 := by
  let x := Finsupp.lmapDomain ℤ ℤ
    (Sum.inl : Cube (GenusVertex q) → Cube (GenusVertex q) ⊕ Finset (GenusVertex q))
    (Finsupp.linearCombination ℤ
      (fun t : QThreeCube (cmpRel (GenusVertex q)) => qCubeCoordinateFacetChain t.1) r)
  have hsplit : (qThreeTruncatedCoordinateBoundary r) =
      x +
        Sum.elim (0 : Cube (GenusVertex q) → ℤ) fun σ => -qThreeCutFaceChain r σ := by
    funext f
    rw [qThreeTruncatedCoordinateBoundary_split, Finsupp.sub_apply]
    cases f with
    | inl g =>
        have hz : Finsupp.mapDomain
            (Sum.inr : Finset (GenusVertex q) → Cube (GenusVertex q) ⊕ Finset (GenusVertex q))
            (qThreeCutFaceChain r) (Sum.inl g) = 0 :=
          Finsupp.mapDomain_notin_range _ _ (by rintro ⟨σ, h⟩; cases h)
        simp [Finsupp.lmapDomain_apply, hz, x]
    | inr σ =>
        have hc : Finsupp.mapDomain
            (Sum.inr : Finset (GenusVertex q) → Cube (GenusVertex q) ⊕ Finset (GenusVertex q))
            (qThreeCutFaceChain r) (Sum.inr σ) = qThreeCutFaceChain r σ :=
          Finsupp.mapDomain_apply_of_injective Sum.inr_injective _ σ
        simp [Finsupp.lmapDomain_apply, hc, x, sub_eq_add_neg]
  have hz := genus_truncated_three_boundary_collapse_zero q r
  rw [hsplit, CollapseChain.cmap_add,
    genus_cutFaceChain_collapse_zero_of_old_boundary q d hd r he, add_zero] at hz
  rw [he]
  exact hz

/-- Every capped-cover cycle has an actual old-spine augmentation whose recovered
ordinary coordinate chain is killed by the chosen geometric genus collapse. -/
theorem cappedCoverCycle_oldCoordinate_collapse_zero
    c (hc : Comb.bdry2 (cappedTreeCover q) c = 0) :
    ∃ d : (markedSpineCx q).F →₀ ℤ,
      Finsupp.mapDomain Sum.inl d = Finsupp.mapDomain Prod.snd c ∧
      Comb.bdry2 (markedSpineCx q) d = 0 ∧
      CollapseChain.cmap cubeBdry (genusChainCollapse q)
        (Finsupp.lmapDomain ℤ ℤ Sum.inl
          (Finsupp.lmapDomain ℤ ℤ
            (fun s : QSquare (cmpRel (GenusVertex q)) => qCubeToCoordinate s.1)
            (qSquareCycleCoefficients
              (normalizeOrdChain2 (chain2 (markedSpineToFullCube q) d))))) = 0 := by
  obtain ⟨d, r, hd, hcycle, hr⟩ := cappedCoverCycle_old_coordinate_boundary q c hc
  exact ⟨d, hd, hcycle, genus_oldCoordinate_collapse_zero_of_boundary q d hcycle r hr⟩

/-! Actual old-spine square coefficients vanish after the capped-cover augmentation. -/

theorem markedSpineSquareCoefficients_zero_of_collapse d
    (hd : CollapseChain.cmap cubeBdry (genusChainCollapse q)
      (markedSpineExtendedCoordinateChain q d) = 0) :
    markedSpineSquareCoefficients q d = 0 := by
  have hfun : (markedSpineExtendedCoordinateChain q d :
      (Cube (GenusVertex q) ⊕ Finset (GenusVertex q)) → ℤ) = 0 := by
    rw [← markedSpineExtendedCoordinateChain_fixed]
    exact hd
  have hfin : markedSpineExtendedCoordinateChain q d = 0 := by
    ext f
    exact congrFun hfun f
  have hcoord : markedSpineCoordinateChain q d = 0 := by
    apply Finsupp.mapDomain_injective
      Sum.inl_injective
    erw [Finsupp.mapDomain_zero]
    exact hfin
  apply Finsupp.mapDomain_injective
    (show Function.Injective
      fun s : QSquare (cmpRel (GenusVertex q)) => qCubeToCoordinate s.1 from
      fun _ _ h => Subtype.ext (qCubeToCoordinate_injective h))
  erw [Finsupp.mapDomain_zero]
  exact hcoord

/-- For an actual old-spine cycle, zero recovered square coefficients imply its normalized
full-cube image is the zero chain by the proved two-cycle subdivision dictionary. -/
theorem markedSpine_normalized_image_zero_of_coefficients d
    (hd : Comb.bdry2 (markedSpineCx q) d = 0)
    (hcoeff : markedSpineSquareCoefficients q d = 0) :
    normalizeOrdChain2 (chain2 (markedSpineToFullCube q) d) = 0 := by
  have hcycle : Comb.bdry2 (orderCx (QCube (cmpRel (GenusVertex q))))
      (chain2 (markedSpineToFullCube q) d) = 0 := by
    erw [bdry2_chain2, hd, map_zero]
  have he := qCube_twoCycle_reconstruction _
    (markedSpineToFullCube_normalized_dimension q d) (normalizeOrdChain2_cycle _ hcycle)
  change qSquareChainSubdivision (markedSpineSquareCoefficients q d) = _ at he
  simp_all

/-- Every actual capped-cover cycle augments into an old-spine cycle whose normalized
full-cube chain image is exactly zero. -/
theorem cappedCoverCycle_old_normalized_image_zero
    c (hc : Comb.bdry2 (cappedTreeCover q) c = 0) :
    ∃ d : (markedSpineCx q).F →₀ ℤ,
      Finsupp.mapDomain Sum.inl d = Finsupp.mapDomain Prod.snd c ∧
      Comb.bdry2 (markedSpineCx q) d = 0 ∧
      normalizeOrdChain2 (chain2 (markedSpineToFullCube q) d) = 0 := by
  obtain ⟨d, hd, hcycle, hcollapse⟩ := cappedCoverCycle_oldCoordinate_collapse_zero q c hc
  exact ⟨d, hd, hcycle, markedSpine_normalized_image_zero_of_coefficients q d hcycle
    (markedSpineSquareCoefficients_zero_of_collapse q d hcollapse)⟩

/-! Actual old-spine and total capped-cover augmentation vanishing, with all dependencies proved. -/

/-- The actual normalized full-cube comparison reflects zero on marked-spine cycles,
by the retained-cell retraction and faithful ordinary triangle coordinates. -/
theorem markedSpine_cycle_zero_of_normalized_full_image d
    (hd : Comb.bdry2 (markedSpineCx q) d = 0)
    (hz : normalizeOrdChain2 (chain2 (markedSpineToFullCube q) d) = 0) : d = 0 := by
  change Comb.bdry2 (component (genusSpineCx q) (spineBase q)) d = 0 at hd
  let c := chain2 (componentIncl (genusSpineCx q) (spineBase q)) d
  have hcycle : Comb.bdry2 (genusSpineCx q) c = 0 := by
    erw [bdry2_chain2, hd, map_zero]
  have he : normalizedStrictChain2 (genusSpineCellToFullCube q)
      (genusSpineCellToFullCube_monotone q) c =
      normalizeOrdChain2 (chain2 (markedSpineToFullCube q) d) := by
    change normalizeOrdChain2 (Finsupp.mapDomain
        (orderCxMap (genusSpineCellToFullCube q) (genusSpineCellToFullCube_monotone q)).onF
        (Finsupp.mapDomain (strictOrderIncl (GenusSpineCell q)).onF
          (Finsupp.mapDomain (componentIncl (genusSpineCx q) (spineBase q)).onF d))) =
      normalizeOrdChain2 (Finsupp.mapDomain (markedSpineToFullCube q).onF d)
    erw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
    rfl
  have hc := genusSpine_cycle_zero_of_normalized_full_image q c hcycle (he.trans hz)
  apply Finsupp.mapDomain_injective
    (componentIncl_injective_onF (spineBase q))
  assumption

/-- Every actual capped-cover cycle has zero old-spine augmentation. -/
theorem cappedCoverCycle_old_augmentation_zero
    c (hc : Comb.bdry2 (cappedTreeCover q) c = 0) :
    ∃ d : (markedSpineCx q).F →₀ ℤ,
      Finsupp.mapDomain Sum.inl d = Finsupp.mapDomain Prod.snd c ∧ d = 0 := by
  obtain ⟨d, hd, hcycle, hz⟩ := cappedCoverCycle_old_normalized_image_zero q c hc
  exact ⟨d, hd, markedSpine_cycle_zero_of_normalized_full_image q d hcycle hz⟩

/-- The complete augmentation of every actual capped-cover two-cycle is zero. This
includes all old spine faces as well as the previously proved cap coefficients. -/
theorem cappedCoverCycle_total_augmentation_zero
    c (hc : Comb.bdry2 (cappedTreeCover q) c = 0) :
    Finsupp.mapDomain Prod.snd c = 0 := by
  obtain ⟨d, hd, rfl⟩ := cappedCoverCycle_old_augmentation_zero q c hc
  simp_all

/-! Cockcroftness of the actual capped spine, with no geometric input premise. -/

/-- Collapsing the spanning tree reflects the two-cycle condition. -/
theorem cappedPresentationCycle_treeCycle
    c
    (hc : Comb.bdry2 (univCover (cappedSpinePresentation q)) c = 0) :
    Comb.bdry2 (cappedTreeCover q) c = 0 := by
  let T := cappedSpineTree q
  let N := relSub (cappedSpinePresentation q)
  have hN : ∀ f, SpanningTree.treeRel T f ∈ N := by
    intro f
    erw [cappedSpineTree_rel]
    exact rel_mem_relSub (cappedSpinePresentation q) f
  have hp : SpanningTree.piE T N (Comb.bdry2 (cappedTreeCover q) c) = 0 := by
    erw [SpanningTree.piE_bdry2]
    change Comb.bdry2 (coverComplex N (SpanningTree.treeRel (cappedSpineTree q)) hN) c = 0
    have hrel :=
      cappedSpineTree_rel q
    change Finsupp.linearCombination ℤ
      (fun f => pathChain (liftPath
        (FreeGroup.toWord (SpanningTree.treeRel (cappedSpineTree q) f.2)) f.1)) c = 0
    erw [hrel]
    exact hc
  exact SpanningTree.treeChain_eq_zero (T := T) (N := N) (hN := hN)
    (SpanningTree.support_isTree_of_piE_eq_zero (N := N) hp)
    (Comb.bdry1_bdry2 (X := cappedTreeCover q) c)

/-- The genuine capped presentation is Cockcroft. -/
theorem cappedSpinePresentation_isCockcroft :
    _root_.FiniteChains.IsCockcroft (cappedSpinePresentation q) := by
  apply (coverCycles_cockcroft_iff (cappedSpinePresentation q)).mp
  intro c hc
  exact cappedCoverCycle_total_augmentation_zero q c
    (cappedPresentationCycle_treeCycle q c hc)

end FiniteChains.Davis.Genus
