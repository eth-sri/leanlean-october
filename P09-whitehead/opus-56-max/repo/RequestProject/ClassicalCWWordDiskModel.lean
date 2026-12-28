module

public import RequestProject.OrderNerveRealizationContraction

@[expose] public noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
namespace FiniteChains.RelativeAttachment
open Set Topology Metric
open scoped Classical unitInterval
/-! Actual path cellularization away from the centers of arbitrary families
of attached disks of dimension at least two. All chart and intersection
hypotheses of the open-cover replacement lemma are proved here.
Pending Lean verification. -/

variable {E X J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X]

abbrev OpenNormBall (E : Type) [Norm E] := {x : E // ‖x‖ < 1}

def normBallHomeomorph : E ≃ₜ OpenNormBall E :=
  Homeomorph.unitBall.trans (Homeomorph.setCongr (by
    aesop))

theorem normBallHomeomorph_zero : (normBallHomeomorph (E := E) 0).val = 0 :=
  Homeomorph.coe_unitBall_apply_zero

def openDiskMap (r : BoundaryFamily J E → X) (j : J) : OpenNormBall E → DiskAttachment r :=
  fresh r _ ∘ interiorDiskPoint j

omit [NormedSpace ℝ E] in
theorem openDiskMap_isOpenEmbedding (r : BoundaryFamily J E → X) (j : J) :
    IsOpenEmbedding (openDiskMap r j) :=
  (fresh_isOpenEmbedding r _ (boundaryFamilyInclusion_isClosedEmbedding J E).isClosed_range).comp
    (interiorDiskPoint_isOpenEmbedding j)

def openDisk (r : BoundaryFamily J E → X) (j : J) : Set (DiskAttachment r) :=
  Set.range (openDiskMap r j)

def puncturedAttachment (r : BoundaryFamily J E → X) : Set (DiskAttachment r) :=
  oldCollar r 0 le_rfl Set.univ

omit [NormedSpace ℝ E] in
theorem openDisk_isOpen (r : BoundaryFamily J E → X) j : IsOpen (openDisk r j) :=
  (openDiskMap_isOpenEmbedding r j).isOpen_range

theorem puncturedAttachment_isOpen (r : BoundaryFamily J E → X) (hr : Continuous r) :
    IsOpen (puncturedAttachment r) :=
  oldCollar_isOpen r hr 0 le_rfl zero_lt_one Set.univ isOpen_univ

omit [TopologicalSpace X] in
theorem puncturedAttachment_inter_openDisk (r : BoundaryFamily J E → X) (j : J) :
    puncturedAttachment r ∩ openDisk r j =
      openDiskMap r j '' {x : OpenNormBall E | x.val ≠ 0} := by
  ext z
  constructor
  · rintro ⟨hz, ⟨x, rfl⟩⟩
    obtain ⟨hx, _⟩ := hz
    exact ⟨x, norm_pos_iff.mp hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨norm_pos_iff.mpr hx, trivial⟩, ⟨x, rfl⟩⟩

/-- The path and its homotopy are built in the actual attachment; neither
an abstract presentation nor a surjectivity premise is used. -/
theorem diskAttachment_path_avoid_centers (r : BoundaryFamily J E → X) (hr : Continuous r)
    (hdim : 1 < Module.rank ℝ E) {x y : DiskAttachment r}
    (hx : x ∈ puncturedAttachment r) (hy : y ∈ puncturedAttachment r) (p : Path x y) :
    ∃ q : Path x y, Set.range q ⊆ puncturedAttachment r ∧ Path.Homotopic p q :=
  PathReplacement.path_into_core _ _
    (by
      apply Set.eq_univ_of_forall
      rintro (x | d)
      · exact Or.inl trivial
      · apply Or.inr
        exact Set.mem_iUnion.mpr ⟨d.val.1, ⟨⟨d.val.2.val, (lt_of_le_of_ne d.val.2.property
          (fun h => d.property ((boundaryFamilyInclusion_range J E _).mpr h)))⟩, rfl⟩⟩) (by
            intro i j hij
            apply Set.disjoint_left.mpr
            rintro _ ⟨x, rfl⟩ ⟨y, he⟩
            exact hij (congrArg (fun d => d.val.1) (Sum.inr_injective he)).symm)
    (fun j => by
      rw [puncturedAttachment_inter_openDisk]
      exact (by
        have hp := (isPathConnected_compl_singleton_of_one_lt_rank hdim 0).image
          (normBallHomeomorph ).continuous
        have he : normBallHomeomorph  '' {0}ᶜ =
            {x : OpenNormBall E | x.val ≠ 0} := by
          ext x
          constructor
          · rintro ⟨y, hy, rfl⟩ heq
            have hy0  := (normBallHomeomorph ).injective
              (Subtype.ext (heq.trans normBallHomeomorph_zero.symm))
            grind
          · intro hx
            refine ⟨_, ?_,
              (normBallHomeomorph ).apply_symm_apply x⟩
            intro hzero
            have h := congrArg (fun z => (normBallHomeomorph  z).val) hzero
            rw [(normBallHomeomorph ).apply_symm_apply, normBallHomeomorph_zero] at h
            trivial
        grind : IsPathConnected {x : OpenNormBall E | x.val ≠ 0}).image (openDiskMap_isOpenEmbedding r j).continuous) fun j => by
          letI : ContractibleSpace (Metric.ball (0 : E) 1) := Metric.contractibleSpace_ball zero_lt_one
          let e : Metric.ball (0 : E) 1 ≃ₜ OpenNormBall E := Homeomorph.setCongr (by
            aesop)
          letI  := e.symm.toHomotopyEquiv.simplyConnectedSpace
          exact (openDiskMap_isOpenEmbedding r j).isEmbedding.toHomeomorph.symm.toHomotopyEquiv.simplyConnectedSpace
    (puncturedAttachment_isOpen r hr) (openDisk_isOpen r) hx hy p

end FiniteChains.RelativeAttachment
namespace FiniteChains.RelativeAttachment
open Set Topology
open scoped Classical unitInterval
/-! Explicit radial deformation of the complement of the disk centers to
the literal old space. Continuity is proved with the actual attachment
quotient and compact-open currying; infinite families need no extra premise.
Pending Lean verification. -/

variable {E X J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X]

def radialDiskPoint (t : I) (x : ClosedUnitBall E) : ClosedUnitBall E :=
  ⟨((1 - (t : ℝ)) + (t : ℝ) / ‖x.val‖) • x.val, by
    have ht1 := t.property.2
    have hr := x.property
    rw [norm_smul, Real.norm_of_nonneg (add_nonneg (sub_nonneg.mpr ht1) (div_nonneg t.property.1 (norm_nonneg _))), add_mul]
    by_cases hx : ‖x.val‖ = 0
    · simp_all
    · rw [div_mul_cancel₀ _ hx]
      nlinarith⟩

theorem radialDiskPoint_zero (x : ClosedUnitBall E) : radialDiskPoint 0 x = x := by
  simp [radialDiskPoint]

theorem radialDiskPoint_boundary t x :
    radialDiskPoint t (unitBoundaryInclusion E x) = unitBoundaryInclusion E x := by
  apply Subtype.ext
  simp [radialDiskPoint, unitBoundaryInclusion, x.property]

theorem radialDiskPoint_one (x : ClosedUnitBall E) (hx : 0 < ‖x.val‖) :
    radialDiskPoint 1 x =
      unitBoundaryInclusion E (annulusBoundary 0 le_rfl ⟨x, hx⟩) := by
  simp [radialDiskPoint, annulusBoundary, unitBoundaryInclusion]

def radialCoreBack (r : BoundaryFamily J E → X) (z : puncturedAttachment r) : X :=
  match z with
  | ⟨Sum.inl x, _⟩ => x
  | ⟨Sum.inr d, hd⟩ =>
      r ⟨d.val.1, annulusBoundary 0 le_rfl ⟨d.val.2, Classical.choose hd⟩⟩

omit [TopologicalSpace X] in
theorem radialCoreBack_mem_iff (r : BoundaryFamily J E → X)
    (z : puncturedAttachment r) (U : Set X) :
    radialCoreBack r z ∈ U ↔ z.val ∈ oldCollar r 0 le_rfl U := by
  rcases z with ⟨x | d, hz⟩
  · rfl
  · change r ⟨d.val.1, _⟩ ∈ U ↔
      ∃ h : _, _
    grind

theorem radialCoreBack_continuous (r : BoundaryFamily J E → X) (hr : Continuous r) :
    Continuous (radialCoreBack r) := by
  apply continuous_def.mpr
  intro U hU
  rw [(by
    grind [radialCoreBack_mem_iff] : radialCoreBack r ⁻¹' U =
      Subtype.val ⁻¹' oldCollar r 0 le_rfl U)]
  exact (oldCollar_isOpen r hr 0 le_rfl zero_lt_one U hU).preimage continuous_subtype_val

def radialDiskPath (r : BoundaryFamily J E → X) (j : J) (x : ClosedUnitBall E) :
    C(I, DiskAttachment r) :=
  ⟨fun t => cell r (boundaryFamilyInclusion J E) ⟨j, radialDiskPoint t x⟩,
    (cell_continuous r _).comp (continuous_sigmaMk.comp (by
      apply Continuous.subtype_mk
      fun_prop))⟩

def radialFamily (r : BoundaryFamily J E → X) : DiskAttachment r → C(I, DiskAttachment r)
  | Sum.inl x => ContinuousMap.const I (old r _ x)
  | Sum.inr d => radialDiskPath r d.val.1 d.val.2

theorem radialFamily_cell (r : BoundaryFamily J E → X) (d : DiskFamily J E) :
    radialFamily r (cell r (boundaryFamilyInclusion J E) d) = radialDiskPath r d.1 d.2 := by
  by_cases hd : d ∈ Set.range (boundaryFamilyInclusion J E)
  · obtain ⟨a, rfl⟩ := hd
    rw [cell_boundary r _ (boundaryFamilyInclusion_isClosedEmbedding J E).injective]
    ext t
    change _ =
      cell r (boundaryFamilyInclusion J E) ⟨a.1, radialDiskPoint t (unitBoundaryInclusion E a.2)⟩
    rw [radialDiskPoint_boundary]
    exact (cell_boundary r _ (boundaryFamilyInclusion_isClosedEmbedding J E).injective a).symm
  aesop

/-- The radial homotopy lands in the actual attachment and fixes every
old point at every time. This is the part needed to cellularize paths. -/
def radialCoreHomotopy (r : BoundaryFamily J E → X) (hr : Continuous r) :
    ContinuousMap.Homotopy
      (⟨Subtype.val, continuous_subtype_val⟩ : C(puncturedAttachment r, DiskAttachment r))
      (⟨fun z => old r (boundaryFamilyInclusion J E) (radialCoreBack r z),
        (old_continuous r _).comp (radialCoreBack_continuous r hr)⟩) := by
  let F : C(puncturedAttachment r, C(I, DiskAttachment r)) :=
    ⟨fun z => radialFamily r z.val, (by
      apply ((⟨⟨rfl⟩, quotientMap_surjective r _⟩ : IsQuotientMap (quotientMap r (boundaryFamilyInclusion J E))).continuousOn_isOpen_iff (puncturedAttachment_isOpen r hr)).mpr
      apply continuousOn_of_forall_continuousAt
      rintro (x | d) hz
      · apply IsOpenEmbedding.inl.continuousAt_iff.mp
        let F : C(X × I, DiskAttachment r) :=
          ⟨_, (old_continuous r _).comp continuous_fst⟩
        exact F.curry.continuous.continuousAt
      · apply IsOpenEmbedding.inr.continuousAt_iff.mp
        change ContinuousAt (radialFamily r ∘ cell r _) d
        rw [(funext (radialFamily_cell r) : radialFamily r ∘ _ =
            _)]
        rcases d with ⟨j, x⟩
        apply IsOpenEmbedding.sigmaMk.continuousAt_iff.mp
        exact ((isOpen_lt continuous_const (continuous_norm.comp continuous_subtype_val)).isOpenEmbedding_subtypeVal.continuousAt_iff
           (x := ⟨x, (((cell_mem_oldCollar r 0 le_rfl zero_lt_one Set.univ j x).mp hz).choose)⟩)).mp (by
             let F : C({x : ClosedUnitBall E // _} × I, DiskAttachment r) :=
               ⟨fun z => cell r _ ⟨j, radialDiskPoint z.2 z.1.val⟩,
                 (cell_continuous r _).comp (continuous_sigmaMk.comp (by
                   apply Continuous.subtype_mk
                   exact ((continuous_const.sub continuous_snd.subtype_val).add
                     (continuous_snd.subtype_val.div (by
                     fun_prop) (fun z => ne_of_gt z.1.property))).smul
                       (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)) : Continuous (fun z : {x : ClosedUnitBall E // 0 < ‖x.val‖} × I =>
                 radialDiskPoint z.2 z.1.val)))⟩
             exact F.curry.continuous.continuousAt) : ContinuousOn (radialFamily r) (puncturedAttachment r)).restrict⟩
  refine {
    toContinuousMap := F.uncurry.comp ⟨Prod.swap, continuous_swap⟩
    map_zero_left := ?_
    map_one_left := ?_ }
  · rintro ⟨x | d, hz⟩
    · rfl
    · change cell r _ ⟨d.val.1, radialDiskPoint 0 d.val.2⟩ = Sum.inr d
      rw [radialDiskPoint_zero]
      exact cell_of_not_mem r _ d.val d.property
  · rintro ⟨x | d, hz⟩
    · rfl
    · change cell r (boundaryFamilyInclusion J E) ⟨d.val.1, radialDiskPoint 1 d.val.2⟩ = _
      rw [radialDiskPoint_one d.val.2 _]
      exact cell_boundary r _ (boundaryFamilyInclusion_isClosedEmbedding J E).injective
        ⟨d.val.1, _⟩

theorem radialDiskPoint_positive (t : I) (x : ClosedUnitBall E)
    (hx : 0 < ‖x.val‖) : 0 < ‖(radialDiskPoint t x).val‖ := by
  have hs : 0 < (1 - t) + t / ‖x.val‖ := by
    by_cases ht : t < 1
    · exact add_pos_of_pos_of_nonneg (sub_pos.mpr ht)
        (div_nonneg t.property.1 hx.le)
    · have ht'  := le_antisymm t.property.2 (le_of_not_gt ht)
      simp_all
  change 0 < ‖_ • x.val‖
  aesop

theorem radialDiskPoint_normalize t (x : ClosedUnitBall E)
    hx :
    annulusBoundary 0 le_rfl ⟨radialDiskPoint t x, radialDiskPoint_positive t x hx⟩ =
      annulusBoundary 0 le_rfl ⟨x, hx⟩ := by
  have hs : 0 < 1 - t + t / ‖x.val‖ := by
    by_cases ht : t < 1
    · exact add_pos_of_pos_of_nonneg (sub_pos.mpr ht)
        (div_nonneg t.property.1 hx.le)
    · have ht'  := le_antisymm t.property.2 (le_of_not_gt ht)
      simp_all
  apply Subtype.ext
  change ‖_ • x.val‖⁻¹ •
      _ • x.val = _ • x.val
  rw [norm_smul, Real.norm_of_nonneg hs.le, smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ (ne_of_gt hs), mul_one]

/-- Every radial ray remains over its same point of the old space. -/
theorem radialCoreHomotopy_mem_oldCollar (r : BoundaryFamily J E → X)
    hr t z U
    (hz : z.val ∈ oldCollar r 0 le_rfl U) :
    radialCoreHomotopy r hr (t, z) ∈ oldCollar r 0 le_rfl U := by
  rcases z with ⟨x | d, hzcore⟩
  · exact hz
  · obtain ⟨hx, hU⟩ := hz
    change cell r _
      ⟨d.val.1, radialDiskPoint t d.val.2⟩ ∈ oldCollar r 0 le_rfl U
    rw [cell_mem_oldCollar r 0 le_rfl zero_lt_one]
    grind [radialDiskPoint_normalize]

/-- A path between old points in a disk attachment of dimension at least
two is homotopic, fixing its endpoints, to an actual path in the old space. -/
theorem diskAttachment_path_into_old (r : BoundaryFamily J E → X) (hr : Continuous r)
    (hdim : 1 < Module.rank ℝ E) (x y : X)
    (p : Path (old r (boundaryFamilyInclusion J E) x) (old r (boundaryFamilyInclusion J E) y)) :
    ∃ q : Path x y, Path.Homotopic p (q.map (old_continuous r (boundaryFamilyInclusion J E))) := by
  obtain ⟨q, hq, hpq⟩ := diskAttachment_path_avoid_centers r hr hdim
    (x := old r _ x)
    (y := old r _ y) trivial trivial p
  let Q : Path (⟨old r _ x, trivial⟩ : puncturedAttachment r)
      ⟨old r _ y, trivial⟩ := {
    toFun := fun t => ⟨q t, hq ⟨t, rfl⟩⟩
    continuous_toFun := q.continuous.subtype_mk _
    source' := Subtype.ext q.source
    target' := Subtype.ext q.target }
  let v  := Q.map (radialCoreBack_continuous r hr)
  let H := radialCoreHomotopy r hr
  exact ⟨v, hpq.trans (by
    refine ⟨{
      toFun := _
      continuous_toFun := H.continuous.comp (continuous_fst.prodMk (Q.continuous.comp continuous_snd))
      map_zero_left := fun s => H.map_zero_left _
      map_one_left := fun s => H.map_one_left _
      prop' := ?_ }⟩
    all_goals aesop)⟩

end FiniteChains.RelativeAttachment
namespace FiniteChains.RelativeAttachment
open Set Topology
open scoped Classical unitInterval
/-! Each radial vertex star in an arbitrary disk attachment is genuinely
contractible. The contraction fixes the old vertex and works for infinitely
many incident cells. Pending Lean verification. -/

variable {E V J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace V]

def vertexStar (r : BoundaryFamily J E → V) (v : V) : Set (DiskAttachment r) :=
  oldCollar r 0 le_rfl {v}

omit [TopologicalSpace V] in
theorem vertexStar_subset_core (r : BoundaryFamily J E → V) (v : V) :
    vertexStar r v ⊆ puncturedAttachment r := by
  rintro (x | d) hx
  · trivial
  · exact ⟨hx.choose, trivial⟩

def vertexStarPoint (r : BoundaryFamily J E → V) v : vertexStar r v :=
  ⟨old r _ v, rfl⟩

/-- Restricting the actual radial homotopy gives an actual contraction,
rather than just a claim about the induced fundamental group. -/
def vertexStarContraction (r : BoundaryFamily J E → V) (hr : Continuous r) (v : V) :
    ContinuousMap.Homotopy (ContinuousMap.id (vertexStar r v))
      (ContinuousMap.const _ (vertexStarPoint r v)) := by
  let j : C(vertexStar r v, puncturedAttachment r) :=
    ⟨fun z => ⟨z.val, vertexStar_subset_core r v z.property⟩,
      continuous_subtype_val.subtype_mk _⟩
  let H := radialCoreHomotopy r hr
  refine {
    toFun := fun tx => ⟨H (tx.1, j tx.2),
      radialCoreHomotopy_mem_oldCollar r hr tx.1 (j tx.2) {v} tx.2.property⟩
    continuous_toFun :=
      (H.continuous.comp (continuous_fst.prodMk (j.continuous.comp continuous_snd))).subtype_mk _
    map_zero_left := ?_
    map_one_left := ?_ }
  · aesop
  · intro z
    apply Subtype.ext
    change H (1, j z) = old r _ v
    refine (H.map_one_left _).trans ?_
    have hz  :=
      (radialCoreBack_mem_iff r (j z) {v}).mpr z.property
    simp_all

end FiniteChains.RelativeAttachment
namespace FiniteChains.ClassicalCW
open Set Topology ClassicalSkeletonAttachment RelativeAttachment
open scoped Classical
/-! Actual paths and loops in the given two-dimensional CW complex can be
moved, relative to endpoints already in its one-skeleton, into that original
one-skeleton. The conclusion retains the original space and cells.
Pending Lean verification. -/

def OneSkeleton (K : Whitehead.TwoComplex) := SkeletonCarrier (Set.univ : Set K) 2

instance (K : Whitehead.TwoComplex) : TopologicalSpace (OneSkeleton K) :=
  inferInstanceAs (TopologicalSpace (SkeletonCarrier (Set.univ : Set K) 2))

theorem twoComplex_mem_skeleton_three (K : Whitehead.TwoComplex) x :
    x ∈ CWComplex.skeletonLT (Set.univ : Set K) 3 := by
  obtain ⟨n, j, hj⟩ := by simpa only [Set.mem_iUnion] using (by rw [CWComplex.union]; trivial : x ∈ ⋃ n, ⋃ j : RelCWComplex.cell Set.univ n,
      CWComplex.closedCell n j)
  have hn : n ≤ 2 := by
    by_contra h
    letI := K.dimension n (Nat.lt_of_not_ge h)
    exact isEmptyElim j
  exact CWComplex.skeletonLT_mono 
    (show _ by exact_mod_cast by omega)
    (CWComplex.closedCell_subset_skeletonLT n j hj)

/-- Every path between original one-skeleton points is homotopic to a
path entirely in that original one-skeleton, fixing both endpoints. -/
theorem path_into_oneSkeleton (K : Whitehead.TwoComplex) (x y : OneSkeleton K)
    (p : Path x.val y.val) :
    ∃ q : Path x y, Path.Homotopic p (q.map continuous_subtype_val) := by
  let P : Path (skeletonInclusion Set.univ 2 x)
      (skeletonInclusion Set.univ 2 y) := {
    toFun := fun t => ⟨p t, twoComplex_mem_skeleton_three K _⟩
    continuous_toFun := p.continuous.subtype_mk _
    source' := Subtype.ext p.source
    target' := Subtype.ext p.target }
  let e := skeletonAsDiskAttachment (Set.univ : Set K) 2
  let r := skeletonAttachingMap (Set.univ : Set K) 2
  let P' := (P.map e.continuous).cast
    (skeletonAsDiskAttachment_inclusion Set.univ 2 x).symm
    (skeletonAsDiskAttachment_inclusion Set.univ 2 y).symm
  obtain ⟨q, hq⟩ := by
    apply diskAttachment_path_into_old r r.continuous _ x y P'
    simp
  refine ⟨q, ?_⟩
  have h := hq.map (skeletonAttachmentOrigin Set.univ 2)
  have hleft : P'.map (skeletonAttachmentOrigin Set.univ 2).continuous = p := by
    apply Path.ext
    funext t
    change (skeletonAttachmentHomeomorph Set.univ 2
      ((skeletonAttachmentHomeomorph Set.univ 2).symm _)).val = p t
    aesop
  aesop

end FiniteChains.ClassicalCW
namespace FiniteChains.ClassicalCW
open Topology RelativeAttachment
open scoped unitInterval Classical
/-! Cellular representatives for actual attaching circle maps, including
maps whose chosen starting point is not in the one-skeleton. Four endpoint
motions are extended over the sides, then genuine path cellularization
and corner-compatible homotopy pasting finish the construction. -/

def pointVertexInOneSkeleton (K : Whitehead.TwoComplex) (x : K) : OneSkeleton K :=
  ⟨vertexPoint (pointVertex x), by
    apply CWComplex.skeletonLT_mono 
      (show 0 + 1 ≤ 2 by norm_num)
    apply CWComplex.closedCell_subset_skeletonLT 0 _
    rw [RelCWComplex.closedCell_zero_eq_singleton]
    rfl⟩

/-- Any continuous square-boundary map can be moved into the original
one-skeleton, without any initial condition on its corner values. -/
theorem squareBoundary_into_oneSkeleton (K : Whitehead.TwoComplex)
    (r : C(SquareBoundary, K)) :
    ∃ q : C(SquareBoundary, OneSkeleton K),
      r.Homotopic ((⟨Subtype.val, continuous_subtype_val⟩ : C(OneSkeleton K, K)).comp q) := by
  let v := fun z => pointVertexInOneSkeleton K (r z)
  obtain ⟨l, hl, h⟩ := squareBoundary_homotopic_pasting r (v := fun z => (v z).val)
    (fun z => pointVertexPath (r z))
    (q := fun s l => ∃ q : Path (v (squareSideMap s 0)) (v (squareSideMap s 1)),
      l = q.map continuous_subtype_val)
    fun s l => let ⟨q, h⟩ := path_into_oneSkeleton K _ _ l; ⟨_, ⟨q, rfl⟩, h⟩
  choose q hq using hl
  refine ⟨squareBoundaryPasting (fun s => (q s).toContinuousMap) v fun s => path_endpoints (q s),
    h.trans ?_⟩
  convert ContinuousMap.Homotopic.refl _ using 1
  refine ContinuousMap.ext fun z => ?_
  obtain ⟨⟨s, t⟩, rfl⟩ := squareSideQuotient_surjective z
  change ((squareBoundaryPasting _ _ _ : C(SquareBoundary, OneSkeleton K)) (squareSideMap s t)).val =
    squareBoundaryPasting _ _ _ (squareSideMap s t)
  rw [squareBoundaryPasting_side, squareBoundaryPasting_side, hq]
  rfl

/-- This is the actual normed circle used by classical CW attachments,
not a replacement of the attaching domain by a combinatorial loop. -/
theorem boundary_into_oneSkeleton (K : Whitehead.TwoComplex)
    (r : C(UnitBoundary _, K)) :
    ∃ q : C(UnitBoundary (Fin 2 → ℝ), OneSkeleton K),
      r.Homotopic ((⟨Subtype.val, continuous_subtype_val⟩ : C(OneSkeleton K, K)).comp q) := by
  obtain ⟨q, hq⟩ := squareBoundary_into_oneSkeleton K
    _
  exact ⟨q.comp unitBoundarySquareHomeomorph.toContinuousMap,
    homotopic_comp_homeomorph unitBoundarySquareHomeomorph hq⟩

/-- Arbitrary families are cellularized simultaneously. Each new boundary
has finite support in the original lower-dimensional cells; the whole
family and the old CW complex may both be infinite. -/
theorem boundaryFamily_into_oneSkeleton (K : Whitehead.TwoComplex) {J : Type}
    (r : C(BoundaryFamily J (Fin 2 → ℝ), K)) :
    ∃ q : C(BoundaryFamily J (Fin 2 → ℝ), K),
      r.Homotopic q ∧ FiniteLowerBoundary 2 q := by
  choose q hq using fun j => boundary_into_oneSkeleton K (r.comp (.sigmaMk (X := fun _ : J => UnitBoundary (Fin 2 → ℝ)) j))
  let ι : C(OneSkeleton K, K) := ⟨Subtype.val, continuous_subtype_val⟩
  refine ⟨.sigma fun j => ι.comp (q j), ⟨.sigma fun j => (hq j).some⟩, ?_⟩
  letI : CompactSpace (UnitBoundary (Fin 2 → ℝ)) := isCompact_iff_compactSpace.mp (by
    convert isCompact_sphere (0 : Fin 2 → ℝ) 1 using 1
    ext x
    simp only [Metric.mem_sphere, dist_zero_right]
    rfl)
  intro j
  obtain ⟨support, hsupport⟩ := IsCompact.finite_lower_support (isCompact_range (ι.comp (q j)).continuous) 2
    (by rintro _ ⟨a, rfl⟩; exact (q j a).property)
  exact ⟨support, fun a => hsupport ⟨a, rfl⟩⟩

end FiniteChains.ClassicalCW
namespace FiniteChains.ClassicalGraphModel
open Set Topology RelativeAttachment ContinuousEdgeWords PathReplacement
open scoped Classical unitInterval
/-! Every continuous path between vertices of the literal graph attachment
is homotopic relative endpoints to a finite word in its original edges.
No finiteness or local finiteness of the graph is assumed.
Pending Lean verification. -/

abbrev GraphBall := ClosedUnitBall (Fin 1 → ℝ)

def graphBallSegment (x y : GraphBall) : Path x y where
  toFun t := ⟨Path.segment x.val y.val t, by
    have h := (convex_closedBall 0 1).segment_subset
      (by aesop)
      (by aesop)
      (show Path.segment x.val y.val t ∈ segment ℝ x.val y.val by
        rw [← Path.range_segment]
        grind)
    simp_all⟩
  continuous_toFun := (Path.segment x.val y.val).continuous.subtype_mk _
  source' := Subtype.ext (Path.segment x.val y.val).source
  target' := Subtype.ext (Path.segment x.val y.val).target

def graphSnapBoundary (x : GraphBall) : UnitBoundary (Fin 1 → ℝ) :=
  if h : 0 < ‖x.val‖ then annulusBoundary 0 le_rfl ⟨x, h⟩ else graphBoundaryNeg

variable {V J : Type} [TopologicalSpace V]
  (r : BoundaryFamily J (Fin 1 → ℝ) → V)

def graphCellMap (j : J) : C(GraphBall, DiskAttachment r) :=
  ⟨fun x => cell r _ ⟨j, x⟩,
    (cell_continuous r _).comp continuous_sigmaMk⟩

theorem graphCellMap_interior (j : J) (x : OpenNormBall (Fin 1 → ℝ)) :
    graphCellMap r j ⟨x.val, x.property.le⟩ = openDiskMap r j x := by
  exact cell_of_not_mem r _ ⟨j, ⟨x.val, x.property.le⟩⟩
    (fun h => (ne_of_lt x.property)
      ((boundaryFamilyInclusion_range J _ _).mp h))

def graphOpenPath (j : J) (x y : OpenNormBall (Fin 1 → ℝ))
    (P : Path (⟨x.val, x.property.le⟩ : GraphBall) ⟨y.val, y.property.le⟩) :
    Path (openDiskMap r j x) (openDiskMap r j y) :=
  (P.map (graphCellMap r j).continuous).cast (graphCellMap_interior r j x).symm
    (graphCellMap_interior r j y).symm

def graphSnap : DiskAttachment r → V
  | Sum.inl v => v
  | Sum.inr d => r ⟨d.val.1, graphSnapBoundary d.val.2⟩

def graphConnector (z : DiskAttachment r) :
    Path z (old r _ (graphSnap r z)) :=
  match z with
  | Sum.inl _ => Path.refl _
  | Sum.inr d =>
      ((graphBallSegment d.val.2 (unitBoundaryInclusion _ (graphSnapBoundary d.val.2))).map
        (graphCellMap r d.val.1).continuous).cast
          (cell_of_not_mem r _ d.val d.property).symm
          (cell_boundary r _ (boundaryFamilyInclusion_isClosedEmbedding J _).injective
            ⟨d.val.1, graphSnapBoundary d.val.2⟩).symm

omit [TopologicalSpace V] in
theorem graphSnap_of_mem_vertexStar {v : V} {z : DiskAttachment r}
    (hz : z ∈ vertexStar r v) : graphSnap r z = v := by
  cases z with
  | inl w => exact hz
  | inr d =>
    obtain ⟨hx, hv⟩ := hz <;> simp_all [graphSnap, graphSnapBoundary]

theorem graphConnector_eq_radial (hr : Continuous r)
    (z : puncturedAttachment r) :
    ∀ t : I, graphConnector r z.val t = radialCoreHomotopy r hr (t, z) := by
  rcases z with ⟨v | d, hz⟩
  · intro t
    rfl
  · obtain ⟨hx, _⟩ := hz
    intro t
    change cell r _
        ⟨d.val.1, _⟩ =
      cell r (boundaryFamilyInclusion J _)
        ⟨d.val.1, ⟨((1 - t) + t / ‖d.val.2.val‖) • d.val.2.val, _⟩⟩
    apply congrArg (cell r _)
    apply congrArg (Sigma.mk d.val.1)
    apply Subtype.ext
    change Path.segment d.val.2.val (graphSnapBoundary d.val.2).val t =
      _ • d.val.2.val
    rw [Path.segment_apply, AffineMap.lineMap_apply_module, graphSnapBoundary, dif_pos hx]
    change _ +
      _ • (_ • d.val.2.val) = _
    module

theorem graphConnector_range_vertexStar (hr : Continuous r) {v : V}
    {z : DiskAttachment r} (hz : z ∈ vertexStar r v) :
    Set.range (graphConnector r z) ⊆ vertexStar r v := by
  rintro _ ⟨t, rfl⟩
  rw [graphConnector_eq_radial r hr ⟨z, vertexStar_subset_core r v hz⟩ t]
  exact radialCoreHomotopy_mem_oldCollar r hr t _ {v} hz

def graphBoundaryPath j a b
    (p : Path (unitBoundaryInclusion _ a) (unitBoundaryInclusion _ b)) :
    Path (old r _ (r ⟨j, a⟩))
      (old r (boundaryFamilyInclusion J _) (r ⟨j, b⟩)) :=
  (p.map (graphCellMap r j).continuous).cast
    (cell_boundary r _ (boundaryFamilyInclusion_isClosedEmbedding J _).injective ⟨j, a⟩).symm
    (cell_boundary r _ (boundaryFamilyInclusion_isClosedEmbedding J _).injective ⟨j, b⟩).symm

def graphClosedEdgePath :
    Path (unitBoundaryInclusion _ graphBoundaryNeg) (unitBoundaryInclusion _ graphBoundaryPos) where
  toFun := graphDiskHomeomorph
  continuous_toFun := graphDiskHomeomorph.continuous
  source' := graphDiskHomeomorph_zero
  target' := graphDiskHomeomorph_one

theorem graphBoundaryPath_refl (j : J) (a : UnitBoundary (Fin 1 → ℝ)) :
    graphBoundaryPath r j a a (Path.refl _) =
      Path.refl (old r (boundaryFamilyInclusion J (Fin 1 → ℝ)) (r ⟨j, a⟩)) := by
  apply Path.ext
  funext t
  exact cell_boundary r _ (boundaryFamilyInclusion_isClosedEmbedding J _).injective ⟨j, a⟩

theorem graphBoundaryPath_isWord (j : J) (a b : UnitBoundary (Fin 1 → ℝ))
    (p : Path (unitBoundaryInclusion _ a) (unitBoundaryInclusion _ b)) :
    IsWord (graphSrc r) (graphTgt r) (old r (boundaryFamilyInclusion J (Fin 1 → ℝ)))
      (graphEdgePath r) (graphBoundaryPath r j a b p) := by
  letI := by
    letI := Metric.contractibleSpace_closedBall (E := Fin 1 → ℝ) (x := 0) zero_le_one
    let e : Metric.closedBall (0 : Fin 1 → ℝ) 1 ≃ₜ GraphBall := Homeomorph.setCongr (by
      aesop)
    exact e.symm.toHomotopyEquiv.simplyConnectedSpace
  rcases graphBoundary_cases a with rfl | rfl <;>
    rcases graphBoundary_cases b with rfl | rfl
  · refine ⟨[], rfl, ?_⟩
    have h' : Path.Homotopic (graphBoundaryPath r j graphBoundaryNeg graphBoundaryNeg p)
        (graphBoundaryPath r j graphBoundaryNeg graphBoundaryNeg _) := ((SimplyConnectedSpace.paths_homotopic p (Path.refl _)).map _).pathCast _ _
    simp_all [graphBoundaryPath_refl]
  · exact ⟨[(j, true)], ⟨rfl, rfl⟩, (((SimplyConnectedSpace.paths_homotopic p graphClosedEdgePath).map _).pathCast _ _).trans (Path.Homotopic.trans_refl _).symm⟩
  · exact ⟨[(j, false)], ⟨rfl, rfl⟩, (((SimplyConnectedSpace.paths_homotopic p graphClosedEdgePath.symm).map _).pathCast _ _).trans (Path.Homotopic.trans_refl _).symm⟩
  · refine ⟨[], rfl, ?_⟩
    have h' : Path.Homotopic (graphBoundaryPath r j graphBoundaryPos graphBoundaryPos p)
        (graphBoundaryPath r j graphBoundaryPos graphBoundaryPos _) := ((SimplyConnectedSpace.paths_homotopic p (Path.refl _)).map _).pathCast _ _
    simp_all [graphBoundaryPath_refl]

theorem graph_isWord_local_edge (j : J) {x y : DiskAttachment r}
    (p : Path x y) (hp : Set.range p ⊆ openDisk r j) :
    IsWord (graphSrc r) (graphTgt r) (old r (boundaryFamilyInclusion J (Fin 1 → ℝ)))
      (graphEdgePath r) (((graphConnector r x).symm.trans p).trans (graphConnector r y)) := by
  obtain ⟨x, rfl⟩ := hp p.source_mem_range
  obtain ⟨y, rfl⟩ := hp p.target_mem_range
  obtain ⟨P, rfl⟩ := (by
    let e := (openDiskMap_isOpenEmbedding r j).isEmbedding.toHomeomorph
    let Q : Path (e x) (e y) := {
      toFun := fun t => ⟨p t, hp ⟨t, rfl⟩⟩
      continuous_toFun := p.continuous.subtype_mk _
      source' := Subtype.ext p.source
      target' := Subtype.ext p.target }
    let incl : C(OpenNormBall (Fin 1 → ℝ), GraphBall) :=
      ⟨fun x => ⟨x.val, x.property.le⟩, continuous_subtype_val.subtype_mk _⟩
    let P := ((Q.map e.symm.continuous).cast (e.symm_apply_apply x).symm
      (e.symm_apply_apply y).symm).map incl.continuous
    refine ⟨P, ?_⟩
    apply Path.ext
    funext t
    change graphCellMap r j ⟨_, _⟩ = p t
    rw [graphCellMap_interior]
    exact congrArg Subtype.val (e.apply_symm_apply _) : ∃ P : Path (⟨x.val, x.property.le⟩ : GraphBall) ⟨y.val, y.property.le⟩,
      graphOpenPath r j x y P = p)
  let a : GraphBall := ⟨x.val, x.property.le⟩
  let b : GraphBall := ⟨y.val, y.property.le⟩
  let A := graphSnapBoundary a
  let B := graphSnapBoundary b
  let Q := ((graphBallSegment a (unitBoundaryInclusion _ A)).symm.trans P).trans
    (graphBallSegment b (unitBoundaryInclusion _ B))
  have h := graphBoundaryPath_isWord r j A B Q
  have he : graphBoundaryPath r j A B Q =
      (((graphConnector r _).symm.trans (graphOpenPath r j x y P)).trans
        (graphConnector r _)) := by
    apply Path.ext
    funext t
    simp  [graphBoundaryPath, Q, Path.trans_apply]
    split_ifs <;> rfl
  simp_all

theorem graph_isWord_local_vertex (hr : Continuous r) (v : V) {x y : DiskAttachment r}
    (p : Path x y) (hp : Set.range p ⊆ vertexStar r v) :
    IsWord (graphSrc r) (graphTgt r) (old r (boundaryFamilyInclusion J (Fin 1 → ℝ)))
      (graphEdgePath r) (((graphConnector r x).symm.trans p).trans (graphConnector r y)) := by
  have hx := hp p.source_mem_range
  have hy := hp p.target_mem_range
  refine ⟨[], ((graphSnap_of_mem_vertexStar r hx).trans (graphSnap_of_mem_vertexStar r hy).symm), ?_⟩
  apply Comb.paths_homotopic_of_range_subset (by
    letI := (contractible_iff_id_nullhomotopic _).mpr
        ⟨vertexStarPoint r v, ⟨vertexStarContraction r hr v⟩⟩
    change SimplyConnectedSpace _
    infer_instance : IsSimplyConnected (vertexStar r v))
  · exact range_trans_subset _ _
      (range_trans_subset _ _ (range_symm_subset _ (graphConnector_range_vertexStar r hr hx)) hp)
      (graphConnector_range_vertexStar r hr hy)
  · rintro _ ⟨t, rfl⟩
    exact graphSnap_of_mem_vertexStar r hx

/-- Every path between actual vertices is represented by a finite list of
the actual original oriented edges. -/
theorem graph_path_isWord [DiscreteTopology V] (hr : Continuous r) (v w : V)
    (p : Path (old r (boundaryFamilyInclusion J (Fin 1 → ℝ)) v)
      (old r (boundaryFamilyInclusion J (Fin 1 → ℝ)) w)) :
    IsWord (graphSrc r) (graphTgt r) (old r (boundaryFamilyInclusion J (Fin 1 → ℝ)))
      (graphEdgePath r) p := by
  let U  := Sum.elim (vertexStar r) (openDisk r)
  apply (isWord_of_open_cover _ _
    _ _
    U (by
    rintro (v | j)
    · exact oldCollar_isOpen r hr 0 le_rfl zero_lt_one {v} (isOpen_discrete _)
    · exact openDisk_isOpen r j) (by
    rintro (v | d) _
    · exact Set.mem_iUnion.mpr ⟨Sum.inl v, rfl⟩
    · exact Set.mem_iUnion.mpr ⟨Sum.inr d.val.1, ⟨⟨d.val.2.val, (lt_of_le_of_ne d.val.2.property
        (fun h => d.property ((boundaryFamilyInclusion_range J _ _).mpr h)))⟩, rfl⟩⟩) _ _ (by
    grind [graph_isWord_local_vertex, graph_isWord_local_edge] : ∀ i {x y : DiskAttachment r} (p : Path x y), Set.range p ⊆ U i →
      IsWord _ _ _
        _ (((graphConnector r x).symm.trans p).trans _)) p).of_homotopic
  exact ((Path.Homotopic.refl_trans p).hcomp (Path.Homotopic.refl _)
    |>.trans (Path.Homotopic.trans_refl p)).symm

end FiniteChains.ClassicalGraphModel
namespace FiniteChains.ClassicalGraphModel
open Set Topology RelativeAttachment ContinuousEdgeWords
open scoped Classical unitInterval
/-! Genuine attaching-circle maps into a graph can be replaced by finite
words in its actual edges, through homotopies entirely in that graph. Four
side words retain their exact parametrized attaching map. Pending Lean
verification. -/

variable {V J : Type} [TopologicalSpace V]
  (r : BoundaryFamily J (Fin 1 → ℝ) → V)

/-- Finite words on the four sides, with their exact corner incidences. -/
structure BoundaryWords where
  vertex : SquareBoundary → V
  word : SquareSide → List (J × Bool)
  isPath : ∀ s, Comb.IsPath (graphSrc r) (graphTgt r) (word s)
    (vertex (squareSideMap s 0)) (vertex (squareSideMap s 1))

namespace BoundaryWords

variable {r} (W : BoundaryWords r)

def sidePath (s : SquareSide) :
    Path (old r (boundaryFamilyInclusion J (Fin 1 → ℝ)) (W.vertex (squareSideMap s 0)))
      (old r (boundaryFamilyInclusion J (Fin 1 → ℝ)) (W.vertex (squareSideMap s 1))) :=
  realize (graphSrc r) (graphTgt r) (old r (boundaryFamilyInclusion J (Fin 1 → ℝ)))
    (graphEdgePath r) (W.word s) (W.isPath s)

theorem sidePath_endpoint (s : SquareSide) (t : I) (ht : t = 0 ∨ t = 1) :
    W.sidePath s t = old r (boundaryFamilyInclusion J (Fin 1 → ℝ))
      (W.vertex (squareSideMap s t)) := by
  rcases ht with rfl | rfl
  · exact (W.sidePath s).source
  · exact (W.sidePath s).target

def squareMap : C(SquareBoundary, DiskAttachment r) :=
  squareBoundaryPasting _
    (fun z => old r _ _)
    W.sidePath_endpoint

@[simp] theorem squareMap_side (s : SquareSide) (t : I) :
    W.squareMap (squareSideMap s t) = W.sidePath s t :=
  squareBoundaryPasting_side _ _ _ s t

def boundaryMap : C(UnitBoundary (Fin 2 → ℝ), DiskAttachment r) :=
  W.squareMap.comp unitBoundarySquareHomeomorph.toContinuousMap

/-- The based combinatorial word obtained by travelling around the four
sides, reversing the two sides whose coordinate direction opposes travel. -/
def loopWord : List (J × Bool) :=
  List.append (α := J × Bool)
    (List.append (α := J × Bool)
      (List.append (W.word (0, false)) (W.word (1, true)))
      (Comb.revPath (X := graphCx r) (W.word (0, true))))
    (Comb.revPath (X := graphCx r) (W.word (1, false)))

theorem corner01 : squareSideMap (0, false) 1 = squareSideMap (1, true) 0 := by
  apply Subtype.ext
  funext i
  fin_cases i <;> rfl

theorem corner11 : squareSideMap (1, true) 1 = squareSideMap (0, true) 1 := by
  apply Subtype.ext
  funext i
  fin_cases i <;> rfl

theorem corner10 : squareSideMap (0, true) 0 = squareSideMap (1, false) 1 := by
  apply Subtype.ext
  funext i
  fin_cases i <;> rfl

theorem corner00 : squareSideMap (1, false) 0 = squareSideMap (0, false) 0 := by
  apply Subtype.ext
  funext i
  fin_cases i <;> rfl

omit [TopologicalSpace V] in
theorem loopWord_isPath : Comb.IsPath (graphSrc r) (graphTgt r) W.loopWord
    (W.vertex (squareSideMap (0, false) 0)) (W.vertex (squareSideMap (0, false) 0)) := by
  have h₁ := W.isPath (1, true)
  have h₂ := Comb.isPath_revPath (X := graphCx r) (W.isPath (0, true))
  have h₃ := Comb.isPath_revPath (X := graphCx r) (W.isPath (1, false))
  rw [← corner01] at h₁
  rw [← corner11] at h₂
  rw [← corner10, corner00] at h₃
  exact (((W.isPath (0, false)).append h₁).append h₂).append h₃

end BoundaryWords

/-- The endpoint motions and edge-word homotopies descend through the
actual four-side quotient. No cellular approximation premise is assumed. -/
theorem squareMap_homotopic_boundaryWords [DiscreteTopology V] (hr : Continuous r)
    (f : C(SquareBoundary, DiskAttachment r)) :
    ∃ W : BoundaryWords r, f.Homotopic W.squareMap := by
  obtain ⟨l, hl, h⟩ := squareBoundary_homotopic_pasting f (fun z => graphConnector r (f z))
    (q := fun s l => ∃ w h, l = realize (graphSrc r) (graphTgt r)
      (old r (boundaryFamilyInclusion J (Fin 1 → ℝ))) (graphEdgePath r) w h)
    fun s l => let ⟨w, h, k⟩ := graph_path_isWord r hr _ _ l; ⟨_, ⟨w, h, rfl⟩, k⟩
  choose w hw h' using hl
  obtain rfl := funext h'
  exact ⟨⟨fun z => graphSnap r (f z), w, hw⟩, h⟩

theorem boundaryMap_homotopic_boundaryWords [DiscreteTopology V] (hr : Continuous r)
    (f : C(UnitBoundary (Fin 2 → ℝ), DiskAttachment r)) :
    ∃ W : BoundaryWords r, f.Homotopic W.boundaryMap := by
  obtain ⟨W, hW⟩ := squareMap_homotopic_boundaryWords r hr
    (f.comp (unitBoundarySquareHomeomorph.symm : C(_, _)))
  exact ⟨W, homotopic_comp_homeomorph _ hW⟩

end FiniteChains.ClassicalGraphModel
namespace FiniteChains.ClassicalGraphModel
open RelativeAttachment
open scoped Classical unitInterval Topology
section
/-! Attaching word disks cannot connect distinct graph components.
Thus connectedness of an actual word-disk model supplies connectedness
of its labelled combinatorial graph. No finiteness is required. Unverified. -/

variable {V J M : Type} [TopologicalSpace V] [DiscreteTopology V]
  (r : BoundaryFamily J (Fin 1 → ℝ) → V)

def graphComponentSetoid : Setoid V where
  r := Comb.Reach (graphCx r)
  iseqv := {
    refl := Comb.reach_self (graphCx r)
    symm := by
      rintro a b ⟨l, hl⟩
      exact ⟨Comb.revPath l, Comb.isPath_revPath hl⟩
    trans := by
      rintro a b c ⟨l, hl⟩ ⟨m, hm⟩
      exact ⟨l ++ m, hl.append hm⟩ }

abbrev GraphComponents := Quotient (graphComponentSetoid r)
local instance : TopologicalSpace (GraphComponents r) := ⊥
local instance : DiscreteTopology (GraphComponents r) := ⟨rfl⟩

def graphComponentMap : C(DiskAttachment r, GraphComponents r) :=
  desc r (boundaryFamilyInclusion J (Fin 1 → ℝ))
    ⟨Quotient.mk _, continuous_of_discreteTopology⟩
    ⟨fun d => Quotient.mk _ (graphSrc r d.1),
      continuous_sigma (fun j =>
        (continuous_const : Continuous (fun _ : ClosedUnitBall (Fin 1 → ℝ) =>
          Quotient.mk (graphComponentSetoid r) (graphSrc r j))))⟩
    (fun a => by
      rcases a with ⟨j, a⟩
      rcases graphBoundary_cases a with rfl | rfl
      · rfl
      · apply Eq.symm
        exact Quotient.sound (⟨[(j, true)], rfl, rfl⟩))

theorem graphComponentMap_path 
    (p : Path (old r _ x)
      (old r _ y)) t :
    graphComponentMap r (p t) = Quotient.mk _ x := by
  simpa [graphComponentMap] using TotallyDisconnectedSpace.eq_of_continuous
    _ ((graphComponentMap r).continuous.comp p.continuous) t 0

variable (W : M → BoundaryWords r)

def boundaryWordsAttaching : C(BoundaryFamily M (Fin 2 → ℝ), DiskAttachment r) :=
  ⟨fun a => (W a.1).boundaryMap a.2, continuous_sigma (fun m => (W m).boundaryMap.continuous)⟩

def wordDiskComponentMap : C(DiskAttachment (boundaryWordsAttaching r W), GraphComponents r) :=
  desc (boundaryWordsAttaching r W) (boundaryFamilyInclusion M (Fin 2 → ℝ))
    (graphComponentMap r)
    ⟨fun d => Quotient.mk _ ((W d.1).vertex (squareSideMap (0, false) 0)),
      continuous_sigma (fun j =>
        (continuous_const : Continuous (fun _ : ClosedUnitBall (Fin 2 → ℝ) =>
          Quotient.mk (graphComponentSetoid r) ((W j).vertex (squareSideMap (0, false) 0)))))⟩
    (fun a => by
      have hedge s :
          Quotient.mk _ ((W a.1).vertex (squareSideMap s 0)) =
            Quotient.mk (graphComponentSetoid r) ((W a.1).vertex (squareSideMap s 1)) := Quotient.sound ⟨(W a.1).word s, (W a.1).isPath s⟩
      have hcorner (s : SquareSide) :
          Quotient.mk (graphComponentSetoid r) ((W a.1).vertex (squareSideMap s 0)) =
            Quotient.mk (graphComponentSetoid r) ((W a.1).vertex (squareSideMap (0, false) 0)) := by
        rcases s with ⟨i, b⟩
        fin_cases i <;> cases b
        · rfl
        · have h₁ : squareSideMap (0, true) 0 = squareSideMap (1, false) 1 := by
            apply Subtype.ext
            funext i
            fin_cases i <;> rfl
          have h₀ : squareSideMap (1, false) 0 = squareSideMap (0, false) 0 := by
            apply Subtype.ext
            funext i
            fin_cases i <;> rfl
          grind
        · have h₀ : squareSideMap (1, false) 0 = squareSideMap (0, false) 0 := by
            apply Subtype.ext
            funext i
            fin_cases i <;> rfl
          grind
        · have h₀ : squareSideMap (1, true) 0 = squareSideMap (0, false) 1 := by
            apply Subtype.ext
            funext i
            fin_cases i <;> rfl
          grind
      obtain ⟨⟨s, t⟩, hs⟩ := squareSideQuotient_surjective (unitBoundarySquareHomeomorph a.2)
      change squareSideMap s t = unitBoundarySquareHomeomorph a.2 at hs
      change graphComponentMap r ((W a.1).squareMap (unitBoundarySquareHomeomorph a.2)) = _
      rw [← hs, (W a.1).squareMap_side, graphComponentMap_path]
      exact hcorner s)

theorem graphCx_isConnected_of_wordDisks
    [PreconnectedSpace (DiskAttachment (boundaryWordsAttaching r W))] :
    Comb.IsConnected (graphCx r) := by
  intro a b
  apply Quotient.exact (s := graphComponentSetoid r)
  exact TotallyDisconnectedSpace.eq_of_continuous _
    (wordDiskComponentMap r W).continuous
    (old _ _ (old r _ a)) (old _ _ (old r _ b))

omit [DiscreteTopology V] in
theorem graph_vertices_nonempty_of_wordDisks
    [Nonempty (DiskAttachment (boundaryWordsAttaching r W))] : Nonempty V := by
  obtain ⟨x⟩ := (inferInstance : Nonempty (DiskAttachment (boundaryWordsAttaching r W)))
  obtain ⟨z, rfl⟩ := quotientMap_surjective _
    _ x
  cases z with
  | inr d => exact ⟨(W d.1).vertex (squareSideMap (0, false) 0)⟩
  | inl x =>
    obtain ⟨z, rfl⟩ := quotientMap_surjective r _ x
    cases z with
    | inl v => exact ⟨v⟩
    | inr d => exact ⟨graphSrc r d.1⟩

end
end FiniteChains.ClassicalGraphModel
namespace FiniteChains.ClassicalGraphModel
open RelativeAttachment
open scoped Classical unitInterval
/-! Collapsing the graph's spanning tree changes the actual boundary
map to the word obtained by deleting tree letters. The homotopy is
constructed on all four sides with fixed corner values. Unverified. -/

variable {V J : Type} [TopologicalSpace V] [DiscreteTopology V]
  (r : BoundaryFamily J (Fin 1 → ℝ) → V) (hr : Continuous r)
  (T : Comb.SpanningTree (graphCx r))

def BoundaryWords.eraseTree (W : BoundaryWords r) :
    BoundaryWords (roseAttaching {j : J // ¬T.isTree j}) where
  vertex := fun _ => PUnit.unit
  word s := treeLetters r T (W.word s)
  isPath _ := rose_word_isPath _

omit [TopologicalSpace V] [DiscreteTopology V] in
theorem BoundaryWords.eraseTree_loopWord (W : BoundaryWords r) :
    (W.eraseTree r T).loopWord = treeLetters r T W.loopWord := by
  simp  [BoundaryWords.loopWord, BoundaryWords.eraseTree,
    treeLetters_append, treeLetters_revPath]

omit [TopologicalSpace V] [DiscreteTopology V] in
theorem BoundaryWords.eraseTree_mk (W : BoundaryWords r) :
    FreeGroup.mk (W.eraseTree r T).loopWord = Comb.SpanningTree.pathWord T W.loopWord := by
  rw [W.eraseTree_loopWord, treeLetters_mk]

theorem BoundaryWords.collapse_homotopic_eraseTree (W : BoundaryWords r) :
    ((graphRoseHomotopyEquiv r hr T).toFun.comp W.boundaryMap).Homotopic
      (W.eraseTree r T).boundaryMap := by
  let W' := W.eraseTree r T
  let H s := Classical.choice
    (collapsedWordPath_homotopic_treeWord r hr T _ (W.isPath s))
  have hend : ∀ s t u, u = 0 ∨ u = 1 →
      H s (t, u) = roseVertex _ := by
    aesop
  let G := squareBoundaryHomotopyPasting _
    (fun _ _ => _) hend
  let HG : ((graphRoseHomotopyEquiv r hr T).toFun.comp W.squareMap).Homotopy W'.squareMap := {
    toContinuousMap := G
    map_zero_left := by
      intro z
      obtain ⟨⟨s, u⟩, rfl⟩ := squareSideQuotient_surjective z
      change squareBoundaryHomotopyPasting _ _ hend (0, squareSideMap s u) = _
      rw [squareBoundaryHomotopyPasting_side]
      change H s (0, u) = graphRoseHomotopyEquiv r hr T (W.squareMap (squareSideMap s u))
      rw [(H s).apply_zero, W.squareMap_side]
      rfl
    map_one_left := by
      intro z
      obtain ⟨⟨s, u⟩, rfl⟩ := squareSideQuotient_surjective z
      change squareBoundaryHomotopyPasting _ _ hend (1, squareSideMap s u) = _
      change _ = W'.squareMap (squareSideMap s u)
      aesop }
  exact ⟨HG.compContinuousMap unitBoundarySquareHomeomorph.toContinuousMap⟩

end FiniteChains.ClassicalGraphModel
namespace FiniteChains.ClassicalCW
open Set Topology ClassicalSkeletonAttachment RelativeAttachment ClassicalGraphModel ContinuousEdgeWords
open scoped Classical
/-! The actual graph underlying the original CW one-skeleton. Its vertices
are the literal zero-skeleton points and its edges the original one-cell
indices. Connectedness and finite edge-word representatives are proved from
the original CW axioms. Pending Lean verification. -/

variable {X : Type} [TopologicalSpace X] [T2Space X] [CWComplex (Set.univ : Set X)]

theorem isClosed_of_closedCell_constant S
    (hS : ∀ n (j : RelCWComplex.cell (Set.univ : Set X) n),
      CWComplex.closedCell n j ⊆ S ∨ Disjoint (CWComplex.closedCell n j) S) : IsClosed S := by
  apply (CWComplex.closed Set.univ S (Set.subset_univ _)).mpr
  intro n j
  rcases hS n j with h | h
  · rw [Set.inter_eq_right.mpr h]
    exact CWComplex.isClosed_closedCell
  · rw [Set.disjoint_iff_inter_eq_empty.mp h.symm]
    exact isClosed_empty

/-- Connected classical CW complexes are actually path connected. -/
theorem cw_pathConnectedSpace [ConnectedSpace X] : PathConnectedSpace X where
  nonempty := inferInstance
  joined x y := by
    have h := (by
      have hcell (n : ℕ) (j : RelCWComplex.cell (Set.univ : Set X) n) :
          CWComplex.closedCell n j ⊆ pathComponent x ∨
            Disjoint (CWComplex.closedCell n j) (pathComponent x) := by
        by_cases h : (CWComplex.closedCell n j ∩ pathComponent x).Nonempty
        · obtain ⟨y, hy, hxy⟩ := h
          left
          intro z hz
          exact hxy.trans ((closedCell_joined n j hy hz).joined)
        · exact Or.inr (Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp h))
      refine ⟨isClosed_of_closedCell_constant (pathComponent x) hcell, ?_⟩
      apply isClosed_compl_iff.mp
      apply isClosed_of_closedCell_constant
      intro n j
      rcases hcell n j with h | h
      · right
        exact Set.disjoint_left.mpr (fun _ hy hz => hz (h hy))
      · left
        intro y hy hz
        exact Set.disjoint_left.mp h hy hz : IsClopen (pathComponent x)).eq_univ (pathComponent.nonempty x)
    exact (show y ∈ pathComponent x from by grind)

theorem zeroSkeleton_cellSeparated :
    CellSeparated (CWComplex.skeletonLT (Set.univ : Set X) (1 : ℕ∞) : Set X) := by
  intro n j
  by_cases hn : n = 0
  · subst n
    exact (Set.subsingleton_singleton ).anti (by
      intro x hx
      simpa  [CWComplex.openCell_zero_eq_singleton] using hx.2)
  · intro x hx y hy
    exact False.elim (Set.disjoint_left.mp
      (CWComplex.disjoint_skeletonLT_openCell  
        (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)) hx.1 hx.2)

theorem zeroSkeleton_discrete :
    DiscreteTopology (SkeletonCarrier (Set.univ : Set X) 1) :=
  (zeroSkeleton_cellSeparated ).isDiscrete.to_subtype

def zeroCellPoint (j : RelCWComplex.cell (Set.univ : Set X) 0) :
    SkeletonCarrier (Set.univ : Set X) 1 :=
  ⟨vertexPoint j, CWComplex.closedCell_subset_skeletonLT 0 j
    (by rw [CWComplex.closedCell_zero_eq_singleton]; rfl)⟩

/-- The literal original zero-cells label the vertices bijectively. -/
def zeroCellEquiv : RelCWComplex.cell (Set.univ : Set X) 0 ≃
    SkeletonCarrier (Set.univ : Set X) 1 :=
  Equiv.ofBijective zeroCellPoint (by
    constructor
    · intro i j h
      have hi : vertexPoint i ∈ CWComplex.openCell 0 i := by
        rw [CWComplex.openCell_zero_eq_singleton]
        rfl
      have hlabel := RelCWComplex.eq_of_not_disjoint_openCell
        (fun hd => Set.disjoint_left.mp hd hi (by
        have hv : vertexPoint i = vertexPoint j := congrArg Subtype.val h
        simp_all [vertexPoint] : vertexPoint i ∈ CWComplex.openCell 0 j))
      grind
    · intro x
      have hx := x.property
      change x.val ∈ (CWComplex.skeletonLT (Set.univ : Set X) 1 : Set X) at hx
      rw [← CWComplex.iUnion_openCell_eq_skeletonLT] at hx
      obtain ⟨n, hn, j, hj⟩ := by simpa only [Set.mem_iUnion] using hx
      have hn'  := by exact_mod_cast hn
      have hn0 : n = 0 := by omega
      subst n
      exact ⟨j, Subtype.ext (show x.val = vertexPoint j from by
        simpa  [CWComplex.openCell_zero_eq_singleton, vertexPoint] using hj).symm⟩)

variable (K : Whitehead.TwoComplex)

theorem oneSkeleton_pathConnectedSpace : PathConnectedSpace (OneSkeleton K) where
  nonempty := by
    let x : K := Classical.choice inferInstance
    let j := pointVertex x
    exact ⟨skeletonInclusion Set.univ 1 (zeroCellPoint j)⟩
  joined x y := by
    letI := cw_pathConnectedSpace (X := K)
    obtain ⟨p⟩ := PathConnectedSpace.joined x.val y.val
    obtain ⟨q, _⟩ := path_into_oneSkeleton K x y p
    exact ⟨q⟩

abbrev originalGraphAttaching := skeletonAttachingMap (Set.univ : Set K) 1

def originalGraph : Comb.Complex2 := graphCx (originalGraphAttaching K)

/-- The original graph admits a spanning tree, including for arbitrary
infinite cell families. Its existence uses actual continuous connectedness. -/
theorem originalGraph_exists_spanningTree (v : SkeletonCarrier (Set.univ : Set K) 1) :
    ∃ T : Comb.SpanningTree (originalGraph K), T.root = v :=
  Comb.SpanningTree.exists_of_isConnected (by
    letI := zeroSkeleton_discrete (X := K)
    letI : PathConnectedSpace (SkeletonCarrier (Set.univ : Set K) 2) :=
      oneSkeleton_pathConnectedSpace K
    let e := skeletonAsDiskAttachment (Set.univ : Set K) 1
    letI  :=
      e.surjective.pathConnectedSpace e.continuous
    intro v w
    obtain ⟨p⟩ := PathConnectedSpace.joined
      _
      (old (⇑(originalGraphAttaching K)) (boundaryFamilyInclusion (RelCWComplex.cell univ 1) _) w)
    obtain ⟨l, hl, _⟩ := graph_path_isWord (⇑(originalGraphAttaching K)) (originalGraphAttaching K).continuous v w p <;> aesop : Comb.IsConnected (originalGraph K)) v

end FiniteChains.ClassicalCW
namespace FiniteChains.ClassicalCW
open ClassicalSkeletonAttachment ClassicalGraphModel RelativeAttachment Set Topology
open scoped Classical unitInterval
/-! Original subcomplex inclusions induce compatible graph inclusions and
actual maps of disk models, retaining every original vertex and edge.
This is the simultaneous graph datum for necessity. Unverified source. -/

variable {X : Type} [TopologicalSpace X] [T2Space X] [CWComplex (Set.univ : Set X)]
  {C D E : CWComplex.Subcomplex (Set.univ : Set X)}

theorem subcomplex_cell_mono (h : (C : Set X) ⊆ D) (n : ℕ) : C.I n ⊆ D.I n := by
  intro j hj
  have hx := CWComplex.map_zero_mem_openCell  n j
  by_contra hn
  exact Set.disjoint_left.mp (D.disjoint_openCell_subcomplex_of_not_mem hn) hx (h (C.openCell_subset_of_mem hj hx))

def subcomplexCellInclusion (h : (C : Set X) ⊆ D) (n : ℕ) :
    RelCWComplex.cell (C : Set X) n ↪ RelCWComplex.cell (D : Set X) n :=
  ⟨fun j => ⟨j.val, subcomplex_cell_mono h n j.property⟩,
    fun _ _ he => Subtype.ext (congrArg (fun z : RelCWComplex.cell (D : Set X) n => z.val) he)⟩

theorem subcomplex_skeleton_mono (h : (C : Set X) ⊆ D) (n : ℕ) :
    (CWComplex.skeletonLT (C : Set X) (n : ℕ∞) : Set X) ⊆
      CWComplex.skeletonLT (D : Set X) (n : ℕ∞) := by
  intro x hx
  rw [← CWComplex.iUnion_openCell_eq_skeletonLT] at hx ⊢
  obtain ⟨m, hm, j, hxj⟩ := by simpa only [Set.mem_iUnion] using hx
  exact Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨hm,
    Set.mem_iUnion.mpr ⟨subcomplexCellInclusion h m j, hxj⟩⟩⟩

def subcomplexSkeletonInclusion (h : (C : Set X) ⊆ D) n :
    C(SkeletonCarrier (C : Set X) n, SkeletonCarrier (D : Set X) n) :=
  ⟨fun x => ⟨x.val, subcomplex_skeleton_mono h n x.property⟩,
    continuous_subtype_val.subtype_mk _⟩

def subcomplexGraph (C : CWComplex.Subcomplex (Set.univ : Set X)) : Comb.Complex2 :=
  graphCx (skeletonAttachingMap (C : Set X) 1)

def subcomplexGraphInclusion (h : (C : Set X) ⊆ D) :
    Comb.Hom (subcomplexGraph C) (subcomplexGraph D) where
  onV := subcomplexSkeletonInclusion h 1
  onE := subcomplexCellInclusion h 1
  onF := Empty.elim
  src_onE _ := Subtype.ext rfl
  tgt_onE _ := Subtype.ext rfl
  base_onF f := Empty.elim f
  att_onF f := Empty.elim f

theorem subcomplexGraphInclusion_injective_V (h : (C : Set X) ⊆ D) :
    Function.Injective (subcomplexGraphInclusion h).onV :=
  fun _ _ he => Subtype.ext (congrArg (fun z  => z.val) he)

theorem subcomplexGraphInclusion_injective_E (h : (C : Set X) ⊆ D) :
    Function.Injective (subcomplexGraphInclusion h).onE :=
  (subcomplexCellInclusion h 1).injective

theorem subcomplexZeroSkeleton_discrete (C : CWComplex.Subcomplex (Set.univ : Set X)) :
    DiscreteTopology (SkeletonCarrier (C : Set X) 1) := ((zeroSkeleton_cellSeparated ).mono (by
    intro x hx
    rw [← CWComplex.iUnion_openCell_eq_skeletonLT] at hx ⊢
    obtain ⟨n, hn, j, hj⟩ := by simpa only [Set.mem_iUnion] using hx
    exact Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨hn,
      Set.mem_iUnion.mpr ⟨j.val, hj⟩⟩⟩)).isDiscrete.to_subtype

def subcomplexDiskMap (h : (C : Set X) ⊆ D) n :
    C(DiskAttachment (skeletonAttachingMap (C : Set X) n),
      DiskAttachment (skeletonAttachingMap (D : Set X) n)) :=
  (⟨_, (skeletonAsDiskAttachment (D : Set X) n).continuous⟩ :
      C(SkeletonCarrier (D : Set X) _, _)).comp
    ((subcomplexSkeletonInclusion h _).comp
      ⟨_, (skeletonAttachmentHomeomorph (C : Set X) n).continuous⟩)

theorem subcomplexDiskMap_skeleton (h : (C : Set X) ⊆ D) (n : ℕ)
    (z : DiskAttachment (skeletonAttachingMap (C : Set X) n)) :
    skeletonAttachmentHomeomorph (D : Set X) n (subcomplexDiskMap h n z) =
      subcomplexSkeletonInclusion h (n + 1) (skeletonAttachmentHomeomorph (C : Set X) n z) :=
  (skeletonAttachmentHomeomorph _ n).apply_symm_apply _

theorem subcomplexDiskMap_old (h : (C : Set X) ⊆ D) (n : ℕ)
    (x : SkeletonCarrier (C : Set X) n) :
    subcomplexDiskMap h n (old (skeletonAttachingMap (C : Set X) n) _ x) =
      old (skeletonAttachingMap (D : Set X) n) _ (subcomplexSkeletonInclusion h n x) := by
  apply (skeletonAttachmentHomeomorph _ n).injective
  rw [subcomplexDiskMap_skeleton]
  rfl

theorem subcomplexDiskMap_cell (h : (C : Set X) ⊆ D) (n : ℕ)
    (j : RelCWComplex.cell (C : Set X) n) (x : ClosedUnitBall (Fin n → ℝ)) :
    subcomplexDiskMap h n (cell (skeletonAttachingMap (C : Set X) n) _ ⟨j, x⟩) =
      cell (skeletonAttachingMap (D : Set X) n) _ ⟨subcomplexCellInclusion h n j, x⟩ := by
  apply (skeletonAttachmentHomeomorph _ n).injective
  rw [subcomplexDiskMap_skeleton]
  apply Subtype.ext
  change (skeletonAttachmentHomeomorph _ n _).val = _
  rw [skeletonAttachmentHomeomorph_cell, skeletonAttachmentHomeomorph_cell]
  rfl

def subcomplexGraphDiskMap (h : (C : Set X) ⊆ D) :
    C(DiskAttachment (skeletonAttachingMap (C : Set X) 1),
      DiskAttachment (skeletonAttachingMap (D : Set X) 1)) := subcomplexDiskMap h 1

theorem subcomplexGraphDiskMap_skeleton (h : (C : Set X) ⊆ D)
    (z : DiskAttachment (skeletonAttachingMap (C : Set X) 1)) :
    skeletonAttachmentHomeomorph (D : Set X) 1 (subcomplexGraphDiskMap h z) =
      subcomplexSkeletonInclusion h 2 (skeletonAttachmentHomeomorph (C : Set X) 1 z) :=
  (skeletonAttachmentHomeomorph _ 1).apply_symm_apply _

theorem subcomplexGraphDiskMap_old (h : (C : Set X) ⊆ D)
    (v : (subcomplexGraph C).V) :
    subcomplexGraphDiskMap h
      (old (skeletonAttachingMap (C : Set X) 1) _ v) =
      old (skeletonAttachingMap (D : Set X) 1) _ ((subcomplexGraphInclusion h).onV v) := by
  apply (skeletonAttachmentHomeomorph _ 1).injective
  rw [subcomplexGraphDiskMap_skeleton]
  rfl

end FiniteChains.ClassicalCW
namespace FiniteChains.ClassicalCW
open Set Topology ClassicalSkeletonAttachment RelativeAttachment ClassicalGraphModel
open scoped Classical unitInterval ContinuousMap
/-! A genuine homotopy equivalence from the given original two-dimensional
CW complex to a rose with word disks. The disks retain the original two-cell
index type. Every change of attaching map is a constructed homotopy in the
actual graph; no presentation-realization or homeomorphic-model premise is
assumed. Pending Lean verification. -/

variable (K : Whitehead.TwoComplex)

def originalGraphRoot : SkeletonCarrier (Set.univ : Set K) 1 :=
  zeroCellPoint (pointVertex (Classical.choice (inferInstance : Nonempty K)))

def originalGraphTree : Comb.SpanningTree (originalGraph K) :=
  Classical.choose (originalGraph_exists_spanningTree K (originalGraphRoot K))

abbrev OriginalRoseGen :=
  {j : RelCWComplex.cell (Set.univ : Set K) 1 // ¬(originalGraphTree K).isTree j}

abbrev OriginalRoseRel := RelCWComplex.cell (Set.univ : Set K) 2

def originalOneSkeletonRoseEquiv : OneSkeleton K ≃ₕ Rose (OriginalRoseGen K) := by
  letI := zeroSkeleton_discrete (X := K)
  exact (skeletonAsDiskAttachment (Set.univ : Set K) 1).toHomotopyEquiv.trans
    (graphRoseHomotopyEquiv (originalGraphAttaching K)
      (originalGraphAttaching K).continuous (originalGraphTree K))

def originalTopSkeletonHomeomorph : K ≃ₜ SkeletonCarrier (Set.univ : Set K) 3 where
  toFun x := ⟨x, twoComplex_mem_skeleton_three K x⟩
  invFun := Subtype.val
  left_inv _ := rfl
  right_inv _ := Subtype.ext rfl
  continuous_toFun := continuous_id.subtype_mk _
  continuous_invFun := continuous_subtype_val

/-- Literal original characteristic disks, prior to any graph collapse. -/
def originalAsDiskAttachment :
    K ≃ₜ DiskAttachment (skeletonAttachingMap (Set.univ : Set K) 2) :=
  (originalTopSkeletonHomeomorph K).trans
    (skeletonAsDiskAttachment (Set.univ : Set K) 2)

def originalRoseAttaching :
    C(BoundaryFamily (OriginalRoseRel K) (Fin 2 → ℝ), Rose (OriginalRoseGen K)) :=
  (originalOneSkeletonRoseEquiv K).toFun.comp (skeletonAttachingMap (Set.univ : Set K) 2)

def originalRoseDiskEquiv : K ≃ₕ DiskAttachment (originalRoseAttaching K) :=
  (originalAsDiskAttachment K).toHomotopyEquiv.trans
    (diskAttachmentBaseChangeHomotopyEquiv (skeletonAttachingMap (Set.univ : Set K) 2)
      (originalOneSkeletonRoseEquiv K))

theorem originalRoseWords_exists j :
    ∃ W : BoundaryWords _,
      ((originalRoseAttaching K).comp
        ⟨fun a => ⟨j, a⟩, by
          exact continuous_sigmaMk («σ» := fun _  => _) (i := j)⟩).Homotopic W.boundaryMap :=
  boundaryMap_homotopic_boundaryWords _
    (roseAttaching _).continuous _

def originalRoseWords (j : OriginalRoseRel K) :
    BoundaryWords (roseAttaching (OriginalRoseGen K)) :=
  Classical.choose (originalRoseWords_exists K j)

def originalRoseWordAttaching :
    C(BoundaryFamily (OriginalRoseRel K) (Fin 2 → ℝ), Rose (OriginalRoseGen K)) :=
  ⟨fun a => (originalRoseWords K a.1).boundaryMap a.2,
    continuous_sigma (fun j => (originalRoseWords K j).boundaryMap.continuous)⟩

/-- The cellwise homotopies are jointly continuous for arbitrary disk
families, using their disjoint union topology. -/
def originalRoseAttachingHomotopy :
    (originalRoseAttaching K).Homotopy (originalRoseWordAttaching K) := by
  let H (j : OriginalRoseRel K) := Classical.choice (Classical.choose_spec (originalRoseWords_exists K j))
  exact .sigma H

abbrev OriginalWordDiskModel := DiskAttachment (originalRoseWordAttaching K)

/-- This is an actual homotopy equivalence with the given original K.
The endpoint is a rose plus one genuine normed disk per original two-cell. -/
def originalWordDiskHomotopyEquiv : K ≃ₕ OriginalWordDiskModel K :=
  (originalRoseDiskEquiv K).trans
    (diskAttachingHomotopyEquiv (originalRoseAttaching K) (originalRoseWordAttaching K)
      (originalRoseAttachingHomotopy K))

def originalRelatorWords (j : OriginalRoseRel K) : List (OriginalRoseGen K × Bool) :=
  (originalRoseWords K j).loopWord

def originalRelators (j : OriginalRoseRel K) : FreeGroup (OriginalRoseGen K) :=
  FreeGroup.mk (originalRelatorWords K j)

theorem originalRoseGen_finite (hK : Whitehead.FiniteCells K) : Finite (OriginalRoseGen K) := by
  letI : Finite (Σ n, RelCWComplex.cell (Set.univ : Set K) n) := hK
  letI : Finite (RelCWComplex.cell (Set.univ : Set K) 1) :=
    Finite.of_injective (Sigma.mk 1) (fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp h).2)
  infer_instance

theorem originalRoseRel_finite (hK : Whitehead.FiniteCells K) : Finite (OriginalRoseRel K) := by
  letI : Finite (Σ n, RelCWComplex.cell (Set.univ : Set K) n) := hK
  exact Finite.of_injective (Sigma.mk 2) (fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp h).2)

end FiniteChains.ClassicalCW
section
/-! Finite boundary words map naturally under actual graph maps, including
their four-side parametrizations. Unverified source. -/

noncomputable section
namespace FiniteChains
open scoped Classical unitInterval

namespace ContinuousEdgeWords
variable {G H : Comb.Complex2} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  (h : Comb.Hom G H) (f : C(X, Y)) (v : G.V → X) (w : H.V → Y)
  (edge : ∀ e, Path (v (G.src e)) (v (G.tgt e)))
  (edge' : ∀ e, Path (w (H.src e)) (w (H.tgt e)))
  (hv : ∀ a, f (v a) = w (h.onV a))
  (he : ∀ e t, f (edge e t) = edge' (h.onE e) t)

include hv he in
theorem realize_map_apply (l : List (G.E × Bool)) {a b : G.V}
    (hl : Comb.IsPath G.src G.tgt l a b) (t : I) :
    f (realize G.src G.tgt v edge l hl t) =
      realize H.src H.tgt w edge' (Comb.mapPath h l) (Comb.isPath_mapPath h hl) t := by
  have same_start {a a' b : H.V} m (ha : a = a')
      (h₁ : Comb.IsPath H.src H.tgt m a b) (h₂ : Comb.IsPath H.src H.tgt m a' b) s :
      realize H.src H.tgt w edge' m h₁ s = realize H.src H.tgt w edge' m h₂ s := by
    subst a'
    rfl
  induction l generalizing a t with
  | nil => exact hv a
  | cons g l ih =>
    change f (((germPath G.src G.tgt v edge g).cast _ _).trans
      (realize G.src G.tgt v edge l hl.2) t) =
      (((germPath H.src H.tgt w edge' (h.onE g.1, g.2)).cast _ _).trans
        (realize H.src H.tgt w edge' (Comb.mapPath h l) _) t)
    simp only [Path.trans_apply, Path.cast_coe]
    split_ifs
    · cases g with
      | mk e o => cases o <;> exact he e _
    · apply (ih hl.2 _).trans
      exact same_start _ (Comb.germTgt_onE h g).symm
        _ _ _

end ContinuousEdgeWords

namespace ClassicalGraphModel.BoundaryWords
open RelativeAttachment
variable {V W J K : Type} [TopologicalSpace V] [TopologicalSpace W]
  {r : BoundaryFamily J (Fin 1 → ℝ) → V}
  {s : BoundaryFamily K (Fin 1 → ℝ) → W}

def map (h : Comb.Hom (graphCx r) (graphCx s)) (b : BoundaryWords r) : BoundaryWords s where
  vertex := h.onV ∘ b.vertex
  word i := Comb.mapPath h _
  isPath i := Comb.isPath_mapPath h (b.isPath i)

omit [TopologicalSpace V] [TopologicalSpace W] in
theorem map_comp {Z L : Type} [TopologicalSpace Z]
    {t : BoundaryFamily L (Fin 1 → ℝ) → Z}
    (h : Comb.Hom (graphCx r) (graphCx s))
    (k : Comb.Hom (graphCx s) (graphCx t)) (b : BoundaryWords r) :
    (b.map h).map k = b.map (k.comp h) := by
  cases b
  simp only [map, Comb.mapPath, List.map_map, Comb.Hom.comp]
  rfl

omit [TopologicalSpace V] [TopologicalSpace W] in
theorem loopWord_map (h : Comb.Hom (graphCx r) (graphCx s)) (b : BoundaryWords r) :
    (b.map h).loopWord = Comb.mapPath h b.loopWord := by
  simp  [loopWord, map, Comb.mapPath, Comb.revPath]
  rfl

theorem boundaryMap_map (h : Comb.Hom (graphCx r) (graphCx s))
    (f : C(DiskAttachment r, DiskAttachment s))
    (hv : ∀ a, f (old r _ a) = old s _ (h.onV a))
    (he : ∀ e t, f (graphEdgePath r e t) = graphEdgePath s (h.onE e) t)
    (b : BoundaryWords r) :
    f.comp b.boundaryMap = (b.map h).boundaryMap := by
  ext x
  obtain ⟨⟨i, t⟩, hi⟩ := squareSideQuotient_surjective (unitBoundarySquareHomeomorph x)
  change f (b.squareMap (unitBoundarySquareHomeomorph x)) =
    (b.map h).squareMap (unitBoundarySquareHomeomorph x)
  change squareSideMap i t = unitBoundarySquareHomeomorph x at hi
  rw [← hi, squareMap_side, squareMap_side]
  exact ContinuousEdgeWords.realize_map_apply h f _ _
    _ _ hv he _ _ t

end ClassicalGraphModel.BoundaryWords
end FiniteChains

end
end
namespace FiniteChains.ClassicalCW
open ClassicalSkeletonAttachment ClassicalGraphModel RelativeAttachment Set Topology
open scoped Classical
/-! Every original two-cell has a boundary word in the exact graph of
its subcomplex. These data can be pushed along original inclusions,
including their actual attaching homotopy. Unverified source. -/

variable {X : Type} [TopologicalSpace X] [T2Space X] [CWComplex (Set.univ : Set X)]
  {C D : CWComplex.Subcomplex (Set.univ : Set X)}

def subcomplexCellBoundary (C : CWComplex.Subcomplex (Set.univ : Set X))
    (j : RelCWComplex.cell (C : Set X) 2) :
    C(UnitBoundary (Fin 2 → ℝ), DiskAttachment (skeletonAttachingMap (C : Set X) 1)) := by
  let a : C(UnitBoundary (Fin 2 → ℝ),
      BoundaryFamily (RelCWComplex.cell (C : Set X) 2) (Fin 2 → ℝ)) :=
    ⟨fun x => ⟨j, x⟩, continuous_sigmaMk
      (σ := fun _ : RelCWComplex.cell (C : Set X) 2 => UnitBoundary (Fin 2 → ℝ)) (i := j)⟩
  exact (skeletonAsDiskAttachment (C : Set X) 1).toContinuousMap.comp
    ((skeletonAttachingMap (C : Set X) 2).comp a)

theorem subcomplexCellBoundary_natural (h : (C : Set X) ⊆ D)
    (j : RelCWComplex.cell (C : Set X) 2) :
    (subcomplexGraphDiskMap h).comp (subcomplexCellBoundary C j) =
      subcomplexCellBoundary D (subcomplexCellInclusion h 2 j) := by
  ext a
  apply (skeletonAttachmentHomeomorph _ 1).injective
  change skeletonAttachmentHomeomorph _ 1
    (subcomplexGraphDiskMap h _) =
    _
  rw [subcomplexGraphDiskMap_skeleton]
  change subcomplexSkeletonInclusion h 2
      ((skeletonAttachmentHomeomorph _ 1)
        ((skeletonAttachmentHomeomorph _ 1).symm _)) =
    (skeletonAttachmentHomeomorph _ 1)
      ((skeletonAttachmentHomeomorph _ 1).symm _)
  aesop

theorem subcomplexCellBoundary_word_exists
    (C : CWComplex.Subcomplex (Set.univ : Set X))
    (j : RelCWComplex.cell (C : Set X) 2) :
    ∃ W : BoundaryWords (skeletonAttachingMap (C : Set X) 1),
      (subcomplexCellBoundary C j).Homotopic W.boundaryMap := by
  letI := subcomplexZeroSkeleton_discrete C
  exact boundaryMap_homotopic_boundaryWords _
    (skeletonAttachingMap _ 1).continuous _

theorem subcomplexBoundaryWord_map (h : (C : Set X) ⊆ D)
    (W : BoundaryWords (skeletonAttachingMap (C : Set X) 1)) :
    (subcomplexGraphDiskMap h).comp W.boundaryMap =
      (W.map (subcomplexGraphInclusion h)).boundaryMap :=
  W.boundaryMap_map _ (subcomplexGraphDiskMap h)
    (subcomplexGraphDiskMap_old h) fun j t => by
      apply (skeletonAttachmentHomeomorph _ 1).injective
      rw [subcomplexGraphDiskMap_skeleton]
      apply Subtype.ext
      change (skeletonAttachmentHomeomorph C 1
        (cell _ _ ⟨j, graphDiskHomeomorph t⟩)).val =
        (skeletonAttachmentHomeomorph _ 1
          (cell _ _ ⟨subcomplexCellInclusion h 1 j, graphDiskHomeomorph t⟩)).val
      rw [skeletonAttachmentHomeomorph_cell, skeletonAttachmentHomeomorph_cell]
      rfl

end FiniteChains.ClassicalCW
namespace FiniteChains.ClassicalCW.ChainWords
open ClassicalSkeletonAttachment ClassicalGraphModel RelativeAttachment Set Topology
open scoped Classical
/-! Simultaneous original-cell words for a finite filtration. Each actual
two-cell is straightened exactly once, at its first stage. The later
words, bases, and attaching homotopies are transported from this choice.
There is no finite-cell hypothesis. Unverified source. -/

variable {X : Type} [TopologicalSpace X] [T2Space X] [CWComplex (Set.univ : Set X)]
  {n : ℕ} (C : Fin (n + 1) → CWComplex.Subcomplex (Set.univ : Set X))
  (hC : Monotone C)

/-- Actual circle words and their homotopies. A seeded relative construction
may prescribe these on C0; the default is supplied by graph cellularization. -/
class Choices where
  cellWord : ∀ (i : Fin (n + 1)) (_j : RelCWComplex.cell (C i : Set X) 2),
    BoundaryWords (skeletonAttachingMap (C i : Set X) 1)
  cellWord_spec : ∀ i j,
    (subcomplexCellBoundary (C i) j).Homotopic (cellWord i j).boundaryMap

instance (priority := low) defaultChoices : Choices C where
  cellWord i j := Classical.choose _
  cellWord_spec i j := Classical.choose_spec (subcomplexCellBoundary_word_exists _ j)

abbrev TopCell := RelCWComplex.cell (C (Fin.last n) : Set X) 2

def topCell (i : Fin (n + 1)) (j : RelCWComplex.cell (C i : Set X) 2) : TopCell C :=
  subcomplexCellInclusion (hC (Fin.le_last i)) 2 j

def birthSet (j : TopCell C) : Finset (Fin (n + 1)) :=
  Finset.univ.filter (fun i => j.val ∈ (C i).I 2)

theorem birthSet_nonempty j : (birthSet C j).Nonempty :=
  ⟨Fin.last n, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.property⟩⟩

def birth (j : TopCell C) : Fin (n + 1) := (birthSet C j).min' (birthSet_nonempty C j)

theorem birth_mem (j : TopCell C) : j.val ∈ (C (birth C j)).I 2 :=
  (Finset.mem_filter.mp (Finset.min'_mem _ (birthSet_nonempty C j))).2

theorem birth_le (j : TopCell C) (i : Fin (n + 1)) (hj : j.val ∈ (C i).I 2) :
    birth C j ≤ i :=
  Finset.min'_le _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)

def birthCell j : RelCWComplex.cell (C (birth C j) : Set X) 2 :=
  ⟨j.val, birth_mem C j⟩

variable [Choices C]

def birthWord (j : TopCell C) : BoundaryWords (skeletonAttachingMap (C (birth C j) : Set X) 1) :=
  Choices.cellWord (birth C j) (birthCell C j)

def word i (j : RelCWComplex.cell (C i : Set X) 2) :
    BoundaryWords (skeletonAttachingMap (C i : Set X) 1) :=
  (birthWord C _).map
    (subcomplexGraphInclusion (hC (birth_le C (topCell C hC i j) i j.property)))

theorem word_natural {i k : Fin (n + 1)} (hik : i ≤ k)
    (j : RelCWComplex.cell (C i : Set X) 2) :
    word C hC k (subcomplexCellInclusion (hC hik) 2 j) =
      (word C hC i j).map (subcomplexGraphInclusion (hC hik)) := by
  unfold word
  rw [BoundaryWords.map_comp]
  rfl

end FiniteChains.ClassicalCW.ChainWords
namespace FiniteChains.ClassicalCW.ChainWords
open ClassicalSkeletonAttachment ClassicalGraphModel RelativeAttachment Set Topology
open scoped Classical unitInterval ContinuousMap
/-! The actual attaching homotopies are chosen at birth as well. Their
naturality is a pointwise equality, not a fresh choice of homotopy at
each stage. Unverified source. -/

variable {X : Type} [TopologicalSpace X] [T2Space X] [CWComplex (Set.univ : Set X)]
  {n : ℕ} (C : Fin (n + 1) → CWComplex.Subcomplex (Set.univ : Set X))
  (hC : Monotone C)
  [Choices C]

def birthHomotopy (j : TopCell C) :
    (subcomplexCellBoundary (C (birth C j)) (birthCell C j)).Homotopy
      (birthWord C j).boundaryMap := Classical.choice (Choices.cellWord_spec _ _)

def wordHomotopy (i : Fin (n + 1)) (j : RelCWComplex.cell (C i : Set X) 2) :
    (subcomplexCellBoundary (C i) j).Homotopy (word C hC i j).boundaryMap where
  toContinuousMap := (subcomplexGraphDiskMap
    (hC (birth_le C (topCell C hC i j) i j.property))).comp
      (birthHomotopy C (topCell C hC i j)).toContinuousMap
  map_zero_left a := by
    change subcomplexGraphDiskMap _ (birthHomotopy C _ (0, a)) = _
    rw [(birthHomotopy C _).apply_zero]
    exact congrArg (fun f => f a) (subcomplexCellBoundary_natural
      (hC (birth_le C (topCell C hC i j) i j.property))
      (birthCell C (topCell C hC i j)))
  map_one_left a := by
    change subcomplexGraphDiskMap _ (birthHomotopy C _ (1, a)) = _
    rw [(birthHomotopy C _).apply_one]
    exact congrArg (fun f => f a) (subcomplexBoundaryWord_map
      (hC (birth_le C (topCell C hC i j) i j.property))
      (birthWord C (topCell C hC i j)))

def rawAttaching (i : Fin (n + 1)) :
    C(BoundaryFamily (RelCWComplex.cell (C i : Set X) 2) (Fin 2 → ℝ),
      DiskAttachment (skeletonAttachingMap (C i : Set X) 1)) :=
  ⟨fun a => subcomplexCellBoundary (C i) a.1 a.2,
    continuous_sigma (fun j => (subcomplexCellBoundary (C i) j).continuous)⟩

def wordAttaching i :
    C(BoundaryFamily (RelCWComplex.cell (C i : Set X) 2) (Fin 2 → ℝ),
      DiskAttachment (skeletonAttachingMap (C i : Set X) 1)) :=
  ⟨fun a => (word C hC i a.1).boundaryMap a.2,
    continuous_sigma fun j => (word C hC i j).boundaryMap.continuous⟩

def attachingHomotopy (i : Fin (n + 1)) : (rawAttaching C i).Homotopy (wordAttaching C hC i) := by
  let H j := wordHomotopy C hC i j
  exact .sigma H

def wordDiskChange (i : Fin (n + 1)) :
    DiskAttachment (rawAttaching C i) ≃ₕ DiskAttachment (wordAttaching C hC i) :=
  naturalDiskAttachingEquiv (rawAttaching C i) (wordAttaching C hC i)
    (attachingHomotopy C hC i)

end FiniteChains.ClassicalCW.ChainWords
namespace FiniteChains.ClassicalCW
open ClassicalSkeletonAttachment ClassicalGraphModel RelativeAttachment Set Topology
open scoped Classical ContinuousMap
/-! Actual graph-and-word-disk models for all stages of an original CW
chain. These equivalences use the original characteristic disks and the
coherent birth-stage attaching homotopies. Unverified source. -/

variable (K : Whitehead.TwoComplex)

theorem subcomplex_mem_skeleton_three (C : CWComplex.Subcomplex (Set.univ : Set K))
    (x : (C : Set K)) : x.val ∈ CWComplex.skeletonLT (C : Set K) (3 : ℕ∞) := by
  obtain ⟨n, j, hj⟩ := by simpa only [Set.mem_iUnion] using (Eq.mp (congrArg (fun S  => x.val ∈ S) ((CWComplex.iUnion_openCell_eq_complex (C := (C : Set K))).symm)) x.property)
  change x.val ∈ (_ : Set K)
  rw [← CWComplex.iUnion_openCell_eq_skeletonLT]
  exact Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨by exact_mod_cast (by
    by_contra h
    letI := K.dimension n (by omega)
    exact isEmptyElim j.val),
    Set.mem_iUnion.mpr ⟨j, hj⟩⟩⟩

def subcomplexTopSkeletonHomeomorph (C : CWComplex.Subcomplex (Set.univ : Set K)) :
    (C : Set K) ≃ₜ SkeletonCarrier (C : Set K) 3 where
  toFun x := ⟨x.val, subcomplex_mem_skeleton_three K C x⟩
  invFun x := ⟨x.val, (CWComplex.skeletonLT (C : Set K) (3 : ℕ∞)).subset_complex x.property⟩
  left_inv _x := Subtype.ext rfl
  right_inv _x := Subtype.ext rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

def subcomplexAsDiskAttachment (C : CWComplex.Subcomplex (Set.univ : Set K)) :
    (C : Set K) ≃ₜ DiskAttachment (skeletonAttachingMap (C : Set K) 2) :=
  (subcomplexTopSkeletonHomeomorph K C).trans (skeletonAsDiskAttachment (C : Set K) 2)

namespace ChainWords
variable {n : ℕ} (C : Fin (n + 1) → CWComplex.Subcomplex (Set.univ : Set K))
  (hC : Monotone C)
  [Choices C]

def rawDiskEquiv (i : Fin (n + 1)) : (C i : Set K) ≃ₕ DiskAttachment (rawAttaching C i) :=
  (subcomplexAsDiskAttachment K (C i)).toHomotopyEquiv.trans
    (diskAttachmentBaseChangeHomotopyEquiv (skeletonAttachingMap (C i : Set K) 2)
      (skeletonAsDiskAttachment (C i : Set K) 1).toHomotopyEquiv)

def wordDiskEquiv i :
    (C i : Set K) ≃ₕ DiskAttachment (wordAttaching C hC i) :=
  (rawDiskEquiv K C i).trans (wordDiskChange C hC i)

end ChainWords
end FiniteChains.ClassicalCW
namespace FiniteChains.ClassicalCW
open ClassicalSkeletonAttachment ClassicalGraphModel RelativeAttachment Set Topology
open scoped Classical
/-! The coherent word-disk models form actual commuting squares with
the original subcomplex inclusions. Thus original topological pi2
vanishing transfers to the constructed model inclusions. Unverified. -/

variable (K : Whitehead.TwoComplex)

namespace ChainWords
variable {n : ℕ} (C : Fin (n + 1) → CWComplex.Subcomplex (Set.univ : Set K))
  (hC : Monotone C)
  [Choices C]

omit [Choices C] in
theorem rawAttaching_natural {i k : Fin (n + 1)} (hik : i ≤ k)
    (j : RelCWComplex.cell (C i : Set K) 2) (a : UnitBoundary (Fin 2 → ℝ)) :
    subcomplexGraphDiskMap (hC hik) (rawAttaching C i ⟨j, a⟩) =
      rawAttaching C k ⟨subcomplexCellInclusion (hC hik) 2 j, a⟩ :=
  congrArg (fun f => f a) (subcomplexCellBoundary_natural (hC hik) j)

theorem wordAttaching_natural {i k : Fin (n + 1)} (hik : i ≤ k)
    (j : RelCWComplex.cell (C i : Set K) 2) (a : UnitBoundary (Fin 2 → ℝ)) :
    subcomplexGraphDiskMap (hC hik) (wordAttaching C hC i ⟨j, a⟩) =
      wordAttaching C hC k ⟨subcomplexCellInclusion (hC hik) 2 j, a⟩ := by
  change _ =
    (word C hC k _).boundaryMap a
  rw [word_natural C hC hik]
  exact congrArg (fun f => f a) (subcomplexBoundaryWord_map (hC hik) _)

def rawDiskInclusion {i k : Fin (n + 1)} (hik : i ≤ k) :
    C(DiskAttachment (rawAttaching C i), DiskAttachment (rawAttaching C k)) :=
  diskFamilyMap (rawAttaching C i) (rawAttaching C k) (subcomplexGraphDiskMap (hC hik))
    (subcomplexCellInclusion (hC hik) 2) (rawAttaching_natural K C hC hik)

def wordDiskInclusion {i k : Fin (n + 1)} (hik : i ≤ k) :
    C(DiskAttachment (wordAttaching C hC i), DiskAttachment (wordAttaching C hC k)) :=
  diskFamilyMap (wordAttaching C hC i) (wordAttaching C hC k)
    (subcomplexGraphDiskMap (hC hik)) (subcomplexCellInclusion (hC hik) 2)
    (wordAttaching_natural K C hC hik)

def rawBaseChange (i : Fin (n + 1)) :=
  diskAttachmentBaseChangeHomotopyEquiv (skeletonAttachingMap (C i : Set K) 2)
    (skeletonAsDiskAttachment (C i : Set K) 1).toHomotopyEquiv

omit [Choices C] in
theorem rawDiskEquiv_natural {i k : Fin (n + 1)} (hik : i ≤ k) (x : (C i : Set K)) :
    rawDiskInclusion K C hC hik (rawDiskEquiv K C i x) =
      rawDiskEquiv K C k (Set.inclusion (hC hik) x) := by
  change _ =
    rawBaseChange K C k (subcomplexAsDiskAttachment K _ _)
  rw [(by
    apply (skeletonAttachmentHomeomorph _ 2).injective
    rw [subcomplexDiskMap_skeleton]
    change (skeletonAttachmentHomeomorph _ 2)
        ((skeletonAttachmentHomeomorph _ 2).symm _) =
      subcomplexSkeletonInclusion (hC hik) 3
        ((skeletonAttachmentHomeomorph _ 2)
          ((skeletonAttachmentHomeomorph _ 2).symm _))
    aesop : subcomplexAsDiskAttachment K (C k) (Set.inclusion (hC hik) x) =
      subcomplexDiskMap (hC hik) 2 (subcomplexAsDiskAttachment K (C i) x))]
  exact congrArg (fun f => f (subcomplexAsDiskAttachment K _ x))
    (by
      apply hom_ext _
        _
      · intro x
        change rawDiskInclusion K C hC hik
          (diskAttachmentBaseChangeHomotopyEquiv _
            _
            (old (skeletonAttachingMap _ 2)
              _ x)) = _
        change diskFamilyMap _ _ _ _ _ (old _ _ _) =
          diskAttachmentBaseChangeHomotopyEquiv _ _ (subcomplexDiskMap _ 2 _)
        rw [diskFamilyMap_old, subcomplexDiskMap_old, diskAttachmentBaseChangeHomotopyEquiv_old]
        congr 1
        change (skeletonAttachmentHomeomorph _ 1).symm
          (subcomplexSkeletonInclusion (hC hik) 2
            ((skeletonAttachmentHomeomorph _ 1)
              ((skeletonAttachmentHomeomorph _ 1).symm x))) = _
        aesop
      · rintro ⟨j, x⟩
        change rawDiskInclusion K C hC hik (diskAttachmentBaseChangeHomotopyEquiv _ _ _) = _
        rw [diskAttachmentBaseChangeHomotopyEquiv_cell]
        change diskFamilyMap _ _ _ _ _ (cell _ _ _) =
          diskAttachmentBaseChangeHomotopyEquiv _ _ _
        rw [diskFamilyMap_cell, subcomplexDiskMap_cell, diskAttachmentBaseChangeHomotopyEquiv_cell]
        rfl : (rawDiskInclusion K C hC hik).comp (rawBaseChange K C i).toFun =
      (rawBaseChange K C k).toFun.comp (subcomplexDiskMap (hC hik) 2))

theorem wordDiskEquiv_natural {i k : Fin (n + 1)} (hik : i ≤ k) :
    (wordDiskInclusion K C hC hik).comp (wordDiskEquiv K C hC i).toFun =
      (wordDiskEquiv K C hC k).toFun.comp
        ⟨Set.inclusion (hC hik), continuous_inclusion (hC hik)⟩ := by
  ext x
  change wordDiskInclusion K C hC hik (wordDiskChange C hC i _) = _
  have h := congrArg (fun f => f (rawDiskEquiv K C i x)) (show (wordDiskInclusion K C hC hik).comp (wordDiskChange C hC i).toFun =
      (wordDiskChange C hC k).toFun.comp (rawDiskInclusion K C hC hik) from naturalDiskAttachingEquiv_natural _ _ _
      _ _ _ _
      _ _
      _
      (fun t j a => (by
          change subcomplexGraphDiskMap _
              (birthHomotopy C (topCell C hC k (subcomplexCellInclusion (hC hik) 2 j)) (t, a)) =
            subcomplexGraphDiskMap (hC hik)
              (subcomplexGraphDiskMap _ (birthHomotopy C (topCell C hC i j) (t, a)))
          exact (congrArg (fun f => f (birthHomotopy C (topCell C hC i j) (t, a)))
            (by
              ext z
              apply (skeletonAttachmentHomeomorph _ 1).injective
              change skeletonAttachmentHomeomorph _ 1
                (subcomplexGraphDiskMap (hC hik) _) =
                _
              rw [subcomplexGraphDiskMap_skeleton, subcomplexGraphDiskMap_skeleton,
                subcomplexGraphDiskMap_skeleton]
              rfl : (subcomplexGraphDiskMap (hC hik)).comp (subcomplexGraphDiskMap (hC (birth_le C (topCell C hC i j) i j.property))) =
              subcomplexGraphDiskMap ((hC (birth_le C (topCell C hC i j) i j.property)).trans (hC hik)))).symm : attachingHomotopy C hC k (t, ⟨subcomplexCellInclusion (hC hik) 2 j, a⟩) =
        subcomplexGraphDiskMap (hC hik) (attachingHomotopy C hC i (t, ⟨j, a⟩))).symm))
  change wordDiskInclusion K C hC hik _ =
    wordDiskChange C hC k _ at h
  rw [h, rawDiskEquiv_natural]
  rfl

theorem wordDiskInclusion_killsPi2_iff {i k : Fin (n + 1)} (hik : i ≤ k) :
    Whitehead.KillsPi2 (wordDiskInclusion K C hC hik) ↔
      Whitehead.KillsPi2 (⟨Set.inclusion (hC hik), continuous_inclusion (hC hik)⟩ :
        C((C i : Set K), (C k : Set K))) := by
  apply Whitehead.killsPi2_homotopyEquiv_square_iff
    _ _
  rw [wordDiskEquiv_natural]

end ChainWords
end FiniteChains.ClassicalCW
namespace FiniteChains.ClassicalGraphModel
open RelativeAttachment
open scoped Classical
/-! Tree deletion commutes literally with compatible graph inclusions.
Thus the resulting rose relators retain their original cell labels and
the expected generator injection, before taking free-group quotients.
Unverified source. -/

variable {V W J K : Type} [TopologicalSpace V] [TopologicalSpace W]
  [DiscreteTopology V] [DiscreteTopology W]
  (r : BoundaryFamily J (Fin 1 → ℝ) → V)
  (s : BoundaryFamily K (Fin 1 → ℝ) → W)
  (T : Comb.SpanningTree (graphCx r)) (U : Comb.SpanningTree (graphCx s))
  (h : Comb.Hom (graphCx r) (graphCx s))
  (ht : ∀ j, U.isTree (h.onE j) ↔ T.isTree j)

omit [TopologicalSpace V] [TopologicalSpace W] [DiscreteTopology V] [DiscreteTopology W]

theorem treeLetters_map (l : List (J × Bool)) :
    treeLetters s U (Comb.mapPath h l) =
      (treeLetters r T l).map (fun g => (graphNonTreeMap r s T U h ht g.1, g.2)) := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    change treeLetters s U ((h.onE g.1, g.2) :: Comb.mapPath h l) = _
    by_cases hg : T.isTree g.1
    · grind [treeLetters]
    · have hu  := fun hu => hg ((ht g.1).mp hu)
      simp  [treeLetters]
      aesop

theorem BoundaryWords.eraseTree_loop_natural (b : BoundaryWords r) :
    ((b.map h).eraseTree s U).loopWord =
      ((b.eraseTree r T).loopWord).map
        (fun g => (graphNonTreeMap r s T U h ht g.1, g.2)) := by
  rw [(by
    have hw : ∀ i, ((b.map h).eraseTree s U).word i =
        ((b.eraseTree r T).map (graphRoseCombinatorialMap r s T U h ht)).word i :=
      fun i => treeLetters_map r s T U h ht _
    have extWords (x y : BoundaryWords (roseAttaching {k : K // ¬U.isTree k}))
        (hv : x.vertex = y.vertex) (hw : x.word = y.word) : x = y := by
      cases x <;> simp_all
    apply extWords
    · rfl
    grind : (b.map h).eraseTree s U =
      (b.eraseTree r T).map (graphRoseCombinatorialMap r s T U h ht))]
  exact BoundaryWords.loopWord_map _ _

end FiniteChains.ClassicalGraphModel
namespace Whitehead
open FiniteChains.RelativeAttachment
open scoped Topology Classical
/-! Transfer a genuine one- or two-dimensional disk extension of a model
to an arbitrary original two-complex. The new attachment is cellularized
in the original CW structure and retains all of its literal old cells. -/

variable (K : TwoComplex) {P J : Type} [TopologicalSpace P]
  (e : ContinuousMap.HomotopyEquiv P K) (n : ℕ)
  (r : C(BoundaryFamily J (Fin n → ℝ), P))

/-- The actual result of transfer, including the commuting old-space
square and finite/properness consequences of the concrete added disks. -/
structure CellularDiskTransfer where
  target : TwoComplex
  oldEmbedding : CWCellEmbedding K target
  comparison : ContinuousMap.HomotopyEquiv (DiskAttachment r) target
  square : comparison.toFun.comp
      (⟨old r (boundaryFamilyInclusion J (Fin n → ℝ)), old_continuous _ _⟩ :
        C(P, DiskAttachment r)) = oldEmbedding.map.comp e.toFun
  finite : FiniteCells K → Finite J → FiniteCells target
  proper : Nonempty J → ∃ z : target, z ∉ Set.range oldEmbedding.map

def cellularDiskTransferOfRepresentative (hn : 0 < n) (hn₂ : n ≤ 2)
    (q : C(BoundaryFamily J (Fin n → ℝ), K))
    (H : (e.toFun.comp r).Homotopy q) (hq : FiniteLowerBoundary n q) :
    CellularDiskTransfer K e n r := by
  let x₀ : K := Classical.choice inferInstance
  let L := diskAttachmentTwoComplex K n hn hn₂ q x₀ hq
  let E := diskAttachmentCellEmbedding K n hn hn₂ q x₀ hq
  let D := (diskAttachmentBaseChangeHomotopyEquiv r e).trans
    (diskAttachingHomotopyEquiv (e.toFun.comp r) q H)
  refine {
    target := L
    oldEmbedding := E
    comparison := D
    square := ?_
    finite := ?_
    proper := ?_ }
  · aesop
  · intro hK hJ
    exact diskAttachment_finiteCells K n hn hn₂ q x₀ hq hK
  · intro hJ
    by_contra! hall
    exact (diskAttachment_old_ne_univ K n hn hn₂ q x₀ hq) (Set.eq_univ_of_forall hall)

/-- Every actual disk extension in one of the two permitted dimensions
has a transfer. All cellularity and finite boundary-support conditions
are supplied by the original-CW cellularization constructions. -/
def cellularDiskTransfer (hn : n = 1 ∨ n = 2) : CellularDiskTransfer K e n r := by
  by_cases h₁ : n = 1
  · subst n
    let a := e.toFun.comp r
    exact cellularDiskTransferOfRepresentative K e 1 r zero_lt_one (by omega)
      (vertexBoundaryMap a) (vertexBoundaryHomotopy a)
      (vertexBoundaryMap_finiteLowerBoundary a)
  · have h₂ : n = 2 := hn.resolve_left h₁
    subst n
    let a := e.toFun.comp r
    let h := FiniteChains.ClassicalCW.boundaryFamily_into_oneSkeleton K a
    let q := Classical.choose h
    have hq := Classical.choose_spec h
    exact cellularDiskTransferOfRepresentative K e 2 r (by omega) le_rfl q
      (Classical.choice hq.1) hq.2

namespace CellularDiskTransfer

end CellularDiskTransfer
end Whitehead
section
/-! Genuine cap fillings in the path-class universal cover of the full cube quotient. -/
namespace FiniteChains.Comb
variable {X : Complex2.{u}} {a : X.V}

/-- A null-homotopic loop has a finite chain filling after lifting at any cover vertex. -/
theorem exists_lifted_boundary_of_null {v : UV X a}
    {p : List (X.E × Bool)}
    (hp : IsPath X.src X.tgt p (endV v) (endV v))
    (hn : Htpy X (endV v) (endV v) p []) :
    ∃ c : (uCover X a).F →₀ ℤ,
      bdry2 (uCover X a) c = pathChain (uLiftPath p v) := by
  have he  := extendList_htpy hp hn
  simpa using (simplyConnected_univCover v _ (by
    have h := isPath_uLiftPath p v _ hp
    aesop)).exists_boundary

end FiniteChains.Comb

namespace FiniteChains.Davis.Genus
open RACG Mirror Comb
variable (q : ℕ) [NeZero q]

/-- Every exact marked cap loop has a filling at every vertex over its base point. -/
theorem fullCubeCover_cap_filling {a : QCube (cmpRel (GenusVertex q))}
    (x : Fin q × Bool) (v : UV (orderCx (QCube (cmpRel (GenusVertex q)))) a)
    (hv : endV v = (markedSpineToFullCube q).onV (markedSpineBase q)) :
    ∃ c : (uCover (orderCx (QCube (cmpRel (GenusVertex q)))) a).F →₀ ℤ,
      Comb.bdry2 _ c = pathChain
        (uLiftPath (mapPath (markedSpineToFullCube q) (markedSpineLoop q x).1) v) := by
  apply exists_lifted_boundary_of_null
  · rw [hv]
    exact isPath_mapPath _ (markedSpineLoop q x).2
  · rw [hv]
    exact markedSpineToFullCube_mark_null q x

/-- A chosen filling uses actual universal-cover faces and their actual cellular boundary. -/
def fullCubeCoverCapChain {a : QCube (cmpRel (GenusVertex q))}
    (x : Fin q × Bool) (v : UV (orderCx (QCube (cmpRel (GenusVertex q)))) a)
    (hv : endV v = (markedSpineToFullCube q).onV (markedSpineBase q)) :
    (uCover (orderCx (QCube (cmpRel (GenusVertex q)))) a).F →₀ ℤ :=
  Classical.choose (fullCubeCover_cap_filling q x v hv)

theorem fullCubeCoverCapChain_boundary {a : QCube (cmpRel (GenusVertex q))}
    (x : Fin q × Bool) (v : UV (orderCx (QCube (cmpRel (GenusVertex q)))) a)
    (hv : endV v = (markedSpineToFullCube q).onV (markedSpineBase q)) :
    Comb.bdry2 _ (fullCubeCoverCapChain q x v hv) = pathChain
      (uLiftPath (mapPath (markedSpineToFullCube q) (markedSpineLoop q x).1) v) :=
  Classical.choose_spec (fullCubeCover_cap_filling q x v hv)

end FiniteChains.Davis.Genus

end
namespace FiniteChains.Davis.Genus
open RACG Mirror Comb
/-! Equivariant cap fillings obtained by translating one actual filling per disk. -/
variable (q : ℕ) [NeZero q]

abbrev fullCubeMarkBase := (markedSpineToFullCube q).onV (markedSpineBase q)
abbrev fullCubeMarkCover := uCover (orderCx (QCube (cmpRel (GenusVertex q)))) (fullCubeMarkBase q)

def fullCubeBaseCapChain (x : Fin q × Bool) : (fullCubeMarkCover q).F →₀ ℤ :=
  fullCubeCoverCapChain q x (UV.base _ (fullCubeMarkBase q)) rfl

end FiniteChains.Davis.Genus
