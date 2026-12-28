module

public import RequestProject.ConnectedCellularZeroFillings
public import RequestProject.ClassicalCWWordDiskModel
public import RequestProject.FinitePosetCycleNaturality

@[expose] public noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Whitehead
open FiniteChains.RelativeAttachment
open scoped Topology Classical
/-! Transfer a whole relative presentation extension: first its new
one-cells, then its new two-cells. The zero-on-pi2 condition is required
only for the whole model extension, not for either intermediate map. -/

variable (K : TwoComplex) {P J₁ J₂ : Type} [TopologicalSpace P]
  (e : ContinuousMap.HomotopyEquiv P K)
  (r₁ : C(BoundaryFamily J₁ (Fin 1 → ℝ), P))
  (r₂ : C(BoundaryFamily J₂ (Fin 2 → ℝ), DiskAttachment r₁))

def oneTwoAttachmentMap : C(P, DiskAttachment r₂) :=
  (⟨old r₂ (boundaryFamilyInclusion J₂ (Fin 2 → ℝ)), old_continuous _ _⟩ :
    C(DiskAttachment r₁, DiskAttachment r₂)).comp
      ⟨old r₁ (boundaryFamilyInclusion J₁ (Fin 1 → ℝ)), old_continuous _ _⟩

structure OneTwoDiskTransfer where
  target : TwoComplex
  oldEmbedding : CWCellEmbedding K target
  comparison : ContinuousMap.HomotopyEquiv (DiskAttachment r₂) target
  square : comparison.toFun.comp (oneTwoAttachmentMap r₁ r₂) =
    oldEmbedding.map.comp e.toFun
  finite : FiniteCells K → Finite J₁ → Finite J₂ → FiniteCells target
  proper : Nonempty J₁ ∨ Nonempty J₂ → ∃ z : target, z ∉ Set.range oldEmbedding.map

def oneTwoDiskTransfer : OneTwoDiskTransfer K e r₁ r₂ := by
  let T₁ := cellularDiskTransfer K e 1 r₁ (Or.inl rfl)
  let T₂ := cellularDiskTransfer T₁.target T₁.comparison 2 r₂ (Or.inr rfl)
  refine {
    target := T₂.target
    oldEmbedding := T₂.oldEmbedding.comp T₁.oldEmbedding
    comparison := T₂.comparison
    square := ?_
    finite := fun hK hJ₁ hJ₂ => T₂.finite (T₁.finite hK hJ₁) hJ₂
    proper := ?_ }
  · aesop
  · intro hJ
    rcases hJ with hJ | hJ
    · obtain ⟨z, hz⟩ := T₁.proper hJ
      refine ⟨T₂.oldEmbedding.map z, ?_⟩
      rintro ⟨x, hx⟩
      exact hz ⟨x, T₂.oldEmbedding.closedEmbedding.injective hx⟩
    · obtain ⟨z, hz⟩ := T₂.proper hJ
      refine ⟨z, ?_⟩
      rintro ⟨x, hx⟩
      exact hz ⟨T₁.oldEmbedding.map x, hx⟩

namespace OneTwoDiskTransfer

theorem killsPi2_iff (T : OneTwoDiskTransfer K e r₁ r₂) :
    KillsPi2 T.oldEmbedding.map ↔ KillsPi2 (oneTwoAttachmentMap r₁ r₂) := by
  apply killsPi2_homotopyEquiv_square_iff e T.comparison
  rw [T.square]

end OneTwoDiskTransfer
end Whitehead
namespace Whitehead
open FiniteChains.RelativeAttachment
open scoped Topology Classical
section
/-! Transfer a whole sequence of relative one/two-cell models to the
literal original CW complex. Each stage is constructed from the preceding
one; the initial open cells are consequently retained in the final common
ambient complex. -/

structure DiskExtensionModel (P Q : Type) [TopologicalSpace P] [TopologicalSpace Q] where
  oneCells : Type
  twoCells : Type
  oneAttaching : C(BoundaryFamily oneCells (Fin 1 → ℝ), P)
  twoAttaching : C(BoundaryFamily twoCells (Fin 2 → ℝ), DiskAttachment oneAttaching)
  comparison : ContinuousMap.HomotopyEquiv (DiskAttachment twoAttaching) Q

namespace DiskExtensionModel

variable {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q] (M : DiskExtensionModel P Q)

def map : C(P, Q) := M.comparison.toFun.comp (oneTwoAttachmentMap M.oneAttaching M.twoAttaching)

theorem killsPi2_iff : KillsPi2 M.map ↔ KillsPi2 (oneTwoAttachmentMap M.oneAttaching M.twoAttaching) :=
  killsPi2_homotopyEquiv_postcomp_iff M.comparison _

end DiskExtensionModel

structure TransferredModelStage (P : Type) [TopologicalSpace P] where
  complex : TwoComplex
  comparison : ContinuousMap.HomotopyEquiv P complex

variable {P : ℕ → Type} [∀ i, TopologicalSpace (P i)]
  (M : ∀ i, DiskExtensionModel (P i) (P (i + 1)))
  (K : TwoComplex) (e₀ : ContinuousMap.HomotopyEquiv (P 0) K)

def transferredModelStage : (i : ℕ) → TransferredModelStage (P i)
  | 0 => ⟨K, e₀⟩
  | i + 1 =>
    let R := transferredModelStage i
    let T := oneTwoDiskTransfer R.complex R.comparison (M i).oneAttaching (M i).twoAttaching
    ⟨T.target, (M i).comparison.symm.trans T.comparison⟩

def transferredModelStep (i : ℕ) :
    CWCellEmbedding (transferredModelStage M K e₀ i).complex
      (transferredModelStage M K e₀ (i + 1)).complex :=
  (oneTwoDiskTransfer (transferredModelStage M K e₀ i).complex
    (transferredModelStage M K e₀ i).comparison (M i).oneAttaching (M i).twoAttaching).oldEmbedding

theorem transferredModelStage_finite (n : ℕ) (hK : FiniteCells K)
    (hfin : ∀ i, i < n → Finite (M i).oneCells ∧ Finite (M i).twoCells) :
    FiniteCells (transferredModelStage M K e₀ n).complex := by
  have h : ∀ m, m ≤ n → FiniteCells (transferredModelStage M K e₀ m).complex := by
    intro m
    induction m <;> grind [oneTwoDiskTransfer, transferredModelStage]
  grind

include e₀ in
/-- All topological transfer and common-ambient construction steps are
discharged here. Applications supply the concrete relative models and
their already-derived zero-on-pi2 and strictness conclusions. -/
theorem hasChain_of_diskExtensionModels (n : ℕ)
    (hp : ∀ i, i < n → Nonempty (M i).oneCells ∨ Nonempty (M i).twoCells)
    (hz : ∀ i, i < n → KillsPi2 (M i).map)
    (finite : Bool)
    (hfin : finite = true → FiniteCells K ∧
      ∀ i, i < n → Finite (M i).oneCells ∧ Finite (M i).twoCells) :
    HasChain K n finite := by
  apply hasChain_of_successive_cellEmbeddings _ n
    (fun i hi => (oneTwoDiskTransfer _
        _
        _ _).proper (hp i hi))
    (fun i hi => (by
      apply (OneTwoDiskTransfer.killsPi2_iff _ _ _ _
        _).mpr
      exact ((M i).killsPi2_iff).mp (hz i hi) : KillsPi2 (transferredModelStep M K e₀ i).map)) finite
  grind [transferredModelStage_finite]

end
end Whitehead
namespace FiniteChains.ClassicalGraphModel.BoundaryWords
open RelativeAttachment ContinuousEdgeWords
open scoped Classical unitInterval
/-! The actual four-side attaching map is homotopic to the descended
continuous realization of its based edge word. This retains a homotopy
of circle maps, not merely equality in the fundamental group. -/

variable {V J : Type} [TopologicalSpace V]
    {r : BoundaryFamily J (Fin 1 → ℝ) → V} (W : BoundaryWords r)

theorem realize_cast_eq {V E X : Type} [TopologicalSpace X]
    (src tgt : E → V) (v : V → X) (edge : ∀ e, Path (v (src e)) (v (tgt e)))
    (l : List (E × Bool)) {a b a' b' : V}
    (hl : Comb.IsPath src tgt l a b) (hl' : Comb.IsPath src tgt l a' b')
    (ha : a' = a) (hb : b' = b) :
    (realize src tgt v edge l hl).cast (congrArg v ha) (congrArg v hb) =
      realize src tgt v edge l hl' := by
  aesop

def loopRealization :
    Path (old r (boundaryFamilyInclusion J _) (W.vertex squareCorner00))
      (old r (boundaryFamilyInclusion J _) (W.vertex squareCorner00)) :=
  realize (graphSrc r) (graphTgt r) (old r (boundaryFamilyInclusion J _))
    (graphEdgePath r) W.loopWord W.loopWord_isPath

theorem corner_value (s : SquareSide) (t : I) (ht : t = 0 ∨ t = 1) :
    W.squareMap (squareSideMap s t) =
      old r (boundaryFamilyInclusion J _) (W.vertex (squareSideMap s t)) :=
  by aesop

def baseEquality : old r (boundaryFamilyInclusion J _) (W.vertex squareCorner00) =
    W.squareMap squareCorner00 := (corner_value W (0, false) 0 (Or.inl rfl)).symm

def basedTraversal :
    Path (old r (boundaryFamilyInclusion J _) (W.vertex squareCorner00))
      (old r (boundaryFamilyInclusion J _) (W.vertex squareCorner00)) :=
  (squareBoundaryTraversal.map W.squareMap.continuous).cast W.baseEquality W.baseEquality

def loopBoundaryMap : C(UnitBoundary (Fin 2 → ℝ), DiskAttachment r) :=
  (squareLoopDesc W.loopRealization).comp unitBoundarySquareHomeomorph.toContinuousMap

theorem boundaryMap_homotopic_word : W.boundaryMap.Homotopic
    ((squareLoopDesc (realize (graphSrc r) (graphTgt r)
      (old r (boundaryFamilyInclusion J _)) (graphEdgePath r)
      W.loopWord W.loopWord_isPath)).comp unitBoundarySquareHomeomorph.toContinuousMap) :=
  by
    have H := squareLoopDesc_homotopic (by
      let vG := old r (boundaryFamilyInclusion J _)
      let a₀ := W.vertex squareCorner00
      let a₁ := W.vertex squareCorner01
      let a₂ := W.vertex squareCorner11
      let a₃ := W.vertex squareCorner10
      have e₀ : vG a₀ = W.squareMap squareCorner00 := W.baseEquality
      have e₁ : vG a₁ = W.squareMap squareCorner01 :=
        (corner_value W (0, false) 1 (Or.inr rfl)).symm
      have e₂ : vG a₂ = W.squareMap squareCorner11 :=
        (corner_value W (0, true) 1 (Or.inr rfl)).symm
      have e₃ : vG a₃ = W.squareMap squareCorner10 :=
        (corner_value W (0, true) 0 (Or.inl rfl)).symm
      let D₀ := (squareTraversalLeft.map W.squareMap.continuous).cast e₀ e₁
      let D₁ := (squareTraversalTop.map W.squareMap.continuous).cast e₁ e₂
      let D₂ := (squareTraversalRight.map W.squareMap.continuous).cast e₂ e₃
      let D₃ := (squareTraversalBottom.map W.squareMap.continuous).cast e₃ e₀
      let l₀ := W.word (0, false)
      let l₁ := W.word (1, true)
      let l₂ := Comb.revPath (X := graphCx r) (W.word (0, true))
      let l₃ := Comb.revPath (X := graphCx r) (W.word (1, false))
      have hw₀ : Comb.IsPath _ _ l₀ a₀ a₁ := W.isPath (0, false)
      have hw₁ : Comb.IsPath (graphSrc r) (graphTgt r) l₁ a₁ a₂ := by
        have hh := W.isPath (1, true)
        rw [← ClassicalGraphModel.BoundaryWords.corner01, ClassicalGraphModel.BoundaryWords.corner11] at hh
        exact hh
      have hw₂ : Comb.IsPath (graphSrc r) (graphTgt r) l₂ a₂ a₃ :=
        Comb.isPath_revPath (X := graphCx r) (W.isPath (0, true))
      have hw₃ : Comb.IsPath (graphSrc r) (graphTgt r) l₃ a₃ a₀ := by
        have hh := Comb.isPath_revPath (X := graphCx r) (W.isPath (1, false))
        rw [← ClassicalGraphModel.BoundaryWords.corner10, ClassicalGraphModel.BoundaryWords.corner00] at hh
        exact hh
      let R₀ := realize _ _ vG (graphEdgePath r) l₀ hw₀
      let R₁ := realize _ _ vG (graphEdgePath r) l₁ hw₁
      let R₂ := realize _ _ vG (graphEdgePath r) l₂ hw₂
      let R₃ := realize _ _ vG (graphEdgePath r) l₃ hw₃
      simpa  [loopRealization, loopWord, List.append_assoc] using ((by
        rw [(by
        unfold basedTraversal squareBoundaryTraversal
        aesop : W.basedTraversal = (D₀.trans D₁).trans (D₂.trans D₃))]
        exact ((by
        have he : D₀ = R₀ := by
          apply Path.ext
          funext t
          exact W.squareMap_side (0, false) t
        aesop : D₀.Homotopic R₀).hcomp (by
        have ha : a₁ = _ := congrArg W.vertex ClassicalGraphModel.BoundaryWords.corner01
        have hb  := congrArg W.vertex ClassicalGraphModel.BoundaryWords.corner11.symm
        have he  := (by
          apply Path.ext
          funext t
          exact W.squareMap_side (1, true) t : D₁ = (W.sidePath (1, true)).cast (congrArg vG ha) (congrArg vG hb)).trans (realize_cast_eq _ _ vG
          _ l₁ _ hw₁ ha hb)
        aesop)).hcomp ((by
        rw [(by
          apply Path.ext
          funext t
          exact W.squareMap_side (0, true) _ : D₂ = (W.sidePath (0, true)).symm)]
        exact realize_revPath (K := graphCx r) vG _
          _ _ : D₂.Homotopic R₂).hcomp (by
        have ha : a₃ = _ := congrArg W.vertex ClassicalGraphModel.BoundaryWords.corner10
        have hb : a₀ = _ := congrArg W.vertex ClassicalGraphModel.BoundaryWords.corner00.symm
        have hd : (W.sidePath (1, false)).symm.cast (congrArg vG ha) (congrArg vG hb) = D₃ := by
          apply Path.ext
          funext t
          exact (W.squareMap_side (1, false) _).symm
        have HH := (realize_revPath (K := graphCx r) vG (graphEdgePath r)
          _ (W.isPath (1, false))).pathCast (congrArg vG ha) (congrArg vG hb)
        have hr : (realize _ _ vG (graphEdgePath r) l₃
            (Comb.isPath_revPath (X := graphCx r) (W.isPath (1, false)))).cast
              _ _ = R₃ :=
          realize_cast_eq _ _ vG _ l₃ _ hw₃ ha hb
        change ((W.sidePath (1, false)).symm.cast _ _).Homotopic
          ((realize _ _ vG (graphEdgePath r) l₃
            _).cast
              _ _) at HH
        grind)) : W.basedTraversal.Homotopic ((R₀.trans R₁).trans (R₂.trans R₃))).trans (((realize_append _ _ vG (graphEdgePath r) l₀ l₁ hw₀ hw₁).hcomp (realize_append _ _ vG (graphEdgePath r) l₂ l₃ hw₂ hw₃)).trans (realize_append _ _ vG (graphEdgePath r)
        _ _ (hw₀.append hw₁) (hw₂.append hw₃)))) : W.basedTraversal.Homotopic W.loopRealization)
    rw [(by
        rfl : squareLoopDesc W.basedTraversal =
          _).trans (squareLoopDesc_map W.squareMap)] at H
    exact H.comp (ContinuousMap.Homotopic.refl unitBoundarySquareHomeomorph.toContinuousMap)

end FiniteChains.ClassicalGraphModel.BoundaryWords
section
/-! An embedding preserving characteristic maps identifies the literal
old graph, its intervals, and every original two-cell boundary with the
corresponding subcomplex data. Recharacterization supplies precisely this
hypothesis from the original InitialIdentification. Unverified source. -/

noncomputable section
open scoped Classical
open Set Topology
namespace Whitehead.CWCellEmbedding
open FiniteChains FiniteChains.ClassicalCW FiniteChains.ClassicalGraphModel
open FiniteChains.ClassicalSkeletonAttachment FiniteChains.RelativeAttachment
variable {K L : TwoComplex} (e : CWCellEmbedding K L)

theorem skeleton_image (n : ℕ) :
    e.map '' (CWComplex.skeletonLT (Set.univ : Set K) (n : ℕ∞) : Set K) =
      (CWComplex.skeletonLT (e.imageSubcomplex : Set L) (n : ℕ∞) : Set L) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [← CWComplex.iUnion_openCell_eq_skeletonLT] at hx ⊢
    obtain ⟨m, hm, j, hj⟩ := by simpa only [Set.mem_iUnion] using hx
    apply Set.mem_iUnion.mpr
    refine ⟨m, Set.mem_iUnion.mpr ⟨hm, Set.mem_iUnion.mpr ⟨e.imageCellEquiv m j, ?_⟩⟩⟩
    change e.map x ∈ CWComplex.openCell  m (e.cellIndex m j)
    rw [← e.openCell_image]
    grind
  · intro hy
    rw [← CWComplex.iUnion_openCell_eq_skeletonLT] at hy
    obtain ⟨m, hm, j, hj⟩ := by simpa only [Set.mem_iUnion] using hy
    obtain ⟨a, ha⟩ := j.property
    change y ∈ CWComplex.openCell  m j.val at hj
    rw [← ha, ← e.openCell_image] at hj
    obtain ⟨x, hx, rfl⟩ := hj
    refine ⟨x, ?_, rfl⟩
    rw [← CWComplex.iUnion_openCell_eq_skeletonLT]
    exact Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨hm, Set.mem_iUnion.mpr ⟨a, hx⟩⟩⟩

theorem skeletonMap_mem (n : ℕ) (x : SkeletonCarrier (Set.univ : Set K) n) :
    e.map x.val ∈ (CWComplex.skeletonLT (e.imageSubcomplex : Set L) (n : ℕ∞) : Set L) :=
  (skeleton_image e n).subset ⟨x.val, x.property, rfl⟩

def skeletonMap (n : ℕ) :
    C(SkeletonCarrier (Set.univ : Set K) n, SkeletonCarrier (e.imageSubcomplex : Set L) n) where
  toFun x := ⟨e.map x.val, skeletonMap_mem e n x⟩
  continuous_toFun := (e.map.continuous.comp continuous_subtype_val).subtype_mk _

theorem skeletonMap_isEmbedding (n : ℕ) : IsEmbedding (skeletonMap e n) := by
  apply IsEmbedding.subtypeVal.of_comp_iff.mp
  exact e.closedEmbedding.isEmbedding.comp IsEmbedding.subtypeVal

def skeletonHomeomorph (n : ℕ) :
    SkeletonCarrier (Set.univ : Set K) n ≃ₜ SkeletonCarrier (e.imageSubcomplex : Set L) n :=
  (skeletonMap_isEmbedding e n).toHomeomorphOfSurjective (by
    intro y
    have hy : y.val ∈ (_ : Set L) := y.property
    rw [← skeleton_image] at hy
    aesop)

variable (hchart : ∀ n (j : RelCWComplex.cell (Set.univ : Set K) n) (x : Fin n → ℝ),
  RelCWComplex.map (C := (Set.univ : Set L)) n (e.cellIndex n j) x =
    e.map (RelCWComplex.map (C := (Set.univ : Set K)) n j x))

def graphHom : Comb.Hom (originalGraph K) (subcomplexGraph e.imageSubcomplex) where
  onV := skeletonMap e 1
  onE := e.imageCellEquiv 1
  onF := Empty.elim
  src_onE j := Subtype.ext (hchart 1 j _)
  tgt_onE j := Subtype.ext (hchart 1 j _)
  base_onF f := nomatch f
  att_onF f := nomatch f

theorem graphHom_injective_V : Function.Injective (graphHom e hchart).onV :=
  (skeletonMap_isEmbedding e 1).injective

theorem graphHom_injective_E : Function.Injective (graphHom e hchart).onE :=
  (e.imageCellEquiv 1).injective

def graphDiskHomeomorph : DiskAttachment (originalGraphAttaching K) ≃ₜ
    DiskAttachment (skeletonAttachingMap (e.imageSubcomplex : Set L) 1) :=
  ((skeletonAttachmentHomeomorph (Set.univ : Set K) 1).trans (skeletonHomeomorph e 2)).trans
    (skeletonAsDiskAttachment (e.imageSubcomplex : Set L) 1)

theorem graphDiskHomeomorph_skeleton (x : DiskAttachment (originalGraphAttaching K)) :
    skeletonAttachmentHomeomorph (e.imageSubcomplex : Set L) 1 (graphDiskHomeomorph e x) =
      skeletonMap e 2 (skeletonAttachmentHomeomorph (Set.univ : Set K) 1 x) :=
  (skeletonAttachmentHomeomorph _ 1).apply_symm_apply _

theorem graphDiskHomeomorph_old (v : (originalGraph K).V) :
    graphDiskHomeomorph e (old (originalGraphAttaching K) _ v) =
      old (skeletonAttachingMap (e.imageSubcomplex : Set L) 1) _ ((graphHom e hchart).onV v) := by
  apply (skeletonAttachmentHomeomorph _ 1).injective
  rw [graphDiskHomeomorph_skeleton]
  rfl

end Whitehead.CWCellEmbedding

namespace FiniteChains.ClassicalCW
open ClassicalGraphModel ClassicalSkeletonAttachment RelativeAttachment

def originalGraphCellBoundary (K : Whitehead.TwoComplex)
    (j : RelCWComplex.cell (Set.univ : Set K) 2) :
    C(UnitBoundary (Fin 2 → ℝ), DiskAttachment (originalGraphAttaching K)) :=
  (skeletonAsDiskAttachment (Set.univ : Set K) 1).toContinuousMap.comp
    ((skeletonAttachingMap (Set.univ : Set K) 2).comp ⟨fun a => ⟨j, a⟩, by
      exact continuous_sigmaMk (σ := fun _  => _) (i := j)⟩)

theorem originalGraphCellBoundary_word_exists (K : Whitehead.TwoComplex)
    (j : RelCWComplex.cell (Set.univ : Set K) 2) :
    ∃ W : BoundaryWords (originalGraphAttaching K),
      (originalGraphCellBoundary K j).Homotopic W.boundaryMap := by
  letI := zeroSkeleton_discrete (X := K)
  exact boundaryMap_homotopic_boundaryWords _
    (originalGraphAttaching K).continuous _

def fixedGraphWord (K : Whitehead.TwoComplex) (j : RelCWComplex.cell (Set.univ : Set K) 2) :
    BoundaryWords (originalGraphAttaching K) :=
  Classical.choose (originalGraphCellBoundary_word_exists K j)

theorem fixedGraphWord_spec (K : Whitehead.TwoComplex)
    (j : RelCWComplex.cell (Set.univ : Set K) 2) :
    (originalGraphCellBoundary K j).Homotopic (fixedGraphWord K j).boundaryMap :=
  Classical.choose_spec (originalGraphCellBoundary_word_exists K j)

end FiniteChains.ClassicalCW

namespace Whitehead.CWCellEmbedding
open FiniteChains FiniteChains.ClassicalCW FiniteChains.ClassicalGraphModel
open FiniteChains.ClassicalSkeletonAttachment FiniteChains.RelativeAttachment
variable {K L : TwoComplex} (e : CWCellEmbedding K L)
  (hchart : ∀ n (j : RelCWComplex.cell (Set.univ : Set K) n) (x : Fin n → ℝ),
    RelCWComplex.map (C := (Set.univ : Set L)) n (e.cellIndex n j) x =
      e.map (RelCWComplex.map (C := (Set.univ : Set K)) n j x))

include hchart in
theorem originalGraphCellBoundary_natural (j : RelCWComplex.cell (Set.univ : Set K) 2) :
    (graphDiskHomeomorph e).toContinuousMap.comp (originalGraphCellBoundary K j) =
      subcomplexCellBoundary e.imageSubcomplex (e.imageCellEquiv 2 j) := by
  ext a
  apply (skeletonAttachmentHomeomorph _ 1).injective
  change skeletonAttachmentHomeomorph _ 1
    (graphDiskHomeomorph e _) = _
  rw [graphDiskHomeomorph_skeleton]
  change skeletonMap e 2
      (skeletonAttachmentHomeomorph Set.univ 1
        ((skeletonAttachmentHomeomorph Set.univ 1).symm _)) =
    skeletonAttachmentHomeomorph _ 1
      ((skeletonAttachmentHomeomorph _ 1).symm _)
  rw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]
  apply Subtype.ext
  exact (hchart 2 j a.val).symm

theorem fixedGraphWord_transport (j : RelCWComplex.cell (Set.univ : Set K) 2) :
    (subcomplexCellBoundary e.imageSubcomplex (e.imageCellEquiv 2 j)).Homotopic
      ((fixedGraphWord K j).map (graphHom e hchart)).boundaryMap := by
  have H := (ContinuousMap.Homotopic.refl (graphDiskHomeomorph e).toContinuousMap).comp
    (fixedGraphWord_spec K j)
  rw [originalGraphCellBoundary_natural e hchart] at H
  have he := BoundaryWords.boundaryMap_map _
    (graphDiskHomeomorph e).toContinuousMap (graphDiskHomeomorph_old e hchart)
    (fun j t => (by
        apply (skeletonAttachmentHomeomorph _ 1).injective
        rw [graphDiskHomeomorph_skeleton]
        apply Subtype.ext
        change e.map _ =
          (skeletonAttachmentHomeomorph e.imageSubcomplex 1 (cell _ _ ⟨e.imageCellEquiv 1 j, (ClassicalGraphModel.graphDiskHomeomorph t)⟩)).val
        rw [skeletonAttachmentHomeomorph_cell, skeletonAttachmentHomeomorph_cell]
        simp_all [imageSubcomplex, imageCellEquiv] : graphDiskHomeomorph e (cell (originalGraphAttaching K) _ ⟨j, (ClassicalGraphModel.graphDiskHomeomorph t)⟩) =
          cell (skeletonAttachingMap (e.imageSubcomplex : Set L) 1) _ ⟨(graphHom e hchart).onE j, (ClassicalGraphModel.graphDiskHomeomorph t)⟩)) (fixedGraphWord K j)
  grind

end Whitehead.CWCellEmbedding

end
end
namespace FiniteChains.Comb.OrderTriangleAttachment
open RelativeAttachment ClassicalSkeletonAttachment CategoryTheory Topology
open scoped Classical
/-! The actual second skeleton of an order realization is obtained by
attaching explicitly parametrized triangle disks to its actual first
skeleton. The proof replaces the original chosen characteristic charts
through disk quotient maps, so no orientation assumption is needed.
Awaiting final Lean verification. -/

def metricBallNormBallHomeomorph (n : ℕ) :
    (Metric.closedBall 0 1 : Set (Fin n → ℝ)) ≃ₜ ClosedUnitBall (Fin n → ℝ) where
  toFun x := ⟨x.val, by aesop⟩
  invFun x := ⟨x.val, by aesop⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

def simplexNormDiskHomeomorph (n : ℕ) :
    stdSimplex ℝ (Fin (n + 1)) ≃ₜ ClosedUnitBall (Fin n → ℝ) :=
  (standardSimplexClosedBallHomeomorph n).trans (metricBallNormBallHomeomorph n)

theorem simplexNormDiskHomeomorph_positive_iff (n : ℕ)
    (z : stdSimplex ℝ (Fin (n + 1))) :
    (∀ i, 0 < z.val i) ↔ ‖(simplexNormDiskHomeomorph n z).val‖ < 1 := by
  change _ ↔ ‖(standardSimplexClosedBallHomeomorph n z).val‖ < 1
  simpa using
    standardSimplexClosedBallHomeomorph_positive_iff n z

def diskReparametrization : C(ClosedUnitBall (Fin 2 → ℝ), ClosedUnitBall (Fin 2 → ℝ)) :=
  (simplexNormDiskHomeomorph 2).toContinuousMap.comp OrderTriangleDisk.disk

theorem diskReparametrization_interior (x : ClosedUnitBall (Fin 2 → ℝ)) :
    ‖(diskReparametrization x).val‖ < 1 ↔ ‖x.val‖ < 1 :=
  (simplexNormDiskHomeomorph_positive_iff 2 _).symm.trans
    (OrderTriangleDisk.disk_positive_iff x)

theorem diskReparametrization_isQuotientMap : IsQuotientMap diskReparametrization :=
  (simplexNormDiskHomeomorph 2).isQuotientMap.comp OrderTriangleDisk.disk_isQuotientMap

theorem diskReparametrization_injective_interior :
    Set.InjOn diskReparametrization {x | ‖x.val‖ < 1} := fun x hx y hy h => OrderTriangleDisk.disk_injOn_interior hx hy ((simplexNormDiskHomeomorph 2).injective h)

def boundaryReparametrization : C(UnitBoundary (Fin 2 → ℝ), UnitBoundary (Fin 2 → ℝ)) where
  toFun z := ⟨(diskReparametrization (unitBoundaryInclusion _ z)).val, by
    apply le_antisymm (diskReparametrization _).property
    apply le_of_not_gt
    intro h
    have h' := (diskReparametrization_interior _).mp h
    change ‖z.val‖ < 1 at h'
    grind⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    fun_prop

theorem diskReparametrization_boundary (z : UnitBoundary (Fin 2 → ℝ)) :
    diskReparametrization (unitBoundaryInclusion _ z) =
      unitBoundaryInclusion _ (boundaryReparametrization z) := rfl

variable (P : Type) [PartialOrder P]

abbrev OneSkeleton := SkeletonCarrier (Set.univ : Set (orderNerveRealization P)) 2
abbrev TwoSkeleton := SkeletonCarrier (Set.univ : Set (orderNerveRealization P)) 3

def triangleDiskMap (t : StrictOrdTri P) :
    C(ClosedUnitBall (Fin 2 → ℝ), orderNerveRealization P) where
  toFun x := orderNerveRealizationSimplex P (strictTriNerveEquiv P t).val
    (ULift.up ((TopologicalSingular.simplexCoordinates 2).symm (OrderTriangleDisk.disk x)))
  continuous_toFun := (orderNerveRealizationSimplex P (strictTriNerveEquiv P t).val).hom.continuous.comp
    (continuous_uliftUp.comp
      ((TopologicalSingular.simplexCoordinates 2).symm.continuous.comp OrderTriangleDisk.disk.continuous))

theorem characteristicDisk_simplex (n : ℕ) (s : (nerve P).nonDegenerate n)
    (z : stdSimplex ℝ (Fin (n + 1))) :
    Topology.CWComplex.map (C := (Set.univ : Set (orderNerveRealization P))) n s
      (simplexNormDiskHomeomorph n z).val =
        orderNerveRealizationSimplex P s.val (ULift.up ((TopologicalSingular.simplexCoordinates n).symm z)) := by
  rw [show Topology.CWComplex.map (C := Set.univ) n s
      (simplexNormDiskHomeomorph n z).val =
        orderNerveClosedBallChart s _ from
    orderNerveCharacteristicFunction_closedBall s _]
  change orderNerveRealizationSimplex P s.val
    (ULift.up ((TopologicalSingular.simplexCoordinates n).symm
      _)) = _
  simp

theorem triangleDiskMap_characteristic (t : StrictOrdTri P)
    (x : ClosedUnitBall (Fin 2 → ℝ)) :
    Topology.CWComplex.map (C := (Set.univ : Set (orderNerveRealization P))) 2
      (strictTriNerveEquiv P t) (diskReparametrization x).val = triangleDiskMap P t x :=
  characteristicDisk_simplex P 2 _ _

def triangleAttaching : C(BoundaryFamily (StrictOrdTri P) (Fin 2 → ℝ), OneSkeleton P) where
  toFun := reparametrizedAttaching
    (skeletonAttachingMap (Set.univ : Set (orderNerveRealization P)) 2)
    (strictTriNerveEquiv P) (fun _ => boundaryReparametrization)
  continuous_toFun := by
    apply continuous_sigma
    intro t
    have hs : Continuous (Sigma.mk
        (β := fun _  => UnitBoundary (Fin 2 → ℝ))
        (strictTriNerveEquiv P t)) := continuous_sigmaMk
    exact (skeletonAttachingMap Set.univ 2).continuous.comp
      (hs.comp boundaryReparametrization.continuous)

theorem triangleAttaching_val (t : StrictOrdTri P) (z : UnitBoundary (Fin 2 → ℝ)) :
    (triangleAttaching P ⟨t, z⟩).val = triangleDiskMap P t (unitBoundaryInclusion _ z) :=
  triangleDiskMap_characteristic P t _

def triangleReparametrizationHomeomorph :
    DiskAttachment (triangleAttaching P) ≃ₜ
      DiskAttachment (skeletonAttachingMap (Set.univ : Set (orderNerveRealization P)) 2) :=
  diskAttachmentQuotientReparametrization
    (skeletonAttachingMap (Set.univ : Set (orderNerveRealization P)) 2)
    (strictTriNerveEquiv P) (fun _ => diskReparametrization)
    (fun _ => boundaryReparametrization) (fun _ => diskReparametrization_boundary)
    (fun _ => diskReparametrization_isQuotientMap)
    (fun _ => diskReparametrization_interior)
    (fun _ => diskReparametrization_injective_interior)

def triangleAttachmentHomeomorph : DiskAttachment (triangleAttaching P) ≃ₜ TwoSkeleton P :=
  (triangleReparametrizationHomeomorph P).trans
    (skeletonAttachmentHomeomorph (Set.univ : Set (orderNerveRealization P)) 2)

@[simp] theorem triangleAttachmentHomeomorph_old (x : OneSkeleton P) :
    (triangleAttachmentHomeomorph P
      (old (triangleAttaching P) (boundaryFamilyInclusion (StrictOrdTri P) _) x)).val = x.val := rfl

@[simp] theorem triangleAttachmentHomeomorph_cell (t : StrictOrdTri P)
    (x : ClosedUnitBall (Fin 2 → ℝ)) :
    (triangleAttachmentHomeomorph P
      (cell (triangleAttaching P) (boundaryFamilyInclusion (StrictOrdTri P) _) ⟨t, x⟩)).val =
        triangleDiskMap P t x := by
  change (skeletonAttachmentHomeomorph Set.univ 2
    (triangleReparametrizationHomeomorph P _)).val = _
  erw [diskAttachmentQuotientReparametrization_cell]
  rw [skeletonAttachmentHomeomorph_cell]
  exact triangleDiskMap_characteristic P t x

/-- When the nerve is two-dimensional, these are all the cells of the
actual realization, not just an auxiliary finite or truncated space. -/
def triangleAttachmentRealizationHomeomorph [Nonempty P]
    [(nerve P).HasDimensionLE 2] (hP : IsConnected (orderCx P)) :
    DiskAttachment (triangleAttaching P) ≃ₜ orderNerveRealization P :=
  (triangleAttachmentHomeomorph P).trans
    (ClassicalCW.originalTopSkeletonHomeomorph (orderNerveTwoComplex P hP)).symm

end FiniteChains.Comb.OrderTriangleAttachment
namespace FiniteChains.Comb.OrderEdgeAttachment
open RelativeAttachment ClassicalSkeletonAttachment ClassicalGraphModel OrderTriangleAttachment CategoryTheory Topology
open scoped Classical unitInterval
/-! Explicitly oriented graph disks for the genuine first skeleton of
an order realization. Vertex labels are the actual zero-skeleton points;
edges are the strict order edges. The comparison fixes every vertex and
reads each edge in its prescribed order. Pending final Lean verification. -/

def intervalSimplexHomeomorph : I ≃ₜ stdSimplex ℝ (Fin 2) where
  toFun t := ⟨![1 - (t : ℝ), (t : ℝ)], by
    constructor
    · intro i
      fin_cases i
      all_goals aesop
    simp⟩
  invFun z := ⟨z.val 1, z.property.1 1, by
    have hs  := (Fin.sum_univ_two z.val).symm.trans z.property.2
    linarith [z.property.1 0]⟩
  left_inv _ := rfl
  right_inv z := by
    apply Subtype.ext
    funext i
    have hs : z.val 0 + z.val 1 = 1 := (Fin.sum_univ_two z.val).symm.trans z.property.2
    fin_cases i
    · change 1 - z.val 1 = z.val 0
      linarith
    · rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    fun_prop
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact (continuous_apply 1).comp continuous_subtype_val

def edgeDiskSimplexHomeomorph : ClosedUnitBall (Fin 1 → ℝ) ≃ₜ stdSimplex ℝ (Fin 2) :=
  oneBallIntervalHomeomorph.trans intervalSimplexHomeomorph

def edgeDiskReparametrization : ClosedUnitBall (Fin 1 → ℝ) ≃ₜ ClosedUnitBall (Fin 1 → ℝ) :=
  edgeDiskSimplexHomeomorph.trans (simplexNormDiskHomeomorph 1)

theorem edgeDiskReparametrization_interior (x : ClosedUnitBall (Fin 1 → ℝ)) :
    ‖(edgeDiskReparametrization x).val‖ < 1 ↔ ‖x.val‖ < 1 :=
  (simplexNormDiskHomeomorph_positive_iff 1 _).symm.trans
    (by
      rw [finOne_norm, abs_lt]
      constructor
      · intro h
        have h₀ : 0 < 1 - (x.val 0 + 1) / 2 := h 0
        have h₁ : 0 < (x.val 0 + 1) / 2 := h 1
        constructor <;> linarith
      · rintro ⟨hl, hu⟩ i
        fin_cases i
        · change 0 < 1 - _ / 2
          linarith
        · change 0 < _ / 2
          linarith)

def edgeBoundaryReparametrization : C(UnitBoundary (Fin 1 → ℝ), UnitBoundary (Fin 1 → ℝ)) where
  toFun z := ⟨(edgeDiskReparametrization (unitBoundaryInclusion _ z)).val, by
    apply le_antisymm (edgeDiskReparametrization _).property
    apply le_of_not_gt
    intro h
    have h' := (edgeDiskReparametrization_interior _).mp h
    change ‖z.val‖ < 1 at h'
    grind⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    fun_prop

variable (P : Type) [PartialOrder P]

abbrev Vertices := SkeletonCarrier (Set.univ : Set (orderNerveRealization P)) 1

def vertexEquiv : P ≃ Vertices P :=
  (vertexNerveEquiv P).trans (ClassicalCW.zeroCellEquiv (X := orderNerveRealization P))

theorem vertexEquiv_val (p : P) : (vertexEquiv P p).val = orderNerveRealizationVertex p := by
  change Topology.CWComplex.map (C := Set.univ) 0
    _ ![] = _
  rw [← (Subsingleton.elim _ _ : (simplexNormDiskHomeomorph 0 (default : stdSimplex ℝ (Fin 1))).val = ![]), characteristicDisk_simplex]
  apply congrArg _
  exact Subsingleton.elim _ _

def edgeDiskMap (e : StrictOrdEdge P) :
    C(ClosedUnitBall (Fin 1 → ℝ), orderNerveRealization P) where
  toFun x := orderNerveRealizationSimplex P (strictEdgeNerveEquiv P e).val
    (ULift.up ((TopologicalSingular.simplexCoordinates 1).symm (edgeDiskSimplexHomeomorph x)))
  continuous_toFun := (orderNerveRealizationSimplex P (strictEdgeNerveEquiv P e).val).hom.continuous.comp
    (continuous_uliftUp.comp
      ((TopologicalSingular.simplexCoordinates 1).symm.continuous.comp edgeDiskSimplexHomeomorph.continuous))

theorem edgeDiskMap_characteristic (e : StrictOrdEdge P) (x : ClosedUnitBall (Fin 1 → ℝ)) :
    Topology.CWComplex.map (C := (Set.univ : Set (orderNerveRealization P))) 1
      (strictEdgeNerveEquiv P e) (edgeDiskReparametrization x).val = edgeDiskMap P e x :=
  characteristicDisk_simplex P 1 _ _

theorem edgeDiskMap_coordinates (e : StrictOrdEdge P) (x : ClosedUnitBall (Fin 1 → ℝ)) (p : P) :
    orderNerveRealizationCoordinates P (edgeDiskMap P e x) p =
      (1 - (oneBallIntervalHomeomorph x : ℝ)) * (if e.val.1 = p then 1 else 0) +
      (oneBallIntervalHomeomorph x : ℝ) * (if e.val.2 = p then 1 else 0) := by
  change orderNerveRealizationCoordinates P
    (orderNerveRealizationSimplex P _
      _) p = _
  rw [orderNerveRealizationCoordinates_simplex]
  simp  [orderNerveAffineSimplex]
  aesop

theorem edgeDiskMap_edgePath (e : StrictOrdEdge P) (t : I) :
    edgeDiskMap P e (graphDiskHomeomorph t) = orderNerveAffineEdgePath e.property.le t := by
  apply orderNerveRealizationCoordinates_injective P
  funext p
  rw [edgeDiskMap_coordinates, orderNerveAffineEdgePath_coordinates]
  simp [oneBallIntervalHomeomorph, graphDiskHomeomorph]

def graphAttaching : C(BoundaryFamily (StrictOrdEdge P) (Fin 1 → ℝ), Vertices P) where
  toFun := reparametrizedAttaching
    (skeletonAttachingMap (Set.univ : Set (orderNerveRealization P)) 1)
    (strictEdgeNerveEquiv P) (fun _ => edgeBoundaryReparametrization)
  continuous_toFun := by
    fun_prop

theorem graphAttaching_val (e : StrictOrdEdge P) (z : UnitBoundary (Fin 1 → ℝ)) :
    (graphAttaching P ⟨e, z⟩).val = edgeDiskMap P e (unitBoundaryInclusion _ z) :=
  edgeDiskMap_characteristic P e _

theorem graphAttaching_source (e : StrictOrdEdge P) :
    graphSrc (graphAttaching P) e = vertexEquiv P e.val.1 := by
  apply Subtype.ext
  rw [graphSrc, graphAttaching_val, vertexEquiv_val, ← graphDiskHomeomorph_zero,
    edgeDiskMap_edgePath]
  simp

theorem graphAttaching_target (e : StrictOrdEdge P) :
    graphTgt (graphAttaching P) e = vertexEquiv P e.val.2 := by
  apply Subtype.ext
  rw [graphTgt, graphAttaching_val, vertexEquiv_val, ← graphDiskHomeomorph_one,
    edgeDiskMap_edgePath]
  simp

def edgeReparametrizationHomeomorph :
    DiskAttachment (graphAttaching P) ≃ₜ
      DiskAttachment (skeletonAttachingMap (Set.univ : Set (orderNerveRealization P)) 1) :=
  diskAttachmentQuotientReparametrization
    (skeletonAttachingMap (Set.univ : Set (orderNerveRealization P)) 1)
    (strictEdgeNerveEquiv P) (fun _ => edgeDiskReparametrization.toContinuousMap)
    (fun _ => edgeBoundaryReparametrization) (fun _ _ => rfl)
    (fun _ => edgeDiskReparametrization.isQuotientMap)
    (fun _ => edgeDiskReparametrization_interior)
    (fun _ _ _ _ _ h => edgeDiskReparametrization.injective h)

def graphHomeomorph : DiskAttachment (graphAttaching P) ≃ₜ OrderTriangleAttachment.OneSkeleton P :=
  (edgeReparametrizationHomeomorph P).trans
    (skeletonAttachmentHomeomorph (Set.univ : Set (orderNerveRealization P)) 1)

@[simp] theorem graphHomeomorph_old (v : Vertices P) :
    (graphHomeomorph P (old (graphAttaching P) (boundaryFamilyInclusion (StrictOrdEdge P) _) v)).val =
      v.val := rfl

@[simp] theorem graphHomeomorph_cell (e : StrictOrdEdge P) (x : ClosedUnitBall (Fin 1 → ℝ)) :
    (graphHomeomorph P (cell (graphAttaching P) (boundaryFamilyInclusion (StrictOrdEdge P) _) ⟨e, x⟩)).val =
      edgeDiskMap P e x := by
  change (skeletonAttachmentHomeomorph Set.univ 1
    (edgeReparametrizationHomeomorph P _)).val = _
  erw [diskAttachmentQuotientReparametrization_cell]
  rw [skeletonAttachmentHomeomorph_cell]
  exact edgeDiskMap_characteristic P e x

theorem graphHomeomorph_edgePath (e : StrictOrdEdge P) (t : I) :
    (graphHomeomorph P (graphEdgePath (graphAttaching P) e t)).val =
      orderNerveAffineEdgePath e.property.le t :=
  (graphHomeomorph_cell P e _).trans (edgeDiskMap_edgePath P e t)

end FiniteChains.Comb.OrderEdgeAttachment
namespace FiniteChains.Comb.OrderTriangleWords
open RelativeAttachment ClassicalGraphModel ContinuousEdgeWords OrderTriangleAttachment OrderEdgeAttachment CategoryTheory
open scoped Classical unitInterval Topology
/-! The actual triangle attaching circle reads the literal strict
boundary 01,12,02^-1 in the graph model. The trailing constant segment in
the recursive word reader is handled by an endpoint-fixed homotopy on
all four sides.  -/

variable (P : Type) [PartialOrder P]

def edge01 (t : StrictOrdTri P) : StrictOrdEdge P := ⟨(t.val.1, t.val.2.1), t.property.1⟩
def edge12 (t : StrictOrdTri P) : StrictOrdEdge P := ⟨(t.val.2.1, t.val.2.2), t.property.2⟩
def edge02 (t : StrictOrdTri P) : StrictOrdEdge P :=
  ⟨(t.val.1, t.val.2.2), t.property.1.trans t.property.2⟩

def corner (t : StrictOrdTri P) (z : SquareBoundary) : Vertices P :=
  vertexEquiv P (if z.val 1 = 0 then t.val.1 else
    if z.val 0 = 0 then t.val.2.1 else t.val.2.2)

def sideWord (t : StrictOrdTri P) (s : SquareSide) : List (StrictOrdEdge P × Bool) :=
  if s.1 = 0 then
    if s.2 then [(edge02 P t, true)] else [(edge01 P t, true)]
  else if s.2 then [(edge12 P t, true)] else []

def words (t : StrictOrdTri P) : BoundaryWords (graphAttaching P) where
  vertex := corner P t
  word := sideWord P t
  isPath := by
    rintro ⟨i, b⟩
    fin_cases i <;> cases b <;>
      simp [sideWord, corner, squareSideMap, Whitehead.squareEdge, boolEndpoint,
        IsPath, germSrc, germTgt, graphAttaching_source, graphAttaching_target,
        edge01, edge12, edge02]

theorem words_loopWord (t : StrictOrdTri P) :
    (words P t).loopWord = (strictOrderCx P).att t := by
  simp [BoundaryWords.loopWord, words, sideWord, revPath, revGerm,
    edge01, edge12, edge02, strictOrderCx]

def graphAttachingTriangles :
    C(BoundaryFamily (StrictOrdTri P) (Fin 2 → ℝ), DiskAttachment (graphAttaching P)) :=
  (graphHomeomorph P).symm.toContinuousMap.comp (triangleAttaching P)

def graphBoundary (t : StrictOrdTri P) :
    C(UnitBoundary (Fin 2 → ℝ), DiskAttachment (graphAttaching P)) :=
  (graphAttachingTriangles P).comp
    ⟨Sigma.mk (β := fun _ : StrictOrdTri P => UnitBoundary (Fin 2 → ℝ)) t,
      by exact continuous_sigmaMk⟩

def graphSquare (t : StrictOrdTri P) : C(SquareBoundary, DiskAttachment (graphAttaching P)) :=
  (graphBoundary P t).comp unitBoundarySquareHomeomorph.symm.toContinuousMap

theorem graphSquare_coordinates (t : StrictOrdTri P) (z : SquareBoundary) (p : P) :
    orderNerveRealizationCoordinates P ((graphHomeomorph P (graphSquare P t z)).val) p =
      (1 - (z.val 1 : ℝ)) * (if t.val.1 = p then 1 else 0) +
      ((z.val 1 : ℝ) * (1 - (z.val 0 : ℝ))) * (if t.val.2.1 = p then 1 else 0) +
      ((z.val 1 : ℝ) * (z.val 0 : ℝ)) * (if t.val.2.2 = p then 1 else 0) := by
  have he : graphHomeomorph P (graphSquare P t z) =
      triangleAttaching P ⟨t, unitBoundarySquareHomeomorph.symm z⟩ :=
    (graphHomeomorph P).apply_symm_apply _
  rw [he, triangleAttaching_val]
  change orderNerveRealizationCoordinates P
    (orderNerveRealizationSimplex P _
      _) p = _
  rw [(by
    change OrderTriangleDisk.parametrization
      (OrderTriangleDisk.squareBallHomeomorph
        _) = _
    rw [OrderTriangleDisk.squareBallHomeomorph_boundary, Homeomorph.apply_symm_apply] : OrderTriangleDisk.disk
      _ =
        OrderTriangleDisk.parametrization z.val), orderNerveRealizationCoordinates_simplex]
  simp  [orderNerveAffineSimplex]
  rw [Fin.sum_univ_three]
  rfl

def intervalPath : Path (0 : I) 1 where
  toFun := id
  continuous_toFun := continuous_id
  source' := rfl
  target' := rfl

def pausedIntervalPath : Path (0 : I) 1 := intervalPath.trans (Path.refl 1)

theorem single_word_paused {V E X : Type} [TopologicalSpace X]
    (src tgt : E → V) (v : V → X) (edge : ∀ e, Path (v (src e)) (v (tgt e)))
    (g : E × Bool) {a b : V} (h : IsPath src tgt [g] a b) (u : I) :
    realize src tgt v edge [g] h u = germPath src tgt v edge g (pausedIntervalPath u) := by
  by_cases hu : (u : ℝ) ≤ 2⁻¹
  · simp [realize, pausedIntervalPath, intervalPath, Path.trans_apply, hu]
  · simp [realize, pausedIntervalPath, Path.trans_apply, hu]

theorem graphBoundary_homotopic_words (t : StrictOrdTri P) :
    (graphBoundary P t).Homotopic (words P t).boundaryMap := by
  have H := (by
    let H := Classical.choice ((Path.Homotopic.trans_refl intervalPath).symm)
    let F s  :=
      (graphSquare P t).comp ((squareSideMap s).comp H.toHomotopy.toContinuousMap)
    have hend : ∀ s τ u, u = 0 ∨ u = 1 → F s (τ, u) = graphSquare P t (squareSideMap s u) := by
      intro s τ u hu
      cases hu <;> aesop
    let G := squareBoundaryHomotopyPasting F _ hend
    exact ⟨{
      toContinuousMap := G
      map_zero_left := by
        intro z
        obtain ⟨⟨s, u⟩, rfl⟩ := squareSideQuotient_surjective z
        change squareBoundaryHomotopyPasting F _ hend
          (0, squareSideMap s u) = _
        aesop
      map_one_left := by
        intro z
        obtain ⟨⟨s, u⟩, rfl⟩ := squareSideQuotient_surjective z
        change squareBoundaryHomotopyPasting F _ hend
          (1, squareSideMap s u) = (words P t).squareMap (squareSideMap s u)
        rw [squareBoundaryHomotopyPasting_side, BoundaryWords.squareMap_side]
        change graphSquare P t (squareSideMap s (H (1, u))) = _
        rw [H.apply_one]
        exact (by
          rcases s with ⟨i, b⟩
          fin_cases i <;> cases b
          · erw [(by
            apply (graphHomeomorph P).injective
            apply Subtype.ext
            apply orderNerveRealizationCoordinates_injective P
            funext p
            rw [graphSquare_coordinates, graphHomeomorph_edgePath, orderNerveAffineEdgePath_coordinates]
            simp [squareSideMap, Whitehead.squareEdge, boolEndpoint, edge01] : graphSquare P t (squareSideMap (0, false) (pausedIntervalPath u)) = graphEdgePath (graphAttaching P) (edge01 P t) (pausedIntervalPath u))]
            exact single_word_paused _ _ _ _ _ _ u
          · erw [(by
            apply (graphHomeomorph P).injective
            apply Subtype.ext
            apply orderNerveRealizationCoordinates_injective P
            funext p
            rw [graphSquare_coordinates, graphHomeomorph_edgePath, orderNerveAffineEdgePath_coordinates]
            simp [squareSideMap, Whitehead.squareEdge, boolEndpoint, edge02] : graphSquare P t (squareSideMap (0, true) (pausedIntervalPath u)) = graphEdgePath (graphAttaching P) (edge02 P t) (pausedIntervalPath u))]
            exact single_word_paused _ _ _ _ _ _ u
          · erw [(by
            apply (graphHomeomorph P).injective
            apply Subtype.ext
            apply orderNerveRealizationCoordinates_injective P
            funext p
            rw [graphSquare_coordinates, graphHomeomorph_old, vertexEquiv_val,
              orderNerveRealizationCoordinates_vertex]
            simp [squareSideMap, Whitehead.squareEdge, boolEndpoint] : graphSquare P t (squareSideMap (1, false) (pausedIntervalPath u)) =
              old (graphAttaching P) (boundaryFamilyInclusion (StrictOrdEdge P) _) (vertexEquiv P t.val.1))]
            simp [BoundaryWords.sidePath, words, sideWord, realize, corner,
              squareSideMap, Whitehead.squareEdge, boolEndpoint]
          · erw [(by
            apply (graphHomeomorph P).injective
            apply Subtype.ext
            apply orderNerveRealizationCoordinates_injective P
            funext p
            rw [graphSquare_coordinates, graphHomeomorph_edgePath, orderNerveAffineEdgePath_coordinates]
            simp [squareSideMap, Whitehead.squareEdge, boolEndpoint, edge12] : graphSquare P t (squareSideMap (1, true) (pausedIntervalPath u)) = graphEdgePath (graphAttaching P) (edge12 P t) (pausedIntervalPath u))]
            exact single_word_paused _ _ _ _ _ _ u : (words P t).sidePath s u = graphSquare P t (squareSideMap s (pausedIntervalPath u))).symm }⟩ : (graphSquare P t).Homotopic (words P t).squareMap).comp
    (ContinuousMap.Homotopic.refl unitBoundarySquareHomeomorph.toContinuousMap)
  have he : (graphSquare P t).comp unitBoundarySquareHomeomorph.toContinuousMap =
      graphBoundary P t := by
    ext z
    exact congrArg (graphBoundary P t) (unitBoundarySquareHomeomorph.symm_apply_apply z)
  aesop

end FiniteChains.Comb.OrderTriangleWords
