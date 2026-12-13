module

public import RequestProject.Cellularization
public import RequestProject.TopologicalCovers

@[expose] public section

noncomputable section

open scoped Classical

namespace Whitehead

/-! Closed embeddings retaining the actual open cells of classical CW
complexes. Compatible embeddings into a final stage give the exact chain
predicate, including its original-cell identification. -/

open Topology in
structure CWCellEmbedding (K L : TwoComplex) where
  map : C(K, L)
  closedEmbedding : IsClosedEmbedding map
  cellIndex : ∀ m, RelCWComplex.cell (Set.univ : Set K) m ↪
    RelCWComplex.cell (Set.univ : Set L) m
  openCell_image : ∀ m j,
    map '' CWComplex.openCell (C := (Set.univ : Set K)) m j =
      CWComplex.openCell (C := (Set.univ : Set L)) m (cellIndex m j)

end Whitehead

namespace Whitehead.CWCellEmbedding

open Topology
variable {K L M : TwoComplex}

def refl K : CWCellEmbedding K K where
  map := ContinuousMap.id K
  closedEmbedding := IsClosedEmbedding.id
  cellIndex _ := Function.Embedding.refl _
  openCell_image _ _ := Set.image_id _

def comp (g : CWCellEmbedding L M) (f : CWCellEmbedding K L) : CWCellEmbedding K M where
  map := g.map.comp f.map
  closedEmbedding := g.closedEmbedding.comp f.closedEmbedding
  cellIndex m := (f.cellIndex m).trans (g.cellIndex m)
  openCell_image m j := by
    change (g.map ∘ f.map) '' _ = _
    rw [Set.image_comp, f.openCell_image, g.openCell_image]
    rfl

/-- The image has the CW subcomplex structure specified by the actual
cell images, not by a separately chosen CW decomposition of the range. -/
def imageSubcomplex (e : CWCellEmbedding K L) : CWComplex.Subcomplex (Set.univ : Set L) where
  carrier := Set.range e.map
  I m := Set.range (e.cellIndex m)
  closed' := e.closedEmbedding.isClosed_range
  union' := by
    rw [Set.empty_union]
    ext z
    constructor
    · intro hz
      obtain ⟨m, ⟨j, hj⟩, hz⟩ := by simpa only [Set.mem_iUnion] using hz
      obtain ⟨j, rfl⟩ := hj
      rw [← e.openCell_image] at hz
      exact Set.image_subset_range _ _ hz
    · rintro ⟨x, rfl⟩
      have hx : x ∈ ⋃ m, ⋃ j : RelCWComplex.cell Set.univ m,
          CWComplex.openCell m j := by
        rw [CWComplex.iUnion_openCell_eq_complex]
        trivial
      obtain ⟨m, j, hj⟩ := by simpa only [Set.mem_iUnion] using hx
      apply Set.mem_iUnion.mpr
      refine ⟨m, Set.mem_iUnion.mpr ⟨⟨e.cellIndex m j, ⟨j, rfl⟩⟩, ?_⟩⟩
      rw [← e.openCell_image]
      exact ⟨x, hj, rfl⟩

def imageHomeomorph (e : CWCellEmbedding K L) :=
  e.closedEmbedding.isEmbedding.toHomeomorph

def imageCellEquiv (e : CWCellEmbedding K L) m :=
  Equiv.ofInjective (e.cellIndex m) (e.cellIndex m).injective

theorem initialIdentification (e : CWCellEmbedding K L) :
    InitialIdentification e.imageSubcomplex e.imageHomeomorph := fun m => ⟨e.imageCellEquiv m, e.openCell_image m⟩

theorem image_connectedSpace (e : CWCellEmbedding K L) :
    ConnectedSpace e.imageSubcomplex :=
  e.imageHomeomorph.surjective.connectedSpace e.imageHomeomorph.continuous

end Whitehead.CWCellEmbedding

namespace Whitehead

section

open Topology

/-- Each actual cellular disk extension supplies a closed embedding
retaining every original cell, for use in subsequent extensions. -/
def diskAttachmentCellEmbedding (K : TwoComplex) {J : Type}
    n hn hn₂
    (r : C(FiniteChains.RelativeAttachment.BoundaryFamily J (Fin n → ℝ), K)) x₀
    (hb : FiniteChains.RelativeAttachment.FiniteLowerBoundary n r) :
    CWCellEmbedding K (diskAttachmentTwoComplex K n hn hn₂ r x₀ hb) where
  map := ⟨FiniteChains.RelativeAttachment.old r
    (FiniteChains.RelativeAttachment.boundaryFamilyInclusion J (Fin n → ℝ)),
    FiniteChains.RelativeAttachment.old_continuous _ _⟩
  closedEmbedding := FiniteChains.RelativeAttachment.old_isClosedEmbedding r _ r.continuous
    (FiniteChains.RelativeAttachment.boundaryFamilyInclusion_isClosedEmbedding J (Fin n → ℝ))
  cellIndex _ := ⟨Sum.inl, Sum.inl_injective⟩
  openCell_image :=
    FiniteChains.RelativeAttachment.attachment_old_openCell n r r.continuous x₀ hb

/-- A finite compatible family of embeddings yields the original chain
statement in the chosen common ambient two-complex. -/
theorem hasChain_of_cellEmbeddings {n : ℕ} (K : Fin (n + 1) → TwoComplex) L
    (e : ∀ i, CWCellEmbedding (K i) L)
    (f : ∀ i : Fin n, C(K i.castSucc, K i.succ))
    (he : ∀ i : Fin n, (e i.succ).map.comp (f i) = (e i.castSucc).map)
    (hp : ∀ i : Fin n, ∃ x : K i.succ, (e i.succ).map x ∉ Set.range (e i.castSucc).map)
    (hk : ∀ i : Fin n, KillsPi2 (f i))
    finite (hfin : finite = true → FiniteCells L) :
    HasChain (K 0) n finite := by
  refine ⟨L, fun i => (e i).imageSubcomplex, (e 0).imageHomeomorph,
    (e 0).initialIdentification, hfin, fun i => (e i).image_connectedSpace, ?_⟩
  intro i
  have hs : Set.range (e i.castSucc).map ⊆ Set.range (e i.succ).map := by
    rintro _ ⟨x, rfl⟩
    exact ⟨f i x, congrArg (fun g : C(K i.castSucc, L) => g x) (he i)⟩
  refine ⟨hs, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := hp i
    intro heq
    apply hx
    change Set.range (e i.castSucc).map = Set.range (e i.succ).map at heq
    rw [heq]
    exact ⟨x, rfl⟩
  · apply (killsPi2_homotopyEquiv_square_iff
      (e i.castSucc).imageHomeomorph.toHomotopyEquiv
      (e i.succ).imageHomeomorph.toHomotopyEquiv (f i)
      ⟨Set.inclusion hs, continuous_inclusion hs⟩ ?_).mpr (hk i)
    have hsq :
        (⟨Set.inclusion hs, continuous_inclusion hs⟩ :
          C(((e i.castSucc).imageSubcomplex : Set L),
            ((e i.succ).imageSubcomplex : Set L))).comp
            (e i.castSucc).imageHomeomorph.toContinuousMap =
        (e i.succ).imageHomeomorph.toContinuousMap.comp (f i) := by
      apply ContinuousMap.ext
      intro x
      apply Subtype.ext
      exact (congrArg (fun g : C(K i.castSucc, L) => g x) (he i)).symm
    exact hsq ▸ ContinuousMap.Homotopic.refl _

end

open scoped Topology
open FiniteChains.RelativeAttachment
variable (K : TwoComplex)

section
variable {P J : Type} [TopologicalSpace P] (e : ContinuousMap.HomotopyEquiv P K) (n : ℕ)
  (r : C(BoundaryFamily J (Fin n → ℝ), P))

/-! Transfer a genuine one- or two-dimensional disk extension of a model
to an arbitrary original two-complex. The new attachment is cellularized
in the original CW structure and retains all of its literal old cells. -/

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
    q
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
  · rfl
  · intro hK hJ <;> exact diskAttachment_finiteCells K n hn hn₂ q x₀ hq hK
  · intro hJ
    letI := hJ
    have hnrange :=
      diskAttachment_old_ne_univ K n hn hn₂ q x₀ hq
    by_contra! hall
    exact hnrange (Set.eq_univ_of_forall hall)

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
  · have h₂ := hn.resolve_left h₁
    subst n
    let a := e.toFun.comp r
    let h := FiniteChains.ClassicalCW.boundaryFamily_into_oneSkeleton K a
    let q := Classical.choose h
    have hq := Classical.choose_spec h
    exact cellularDiskTransferOfRepresentative K e 2 r (by omega) le_rfl q
      (Classical.choice hq.1) hq.2

end

variable {P J₁ J₂ : Type} [TopologicalSpace P] (e : ContinuousMap.HomotopyEquiv P K)
  (r₁ : C(BoundaryFamily J₁ (Fin 1 → ℝ), P))
  (r₂ : C(BoundaryFamily J₂ (Fin 2 → ℝ), DiskAttachment r₁))

/-! Transfer a whole relative presentation extension: first its new
one-cells, then its new two-cells. The zero-on-pi2 condition is required
only for the whole model extension, not for either intermediate map. -/

def oneTwoAttachmentMap :=
  (⟨old r₂ (boundaryFamilyInclusion J₂ (Fin 2 → ℝ)), old_continuous ..⟩ :
    C(DiskAttachment r₁, DiskAttachment r₂)).comp
      ⟨old r₁ (boundaryFamilyInclusion J₁ (Fin 1 → ℝ)), old_continuous ..⟩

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
  · rfl
  · intro hJ
    rcases hJ with hJ | hJ
    · obtain ⟨z, hz⟩ := T₁.proper hJ
      refine ⟨T₂.oldEmbedding.map z, ?_⟩
      rintro ⟨x, hx⟩
      exact hz ⟨x, T₂.oldEmbedding.closedEmbedding.injective hx⟩
    · obtain ⟨z, hz⟩ := T₂.proper hJ
      refine ⟨z, ?_⟩
      rintro ⟨x, hx⟩
      tauto

namespace OneTwoDiskTransfer

theorem killsPi2_iff (T : OneTwoDiskTransfer K e r₁ r₂) :
    KillsPi2 T.oldEmbedding.map ↔ KillsPi2 (oneTwoAttachmentMap r₁ r₂) := by
  apply killsPi2_homotopyEquiv_square_iff e T.comparison
  rw [T.square]

end OneTwoDiskTransfer

end Whitehead

namespace Whitehead.CWCellEmbedding

variable {K : ℕ → TwoComplex} (f : ∀ i, CWCellEmbedding (K i) (K (i + 1)))

/-! Compose the actual successive cellular embeddings into the last
stage. Thus the common ambient complex in HasChain is constructed from
the extensions themselves. -/

def chain (i j : ℕ) (hij : i ≤ j) :=
  Nat.leRecOn (C := fun k => CWCellEmbedding (K i) (K k)) hij
    (fun {k} e => (f k).comp e) (refl (K i))

theorem chain_map_self i : (chain f i i le_rfl).map = ContinuousMap.id (K i) := by
  have he :=
    Nat.leRecOn_self (next := fun {k} e => (f k).comp e) (refl (K i))
  exact congrArg (fun q : CWCellEmbedding (K i) (K i) => q.map) he

theorem chain_map_succ_right i j hij :
    (chain f i (j + 1) (Nat.le_trans hij (Nat.le_succ j))).map =
      (f j).map.comp (chain f i j hij).map := by
  have he : chain f i (j + 1) (Nat.le_trans hij (Nat.le_succ j)) =
      (f j).comp (chain f i j hij) :=
    Nat.leRecOn_succ (next := fun {k} e => (f k).comp e) hij (refl (K i))
  exact congrArg (fun q : CWCellEmbedding (K i) (K (j + 1)) => q.map) he

theorem chain_map_step i j hij :
    (chain f i j (Nat.le_trans (Nat.le_succ i) hij)).map =
      (chain f (i + 1) j hij).map.comp (f i).map := by
  induction hij with
  | refl =>
      simp [chain_map_self, chain_map_succ_right]
  | @step j hij ih =>
      rw [chain_map_succ_right f i j (Nat.le_trans (Nat.le_succ i) hij),
        chain_map_succ_right, ih]
      rfl

end Whitehead.CWCellEmbedding

namespace Whitehead

theorem hasChain_of_successive_cellEmbeddings {K : ℕ → TwoComplex}
    (f : ∀ i, CWCellEmbedding (K i) (K (i + 1))) n
    (hp : ∀ i, i < n → ∃ x : K (i + 1), x ∉ Set.range (f i).map)
    (hk : ∀ i, i < n → KillsPi2 (f i).map)
    finite (hfin : finite = true → FiniteCells (K n)) :
    HasChain (K 0) n finite := by
  let e (i : Fin (n + 1)) :=
    CWCellEmbedding.chain f i.val n (Nat.le_of_lt_succ i.isLt)
  apply hasChain_of_cellEmbeddings (fun i : Fin (n + 1) => K i.val) (K n)
    e (fun i => (f i.val).map) ?_ ?_ (fun i => hk i.val i.isLt) finite hfin
  · intro i
    exact (CWCellEmbedding.chain_map_step f i.val n i.isLt).symm
  · intro i
    obtain ⟨x, hx⟩ := hp i.val i.isLt
    refine ⟨x, ?_⟩
    rintro ⟨y, hy⟩
    apply hx
    refine ⟨y, (e i.succ).closedEmbedding.injective ?_⟩
    have hs := congrArg (fun g : C(K i.val, K n) => g y)
      (CWCellEmbedding.chain_map_step f i.val n i.isLt)
    exact hs.symm.trans hy

/-! Transfer a whole sequence of relative one/two-cell models to the
literal original CW complex. Each stage is constructed from the preceding
one; the initial open cells are consequently retained in the final common
ambient complex. -/

open FiniteChains.RelativeAttachment in
open scoped Topology in
structure DiskExtensionModel (P Q : Type) [TopologicalSpace P] [TopologicalSpace Q] where
  oneCells : Type
  twoCells : Type
  oneAttaching : C(BoundaryFamily oneCells (Fin 1 → ℝ), P)
  twoAttaching : C(BoundaryFamily twoCells (Fin 2 → ℝ), DiskAttachment oneAttaching)
  comparison : ContinuousMap.HomotopyEquiv (DiskAttachment twoAttaching) Q

end Whitehead

namespace Whitehead.DiskExtensionModel

open FiniteChains.RelativeAttachment
open scoped Topology
variable {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q] (M : DiskExtensionModel P Q)

def map := M.comparison.toFun.comp (oneTwoAttachmentMap M.oneAttaching M.twoAttaching)

theorem killsPi2_iff : KillsPi2 M.map ↔ KillsPi2 (oneTwoAttachmentMap M.oneAttaching M.twoAttaching) :=
  killsPi2_homotopyEquiv_postcomp_iff M.comparison _

end Whitehead.DiskExtensionModel

namespace Whitehead

open FiniteChains.RelativeAttachment
open scoped Topology

structure TransferredModelStage (P : Type) [TopologicalSpace P] where
  complex : TwoComplex
  comparison : ContinuousMap.HomotopyEquiv P complex

variable {P : ℕ → Type} [∀ i, TopologicalSpace (P i)]
  (M : ∀ i, DiskExtensionModel (P i) (P (i + 1))) (K : TwoComplex)
  (e₀ : ContinuousMap.HomotopyEquiv (P 0) K)

def transferredModelStage : (i : ℕ) → TransferredModelStage (P i)
  | 0 => ⟨K, e₀⟩
  | i + 1 =>
    let R := transferredModelStage i
    let T := oneTwoDiskTransfer R.complex R.comparison (M i).oneAttaching (M i).twoAttaching
    ⟨T.target, (M i).comparison.symm.trans T.comparison⟩

def transferredModelStep i :=
  (oneTwoDiskTransfer (transferredModelStage M K e₀ i).complex
    (transferredModelStage M K e₀ i).comparison (M i).oneAttaching (M i).twoAttaching).oldEmbedding

theorem transferredModelStep_killsPi2 i (h : KillsPi2 (M i).map) :
    KillsPi2 (transferredModelStep M K e₀ i).map := by
  apply (OneTwoDiskTransfer.killsPi2_iff _ _ _ _
    (oneTwoDiskTransfer (transferredModelStage M K e₀ i).complex
      (transferredModelStage M K e₀ i).comparison (M i).oneAttaching (M i).twoAttaching)).mpr
  exact (M i).killsPi2_iff.mp h

theorem transferredModelStep_proper i
    (h : Nonempty (M i).oneCells ∨ Nonempty (M i).twoCells) :
    ∃ z : (transferredModelStage M K e₀ (i + 1)).complex,
      z ∉ Set.range (transferredModelStep M K e₀ i).map :=
  (oneTwoDiskTransfer (transferredModelStage M K e₀ i).complex
    (transferredModelStage M K e₀ i).comparison
    (M i).oneAttaching (M i).twoAttaching).proper h

theorem transferredModelStage_finite n (hK : FiniteCells K)
    (hfin : ∀ i, i < n → Finite (M i).oneCells ∧ Finite (M i).twoCells) :
    FiniteCells (transferredModelStage M K e₀ n).complex := by
  have h : ∀ m, m ≤ n → FiniteCells (transferredModelStage M K e₀ m).complex := by
    intro m
    induction m with
    | zero => exact fun _ => hK
    | succ m ih =>
        intro hm
        have hc := hfin m (by omega)
        exact (oneTwoDiskTransfer (transferredModelStage M K e₀ m).complex
          (transferredModelStage M K e₀ m).comparison
          (M m).oneAttaching (M m).twoAttaching).finite
            (ih (by omega)) hc.1 hc.2
  exact h n le_rfl

include e₀ in
/-- All topological transfer and common-ambient construction steps are
discharged here. Applications supply the concrete relative models and
their already-derived zero-on-pi2 and strictness conclusions. -/
theorem hasChain_of_diskExtensionModels n
    (hp : ∀ i, i < n → Nonempty (M i).oneCells ∨ Nonempty (M i).twoCells)
    (hz : ∀ i, i < n → KillsPi2 (M i).map)
    finite
    (hfin : finite = true → FiniteCells K ∧
      ∀ i, i < n → Finite (M i).oneCells ∧ Finite (M i).twoCells) :
    HasChain K n finite := by
  change HasChain (transferredModelStage M K e₀ 0).complex n finite
  apply hasChain_of_successive_cellEmbeddings (transferredModelStep M K e₀) n
    (fun i hi => transferredModelStep_proper M K e₀ i (hp i hi))
    (fun i hi => transferredModelStep_killsPi2 M K e₀ i (hz i hi)) finite
  intro hf
  exact transferredModelStage_finite M K e₀ n (hfin hf).1 (hfin hf).2

end Whitehead

namespace Whitehead.CWCellEmbedding

open Set Topology Metric
open FiniteChains
variable {K L : TwoComplex} (e : CWCellEmbedding K L)

/-! Replace the characteristic maps on an embedded subcomplex by the
literal transported maps of its given CW structure. -/

def recharacterizationMap n j :=
  if hj : j ∈ Set.range (e.cellIndex n) then
    ClosedEmbeddingCW.imageCharacteristic e.map e.closedEmbedding n (Classical.choose hj)
  else RelCWComplex.map n j

theorem recharacterizationMap_old n j :
    recharacterizationMap e n (e.cellIndex n j) =
      ClosedEmbeddingCW.imageCharacteristic e.map e.closedEmbedding n j := by
  simp [recharacterizationMap]

theorem recharacterizationMap_open n j :
    recharacterizationMap e n j '' ball 0 1 = CWComplex.openCell n j := by
  by_cases hj : j ∈ Set.range (e.cellIndex n)
  · rw [recharacterizationMap, dif_pos, ClosedEmbeddingCW.imageCharacteristic_image]
    change e.map '' CWComplex.openCell n (Classical.choose hj) = _
    rw [e.openCell_image, Classical.choose_spec hj]
  · rw [recharacterizationMap, dif_neg hj]
    rfl

theorem image_closedCell n j :
    e.map '' CWComplex.closedCell n j =
      CWComplex.closedCell n (e.cellIndex n j) := by
  rw [← CWComplex.closure_openCell_eq_closedCell,
    ← CWComplex.closure_openCell_eq_closedCell, ← e.openCell_image,
    e.closedEmbedding.closure_image_eq]

theorem recharacterizationMap_closed n j :
    recharacterizationMap e n j '' closedBall 0 1 =
      CWComplex.closedCell n j := by
  by_cases hj : j ∈ Set.range (e.cellIndex n)
  · rw [recharacterizationMap, dif_pos, ClosedEmbeddingCW.imageCharacteristic_image]
    change e.map '' CWComplex.closedCell n (Classical.choose hj) = _
    rw [image_closedCell, Classical.choose_spec hj]
  · rw [recharacterizationMap, dif_neg hj]
    rfl

def recharacterizedCW : CWComplex (Set.univ : Set L) where
  cell n := RelCWComplex.cell Set.univ n
  map := recharacterizationMap e
  source_eq := by
    intro n j
    by_cases hj : j ∈ Set.range (e.cellIndex n)
    · rw [recharacterizationMap, dif_pos hj]
      exact ClosedEmbeddingCW.imageCharacteristic_source ..
    · rw [recharacterizationMap, dif_neg hj]
      exact RelCWComplex.source_eq n j
  continuousOn := by
    intro n j
    by_cases hj : j ∈ Set.range (e.cellIndex n)
    · rw [recharacterizationMap, dif_pos hj]
      exact ClosedEmbeddingCW.imageCharacteristic_continuousOn _ _ _ _
    · rw [recharacterizationMap, dif_neg hj]
      exact RelCWComplex.continuousOn n j
  continuousOn_symm := by
    intro n j
    by_cases hj : j ∈ Set.range (e.cellIndex n)
    · rw [recharacterizationMap, dif_pos hj]
      exact ClosedEmbeddingCW.imageCharacteristic_continuousOn_symm _ _ _ _
    · rw [recharacterizationMap, dif_neg hj]
      exact RelCWComplex.continuousOn_symm n j
  pairwiseDisjoint' := by
    intro a _ b _ hab
    change Disjoint (recharacterizationMap e a.1 a.2 '' ball 0 1)
      (recharacterizationMap e b.1 b.2 '' ball 0 1)
    rw [recharacterizationMap_open, recharacterizationMap_open]
    exact RelCWComplex.disjoint_openCell_of_ne hab
  mapsTo' := by
    intro n j
    by_cases hj : j ∈ Set.range (e.cellIndex n)
    · let k := Classical.choose hj
      obtain ⟨I, hI⟩ := CWComplex.mapsTo' n k
      refine ⟨fun m => (I m).map (e.cellIndex m), ?_⟩
      intro x hx
      obtain ⟨m, hm, a, ha, hy⟩ := by simpa only [Set.mem_iUnion] using hI hx
      simp only [Set.mem_iUnion]
      refine ⟨m, hm, e.cellIndex m a, Finset.mem_map.mpr ⟨a, ha, rfl⟩, ?_⟩
      rw [recharacterizationMap_closed, ← image_closedCell]
      refine ⟨RelCWComplex.map n k x, hy, ?_⟩
      rw [recharacterizationMap, dif_pos]
      rfl
    · obtain ⟨I, hI⟩ := CWComplex.mapsTo' n j
      refine ⟨I, ?_⟩
      intro x hx
      change recharacterizationMap e n j x ∈
        ⋃ m, ⋃ (_ : m < n), ⋃ k ∈ I m, recharacterizationMap e m k '' closedBall 0 1
      simp only [recharacterizationMap_closed]
      rw [recharacterizationMap, dif_neg hj]
      exact hI hx
  closed' := by
    intro A hA hclosed
    apply (CWComplex.closed Set.univ A hA).mpr
    intro n j
    simpa only [recharacterizationMap_closed] using hclosed n j
  union' := by
    simp only [recharacterizationMap_closed]
    exact CWComplex.union

def recharacterizedComplex : TwoComplex where
  space := L
  topology := L.topology
  hausdorff := L.hausdorff
  cw := recharacterizedCW e
  connected := L.connected
  dimension := L.dimension

theorem recharacterized_openCell n (j : RelCWComplex.cell (Set.univ : Set L) n) :
    @RelCWComplex.openCell L L.topology Set.univ ∅
      (@CWComplex.instRelCWComplex L L.topology Set.univ (recharacterizedCW e)) n j =
      CWComplex.openCell n j :=
  recharacterizationMap_open e n j

def recharacterizedSubcomplex (D : CWComplex.Subcomplex (Set.univ : Set L)) :
    CWComplex.Subcomplex (Set.univ : Set (recharacterizedComplex e)) where
  carrier := D.carrier
  I := D.I
  closed' := D.closed
  union' := by
    change ∅ ∪ (⋃ m, ⋃ j : {j // j ∈ D.I m},
      recharacterizationMap e m j.val '' ball 0 1) = D.carrier
    simp only [recharacterizationMap_open]
    exact D.union

def recharacterizedEmbedding : CWCellEmbedding K (recharacterizedComplex e) where
  map := e.map
  closedEmbedding := e.closedEmbedding
  cellIndex := e.cellIndex
  openCell_image n j := (e.openCell_image n j).trans (recharacterized_openCell e n _).symm

theorem recharacterizedEmbedding_characteristic n
    j x :
    @CWComplex.map L L.topology Set.univ (recharacterizedCW e) n (e.cellIndex n j) x =
      e.map (RelCWComplex.map n j x) := by
  change recharacterizationMap e n (e.cellIndex n j) x = _
  rw [recharacterizationMap_old]
  rfl

end Whitehead.CWCellEmbedding

namespace Whitehead

open Set Topology Metric
variable {K L : TwoComplex} (C : CWComplex.Subcomplex (Set.univ : Set L)) (e : K ≃ₜ (C : Set L))
  (he : InitialIdentification C e)

def initialCellEmbedding : CWCellEmbedding K L where
  map := ⟨fun x => (e x).val, continuous_subtype_val.comp e.continuous⟩
  closedEmbedding := C.closed.isClosedEmbedding_subtypeVal.comp e.isClosedEmbedding
  cellIndex n := {
    toFun := fun j => (Classical.choose (he n) j).val
    inj' := fun _ _ hjk => (Classical.choose (he n)).injective (Subtype.ext hjk) }
  openCell_image n j := Classical.choose_spec (he n) j

theorem initialCellEmbedding_range : Set.range (initialCellEmbedding C e he).map = C := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact (e x).property
  · intro hy
    obtain ⟨x, hx⟩ := e.surjective ⟨y, hy⟩
    exact ⟨x, congrArg Subtype.val hx⟩

end Whitehead
