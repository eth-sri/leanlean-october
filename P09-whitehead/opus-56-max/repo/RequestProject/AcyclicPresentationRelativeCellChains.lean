module

public import RequestProject.ClassicalRoseWordNaturality

@[expose] public noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
section
/-! Exact sheet and marking coordinates of the normalized reference after
arbitrary substitutions. Pending final Lean verification. -/
noncomputable section
open scoped Classical

namespace FiniteChains.Comb.ReceivedTree
variable {G H E : Type u} [Group G] [Group H] (φ : G →* H)

/-- Changing the receiving group retains each cell coordinate and pushes
forward its full group-ring coefficient, including coincident sheets. -/
theorem cellCoefficient_mapSheets (e : E) (c : (G × E) →₀ ℤ) :
    cellCoefficient e (Finsupp.mapDomain (fun x : G × E => (φ x.1, x.2)) c) =
      MonoidAlgebra.mapDomainRingHom ℤ φ (cellCoefficient e c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp  [Finsupp.mapDomain_add, map_add, hc, hd]
  | single x n =>
    obtain ⟨g, j⟩ := x
    erw [Finsupp.mapDomain_single, cellCoefficient_single, cellCoefficient_single]
    aesop

theorem cellCoordinates_symm_mapSheets [Fintype E] (v : E → MonoidAlgebra ℤ G) :
    (cellCoordinates E).symm (fun e => MonoidAlgebra.mapDomainRingHom ℤ φ (v e)) =
      Finsupp.mapDomain (fun x : G × E => (φ x.1, x.2)) ((cellCoordinates E).symm v) := by
  apply (cellCoordinates E).injective
  funext e
  erw [LinearEquiv.apply_symm_apply, ← cellCoefficient_eq_coordinates,
    cellCoefficient_mapSheets, cellCoefficient_coordinates_symm]

end FiniteChains.Comb.ReceivedTree

namespace FiniteChains.Davis.Genus
open RACG Mirror Comb BlockFamily
variable {α Jr S : Type} (ρ : Jr ⊕ S → FreeGroup α)
  (q : S → ℕ) [∀ s, NeZero (q s)] (u : ∀ s, Fin (q s) × Bool → FreeGroup α)

theorem finiteSpineFamilyFilling_named_coeff (s : S) (m : NamedSpineRel (q s)) :
    finiteSpineFamilyFilling ρ q u s m =
      MonoidAlgebra.mapDomainRingHom ℤ (familySpineHom ρ q u s)
        (normalizedNamedSpineVector (q s) (normalizedSpineReference (q s)) m) := by
  erw [mapDomainRingHom_comp_apply]
  rfl

theorem finiteSpineFamilyFilling_markingChain (s : S) :
    (ReceivedTree.cellCoordinates (Fin (q s) × Bool)).symm
      (fun i => finiteSpineFamilyFilling ρ q u s (Sum.inr i)) =
      Finsupp.mapDomain
        (fun x : PresGroup (namedSpinePresentation (q s)) × (Fin (q s) × Bool) =>
          (familySpineHom ρ q u s x.1, x.2)) (universalReferenceMarkingCoefficients (q s)) := by
  simp  [finiteSpineFamilyFilling_named_coeff]
  exact ReceivedTree.cellCoordinates_symm_mapSheets _
    _

end FiniteChains.Davis.Genus

end
end
namespace FiniteChains.Davis.Genus
open RACG Mirror Comb PresModel BlockFamily
open scoped Classical
/-! The fixed normalized reference in one actual substituted spine, and its
compatibility with the arbitrary-family reference. Awaiting Lean verification. -/
variable {α Jr : Type} (ρ : Jr ⊕ PUnit.{1} → FreeGroup α)
  (q : ℕ) [NeZero q] (u : Fin q × Bool → FreeGroup α)

def singleFiniteSpineReference : NamedSpineRel q →₀
    MonoidAlgebra ℤ (PresGroup (substPresF ρ (finiteSpineWordBlock q u))) :=
  finiteSpineFamilyFilling ρ (fun _ : PUnit.{1} => q) (fun _ => u) PUnit.unit

theorem singleFiniteSpineReference_markingChain :
    (ReceivedTree.cellCoordinates (Fin q × Bool)).symm
      (fun i => singleFiniteSpineReference ρ q u (Sum.inr i)) =
    Finsupp.mapDomain
      (fun x : PresGroup (namedSpinePresentation q) × (Fin q × Bool) =>
        (familySpineHom ρ (fun _ : PUnit.{1} => q) (fun _ => u) PUnit.unit x.1, x.2))
      (universalReferenceMarkingCoefficients q) :=
  finiteSpineFamilyFilling_markingChain ρ _ _ PUnit.unit

variable {S : Type} (σ : Jr ⊕ S → FreeGroup α)
  (qs : S → ℕ) [∀ s, NeZero (qs s)] (us : ∀ s, Fin (qs s) × Bool → FreeGroup α)

end FiniteChains.Davis.Genus
section
/-! The chosen source spine filling and its exact marking corrections map
to the actual substituted reference. This supplies its geometric reference
class, not an additional B2 hypothesis. Awaiting final Lean verification. -/
noncomputable section
open scoped Classical

namespace FiniteChains.Comb
variable {K X Y : Complex2.{u}}

theorem univLiftV_extendList (f : Hom X Y) (a : X.V)
    (v : UV X a) {p : List (X.E × Bool)} {b : X.V}
    (hp : IsPath X.src X.tgt p (endV v) b) :
    univLiftV a f (extendList p v) =
      extendList (mapPath f p) (univLiftV a f v) := by
  induction p generalizing v with
  | nil => rfl
  | cons e p ih =>
      change univLiftV a f (extendList p _) =
        extendList (mapPath f p) _
      rw [ih _ (by
        rw [endV_extend hp.1]
        exact hp.2), univLiftV_extend a f hp.1]

theorem SpanningTree.univLiftV_mappedTreeReference (T : SpanningTree K)
    (f : Hom K X) (j : Hom X Y) (a : K.V) :
    univLiftV (f.onV T.root) j (T.mappedTreeReference f a) =
      T.mappedTreeReference (j.comp f) a := by
  rw [SpanningTree.mappedTreeReference,
    univLiftV_extendList j (f.onV T.root) (UV.base X (f.onV T.root))
      (isPath_mapPath f (T.treePath_isPath a))]
  change extendList (mapPath j (mapPath f (T.treePath a))) (UV.base _ _) =
    extendList (mapPath (j.comp f) (T.treePath a)) (UV.base _ _)
  rw [mapPath_comp]

end FiniteChains.Comb

namespace FiniteChains.Davis.Genus
open RACG Mirror Comb PresModel BlockFamily Nerve
variable {α Jr : Type} (ρ : Jr ⊕ PUnit.{1} → FreeGroup α)
  (q : ℕ) [NeZero q] (u : Fin q × Bool → FreeGroup α)
  (hrho : ρ (Sum.inr PUnit.unit) = commWord u (finitePairs q))

/-- Equality on the entire named source group follows from the already
proved compatibility on the surjective tree-presentation inclusion. -/
theorem universalSpineOldReceiver_to_single_old
    (g : PresGroup (namedSpinePresentation q)) :
    finiteSpineOldRootReceiver q ρ u hrho (singleSpineNamedReceiver ρ q u g) =
      pi1Map (oldIntoNamedQuotient q ρ u) (universalSpineOldBase q)
        (universalSpineOldReceiver q g) := by
  obtain ⟨z, rfl⟩ := (namedSpineGroupEquiv q).surjective g
  calc
    _ = _ := (DFunLike.congr_fun (finiteSpineOldRootReceiver_compatible q ρ u hrho) z)
    _ = _ :=
      pi1Map_comp_apply _ _
        _ _
    _ = _ := congrArg _ (DFunLike.congr_fun (universalSpineOldReceiver_compatible q) z).symm

def universalReceivedSpineToSingle :
    Hom (universalNamedSpineCover q) (singleReceivedSpineCover q ρ u) :=
  ReceivedTree.changeGroup (markedSpineTree q) (universalSpineWordReceiver q)
    (singleSpineNamedReceiver ρ q u)

theorem universalNamedSpineComparison_vertex_factor
    (g : PresGroup (namedSpinePresentation q)) (a : (markedSpineCx q).V) :
    (receivedSpineToQuotient q ρ u hrho).onV (singleSpineNamedReceiver ρ q u g, a) =
      (universalOldToNamedQuotient ρ q u).onV
        ((universalNamedSpineComparison q).onV (g, a)) := congrArg _ (by
    rw [ReceivedTree.receiverVertex, univLiftV_deckV,
      SpanningTree.univLiftV_mappedTreeReference,
      ← universalSpineOldReceiver_to_single_old ρ q u hrho g]
    rfl : univLiftV _ (oldIntoNamedQuotient q ρ u)
      (ReceivedTree.receiverVertex _ _
        (universalSpineOldReceiver q) g a) =
      ReceivedTree.receiverVertex _ _
        (finiteSpineOldRootReceiver q ρ u hrho) (singleSpineNamedReceiver ρ q u g) a).symm

theorem universalOldToNamedQuotient_deckV
    (g : PresGroup (namedSpinePresentation q))
    (v : UV (spineOldCx q) (universalSpineOldBase q)) :
    (universalOldToNamedQuotient ρ q u).onV (deckV (universalSpineOldReceiver q g) v) =
      deckV (finiteSpineToQuotient ρ q u hrho (singleSpineNamedReceiver ρ q u g))
        ((universalOldToNamedQuotient ρ q u).onV v) := by
  change (uCoverPathTransport (spineQuotientCylinderPath_isPath q ρ u)).onV
    (univLiftV (universalSpineOldBase q) (oldIntoNamedQuotient q ρ u)
      _) = _
  rw [univLiftV_deckV, uCoverPathTransport_deckV,
    ← universalSpineOldReceiver_to_single_old ρ q u hrho g]
  change deckV (pi1Conj _
    (pi1Conj _
      _)) _ = _
  rw [pi1Conj_cancel_reverse]
  rfl

theorem universalOldToNamedQuotient_chain2_deck
    (g : PresGroup (namedSpinePresentation q))
    (c : (uCover (spineOldCx q) (universalSpineOldBase q)).F →₀ ℤ) :
    chain2 (universalOldToNamedQuotient ρ q u)
      ((univDeck (spineOldCx q) (universalSpineOldBase q)).faceChains
        (universalSpineOldReceiver q g) c) =
      (univDeck (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)).faceChains
        (finiteSpineToQuotient ρ q u hrho (singleSpineNamedReceiver ρ q u g))
        (chain2 (universalOldToNamedQuotient ρ q u) c) := by
  change Finsupp.mapDomain (universalOldToNamedQuotient ρ q u).onF
      (Finsupp.mapDomain (deckF _) c) =
    Finsupp.mapDomain _ (Finsupp.mapDomain (universalOldToNamedQuotient ρ q u).onF c)
  rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  congr 1
  funext t
  apply Subtype.ext
  exact Prod.ext (universalOldToNamedQuotient_deckV ρ q u hrho g t.1.1) rfl

theorem universalOldToNamedQuotient_baseTransport_vertex
    (v : UV (spineOldCx q) (spineOldBase q)) :
    (universalOldToNamedQuotient ρ q u).onV ((universalOldBaseTransport q).onV v) =
      (oldCoverToNamedQuotient q ρ u).onV v := by
  induction v using UV.ind with
  | h p =>
      rfl

/-- The correction uses exactly the same old-cell filling after substitution. -/
theorem universalOldMarkingCorrection_factor
    (g : PresGroup (namedSpinePresentation q)) (i : Fin q × Bool) :
    chain2 (universalOldToNamedQuotient ρ q u) (universalOldMarkingCorrection q g i) =
      quotientMarkingCorrection q ρ u hrho (singleSpineNamedReceiver ρ q u g) i := by
  rw [universalOldMarkingCorrection, universalOldToNamedQuotient_chain2_deck,
    ← chain2_comp_apply, (by
      apply Hom.ext'
      · funext v
        exact universalOldToNamedQuotient_baseTransport_vertex ρ q u v
      · funext e
        apply Subtype.ext
        exact Prod.ext (universalOldToNamedQuotient_baseTransport_vertex ρ q u e.1.1) rfl
      · funext t
        apply Subtype.ext
        exact Prod.ext (universalOldToNamedQuotient_baseTransport_vertex ρ q u t.1.1) rfl : (universalOldToNamedQuotient ρ q u).comp (universalOldBaseTransport q) =
      oldCoverToNamedQuotient q ρ u)]
  rfl

theorem universalOldMarkingCorrections_factor
    (c : (PresGroup (namedSpinePresentation q) × (Fin q × Bool)) →₀ ℤ) :
    chain2 (universalOldToNamedQuotient ρ q u) (universalOldMarkingCorrections q c) =
      quotientMarkingCorrections q ρ u hrho
        (Finsupp.mapDomain (fun x : PresGroup (namedSpinePresentation q) × (Fin q × Bool) =>
          (singleSpineNamedReceiver ρ q u x.1, x.2)) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp  [map_add, Finsupp.mapDomain_add, hc, hd]
  | single x n =>
      rw [universalOldMarkingCorrections, Finsupp.linearCombination_single, map_smul,
        universalOldMarkingCorrection_factor, Finsupp.mapDomain_single,
        quotientMarkingCorrections, Finsupp.linearCombination_single]

end FiniteChains.Davis.Genus

end
end
namespace FiniteChains.Davis.Genus
open RACG Mirror Comb PresModel BlockFamily Nerve
open scoped Classical
section
/-! B2 for the actual finite genus spine, and its arbitrary-family
finite-support consequence. All geometric reference hypotheses are discharged
by the explicitly constructed pre-substitution degree-one polygon.

This file does not assert the original topological MainClaim.
-/
variable {α Jr : Type} (ρ : Jr ⊕ PUnit.{1} → FreeGroup α)
  (q : ℕ) [NeZero q] (u : Fin q × Bool → FreeGroup α)
  (hrho : ρ (Sum.inr PUnit.unit) = commWord u (finitePairs q))

include hrho in
/-- Actual single-block B2. The only premise on the arbitrary vector is
the original internal Fox-boundary equation, over the original substituted
group ring. No receiver, degree, comparison, or reference assumption remains. -/
theorem finiteSpineActualB2
    (β : NamedSpineRel q → MonoidAlgebra ℤ
      (PresGroup (substPresF ρ (finiteSpineWordBlock q u))))
    (hβ : ∀ z : SpinePresentationGen q,
      (∑ m, β m * foxMatrixPres (substPresF ρ (finiteSpineWordBlock q u))
        (Sum.inr ⟨PUnit.unit, z⟩) (Sum.inr ⟨PUnit.unit, m⟩)) = 0) :
    ∃ a : MonoidAlgebra ℤ (PresGroup (substPresF ρ (finiteSpineWordBlock q u))),
      ∀ m, β m = a * singleFiniteSpineReference ρ q u m := by
  obtain ⟨y, hy, hreference⟩ := (by
    have h := universalOldToNamedQuotient_polygon_reference ρ q u
      _
      (normalizedSpineReference_corrected_geometry q)
    simp_all [quotientCorrectedRelativeNerveChain, (by
      rw [quotientCorrectedRelativeChain, (by
          apply (ReceivedTree.cellCoordinates (SpinePresentationRel _)).injective
          funext j
          erw [← ReceivedTree.cellCoefficient_eq_coordinates,
            receivedSpineFaceChain_coefficient, ← ReceivedTree.cellCoefficient_eq_coordinates,
            ReceivedTree.cellCoefficient_mapSheets, finiteSpineFamilyFilling_named_coeff]
          rfl : receivedSpineFaceChain ρ (fun _ : PUnit.{1} => q) (fun _ => u) PUnit.unit
          (singleFiniteSpineReference ρ q u) =
        Finsupp.mapDomain
          (fun x : PresGroup (namedSpinePresentation q) × SpinePresentationRel q =>
            (familySpineHom ρ (fun _ : PUnit.{1} => q) (fun _ => u) PUnit.unit x.1, x.2))
          (normalizedSpineReference q)),
        singleFiniteSpineReference_markingChain, map_sub, show chain2 (receivedSpineToQuotient q ρ u hrho)
          (Finsupp.mapDomain (fun x : _ × SpinePresentationRel q =>
            (familySpineHom ρ _ _ PUnit.unit x.1, x.2))
            _) =
          _ from
          by
            change chain2 _
              (chain2 (universalReceivedSpineToSingle ρ q u) (normalizedSpineReference q)) = _
            rw [← chain2_comp_apply, (by
              apply Hom.ext'
              · funext x
                exact universalNamedSpineComparison_vertex_factor ρ q u hrho x.1 x.2
              · funext e
                apply Subtype.ext
                exact Prod.ext (universalNamedSpineComparison_vertex_factor ρ q u hrho e.1 _ ) rfl
              · funext t
                apply Subtype.ext
                exact Prod.ext (universalNamedSpineComparison_vertex_factor ρ q u hrho t.1 _ ) rfl : (receivedSpineToQuotient q ρ u hrho).comp (universalReceivedSpineToSingle ρ q u) =
                (universalOldToNamedQuotient ρ q u).comp (universalNamedSpineComparison q)), chain2_comp_apply], universalOldMarkingCorrections_factor]
      rfl : quotientCorrectedRelativeChain q ρ u hrho (singleFiniteSpineReference ρ q u) =
        chain2 (universalOldToNamedQuotient ρ q u)
          (chain2 (universalNamedSpineComparison q) (normalizedSpineReference q) -
            universalOldMarkingCorrections q (universalReferenceMarkingCoefficients q)))] : ∃ y ∈ IncOn (fun p => InQOld (uOrderEnd p)),
      quotientCorrectedRelativeNerveChain q ρ u hrho (singleFiniteSpineReference ρ q u) =
        cmap Subtype.val (transportedUniversalPolygonAttachingChain ρ q u) + Nerve.bdry y)
  exact finiteSpine_polygon_reference_generates q ρ u hrho
    _ fun z => by
      letI : DecidableEq PUnit.{1} := Classical.decEq _
      have h := (finiteSpineFamilyFilling_isFilling ρ
        _ _ (fun s => by omega)).internal
          PUnit.unit z
      rw [Finsupp.sum_fintype _ _ (fun _ => zero_mul _)] at h
      have hwords : familyFiniteSpineWordBlock _ (fun _ => u) =
          finiteSpineWordBlock q u := by
        rfl
      with_reducible
        convert h using 1
        apply Finset.sum_congr rfl
        intro m hm
        congr 2
        all_goals first
          | exact Subsingleton.elim _ _
          | (unfold singleFiniteSpineReference; rfl)
          | exact (congrArg (substPresF ρ) hwords).symm
          | exact congrArg (fun r => NamedSpineRel q →₀ MonoidAlgebra ℤ (PresGroup r))
              (congrArg (substPresF ρ) hwords).symm
          | exact congrArg (fun r => fun _ : NamedSpineRel q => MonoidAlgebra ℤ (PresGroup r))
              (congrArg (substPresF ρ) hwords).symm
    _
    (transportedUniversalPolygonAttachingChain_mem_inc ρ q u)
    (transportedUniversalPolygonAttachingChain_degree ρ q u)
    y hy hreference _
    (transportedUniversalPolygonAttachingChain_normalized ρ q u) β hβ

variable {S : Type} (σ : Jr ⊕ S → FreeGroup α)
  (qs : S → ℕ) [∀ s, NeZero (qs s)]
  (us : ∀ s, Fin (qs s) × Bool → FreeGroup α)
  (hσ : ∀ s, σ (Sum.inr s) = commWord (us s) (finitePairs (qs s)))

/-- Actual finite-support cycle generation for simultaneous substitution.
The former individual-B2 assumption is discharged by the genus geometry. -/
theorem finiteSpineFamily_fsGenerates_actual
    (x : (Jr ⊕ (Σ s, NamedSpineRel (qs s))) →₀
      MonoidAlgebra ℤ (PresGroup (substPresF σ (familyFiniteSpineWordBlock qs us))))
    (hx : coverSecondBoundary (relSub (substPresF σ (familyFiniteSpineWordBlock qs us)))
      (substPresF σ (familyFiniteSpineWordBlock qs us)) x = 0) :
    x ∈ Submodule.span
      (MonoidAlgebra ℤ (PresGroup (substPresF σ (familyFiniteSpineWordBlock qs us))))
      {v | ∃ y : (Jr ⊕ S) →₀ MonoidAlgebra ℤ (PresGroup σ),
        coverSecondBoundary (relSub σ) σ y = 0 ∧
        v = fsCellsF σ (familyFiniteSpineWordBlock qs us)
          (familyFiniteSpineWordBlock_filled σ qs us hσ)
          (finiteSpineFamilyFilling σ qs us) y} :=
  by grind [finiteSpineFamily_fsGenerates, (show FiniteSpineIndividualB2 σ qs us by
    intro s β hβ
    convert (finiteSpineActualB2 _ _ _ (hσ s) β hβ) using 1 <;> rfl)]

end
end FiniteChains.Davis.Genus
section
/-! The actual genus-block operation as a supported structural map.

B1, B2, and injectivity are discharged by the constructed genus blocks.
The retained cells are fixed literally. The resulting preservation theorems
are the rule-3 input to the fixed-core replacement induction.
No Lean verification has been run on this source yet.
-/

noncomputable section
open scoped Classical

namespace FiniteChains.BlockFamily

variable {α Jr S : Type u} {Z M : S → Type u}
  [DecidableEq α] [DecidableEq S] [∀ s, DecidableEq (Z s)]
  (ρ : Jr ⊕ S → FreeGroup α) (b : ∀ s, M s → FreeGroup (α ⊕ Z s))
  (hfill : FilledF ρ b)
  (c : ∀ s, M s →₀ MonoidAlgebra ℤ (PresGroup (substPresF ρ b)))

/-- The finite-support structural map of an arbitrary simultaneous block
replacement, with exactly the original coefficient map and surface fillings. -/
def substMorFS (hc : IsFillingFS ρ b hfill c) : PresMorFS ρ (substPresF ρ b) where
  hom := substHomF ρ b hfill
  cells := fsCellsF ρ b hfill c
  cells_add := by
    intro y z
    ext k : 1
    exact congrFun (cellsF_add ρ b hfill (fun s => c s) y z) k
  cells_smul := by
    intro a y
    ext k : 1
    exact congrFun (cellsF_smul ρ b hfill (fun s => c s) a y) k
  cells_cycle := by
    intro y hy
    change _ = 0
    rw [fsCellsF_boundary ρ b hfill c hc y, hy]
    simp
  cells_aug := by
    intro y hy k
    change augPres _ (cellsF ρ b hfill (fun s => c s) y k) = 0
    exact augPres_cellsF_eq_zero hy k

/-- The structural map preserves the retained two-cells exactly, including
their actual coefficients in the new group ring. -/
theorem substMorFS_retained (hc : IsFillingFS ρ b hfill c)
    (j : Jr) (a : MonoidAlgebra ℤ (PresGroup ρ)) :
    (substMorFS ρ b hfill c hc).cells (Finsupp.single (Sum.inl j) a) =
      Finsupp.single (Sum.inl j) (coeffF ρ b hfill a) := by
  ext k : 1
  cases k with
  | inl k =>
      change coeffF ρ b hfill _ = _
      by_cases h : k = j <;> grind
  | inr p =>
      change _ *
        c p.1 p.2 = _
      simp

end FiniteChains.BlockFamily

namespace FiniteChains.Davis.Genus

open BlockFamily

variable {α Jr S : Type} (σ : Jr ⊕ S → FreeGroup α)
  (q : S → ℕ) [∀ s, NeZero (q s)]
  (u : ∀ s, Fin (q s) × Bool → FreeGroup α)
  (hσ : ∀ s, σ (Sum.inr s) = commWord (u s) (finitePairs (q s)))

/-- Rule 3 with all its geometric inputs supplied, including for an
infinite family over an infinite fixed core. -/
def finiteSpineFamilyStructuralMap :
    PresMorFS σ (substPresF σ (familyFiniteSpineWordBlock q u)) :=
  substMorFS σ (familyFiniteSpineWordBlock q u)
    (familyFiniteSpineWordBlock_filled σ q u hσ)
    (finiteSpineFamilyFilling σ q u)
    (finiteSpineFamilyFilling_isFilling σ q u hσ)

@[simp] theorem finiteSpineFamilyStructuralMap_cells
    (y : (Jr ⊕ S) →₀ MonoidAlgebra ℤ (PresGroup σ)) :
    (finiteSpineFamilyStructuralMap σ q u hσ).cells y =
      fsCellsF σ (familyFiniteSpineWordBlock q u)
        (familyFiniteSpineWordBlock_filled σ q u hσ)
        (finiteSpineFamilyFilling σ q u) y := rfl

/-- Actual equation (3.3) for the simultaneous genus replacement. -/
theorem finiteSpineFamilyStructuralMap_generates :
    FSGenerates (finiteSpineFamilyStructuralMap σ q u hσ) := fun y hy => finiteSpineFamily_fsGenerates_actual σ q u hσ y hy

/-- On a retained core two-cell the structural map is literally the
labelled inclusion with its induced change of group-ring coefficients. -/
theorem finiteSpineFamilyStructuralMap_core_cell
    (j : Jr) (a : MonoidAlgebra ℤ (PresGroup σ)) :
    (finiteSpineFamilyStructuralMap σ q u hσ).cells
        (Finsupp.single (Sum.inl j) a) =
      Finsupp.single (Sum.inl j)
        (MonoidAlgebra.mapDomainRingHom ℤ
          (finiteSpineFamilyStructuralMap σ q u hσ).hom a) :=
  substMorFS_retained σ _
    _
    _
    _ j a

section Finite

variable [Fintype α] [Fintype Jr] [Fintype S]

end Finite

end FiniteChains.Davis.Genus

end
end
section
/-! A simultaneous labelled relative normal form.

The core relators are retained. Each extra generator is replaced by its own
pair commutator, and each extra relator is corrected using a finite product
of core relators. Correction and surface choices belong to the ambient
relator label, so restricting a stage never repeats a choice.

-/

noncomputable section
open scoped Classical commutatorElement

namespace FiniteChains

variable {A J B K : Type v} [dA : DecidableEq A] [dB : DecidableEq B]
  {ρ : J → FreeGroup A} {τ : K → FreeGroup B}

/-- Changing the equality decision procedures preserves the actual group and cell maps. -/
def PresMorFS.redecide (f : PresMorFS ρ τ) (dA' : DecidableEq A) (dB' : DecidableEq B) :
    @PresMorFS A J B K dA' dB' ρ τ where
  hom := @PresMorFS.hom A J B K dA dB ρ τ f
  cells := @PresMorFS.cells A J B K dA dB ρ τ f
  cells_add := @PresMorFS.cells_add A J B K dA dB ρ τ f
  cells_smul := @PresMorFS.cells_smul A J B K dA dB ρ τ f
  cells_cycle := by
    have hA : dA' = dA := Subsingleton.elim _ _
    have hB : dB' = dB := Subsingleton.elim _ _
    subst dA'
    subst dB'
    exact f.cells_cycle
  cells_aug := @PresMorFS.cells_aug A J B K dA dB ρ τ f

theorem FSGenerates.redecide {f : PresMorFS ρ τ} (hf : FSGenerates f)
    (dA' : DecidableEq A) (dB' : DecidableEq B) :
    @FSGenerates A J B K dA' dB' ρ τ
      (@PresMorFS.redecide A J B K dA dB ρ τ f dA' dB') := by
  have hA : dA' = dA := Subsingleton.elim _ _
  have hB : dB' = dB := Subsingleton.elim _ _
  aesop

end FiniteChains

namespace FiniteChains.RelativeNormalForm

open Davis Davis.Genus BlockFamily

variable {A C Z S : Type}

/-- All positive stages use these shared ambient pairs. -/
abbrev PairGen (A Z : Type) := A ⊕ (Z × Bool)

def forgetExtra : FreeGroup (A ⊕ Z) →* FreeGroup A :=
  FreeGroup.lift (Sum.elim FreeGroup.of (fun _ => 1))

def pairSubstitution : FreeGroup (A ⊕ Z) →* FreeGroup (PairGen A Z) :=
  FreeGroup.lift (Sum.elim (fun a => FreeGroup.of (Sum.inl a))
    (fun z => ⁅FreeGroup.of (Sum.inr (α := A) (z, false)),
      FreeGroup.of (Sum.inr (α := A) (z, true))⁆))

@[simp] theorem forgetExtra_core (a : A) :
    forgetExtra (FreeGroup.of (Sum.inl (β := Z) a)) = FreeGroup.of a := by
  rfl

@[simp] theorem forgetExtra_extra (z : Z) :
    forgetExtra (FreeGroup.of (Sum.inr (α := A) z)) = 1 := by
  rfl

@[simp] theorem pairSubstitution_core (a : A) :
    pairSubstitution (FreeGroup.of (Sum.inl (β := Z) a)) =
      FreeGroup.of (Sum.inl a) := by
  rfl

@[simp] theorem pairSubstitution_extra (z : Z) :
    pairSubstitution (FreeGroup.of (Sum.inr (α := A) z)) =
      ⁅FreeGroup.of (Sum.inr (α := A) (z, false)),
        FreeGroup.of (Sum.inr (α := A) (z, true))⁆ := by
  rfl

@[simp] theorem forgetExtra_map_core (w : FreeGroup A) :
    forgetExtra (FreeGroup.map (Sum.inl (β := Z)) w) = w := by
  have h : (forgetExtra  (Z := Z)).comp (FreeGroup.map Sum.inl) =
      MonoidHom.id (FreeGroup A) := by
    aesop
  exact congrArg (fun f  => f w) h

@[simp] theorem pairSubstitution_map_core (w : FreeGroup A) :
    pairSubstitution (FreeGroup.map (Sum.inl (β := Z)) w) =
      FreeGroup.map (Sum.inl (β := Z × Bool)) w := by
  have h : (pairSubstitution (A := A) ).comp (FreeGroup.map Sum.inl) =
      FreeGroup.map (Sum.inl (β := Z × Bool)) := by
    aesop
  exact congrArg (fun f  => f w) h

/-- Rule 1 leaves the core exponent sums unchanged and annihilates every
extra exponent sum. -/
theorem pairSubstitution_exp_core (w : FreeGroup (A ⊕ Z)) (a : A) :
    expSum (Sum.inl a) (pairSubstitution w) = expSum a (forgetExtra w) := by
  have h : (expSum (Sum.inl (β := Z × Bool) a)).comp pairSubstitution =
      (expSum a).comp forgetExtra := by
    aesop
  exact congrArg (fun f  => f w) h

theorem pairSubstitution_exp_pair (w : FreeGroup (A ⊕ Z)) (z : Z × Bool) :
    expSum (Sum.inr z) (pairSubstitution w) = 1 := by
  have h : (expSum (Sum.inr (α := A) z)).comp pairSubstitution =
      (1 : FreeGroup (A ⊕ Z) →* Multiplicative ℤ) := by
    ext x
    cases x with
    | inl x => rfl
    | inr x =>
        simp  
        exact commutatorElement_eq_one_iff_commute.mpr (Commute.all _ _)
  exact congrArg (fun f  => f w) h

variable (core : C → FreeGroup A)
  (hcore : Function.Surjective (expMatrix core))

/-- The correction is a finite core chain, chosen once for its ambient word. -/
def correctionCoefficients (w : FreeGroup (A ⊕ Z)) : C →₀ ℤ :=
  Classical.choose (exists_correction core (forgetExtra w) hcore)

/-- Rule 2 is a product with actual retained core relators. -/
def correctedWord (w : FreeGroup (A ⊕ Z)) : FreeGroup (A ⊕ Z) :=
  w * FreeGroup.map Sum.inl (correctionWord core (correctionCoefficients core hcore w))

/-- The result of simultaneous rules 1 and 2, before genus replacement. -/
def normalizedWord (w : FreeGroup (A ⊕ Z)) : FreeGroup (PairGen A Z) :=
  pairSubstitution (correctedWord core hcore w)

theorem normalizedWord_eq (w : FreeGroup (A ⊕ Z)) :
    normalizedWord core hcore w = pairSubstitution w *
      FreeGroup.map Sum.inl (correctionWord core (correctionCoefficients core hcore w)) := by
  grind [normalizedWord, correctedWord, pairSubstitution_map_core]

theorem normalizedWord_exp_zero (w : FreeGroup (A ⊕ Z)) (i : PairGen A Z) :
    Multiplicative.toAdd (expSum i (normalizedWord core hcore w)) = 0 := by
  cases i with
  | inl a =>
      rw [normalizedWord, pairSubstitution_exp_core]
      simpa  [correctedWord] using (congrArg (fun v  => v a) (show expVec (forgetExtra w * correctionWord core (correctionCoefficients core hcore w)) = 0 from Classical.choose_spec (exists_correction core _ hcore)))
  | inr z =>
      rw [normalizedWord, pairSubstitution_exp_pair]
      rfl

/-- Surface data is constructed from the normalized word; it is not a
hypothesis on the relative presentation. -/
structure SurfaceChoice (w : FreeGroup (PairGen A Z)) where
  genus : ℕ
  genus_ge_two : 2 ≤ genus
  loops : Fin genus × Bool → FreeGroup (PairGen A Z)
  word : w = commWord loops (finitePairs genus)

def surfaceChoice (w : FreeGroup (A ⊕ Z)) : SurfaceChoice (normalizedWord core hcore w) :=
  Classical.choice (by
    obtain ⟨q, a, b, hq, hword⟩ := exists_commutator_factorization
      _ (normalizedWord_exp_zero core hcore w)
    refine ⟨⟨q, hq, (fun x => if x.2 then b x.1 else a x.1), ?_⟩⟩
    rw [hword]
    simp  [commWord, finitePairs, List.ofFn_eq_map]
    rfl)

variable (extra : S → FreeGroup (A ⊕ Z))

def normalizedGenus (s : S) : ℕ := (surfaceChoice core hcore (extra s)).genus

instance normalizedGenus_neZero (s : S) : NeZero (normalizedGenus core hcore extra s) :=
  ⟨by have h := (surfaceChoice core hcore (extra s)).genus_ge_two
      grind [normalizedGenus]⟩

def normalizedLoops (s : S) :
    Fin (normalizedGenus core hcore extra s) × Bool → FreeGroup (PairGen A Z) :=
  (surfaceChoice core hcore (extra s)).loops

def beforeCorrection : C ⊕ S → FreeGroup (PairGen A Z) :=
  Sum.elim (fun c => FreeGroup.map Sum.inl (core c))
    (fun s => pairSubstitution (extra s))

def normalizedPresentation : C ⊕ S → FreeGroup (PairGen A Z) :=
  Sum.elim (fun c => FreeGroup.map Sum.inl (core c))
    (fun s => normalizedWord core hcore (extra s))

theorem normalizedPresentation_surface (s : S) :
    normalizedPresentation core hcore extra (Sum.inr s) =
      commWord (normalizedLoops core hcore extra s)
        (finitePairs (normalizedGenus core hcore extra s)) :=
  (surfaceChoice core hcore _).word

/-- Every correction belongs to the normal subgroup of retained core
relators, for arbitrary cardinalities of the core and the extra family. -/
theorem coreCorrection_mem (N : Subgroup (FreeGroup (PairGen A Z)))
    (hN : ∀ c, FreeGroup.map (Sum.inl (β := Z × Bool)) (core c) ∈ N)
    (v : C →₀ ℤ) :
    FreeGroup.map (Sum.inl (β := Z × Bool)) (correctionWord core v) ∈ N := by
  rw [correctionWord, map_list_prod]
  refine Subgroup.list_prod_mem _ ?_
  aesop

/-- Simultaneous rule 2 does not change the presented group. No ordering
or enumeration of the entire (possibly infinite) extra family is used. -/
theorem relSub_normalizedPresentation :
    relSub (normalizedPresentation core hcore extra) =
      relSub (beforeCorrection core extra) := by
  apply le_antisymm
  · refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨c | s, rfl⟩
    · exact Subgroup.subset_normalClosure ⟨Sum.inl c, rfl⟩
    · change normalizedWord core hcore _ ∈ _
      rw [normalizedWord_eq]
      exact Subgroup.mul_mem _
        (Subgroup.subset_normalClosure ⟨Sum.inr s, rfl⟩)
        (coreCorrection_mem core (relSub _) (fun c =>
          Subgroup.subset_normalClosure ⟨Sum.inl c, rfl⟩) _)
  · refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨c | s, rfl⟩
    · exact Subgroup.subset_normalClosure ⟨Sum.inl c, rfl⟩
    · have hw : normalizedWord core hcore _ ∈
          relSub (normalizedPresentation core hcore extra) :=
          Subgroup.subset_normalClosure ⟨Sum.inr s, rfl⟩
      rw [normalizedWord_eq] at hw
      exact (Subgroup.mul_mem_cancel_right _ (coreCorrection_mem core
        (relSub _)
        (fun c => Subgroup.subset_normalClosure ⟨Sum.inl c, rfl⟩)
        _)).mp hw

/-- The final actual genus replacement of the normalized relative presentation. -/
def blockPresentation :
    C ⊕ (Σ s, NamedSpineRel (normalizedGenus core hcore extra s)) →
      FreeGroup (PairGen A Z ⊕ (Σ s, SpinePresentationGen
        (normalizedGenus core hcore extra s))) :=
  substPresF (normalizedPresentation core hcore extra)
    (familyFiniteSpineWordBlock (normalizedGenus core hcore extra)
      (normalizedLoops core hcore extra))

/-- The input word equality for the actual B1/B2 construction has been
derived from acyclicity of the core, not assumed of the extra relators. -/
def blockStructuralMap : PresMorFS (normalizedPresentation core hcore extra)
    (blockPresentation core hcore extra) := by
  let dSrc : DecidableEq (PairGen A Z) := inferInstance
  let dTgt : DecidableEq (PairGen A Z ⊕ (Σ s, SpinePresentationGen
      (normalizedGenus core hcore extra s))) := inferInstance
  letI : DecidableEq (PairGen A Z) := Classical.decEq _
  let dFamilyTgt : DecidableEq (PairGen A Z ⊕ (Σ s, SpinePresentationGen
      (normalizedGenus core hcore extra s))) :=
    @instDecidableEqSum _ _ (Classical.decEq _) inferInstance
  exact @PresMorFS.redecide _ _ _ _ (Classical.decEq _) dFamilyTgt _ _
    (finiteSpineFamilyStructuralMap (normalizedPresentation core hcore extra)
    (normalizedGenus core hcore extra) (normalizedLoops core hcore extra)
    (normalizedPresentation_surface core hcore extra)) dSrc dTgt

end FiniteChains.RelativeNormalForm

end
end
namespace FiniteChains.RelativeNormalForm
open scoped Classical commutatorElement
/-! Simultaneous rule 1 is injective for arbitrary presentations. Independent
HNN receivers share the old group through a wide amalgam; no finite ordering
of the set of extra generators is needed. Awaiting final Lean verification.
-/

section Receiver
variable {G : Type} [Group G]

abbrev PairReceiver (z : G) :=
  HNNExtension (Monoid.Coprod G (Multiplicative ℤ))
    (Subgroup.zpowers (freeGen (G := G)))
    (Subgroup.zpowers (Monoid.Coprod.inl z * freeGen))
    (zpowersEquivZpowers not_isOfFinOrder_freeGen (not_isOfFinOrder_mul_freeGen z))

def pairReceiverBase (z : G) : G →* PairReceiver z :=
  (HNNExtension.of : Monoid.Coprod G (Multiplicative ℤ) →* PairReceiver z).comp
    Monoid.Coprod.inl

def pairReceiverA (z : G) : PairReceiver z := HNNExtension.t
def pairReceiverB (z : G) : PairReceiver z := HNNExtension.of freeGen

theorem pairReceiver_commutator (z : G) :
    ⁅pairReceiverA z, pairReceiverB z⁆ = pairReceiverBase z z := by
  have hgen :
      (zpowersEquivZpowers not_isOfFinOrder_freeGen (not_isOfFinOrder_mul_freeGen z))
        ⟨freeGen (G := G), Subgroup.mem_zpowers _⟩ =
      ⟨Monoid.Coprod.inl z * freeGen, Subgroup.mem_zpowers _⟩ := by
    have hsymm : (zpowersEquivInt (not_isOfFinOrder_freeGen (G := G))).symm
        ⟨freeGen, Subgroup.mem_zpowers _⟩ = Multiplicative.ofAdd 1 := by
      rw [MulEquiv.symm_apply_eq]
      rfl
    simp_all [zpowersEquivInt, zpowersEquivZpowers]
  have hconj := HNNExtension.equiv_eq_conj
    (φ := zpowersEquivZpowers not_isOfFinOrder_freeGen (not_isOfFinOrder_mul_freeGen z))
    ⟨_, Subgroup.mem_zpowers _⟩
  rw [hgen] at hconj
  change HNNExtension.of (Monoid.Coprod.inl z * freeGen) =
    pairReceiverA z * pairReceiverB z * (pairReceiverA z)⁻¹ at hconj
  rw [map_mul] at hconj
  change pairReceiverBase z z * pairReceiverB z =
    _ at hconj
  rw [commutatorElement_def, ← hconj]
  group

theorem pairReceiverBase_injective (z : G) : Function.Injective (pairReceiverBase z) :=
  rule_one_embedding z

end Receiver

variable {A Z J : Type} (ρ : J → FreeGroup (A ⊕ Z))

def pairRel : J → FreeGroup (PairGen A Z) := fun j => pairSubstitution (ρ j)

def pairSubGroupHom : PresGroup ρ →* PresGroup (pairRel ρ) :=
  QuotientGroup.lift _ ((QuotientGroup.mk' _).comp pairSubstitution) (by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨j, rfl⟩
    exact (QuotientGroup.eq_one_iff _).mpr
      (Subgroup.subset_normalClosure ⟨j, rfl⟩))

def familyPairBase (z : Z) : PresGroup ρ →*
    PairReceiver (QuotientGroup.mk (FreeGroup.of (Sum.inr z)) : PresGroup ρ) :=
  pairReceiverBase _

abbrev PairAmalgam := Monoid.PushoutI (familyPairBase ρ)

def pairReceiverLift : FreeGroup (PairGen A Z) →* PairAmalgam ρ :=
  FreeGroup.lift (Sum.elim
    (fun a => Monoid.PushoutI.base (familyPairBase ρ)
      (QuotientGroup.mk (FreeGroup.of (Sum.inl a))))
    (fun p => Monoid.PushoutI.of p.1
      (if p.2 then pairReceiverB
        (QuotientGroup.mk (FreeGroup.of (Sum.inr p.1)) : PresGroup ρ)
       else pairReceiverA
        (QuotientGroup.mk (FreeGroup.of (Sum.inr p.1)) : PresGroup ρ))))

/-- The prescribed commutator of each pair is the corresponding original
generator in the common amalgamated base group. -/
theorem pairReceiverLift_comp :
    (pairReceiverLift ρ).comp (pairSubstitution (A := A) (Z := Z)) =
      (Monoid.PushoutI.base (familyPairBase ρ)).comp (QuotientGroup.mk' (relSub ρ)) := by
  ext x
  cases x with
  | inl a => rfl
  | inr z =>
      change ⁅Monoid.PushoutI.of (φ := familyPairBase ρ) z
          (pairReceiverA _),
        Monoid.PushoutI.of (φ := familyPairBase ρ) z
          (pairReceiverB _)⁆ = _
      rw [← map_commutatorElement, pairReceiver_commutator]
      exact Monoid.PushoutI.of_apply_eq_base _ z _

def pairComparison : PresGroup (pairRel ρ) →* PairAmalgam ρ :=
  QuotientGroup.lift _ (pairReceiverLift ρ) (by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨j, rfl⟩
    change pairReceiverLift ρ (pairSubstitution _) = 1
    have h := congrArg (fun f  => f (ρ j))
      (pairReceiverLift_comp ρ)
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply] at h
    rw [h, QuotientGroup.mk'_apply, ((QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨j, rfl⟩) : (_ : PresGroup ρ) = 1), map_one])

end FiniteChains.RelativeNormalForm
namespace FiniteChains.RelativeNormalForm
open Davis Davis.Genus BlockFamily
open scoped Classical
/-! Restrictions of the single ambient normalization. No correction or
commutator factorization is re-chosen when a stage is restricted.
The actual genus relators respect the resulting labelled inclusions.

-/

variable {A C Z S : Type} (core : C → FreeGroup A)
  (hcore : Function.Surjective (expMatrix core))
  (extra : S → FreeGroup (A ⊕ Z))

def restrictedPresentation (p : S → Prop) : C ⊕ {s // p s} → FreeGroup (PairGen A Z) :=
  Sum.elim (fun c => FreeGroup.map Sum.inl (core c))
    (fun s => normalizedWord core hcore (extra s.val))

def restrictedGenus (p : S → Prop) (s : {s // p s}) : ℕ :=
  normalizedGenus core hcore extra s.val

instance restrictedGenus_neZero (p : S → Prop) (s : {s // p s}) :
    NeZero (restrictedGenus core hcore extra p s) :=
  normalizedGenus_neZero core hcore extra s.val

def restrictedLoops (p : S → Prop) (s : {s // p s}) :
    Fin (restrictedGenus core hcore extra p s) × Bool → FreeGroup (PairGen A Z) :=
  normalizedLoops core hcore extra s.val

theorem restrictedPresentation_surface (p : S → Prop) (s : {s // p s}) :
    restrictedPresentation core hcore extra p (Sum.inr s) =
      commWord (restrictedLoops core hcore extra p s)
        (finitePairs (restrictedGenus core hcore extra p s)) :=
  normalizedPresentation_surface core hcore extra s.val

def restrictedBlockPresentation (p : S → Prop) :
    C ⊕ (Σ s : {s // p s}, NamedSpineRel (restrictedGenus core hcore extra p s)) →
      FreeGroup (PairGen A Z ⊕
        (Σ s : {s // p s}, SpinePresentationGen (restrictedGenus core hcore extra p s))) :=
  substPresF (restrictedPresentation core hcore extra p)
    (familyFiniteSpineWordBlock (restrictedGenus core hcore extra p)
      (restrictedLoops core hcore extra p))

def restrictedStructuralMap (p : S → Prop) :
    PresMorFS (restrictedPresentation core hcore extra p)
      (restrictedBlockPresentation core hcore extra p) := by
  let dSrc : DecidableEq (PairGen A Z) := inferInstance
  let dTgt : DecidableEq (PairGen A Z ⊕ (Σ s : {s // p s},
      SpinePresentationGen (restrictedGenus core hcore extra p s))) := inferInstance
  letI : DecidableEq (PairGen A Z) := Classical.decEq _
  letI : DecidableEq {s // p s} := Classical.decEq _
  let dFamilyTgt : DecidableEq (PairGen A Z ⊕ (Σ s : {s // p s},
      SpinePresentationGen (restrictedGenus core hcore extra p s))) :=
    @instDecidableEqSum _ _ (Classical.decEq _) inferInstance
  exact @PresMorFS.redecide _ _ _ _ (Classical.decEq _) dFamilyTgt _ _
    (finiteSpineFamilyStructuralMap (restrictedPresentation core hcore extra p)
    (restrictedGenus core hcore extra p) (restrictedLoops core hcore extra p)
    (restrictedPresentation_surface core hcore extra p)) dSrc dTgt

theorem restrictedStructuralMap_generates (p : S → Prop) :
    FSGenerates (restrictedStructuralMap core hcore extra p) := by
  let dSrc : DecidableEq (PairGen A Z) := inferInstance
  let dTgt : DecidableEq (PairGen A Z ⊕ (Σ s : _,
      SpinePresentationGen (restrictedGenus core hcore extra p s))) := inferInstance
  letI : DecidableEq (PairGen A Z) := Classical.decEq _
  letI : DecidableEq {s // p s} := Classical.decEq _
  let dFamilyTgt : DecidableEq (PairGen A Z ⊕ (Σ s : _,
      SpinePresentationGen (restrictedGenus core hcore extra p s))) :=
    @instDecidableEqSum _ _ _ inferInstance
  exact @FSGenerates.redecide _ _ _ _ _ dFamilyTgt _ _ _
    (finiteSpineFamilyStructuralMap_generates _
    _ _
    _) dSrc dTgt

variable {p t : S → Prop} (hpt : ∀ s, p s → t s)

def labelIncl (s : {s // p s}) : {s // t s} := ⟨s.val, hpt s.val s.property⟩

theorem labelIncl_injective : Function.Injective (labelIncl hpt) := fun s s' h => Subtype.ext (congrArg (fun x  => x.val) h)

def oldCellIncl : C ⊕ {s // p s} → C ⊕ {s // t s} := Sum.map id (labelIncl hpt)

theorem oldCellIncl_injective : Function.Injective (oldCellIncl (C := C) hpt) :=
  Function.Injective.sumMap Function.injective_id (labelIncl_injective hpt)

def blockGenIncl :
    (PairGen A Z ⊕ (Σ s : {s // p s}, SpinePresentationGen (restrictedGenus core hcore extra p s))) →
    (PairGen A Z ⊕ (Σ s : {s // t s}, SpinePresentationGen (restrictedGenus core hcore extra t s))) :=
  Sum.map id (fun z => ⟨labelIncl hpt z.1, z.2⟩)

def blockCellIncl :
    (C ⊕ (Σ s : {s // p s}, NamedSpineRel (restrictedGenus core hcore extra p s))) →
    (C ⊕ (Σ s : {s // t s}, NamedSpineRel (restrictedGenus core hcore extra t s))) :=
  Sum.map id (fun m => ⟨labelIncl hpt m.1, m.2⟩)

theorem sigma_labelIncl_injective {F : S → Type}
    : Function.Injective (fun z : Σ s : {s // p s}, F s.val =>
        (⟨labelIncl hpt z.1, z.2⟩ : Σ s : {s // t s}, F s.val)) := by
  rintro ⟨s, x⟩ ⟨s', x'⟩ h
  grind [labelIncl_injective]

theorem blockGenIncl_injective :
    Function.Injective (blockGenIncl core hcore extra hpt) :=
  Function.Injective.sumMap Function.injective_id
    (sigma_labelIncl_injective (F := fun s => SpinePresentationGen
      _) hpt)

theorem blockCellIncl_injective :
    Function.Injective (blockCellIncl core hcore extra hpt) :=
  Function.Injective.sumMap Function.injective_id
    (sigma_labelIncl_injective (F := fun s => NamedSpineRel
      _) hpt)

theorem blockGenIncl_genEmb (s : {s // p s}) :
    (FreeGroup.map (blockGenIncl core hcore extra hpt)).comp
      (FreeGroup.map (genEmb (α := PairGen A Z)
        (Zt := fun r => SpinePresentationGen (restrictedGenus core hcore extra p r)) s)) =
    FreeGroup.map (genEmb (α := PairGen A Z)
      (Zt := fun r => SpinePresentationGen (restrictedGenus core hcore extra t r))
      (labelIncl hpt s)) := by
  aesop

/-- Actual genus relators, not an abstract presentation assignment, respect
the same ambient-label inclusion. -/
theorem restrictedBlockPresentation_incl
    (m : C ⊕ (Σ s : {s // p s}, NamedSpineRel (restrictedGenus core hcore extra p s))) :
    restrictedBlockPresentation core hcore extra t (blockCellIncl core hcore extra hpt m) =
      FreeGroup.map (blockGenIncl core hcore extra hpt)
        (restrictedBlockPresentation core hcore extra p m) := by
  cases m with
  | inl c =>
      exact (congrArg (fun f => f (FreeGroup.map Sum.inl (core c))) (by
        aesop : (FreeGroup.map (blockGenIncl core hcore extra hpt)).comp
          (FreeGroup.map Sum.inl) = FreeGroup.map Sum.inl)).symm
  | inr m =>
      exact (congrArg (fun f => f
        (familyFiniteSpineWordBlock _
          (restrictedLoops core hcore extra p) m.1 m.2))
        (blockGenIncl_genEmb core hcore extra hpt m.1)).symm

end FiniteChains.RelativeNormalForm
namespace FiniteChains.RelativeNormalForm
open Davis Davis.Genus BlockFamily
open scoped Classical
/-! Actual finite-support simultaneous rule 2. The correction chains are
chosen in the core-only presentation, before any extra relators are imposed.
Consequently all later stage maps use the same core chain choices.

-/

variable {A C Z S : Type} (core : C → FreeGroup A)
  (hcore : Function.Surjective (expMatrix core))

def pairCorePresentation : C → FreeGroup (PairGen A Z) :=
  fun c => FreeGroup.map Sum.inl (core c)

def pairCorrection (w : FreeGroup (A ⊕ Z)) : FreeGroup (PairGen A Z) :=
  FreeGroup.map Sum.inl (correctionWord core (correctionCoefficients core hcore w))

theorem pairCorrection_mem (w : FreeGroup (A ⊕ Z)) :
    pairCorrection core hcore w ∈ relSub (pairCorePresentation (Z := Z) core) :=
  coreCorrection_mem core (relSub _)
    (fun c => Subgroup.subset_normalClosure ⟨c, rfl⟩) _

theorem pairCorrection_filling_exists (w : FreeGroup (A ⊕ Z)) :
    ∃ v : C →₀ MonoidAlgebra ℤ (PresGroup (pairCorePresentation (Z := Z) core)),
      coverSecondBoundary (relSub (pairCorePresentation (Z := Z) core))
        (pairCorePresentation core) v =
      coverFoxGradient (relSub (pairCorePresentation (Z := Z) core))
        (pairCorrection core hcore w) := by
  apply (coverFoxGradient_mem_range_iff (relSub _)
    _
    (fun c => Subgroup.subset_normalClosure ⟨c, rfl⟩)
    (pairCorrection_mem core hcore w)).mpr
  exact (le_sup_left : _ ≤
    _ ⊔
      ⁅_,
        relSub _⁆) (pairCorrection_mem core hcore w)

def pairCorrectionFilling (w : FreeGroup (A ⊕ Z)) :
    C →₀ MonoidAlgebra ℤ (PresGroup (pairCorePresentation (Z := Z) core)) :=
  Classical.choose (pairCorrection_filling_exists core hcore w)

variable (extra : S → FreeGroup (A ⊕ Z))

def slideGroupHom : PresGroup (beforeCorrection core extra) →*
    PresGroup (normalizedPresentation core hcore extra) :=
  QuotientGroup.map _ _ (MonoidHom.id _) (by
    rw [Subgroup.comap_id, relSub_normalizedPresentation core hcore extra])

def slideGroupInverse : PresGroup (normalizedPresentation core hcore extra) →*
    PresGroup (beforeCorrection core extra) :=
  QuotientGroup.map _ _ (MonoidHom.id _) (by
    rw [Subgroup.comap_id, relSub_normalizedPresentation core hcore extra])

def pairCoreToNormalized : PresGroup (pairCorePresentation (Z := Z) core) →*
    PresGroup (normalizedPresentation core hcore extra) :=
  QuotientGroup.map _ _ (MonoidHom.id _) (by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨c, rfl⟩
    exact Subgroup.subset_normalClosure ⟨Sum.inl c, rfl⟩)

theorem ringMap_quotient_word {G H : Subgroup (FreeGroup (PairGen A Z))}
    [G.Normal] [H.Normal] (f : (FreeGroup (PairGen A Z) ⧸ G) →*
      (FreeGroup (PairGen A Z) ⧸ H))
    (hf : ∀ w, f (QuotientGroup.mk w) = QuotientGroup.mk w)
    (x : FreeGroupRing (PairGen A Z)) :
    MonoidAlgebra.mapDomainRingHom ℤ f (proj G x) = proj H x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
  | single w a =>
      simp_all

theorem gradient_groupMap {G H : Subgroup (FreeGroup (PairGen A Z))}
    [G.Normal] [H.Normal] (f : (FreeGroup (PairGen A Z) ⧸ G) →*
      (FreeGroup (PairGen A Z) ⧸ H))
    (hf : ∀ w, f (QuotientGroup.mk w) = QuotientGroup.mk w)
    (w : FreeGroup (PairGen A Z)) :
    (coverFoxGradient G w).mapRange (MonoidAlgebra.mapDomainRingHom ℤ f) (map_zero _) =
      coverFoxGradient H w := by
  ext i : 1
  exact ringMap_quotient_word f hf _

def slideCoefficients := MonoidAlgebra.mapDomainRingHom ℤ (slideGroupHom core hcore extra)

def slideCoreCoefficients :=
  MonoidAlgebra.mapDomainRingHom ℤ (pairCoreToNormalized core hcore extra)

/-- Actual correction columns in the target ring, obtained from fixed
core-only chains. There is no dependence of the choice on the stage group. -/
def slideColumns (s : S) :
    C →₀ MonoidAlgebra ℤ (PresGroup (normalizedPresentation core hcore extra)) :=
  (pairCorrectionFilling core hcore (extra s)).mapRange
    (slideCoreCoefficients core hcore extra) (map_zero _)

def slideOldBoundary :
    ((C ⊕ S) →₀ MonoidAlgebra ℤ (PresGroup (normalizedPresentation core hcore extra))) →ₗ[
      MonoidAlgebra ℤ (PresGroup (normalizedPresentation core hcore extra))]
      (PairGen A Z →₀ MonoidAlgebra ℤ (PresGroup (normalizedPresentation core hcore extra))) :=
  fsRingMapBoundary (slideCoefficients core hcore extra)
    (fun j => coverFoxGradient (relSub (beforeCorrection core extra))
      (beforeCorrection core extra j))

theorem slideOldBoundary_single (k : C ⊕ S)
    (a : MonoidAlgebra ℤ (PresGroup (normalizedPresentation core hcore extra))) :
    slideOldBoundary core hcore extra (Finsupp.single k a) =
      a • coverFoxGradient (relSub (normalizedPresentation core hcore extra))
        (beforeCorrection core extra k) := by
  rw [slideOldBoundary, fsRingMapBoundary, Finsupp.linearCombination_single]
  congr 1
  exact gradient_groupMap _ (fun _ => rfl) _

theorem slideColumns_boundary (s : S) :
    slideOldBoundary core hcore extra (fsOldOneIncl (slideColumns core hcore extra s)) =
      coverFoxGradient (relSub (normalizedPresentation core hcore extra))
        (pairCorrection core hcore (extra s)) := by
  have hm : (slideOldBoundary core hcore extra).comp fsOldOneIncl =
      fsRingMapBoundary (slideCoreCoefficients core hcore extra)
        (fun c => coverFoxGradient _
          (pairCorePresentation core c)) := by
    apply Finsupp.lhom_ext
    intro c a
    simp  [slideOldBoundary_single,
      fsRingMapBoundary]
    congr 1
    exact (gradient_groupMap _ (fun _ => rfl) _).symm
  change ((slideOldBoundary core hcore extra).comp fsOldOneIncl)
    ((pairCorrectionFilling core hcore _).mapRange
      (slideCoreCoefficients core hcore extra) (map_zero _)) = _
  rw [hm, fsRingMapBoundary_mapRange]
  erw [fun core hcore w => Classical.choose_spec (pairCorrection_filling_exists core hcore w)]
  exact gradient_groupMap _ (fun _ => rfl) _

/-- The actual normalized Fox boundary is the old boundary after the
explicit triangular correction. -/
theorem normalizationSlide_boundary
    (x : (C ⊕ S) →₀ MonoidAlgebra ℤ (PresGroup (normalizedPresentation core hcore extra))) :
    coverSecondBoundary (relSub (normalizedPresentation core hcore extra))
      (normalizedPresentation core hcore extra) x =
    slideOldBoundary core hcore extra (coreSlideReverse (slideColumns core hcore extra) x) := by
  apply coreSlide_boundary _
    _ _ ?_ ?_ x
  · intro c
    rw [coverSecondBoundary_single, slideOldBoundary_single]
    rfl
  · intro s
    rw [coverSecondBoundary_single, one_smul, slideOldBoundary_single, one_smul,
      slideColumns_boundary]
    change coverFoxGradient _ (normalizedWord core hcore _) = _
    rw [normalizedWord_eq]
    exact coverFoxGradient_mul _ (by
      rw [relSub_normalizedPresentation]
      exact Subgroup.subset_normalClosure ⟨Sum.inr s, rfl⟩) _

def normalizationSlideMap : PresMorFS (beforeCorrection core extra)
    (normalizedPresentation core hcore extra) where
  hom := slideGroupHom core hcore extra
  cells := fun x => coreSlideForward (slideColumns core hcore extra)
    (x.mapRange (slideCoefficients core hcore extra) (map_zero _))
  cells_add := by
    intro x y
    rw [Finsupp.mapRange_add, map_add]
    simp
  cells_smul := by
    intro a x
    rw [(by
      ext
      simp : (a • x).mapRange (slideCoefficients core hcore extra) (map_zero _) =
        (slideCoefficients core hcore extra a) •
          x.mapRange (slideCoefficients core hcore extra) (map_zero _)), map_smul]
    rfl
  cells_cycle := by
    intro x hx
    change coverSecondBoundary _ _ _ = 0
    rw [normalizationSlide_boundary, coreSlideReverse_forward]
    change fsRingMapBoundary (slideCoefficients core hcore extra) _
      _ = 0
    rw [fsRingMapBoundary_mapRange]
    erw [hx]
    simp
  cells_aug := by
    intro x hx k
    apply coreSlideForward_aug_zero
    intro j
    exact (augQ_mapDomain _ _).trans (hx j)

/-- Genuine rule-2 generation for arbitrary cores and relator families.
All correction columns and all boundary equations are constructed above. -/
theorem normalizationSlideMap_generates :
    FSGenerates (normalizationSlideMap core hcore extra) := by
  intro x hx
  let y := coreSlideReverse (slideColumns core hcore extra) x
  have hspan := fs_cycle_mem_span_groupMap_cycles _
    (by
      apply Function.LeftInverse.injective (g := slideGroupInverse core hcore extra)
      intro g
      induction g using QuotientGroup.induction_on with
      | H w => rfl)
    (fun j => coverFoxGradient _
      _) y ((normalizationSlide_boundary core hcore extra x).symm.trans hx)
  have he : coreSlideForward _ y = x :=
    coreSlideForward_reverse _ _
  rw [← he]
  generalize y = z at hspan ⊢
  induction hspan using Submodule.span_induction with
  | mem z hz =>
      aesop
  | zero => simp
  | add z w _ _ hz hw => aesop
  | smul a z _ hz => aesop

end FiniteChains.RelativeNormalForm
namespace FiniteChains
open scoped Classical
section
/-! Actual simultaneous rule-1 generation. Distinct pairs have disjoint
Fox coordinates. The first coordinate of the pair at z is multiplied by
1−a_z b_z a_z⁻¹, whose right regularity follows from the b_z exponent map.
All cell and coefficient chains are finitely supported. Unverified source.
-/

theorem fox_subst_weighted_coordinate {I K : Type} [DecidableEq I] [DecidableEq K]
    (φ : FreeGroup I →* FreeGroup K)
    (a : I) (b : K) (d : FreeGroupRing K)
    (h : ∀ i, fox b (φ (FreeGroup.of i)) = if a = i then d else 0)
    (w : FreeGroup I) :
    fox b (φ w) = MonoidAlgebra.mapDomainRingHom ℤ φ (fox a w) * d := by
  induction w using FreeGroup.induction_on with
  | one => simp
  | of i => simp_all
  | inv_of i ih =>
      rw [map_inv, fox_inv, fox_inv, map_neg, map_mul, ih, groupRingMap_grp, map_inv]
      noncomm_ring
  | mul v w hv hw =>
      rw [map_mul, fox_mul, fox_mul, map_add, map_mul, groupRingMap_grp, hv, hw]
      noncomm_ring

namespace RelativeNormalForm
open BlockFamily

variable {A Z J : Type}

def pairOldCoordinate : PairGen A Z → A ⊕ Z :=
  Sum.elim Sum.inl (fun p => Sum.inr p.1)

def pairFoxWeight (i : PairGen A Z) : FreeGroupRing (PairGen A Z) :=
  fox i (pairSubstitution (FreeGroup.of (pairOldCoordinate i)))

theorem pairSubstitution_fox (i : PairGen A Z) (w : FreeGroup (A ⊕ Z)) :
    fox i (pairSubstitution w) =
      MonoidAlgebra.mapDomainRingHom ℤ pairSubstitution (fox (pairOldCoordinate i) w) *
        pairFoxWeight i :=
  fox_subst_weighted_coordinate _
    _ i _ fun j => by
      by_cases h : pairOldCoordinate i = j
      · aesop
      · rw [if_neg h]
        cases i with
        | inl a =>
            cases j with
            | inl b =>
                have hab : a ≠ b := by simp_all [pairOldCoordinate]
                simp_all
            | inr z =>
                simp [commutatorElement_def, fox_mul, fox_inv]
        | inr p =>
            cases j with
            | inl a => simp
            | inr z =>
                have hpz : p.1 ≠ z := by simp_all [pairOldCoordinate]
                obtain ⟨p, b⟩ := p
                simp [commutatorElement_def, fox_mul, fox_inv, hpz] w

@[simp] theorem pairFoxWeight_core (a : A) : pairFoxWeight (Sum.inl (β := Z × Bool) a) = 1 := by
  simp [pairFoxWeight, pairOldCoordinate]

def pairConjugate (z : Z) : FreeGroup (PairGen A Z) :=
  FreeGroup.of (Sum.inr (z, false)) * FreeGroup.of (Sum.inr (z, true)) *
    (FreeGroup.of (Sum.inr (z, false)))⁻¹

theorem pairFoxWeight_left (z : Z) :
    pairFoxWeight (Sum.inr (α := A) (z, false)) = 1 - grp (pairConjugate z) := by
  simp [pairFoxWeight, pairOldCoordinate, commutatorElement_def, fox_mul,
    fox_inv, pairConjugate, grp_mul]
  noncomm_ring

variable (ρ : J → FreeGroup (A ⊕ Z))

def pairCoefficients := MonoidAlgebra.mapDomainRingHom ℤ (pairSubGroupHom ρ)

theorem pairCoefficients_proj (x : FreeGroupRing (A ⊕ Z)) :
    pairCoefficients ρ (proj (relSub ρ) x) =
      proj (relSub (pairRel ρ)) (MonoidAlgebra.mapDomainRingHom ℤ pairSubstitution x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => rfl
  | add x y hx hy => simp  [map_add, hx, hy]
  | single w a =>
      apply MonoidAlgebra.coeff_injective
      change Finsupp.mapDomain _
        _ =
        _
      aesop

def pairOldBoundary := fsRingMapBoundary (pairCoefficients ρ)
  (fun j => coverFoxGradient (relSub ρ) (ρ j))

theorem pair_boundary_coordinate
    (x : J →₀ MonoidAlgebra ℤ (PresGroup (pairRel ρ))) (i : PairGen A Z) :
    coverSecondBoundary (relSub (pairRel ρ)) (pairRel ρ) x i =
      pairOldBoundary ρ x (pairOldCoordinate i) *
        proj (relSub (pairRel ρ)) (pairFoxWeight i) := by
  rw [fsCoverSecondBoundary_apply]
  have hcol j : foxMatrixPres _ i j =
      pairCoefficients ρ (foxMatrixPres ρ (pairOldCoordinate i) j) *
        proj _ (pairFoxWeight i) := by
    change proj _ (fox i (pairSubstitution _)) = _
    rw [pairSubstitution_fox, map_mul, ← pairCoefficients_proj]
    rfl
  simp_rw [hcol, ← mul_assoc]
  rw [Finsupp.sum, ← Finset.sum_mul]
  simp  [pairOldBoundary, fsRingMapBoundary, Finsupp.linearCombination_apply]
  rfl

def pairExponent (z : Z) : PresGroup (pairRel ρ) →* Multiplicative ℤ :=
  QuotientGroup.lift _ (expSum (Sum.inr (α := A) (z, true))) (by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨j, rfl⟩
    exact pairSubstitution_exp_pair _ (z, true))

def pairStructuralMap : PresMorFS ρ (pairRel ρ) where
  hom := pairSubGroupHom ρ
  cells := fun x => x.mapRange (pairCoefficients ρ) (map_zero _)
  cells_add := by
    aesop
  cells_smul := by
    aesop
  cells_cycle := by
    intro x hx
    ext i : 1
    rw [pair_boundary_coordinate]
    change fsRingMapBoundary (pairCoefficients ρ) _ (x.mapRange _ _) _ * _ = 0
    rw [fsRingMapBoundary_mapRange]
    erw [hx]
    simp
  cells_aug := by
    intro x hx j
    exact (augQ_mapDomain _ _).trans (hx j)

/-- Equation (3.3) for simultaneous rule 1 with every input discharged. -/
theorem pairStructuralMap_generates : FSGenerates (pairStructuralMap ρ) := fun x hx => fs_cycle_mem_span_groupMap_cycles _
    (by
      intro g h he
      apply Monoid.PushoutI.base_injective (φ := familyPairBase ρ)
        (fun z => pairReceiverBase_injective _)
      have hc := congrArg (pairComparison ρ) he
      change ((pairComparison ρ).comp _) g =
        ((pairComparison ρ).comp _) h at hc
      grind [(by
        apply MonoidHom.ext
        intro g
        induction g using QuotientGroup.induction_on with
        | H w =>
            exact congrArg (fun f  => f w)
              (pairReceiverLift_comp ρ) : (pairComparison ρ).comp (pairSubGroupHom ρ) =
        Monoid.PushoutI.base (familyPairBase ρ))])
    _ x (by
      ext i : 1
      cases i with
      | inl a =>
          simpa  [pair_boundary_coordinate, pairOldCoordinate] using (congrArg (fun c => c (Sum.inl a)) hx)
      | inr z =>
          apply mul_one_sub_single_eq_zero (by
            apply not_isOfFinOrder_of_map (pairExponent ρ z)
            rw [(by
              change expSum _ (pairConjugate z) = _
              simp [pairConjugate, expSum] : pairExponent ρ z _ =
                Multiplicative.ofAdd 1)]
            exact not_isOfFinOrder_ofAdd_one : ¬ IsOfFinOrder (QuotientGroup.mk (pairConjugate (A := A) z) : PresGroup (pairRel ρ)))
          simpa  [pair_boundary_coordinate, pairOldCoordinate, pairFoxWeight_left,
            proj_grp, qgrp] using (congrArg (fun c => c (Sum.inr (z, false))) hx) : pairOldBoundary ρ x = 0)

end RelativeNormalForm
end
end FiniteChains
namespace FiniteChains.RelativeNormalForm
open scoped Classical
/-! All three actual structural rules over a fixed core, in finite-support
coordinates. No rule-1 injection, slide filling, commutator factorization,
or block-generation assumption remains. Unverified source.
-/

variable {A C Z S : Type} (core : C → FreeGroup A)
  (hcore : Function.Surjective (expMatrix core))
  (extra : S → FreeGroup (A ⊕ Z))

def rawPresentation : C ⊕ S → FreeGroup (A ⊕ Z) :=
  Sum.elim (fun c => FreeGroup.map Sum.inl (core c)) extra

theorem pairRel_rawPresentation : pairRel (rawPresentation core extra) =
    beforeCorrection core extra := by
  funext j
  cases j <;> simp [pairRel, rawPresentation, beforeCorrection]

def relativeRuleOneMap : PresMorFS (rawPresentation core extra) (beforeCorrection core extra) :=
  (pairStructuralMap (rawPresentation core extra)).castTarget (pairRel_rawPresentation core extra)

def pairGroupHomTo {B W J : Type} (ρ : J → FreeGroup (B ⊕ W))
    (τ : J → FreeGroup (PairGen B W)) (h : pairRel ρ = τ) : PresGroup ρ →* PresGroup τ :=
  QuotientGroup.lift _ ((QuotientGroup.mk' _).comp pairSubstitution) (by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨j, rfl⟩
    apply (QuotientGroup.eq_one_iff _).mpr
    exact Subgroup.subset_normalClosure ⟨j, (congrFun h j).symm⟩)

theorem pairCast_hom {B W J : Type} (ρ : J → FreeGroup (B ⊕ W))
    (τ : J → FreeGroup (PairGen B W)) (h : pairRel ρ = τ) :
    ((pairStructuralMap ρ).castTarget h).hom = pairGroupHomTo ρ τ h := by
  cases h
  rfl

theorem pairCast_cells {B W J : Type} (ρ : J → FreeGroup (B ⊕ W))
    (τ : J → FreeGroup (PairGen B W)) (h : pairRel ρ = τ)
    (x : J →₀ MonoidAlgebra ℤ (PresGroup ρ)) :
    ((pairStructuralMap ρ).castTarget h).cells x =
      x.mapRange (MonoidAlgebra.mapDomainRingHom ℤ ((pairStructuralMap ρ).castTarget h).hom)
        (map_zero _) := by
  cases h
  rfl

@[simp] theorem relativeRuleOneMap_hom_mk (w : FreeGroup (A ⊕ Z)) :
    (relativeRuleOneMap core extra).hom (QuotientGroup.mk w) =
      QuotientGroup.mk (pairSubstitution w) := by
  rw [relativeRuleOneMap, pairCast_hom]
  rfl

theorem relativeRuleOneMap_cells
    (x : (C ⊕ S) →₀ MonoidAlgebra ℤ (PresGroup (rawPresentation core extra))) :
    (relativeRuleOneMap core extra).cells x =
      x.mapRange (MonoidAlgebra.mapDomainRingHom ℤ (relativeRuleOneMap core extra).hom)
        (map_zero _) := pairCast_cells _ _ _ x

theorem relativeRuleOneMap_generates : FSGenerates (relativeRuleOneMap core extra) :=
  (pairStructuralMap_generates _).castTarget
    _

/-- Rules 1 and 2 supply the normalized source used by the terminal theorem. -/
def relativeNormalizationMap : PresMorFS (rawPresentation core extra)
    (normalizedPresentation core hcore extra) :=
  (normalizationSlideMap core hcore extra).comp (relativeRuleOneMap core extra)

theorem normalizedPresentation_cockcroft (hP : FSIsCockcroft (rawPresentation core extra)) :
    FSIsCockcroft (normalizedPresentation core hcore extra) :=
  fsIsCockcroft_of_generates _
    ((normalizationSlideMap_generates core hcore extra).comp
        (relativeRuleOneMap_generates core extra)) hP

end FiniteChains.RelativeNormalForm
namespace FiniteChains.FreePadding
open BlockFamily
open scoped Classical
section
/-! Padding a presentation by any set of free generators preserves the
generation equation, including for infinite cell sets. This lets all
positive stages share one ambient alphabet and supplies a fresh terminal
cap when the original extra alphabet was empty. Unverified source.
-/

variable {A B J : Type} (ρ : J → FreeGroup A) (f : A → B) (hf : Function.Injective f)

def rel : J → FreeGroup B := fun j => FreeGroup.map f (ρ j)

def groupHom : PresGroup ρ →* PresGroup (rel ρ f) :=
  QuotientGroup.map _ _ (FreeGroup.map f) (by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨j, rfl⟩
    exact Subgroup.subset_normalClosure ⟨j, rfl⟩)

def wordRetraction : FreeGroup B →* FreeGroup A :=
  FreeGroup.lift (fun b => if h : ∃ a, f a = b then FreeGroup.of h.choose else 1)

include hf in
theorem wordRetraction_map (w : FreeGroup A) :
    wordRetraction f (FreeGroup.map f w) = w := congrArg (fun h  => h w) (by
    ext a
    simp  [wordRetraction]
    grind : (wordRetraction f).comp _ = MonoidHom.id _)

def groupRetraction : PresGroup (rel ρ f) →* PresGroup ρ :=
  QuotientGroup.lift _ ((QuotientGroup.mk' _).comp (wordRetraction f)) (by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨j, rfl⟩
    change QuotientGroup.mk (wordRetraction f (FreeGroup.map f _)) = 1
    rw [wordRetraction_map f hf]
    exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨j, rfl⟩))

def coefficients := MonoidAlgebra.mapDomainRingHom ℤ (groupHom ρ f)

theorem coefficients_proj (x : FreeGroupRing A) :
    coefficients ρ f (proj (relSub ρ) x) =
      proj (relSub (rel ρ f)) (freeRingMap f x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => rfl
  | add x y hx hy => simp  [hx, hy]
  | single w a =>
      apply MonoidAlgebra.coeff_injective
      change Finsupp.mapDomain _
        _ =
        Finsupp.mapDomain _
          (Finsupp.mapDomain _ _)
      aesop

variable [DecidableEq A] [DecidableEq B]

include hf in
theorem matrix_retained (a : A) (j : J) :
    foxMatrixPres (rel ρ f) (f a) j = coefficients ρ f (foxMatrixPres ρ a j) := by
  change proj _ (fox _ (FreeGroup.map f _)) = _
  rw [fox_map f hf, ← coefficients_proj]
  rfl

omit [DecidableEq A] in
theorem matrix_fresh (b : B) (hb : b ∉ Set.range f) (j : J) :
    foxMatrixPres (rel ρ f) b j = 0 := by
  change proj _ (fox b (FreeGroup.map f _)) = 0
  rw [fox_map_of_not_mem_range f (fun a h => hb ⟨a, h.symm⟩), map_zero]

def oldBoundary := fsRingMapBoundary (coefficients ρ f)
  (fun j => coverFoxGradient (relSub ρ) (ρ j))

include hf in
theorem boundary_retained
    (x : J →₀ MonoidAlgebra ℤ (PresGroup (rel ρ f))) (a : A) :
    coverSecondBoundary (relSub (rel ρ f)) (rel ρ f) x (f a) = oldBoundary ρ f x a := by
  rw [fsCoverSecondBoundary_apply]
  simp only [oldBoundary, fsRingMapBoundary, Finsupp.linearCombination_apply,
    Finsupp.sum_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.mapRange_apply]
  apply Finsupp.sum_congr
  intro j hj
  rw [matrix_retained ρ f hf]
  rfl

def structuralMap : PresMorFS ρ (rel ρ f) where
  hom := groupHom ρ f
  cells := fun x => x.mapRange (coefficients ρ f) (map_zero _)
  cells_add := by
    aesop
  cells_smul := by
    aesop
  cells_cycle := by
    intro x hx
    ext b : 1
    by_cases hb : b ∈ Set.range f
    · obtain ⟨a, rfl⟩ := hb
      rw [boundary_retained ρ f hf]
      change fsRingMapBoundary (coefficients ρ f) _ (x.mapRange _ _) a = 0
      rw [fsRingMapBoundary_mapRange]
      erw [hx]
      rfl
    · rw [fsCoverSecondBoundary_apply]
      apply Finset.sum_eq_zero
      grind [matrix_fresh]
  cells_aug := by
    intro x hx j
    exact (augQ_mapDomain _ _).trans (hx j)

theorem structuralMap_generates : FSGenerates (structuralMap ρ f hf) := fun x hx => fs_cycle_mem_span_groupMap_cycles _ (by
  apply Function.LeftInverse.injective (g := groupRetraction ρ f hf)
  intro g
  induction g using QuotientGroup.induction_on with
  | H w =>
      change QuotientGroup.mk _ = QuotientGroup.mk w
      grind [wordRetraction_map])
    _ x (by
    ext a : 1
    rw [← boundary_retained ρ f hf, hx]
    rfl : oldBoundary ρ f x = 0)

end
end FiniteChains.FreePadding
namespace FiniteChains.InitialFS
open RelativeNormalForm
open scoped Classical
/-! A concrete initial ambient presentation for every acyclic core.
The added alphabet contains a free padding generator, including when the
core alphabet is empty. All core generators and relators retain their
literal `Sum.inl` labels. No ordering or finiteness of the core is assumed
by the final construction. -/

variable {A M : Type}

def chosenOrder (A : Type) : LinearOrder A :=
  IsWellOrder.linearOrder (@WellOrderingRel A)

abbrev ExtraGen (A : Type) := (A × Bool) ⊕ PUnit

def ExtraCell (A : Type) : Type :=
  letI : LinearOrder A := chosenOrder A
  A ⊕ CrossY A

/-- A canonical genuinely new generator, independent of whether `A` is empty. -/
def fresh (A : Type) : ExtraGen A := Sum.inr PUnit.unit

instance (A : Type) : Nonempty (ExtraGen A) := ⟨fresh A⟩

def generatorEmbedding : GenY A → A ⊕ ExtraGen A
  | Sum.inl a => Sum.inl a
  | Sum.inr b => Sum.inr (Sum.inl b)

def baseRel (core : M → FreeGroup A) : M ⊕ ExtraCell A → FreeGroup (GenY A) :=
  letI : LinearOrder A := chosenOrder A
  relY core

@[simp] theorem baseRel_core (core : M → FreeGroup A) (m : M) :
    baseRel core (Sum.inl m) = FreeGroup.map Sum.inl (core m) := rfl

def extra (core : M → FreeGroup A) : ExtraCell A → FreeGroup (A ⊕ ExtraGen A) :=
  fun c => FreeGroup.map generatorEmbedding (baseRel core (Sum.inr c))

theorem rawPresentation_eq_padding (core : M → FreeGroup A) :
    rawPresentation core (extra core) = FreePadding.rel (baseRel core) generatorEmbedding := by
  funext c
  cases c with
  | inl m => exact (by
    have h : (FreeGroup.map generatorEmbedding).comp (FreeGroup.map Sum.inl) =
        FreeGroup.map (Sum.inl (β := ExtraGen A)) := by
      aesop
    exact congrArg (fun f  => f (core m)) h : FreeGroup.map generatorEmbedding (FreeGroup.map Sum.inl (core m)) =
      FreeGroup.map (Sum.inl (β := ExtraGen A)) (core m)).symm
  | inr c => rfl

/-- The explicit initial pair is Cockcroft for arbitrary supported core
chains. The extra free generator preserves Cockcroftness by the actual
free-padding structural map and its proved generation theorem. -/
theorem isCockcroft (core : M → FreeGroup A)
    (hcore : Function.Bijective (expMatrix core)) :
    FSIsCockcroft (rawPresentation core (extra core)) := by
  rw [rawPresentation_eq_padding]
  exact fsIsCockcroft_of_generates
    _
    (FreePadding.structuralMap_generates _ generatorEmbedding (by
      intro x y h
      grind [generatorEmbedding]))
    (by
      letI  := chosenOrder A
      letI  := Classical.decEq A
      exact fsIsCockcroft_relY_of_expMatrix_bijective core hcore)

/-- The original core maps trivially into the actual padded initial group. -/
theorem core_trivial (core : M → FreeGroup A)
    (hcore : Function.Surjective (expMatrix core)) (a : A) :
    (QuotientGroup.mk (FreeGroup.of (Sum.inl a)) :
      PresGroup (rawPresentation core (extra core))) = 1 := by
  rw [rawPresentation_eq_padding]
  have h := congrArg (FreePadding.groupHom _ generatorEmbedding)
    (by
      letI  := chosenOrder A
      exact xEl_eq_one  (expSurjective_of_expMatrix_surjective core hcore) a)
  change QuotientGroup.mk
    _ = 1 at h
  aesop

end FiniteChains.InitialFS
namespace FiniteChains.PresInclusionFS
open BlockFamily
open scoped Classical
section
/-! Literal labelled presentation inclusions as actual supported structural
maps. The boundary proof includes both generator and cell index changes.
Awaiting final Lean verification.
-/

variable {A B J K : Type} (ρ : J → FreeGroup A) (τ : K → FreeGroup B)
  (g : A → B) (f : J → K) (hg : Function.Injective g) (hf : Function.Injective f)
  (hrel : ∀ j, τ (f j) = FreeGroup.map g (ρ j))

def groupHom : PresGroup ρ →* PresGroup τ :=
  QuotientGroup.map _ _ (FreeGroup.map g) (by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨j, rfl⟩
    apply Subgroup.mem_comap.mpr
    rw [← hrel j]
    exact Subgroup.subset_normalClosure ⟨f j, rfl⟩)

def coefficients := MonoidAlgebra.mapDomainRingHom ℤ (groupHom ρ τ g f hrel)

theorem coefficients_proj (x : FreeGroupRing A) :
    coefficients ρ τ g f hrel (proj (relSub ρ) x) =
      proj (relSub τ) (freeRingMap g x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => rfl
  | add x y hx hy => simp  [hx, hy]
  | single w a =>
      apply MonoidAlgebra.coeff_injective
      change Finsupp.mapDomain _
        _ =
        Finsupp.mapDomain _
          (Finsupp.mapDomain _ _)
      aesop

variable [DecidableEq A] [DecidableEq B]

def cells (x : J →₀ MonoidAlgebra ℤ (PresGroup ρ)) :
    K →₀ MonoidAlgebra ℤ (PresGroup τ) :=
  Finsupp.mapDomain f (x.mapRange (coefficients ρ τ g f hrel) (map_zero _))

omit [DecidableEq A] [DecidableEq B] in
@[simp] theorem cells_single (j : J) (a : MonoidAlgebra ℤ (PresGroup ρ)) :
    cells ρ τ g f hrel (Finsupp.single j a) =
      Finsupp.single (f j) (coefficients ρ τ g f hrel a) := by
  simp [cells]

include hg in
theorem boundary (x : J →₀ MonoidAlgebra ℤ (PresGroup ρ)) :
    coverSecondBoundary (relSub τ) τ (cells ρ τ g f hrel x) =
      Finsupp.mapDomain g ((coverSecondBoundary (relSub ρ) ρ x).mapRange
        (coefficients ρ τ g f hrel) (map_zero _)) := by
  induction x using Finsupp.induction_linear with
  | zero => simp [cells]
  | add x y hx hy =>
      simp  [cells, Finsupp.mapRange_add', Finsupp.mapDomain_add] at *
      simp_all
  | single j a =>
      rw [cells_single, coverSecondBoundary_single, coverSecondBoundary_single,
        (by
          ext b : 1
          rw [hrel j]
          by_cases hb : b ∈ Set.range g
          · obtain ⟨a, rfl⟩ := hb
            rw [Finsupp.mapDomain_apply_of_injective hg]
            change proj _ (fox _ _) =
              coefficients ρ τ g f hrel (proj _ (fox a _))
            rw [fox_map g hg, coefficients_proj]
          · rw [Finsupp.mapDomain_notin_range _ b hb]
            change proj _ (fox b _) = 0
            rw [fox_map_of_not_mem_range g (fun a h => hb ⟨a, h.symm⟩), map_zero] : coverFoxGradient (relSub τ) (τ (f j)) =
      Finsupp.mapDomain g ((coverFoxGradient (relSub ρ) (ρ j)).mapRange
        (coefficients ρ τ g f hrel) (map_zero _))), (by
        aesop : (a • coverFoxGradient _ _).mapRange
          _ _ =
        coefficients ρ τ g f hrel a •
          (coverFoxGradient _ _).mapRange
            (coefficients ρ τ g f hrel) (map_zero _)), Finsupp.mapDomain_smul]

def mor : PresMorFS ρ τ where
  hom := groupHom ρ τ g f hrel
  cells := cells ρ τ g f hrel
  cells_add := by intro x y; simp [cells, Finsupp.mapRange_add', Finsupp.mapDomain_add]
  cells_smul := by
    intro a x
    change Finsupp.mapDomain f _ = _
    rw [(by
      aesop : (a • x).mapRange _ _ =
        coefficients ρ τ g f hrel a • x.mapRange (coefficients ρ τ g f hrel) (map_zero _)), Finsupp.mapDomain_smul]
    rfl
  cells_cycle := by
    intro x hx
    change coverSecondBoundary _ _ _ = 0
    rw [boundary ρ τ g f hg hrel, hx]
    simp
  cells_aug := by
    intro x hx k
    by_cases hk : k ∈ Set.range f
    · obtain ⟨j, rfl⟩ := hk
      change augPres τ (Finsupp.mapDomain f _ _) = 0
      rw [Finsupp.mapDomain_apply_of_injective hf]
      exact (augQ_mapDomain _ _).trans (hx j)
    · change augPres τ (Finsupp.mapDomain f _ k) = 0
      rw [Finsupp.mapDomain_notin_range _ k hk, map_zero]

end
end FiniteChains.PresInclusionFS
namespace FiniteChains.PresInclusionFS
open scoped Classical
section
/-! Composition and relabelling for literal supported presentation maps.
These identities are on the actual group-ring coefficients, not only on
homology classes. Awaiting the final Lean verification phase. -/

section Square
variable {A B D E J K L M : Type}
  [DecidableEq A] [DecidableEq B] [DecidableEq D] [DecidableEq E]
  (ρ : J → FreeGroup A) (τ : K → FreeGroup B)
  (σ : L → FreeGroup D) (υ : M → FreeGroup E)
  (g : A → B) (f : J → K) (hg : Function.Injective g) (hf : Function.Injective f)
  (hρτ : ∀ j, τ (f j) = FreeGroup.map g (ρ j))
  (a : A → D) (c : J → L) (ha : Function.Injective a) (hc : Function.Injective c)
  (hρσ : ∀ j, σ (c j) = FreeGroup.map a (ρ j))
  (b : B → E) (d : K → M) (hb : Function.Injective b) (hd : Function.Injective d)
  (hτυ : ∀ k, υ (d k) = FreeGroup.map b (τ k))
  (k : D → E) (l : L → M) (hk : Function.Injective k) (hl : Function.Injective l)
  (hσυ : ∀ z, υ (l z) = FreeGroup.map k (σ z))
  (hgen : ∀ x, k (a x) = b (g x)) (hcell : ∀ j, l (c j) = d (f j))

include hgen hcell in
theorem square_cells (x : J →₀ MonoidAlgebra ℤ (PresGroup ρ)) :
    (mor σ υ k l hk hl hσυ).cells ((mor ρ σ a c ha hc hρσ).cells x) =
    (mor τ υ b d hb hd hτυ).cells ((mor ρ τ g f hg hf hρτ).cells x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
      rw [PresMorFS.cells_add, PresMorFS.cells_add, PresMorFS.cells_add,
        PresMorFS.cells_add, hx, hy]
  | single j r =>
      change cells σ υ k l hσυ (cells ρ σ a c hρσ (Finsupp.single j r)) =
        cells τ υ b d hτυ (cells ρ τ g f hρτ (Finsupp.single j r))
      rw [cells_single, cells_single, cells_single, cells_single, hcell j]
      congr 1
      change MonoidAlgebra.mapDomainRingHom ℤ _
        (MonoidAlgebra.mapDomainRingHom ℤ _ r) =
        MonoidAlgebra.mapDomainRingHom ℤ _
          (MonoidAlgebra.mapDomainRingHom ℤ _ r)
      rw [mapDomainRingHom_comp_apply, mapDomainRingHom_comp_apply,
        (by
          apply MonoidHom.ext
          intro z
          induction z using QuotientGroup.induction_on with
          | H w =>
              exact congrArg (fun h  =>
                QuotientGroup.mk (h w)) (by
                aesop : (FreeGroup.map k).comp (FreeGroup.map a) =
                  (FreeGroup.map b).comp (FreeGroup.map g)) : (groupHom σ υ k l hσυ).comp (groupHom ρ σ a c hρσ) =
    (groupHom τ υ b d hτυ).comp (groupHom ρ τ g f hρτ))]
end Square

section Relabel
variable {A B J K : Type} [DecidableEq A] [DecidableEq B]
  (ρ : J → FreeGroup A) (τ : K → FreeGroup B)
  (g : A ≃ B) (f : J ≃ K)
  (hrel : ∀ j, τ (f j) = FreeGroup.map g (ρ j))

include hrel in
omit [DecidableEq A] [DecidableEq B] in
theorem inverse_rel (k : K) :
    ρ (f.symm k) = FreeGroup.map g.symm (τ k) := by
  rw [(by
    grind : τ k = FreeGroup.map g (ρ (f.symm k)))]
  exact (congrArg (fun h  => h (ρ (f.symm k))) (by
    aesop : (FreeGroup.map g.symm).comp (FreeGroup.map g) = MonoidHom.id _)).symm

theorem relabel_cells_inverse (x : K →₀ MonoidAlgebra ℤ (PresGroup τ)) :
    (mor ρ τ g f g.injective f.injective hrel).cells
      ((mor τ ρ g.symm f.symm g.symm.injective f.symm.injective
        (inverse_rel ρ τ g f hrel)).cells x) = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [PresMorFS.cells_add, PresMorFS.cells_add, hx, hy]
  | single j r =>
      change cells ρ τ g f hrel (cells τ ρ g.symm f.symm
        _ (Finsupp.single j r)) = _
      rw [cells_single, cells_single, Equiv.apply_symm_apply]
      congr 1
      change MonoidAlgebra.mapDomainRingHom ℤ _
        (MonoidAlgebra.mapDomainRingHom ℤ
          _ r) = r
      rw [mapDomainRingHom_comp_apply, (by
    apply MonoidHom.ext
    intro z
    induction z using QuotientGroup.induction_on with
    | H w =>
        exact congrArg (fun h  =>
          QuotientGroup.mk (h w)) (by
          aesop : (FreeGroup.map g).comp (FreeGroup.map g.symm) = MonoidHom.id _) : (groupHom ρ τ g f hrel).comp
      _ = MonoidHom.id _)]
      simp

theorem relabel_generates : FSGenerates (mor ρ τ g f g.injective f.injective hrel) := by
  intro x hx
  let inv := mor τ ρ g.symm f.symm g.symm.injective f.symm.injective
    (inverse_rel ρ τ g f hrel)
  apply Submodule.subset_span
  exact ⟨inv.cells x, inv.cells_cycle x hx, (relabel_cells_inverse ρ τ g f hrel x).symm⟩
end Relabel

section PaddingRelabel
variable {A B J K : Type} [DecidableEq A] [DecidableEq B]
  (ρ : J → FreeGroup A) (τ : K → FreeGroup B)
  (g : A → B) (hg : Function.Injective g) (f : J ≃ K)
  (hrel : ∀ j, τ (f j) = FreeGroup.map g (ρ j))

theorem paddingRelabel_generates : FSGenerates (mor ρ τ g f hg f.injective hrel) := by
  let σ := FreePadding.rel ρ g
  have hσ : ∀ j, τ (f j) = FreeGroup.map (Equiv.refl B) (σ j) := by
    aesop
  let pad := FreePadding.structuralMap ρ g hg
  let relabel := mor σ τ _ f (Equiv.refl B).injective f.injective hσ
  have hc : ∀ x, (mor ρ τ g f hg f.injective hrel).cells x = relabel.cells (pad.cells x) := by
    intro x
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => rw [PresMorFS.cells_add, PresMorFS.cells_add,
        PresMorFS.cells_add, hx, hy]
    | single j r =>
        change cells ρ τ g f hrel (Finsupp.single j r) =
          cells σ τ _ f hσ
            ((Finsupp.single j r).mapRange (FreePadding.coefficients ρ g) (map_zero _))
        rw [Finsupp.mapRange_single, cells_single, cells_single]
        congr 1
        have hh : groupHom ρ τ g f hrel =
            (groupHom σ τ (Equiv.refl B) f hσ).comp (FreePadding.groupHom ρ g) := by
          apply MonoidHom.ext
          intro z
          induction z using QuotientGroup.induction_on with
          | H w => change QuotientGroup.mk _ =
              QuotientGroup.mk _
                   simp
        change MonoidAlgebra.mapDomainRingHom ℤ _ r =
          MonoidAlgebra.mapDomainRingHom ℤ _
            (MonoidAlgebra.mapDomainRingHom ℤ _ r)
        simp_all
  have hgen := (relabel_generates σ τ _ f hσ).comp
    (FreePadding.structuralMap_generates ρ g hg)
  intro x hx
  aesop
end PaddingRelabel

end
end FiniteChains.PresInclusionFS
section
/-! Actual chain squares for restricted genus replacement. The filling
coefficients are the fixed marked-spine coefficients, transported by the
actual inclusion of stage groups. No commuting-square hypothesis is used.

-/

noncomputable section
open scoped Classical

namespace FiniteChains.BlockFamily

variable {A C S : Type} {Z M : S → Type}
  (ρ : C ⊕ S → FreeGroup A) (b : ∀ s, M s → FreeGroup (A ⊕ Z s))
  (hfill : FilledF ρ b)
  (c : ∀ s, M s →₀ MonoidAlgebra ℤ (PresGroup (substPresF ρ b)))

theorem fsCellsF_single_extra (s : S) (a : MonoidAlgebra ℤ (PresGroup ρ)) :
    fsCellsF ρ b hfill c (Finsupp.single (Sum.inr s) a) =
      coeffF ρ b hfill a • fsSurfaceChain c s := by
  rw [fsCellsF, Finsupp.mapRange_single,
    ← Finsupp.smul_single_one _ _,
    map_smul, fsCellsBase_single_inr]

end FiniteChains.BlockFamily

namespace FiniteChains.RelativeNormalForm
open Davis Davis.Genus BlockFamily

variable {A C Z S : Type} (core : C → FreeGroup A)
  (hcore : Function.Surjective (expMatrix core))
  (extra : S → FreeGroup (A ⊕ Z))
  {p t : S → Prop} (hpt : ∀ s, p s → t s)

def normalizedInclusion : PresMorFS (restrictedPresentation core hcore extra p)
    (restrictedPresentation core hcore extra t) :=
  PresInclusionFS.mor _ _ id (oldCellIncl hpt) Function.injective_id
    (oldCellIncl_injective hpt) (by
      aesop)

def blockInclusion : PresMorFS (restrictedBlockPresentation core hcore extra p)
    (restrictedBlockPresentation core hcore extra t) :=
  PresInclusionFS.mor _ _ (blockGenIncl core hcore extra hpt)
    (blockCellIncl core hcore extra hpt)
    (blockGenIncl_injective core hcore extra hpt)
    (blockCellIncl_injective core hcore extra hpt)
    (restrictedBlockPresentation_incl core hcore extra hpt)

theorem blockInclusion_marked_group_square (s : {s // p s}) :
    (blockInclusion core hcore extra hpt).hom.comp
      (finiteSpineFamilyMarkedHom (restrictedPresentation core hcore extra p)
        (restrictedGenus core hcore extra p) (restrictedLoops core hcore extra p) s) =
    finiteSpineFamilyMarkedHom (restrictedPresentation core hcore extra t)
      (restrictedGenus core hcore extra t) (restrictedLoops core hcore extra t)
      (labelIncl hpt s) := by
  apply MonoidHom.ext
  intro g
  induction g using QuotientGroup.induction_on with
  | H w =>
      exact congrArg QuotientGroup.mk (congrArg
        (fun f => f (blockSubst
          (Zt := fun s => _)
          (restrictedLoops core hcore extra p) s w))
        (blockGenIncl_genEmb core hcore extra hpt s))

/-- The coefficient choices of a block are carried to the identical choices
in every later stage; no new filling is selected. -/
theorem blockInclusion_filling (s : {s // p s}) :
    (finiteSpineFamilyFilling (restrictedPresentation core hcore extra p)
      (restrictedGenus core hcore extra p) (restrictedLoops core hcore extra p) s).mapRange
        (MonoidAlgebra.mapDomainRingHom ℤ (blockInclusion core hcore extra hpt).hom) (map_zero _) =
    finiteSpineFamilyFilling (restrictedPresentation core hcore extra t)
      (restrictedGenus core hcore extra t) (restrictedLoops core hcore extra t)
      (labelIncl hpt s) := by
  ext m : 1
  erw [mapDomainRingHom_comp_apply]
  erw [blockInclusion_marked_group_square]
  rfl

theorem blockInclusion_surface_chain (s : {s // p s})
    (x : NamedSpineRel (restrictedGenus core hcore extra p s) →₀
      MonoidAlgebra ℤ (PresGroup (restrictedBlockPresentation core hcore extra p))) :
    (blockInclusion core hcore extra hpt).cells
      (Finsupp.mapDomain (fun m => Sum.inr ⟨s, m⟩) x) =
    Finsupp.mapDomain (fun m => Sum.inr ⟨labelIncl hpt s, m⟩)
      (x.mapRange (MonoidAlgebra.mapDomainRingHom ℤ
        (blockInclusion core hcore extra hpt).hom) (map_zero _)) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
      rw [Finsupp.mapDomain_add, PresMorFS.cells_add, hx, hy,
        Finsupp.mapRange_add', Finsupp.mapDomain_add]
  | single m a =>
      change Finsupp.mapDomain _
        _ = _
      aesop

/-- Actual rule-3 replacement preserves every old zero inclusion. -/
theorem blockInclusion_preserves_zero
    (hzero : ∀ x, FSIsFoxCycle (restrictedPresentation core hcore extra p) x →
      (normalizedInclusion core hcore extra hpt).cells x = 0)
    {x} (hx : FSIsFoxCycle (restrictedBlockPresentation core hcore extra p) x) :
    (blockInclusion core hcore extra hpt).cells x = 0 :=
  fsCells_eq_zero_of_generates _
    _
    _ _
    (fun x => by
      have hcoeff a :
          MonoidAlgebra.mapDomainRingHom ℤ (blockInclusion core hcore extra hpt).hom
            (MonoidAlgebra.mapDomainRingHom ℤ (restrictedStructuralMap core hcore extra p).hom a) =
          MonoidAlgebra.mapDomainRingHom ℤ (restrictedStructuralMap core hcore extra t).hom
            (MonoidAlgebra.mapDomainRingHom ℤ (normalizedInclusion core hcore extra hpt).hom a) := by
        rw [mapDomainRingHom_comp_apply, mapDomainRingHom_comp_apply,
          (by
            aesop : (blockInclusion core hcore extra hpt).hom.comp
          (restrictedStructuralMap core hcore extra p).hom =
        (restrictedStructuralMap core hcore extra t).hom.comp
          (normalizedInclusion core hcore extra hpt).hom)]
      induction x using Finsupp.induction_linear with
      | zero => simp
      | add x y hx hy =>
          rw [PresMorFS.cells_add, PresMorFS.cells_add, PresMorFS.cells_add,
            PresMorFS.cells_add, hx, hy]
      | single k a =>
          have hi := PresInclusionFS.cells_single
            (restrictedPresentation core hcore extra p) (restrictedPresentation core hcore extra t)
            id (oldCellIncl hpt)
            (fun j => by aesop) k a
          change (normalizedInclusion core hcore extra hpt).cells _ = _ at hi
          rw [hi]
          cases k with
          | inl c =>
              dsimp  [oldCellIncl, id]
              rw [show (restrictedStructuralMap core hcore extra p).cells
                  _ = _ from
                finiteSpineFamilyStructuralMap_core_cell _ _ _
                  (restrictedPresentation_surface core hcore extra p) c a, show (blockInclusion core hcore extra hpt).cells (Finsupp.single (Sum.inl c) _) =
                  _ from
                PresInclusionFS.cells_single _ _ _ _ _ _ _, show (restrictedStructuralMap core hcore extra t).cells
                  _ = _ from
                finiteSpineFamilyStructuralMap_core_cell _ _ _
                  (restrictedPresentation_surface core hcore extra t) c _]
              exact congrArg _ (hcoeff a)
          | inr s =>
              dsimp  [oldCellIncl]
              change (blockInclusion core hcore extra hpt).cells (fsCellsF _ _ _ _ _) =
                fsCellsF _ _ _ _ _
              rw [fsCellsF_single_extra, fsCellsF_single_extra, PresMorFS.cells_smul]
              change _ • (blockInclusion core hcore extra hpt).cells
                (Finsupp.mapDomain _ _) = _
              rw [blockInclusion_surface_chain, blockInclusion_filling]
              exact congrArg (fun a => a • _) (hcoeff a)) hzero
    (restrictedStructuralMap_generates core hcore extra p) hx

end FiniteChains.RelativeNormalForm

end
end
namespace FiniteChains.RelativeNormalForm
open scoped Classical
/-! Actual rule-1 squares for shared ambient generator labels. All stage
inclusions are literal labelled presentation inclusions. Unverified source.
-/

variable {A C Z S : Type} (core : C → FreeGroup A)
  (extra : S → FreeGroup (A ⊕ Z))
  {p t : S → Prop} (hpt : ∀ s, p s → t s)

def restrictedExtra (p : S → Prop) (s : {s // p s}) := extra s.val

def rawInclusion : PresMorFS (rawPresentation core (restrictedExtra extra p))
    (rawPresentation core (restrictedExtra extra t)) :=
  PresInclusionFS.mor _ _ id (oldCellIncl hpt) Function.injective_id
    (oldCellIncl_injective hpt) (by intro j; cases j <;> simp [rawPresentation, oldCellIncl,
      restrictedExtra, labelIncl])

def pairInclusion : PresMorFS (beforeCorrection core (restrictedExtra extra p))
    (beforeCorrection core (restrictedExtra extra t)) :=
  PresInclusionFS.mor _ _ id (oldCellIncl hpt) Function.injective_id
    (oldCellIncl_injective hpt) (by aesop)

end FiniteChains.RelativeNormalForm
namespace FiniteChains.RelativeNormalForm
open BlockFamily
open scoped Classical
/-! Simultaneous core slides respect all restrictions of the shared ambient
relator labels. This completes actual zero-arrow preservation for rules
1, 2 and 3, with no commuting-square hypothesis. Unverified source.
-/

variable {A C Z S : Type} (core : C → FreeGroup A)
  (hcore : Function.Surjective (expMatrix core))
  (extra : S → FreeGroup (A ⊕ Z))
  {p t : S → Prop} (hpt : ∀ s, p s → t s)

theorem normalizedInclusion_core_chain
    (x : C →₀ MonoidAlgebra ℤ (PresGroup (restrictedPresentation core hcore extra p))) :
    (normalizedInclusion core hcore extra hpt).cells (fsOldOneIncl x) =
      fsOldOneIncl (x.mapRange (MonoidAlgebra.mapDomainRingHom ℤ
        (normalizedInclusion core hcore extra hpt).hom) (map_zero _)) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
      rw [map_add, PresMorFS.cells_add, hx, hy, Finsupp.mapRange_add', map_add]
  | single c a =>
      change Finsupp.mapDomain _
        _ = _
      aesop

theorem slide_correction_natural
    (x : (C ⊕ {s // p s}) →₀ MonoidAlgebra ℤ
      (PresGroup (restrictedPresentation core hcore extra p))) :
    (normalizedInclusion core hcore extra hpt).cells
      (coreSlideCorrection (slideColumns core hcore (restrictedExtra extra p)) x) =
    coreSlideCorrection (slideColumns core hcore (restrictedExtra extra t))
      ((normalizedInclusion core hcore extra hpt).cells x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
      rw [map_add, PresMorFS.cells_add, PresMorFS.cells_add, map_add, hx, hy]
  | single k a =>
      rw [(by
        change Finsupp.mapDomain _ _ = _
        aesop : (normalizedInclusion core hcore extra hpt).cells (Finsupp.single k a) =
          _)]
      cases k with
      | inl c => simp [oldCellIncl]
      | inr s =>
          rw [coreSlideCorrection_single_inr, PresMorFS.cells_smul]
          change _ = coreSlideCorrection _ (Finsupp.single (Sum.inr _) _)
          rw [coreSlideCorrection_single_inr]
          exact congrArg _
            ((normalizedInclusion_core_chain core hcore extra hpt
                _).trans
              (congrArg _
                (by
                  ext c : 1
                  erw [mapDomainRingHom_comp_apply]
                  erw [(by
                    apply MonoidHom.ext
                    intro g
                    induction g using QuotientGroup.induction_on with
                    | H w =>
                        change QuotientGroup.mk _ = QuotientGroup.mk w
                        simp : (normalizedInclusion core hcore extra hpt).hom.comp
                      (pairCoreToNormalized core hcore (restrictedExtra extra p)) =
                    pairCoreToNormalized core hcore (restrictedExtra extra t))]
                  rfl)))

theorem slide_forward_natural
    (x : (C ⊕ {s // p s}) →₀ MonoidAlgebra ℤ
      (PresGroup (restrictedPresentation core hcore extra p))) :
    (normalizedInclusion core hcore extra hpt).cells
      (coreSlideForward (slideColumns core hcore (restrictedExtra extra p)) x) =
    coreSlideForward (slideColumns core hcore (restrictedExtra extra t))
      ((normalizedInclusion core hcore extra hpt).cells x) := by
  change (normalizedInclusion core hcore extra hpt).cells (x - _) = _ - _
  rw [PresMorFS.cells_sub, slide_correction_natural]
  rfl

theorem slide_chain_square
    (x : (C ⊕ {s // p s}) →₀ MonoidAlgebra ℤ
      (PresGroup (beforeCorrection core (restrictedExtra extra p)))) :
    (normalizedInclusion core hcore extra hpt).cells
      ((normalizationSlideMap core hcore (restrictedExtra extra p)).cells x) =
    (normalizationSlideMap core hcore (restrictedExtra extra t)).cells
      ((pairInclusion core extra hpt).cells x) := (slide_forward_natural core hcore extra hpt
    _).trans
      (congrArg _
        (by
          induction x using Finsupp.induction_linear with
          | zero => simp
          | add x y hx hy =>
              rw [(Finsupp.mapRange_add'
                (f := slideCoefficients core hcore _) x y), PresMorFS.cells_add, PresMorFS.cells_add, (Finsupp.mapRange_add'
        
                _ _), hx, hy]
          | single j a =>
              rw [Finsupp.mapRange_single]
              change Finsupp.mapDomain _ _ =
                (Finsupp.mapDomain _ ((Finsupp.single j a).mapRange _ _)).mapRange _ _
              rw [Finsupp.mapRange_single, Finsupp.mapDomain_single,
                Finsupp.mapRange_single, Finsupp.mapDomain_single, Finsupp.mapRange_single]
              congr 1
              change _ =
                MonoidAlgebra.mapDomainRingHom ℤ (slideGroupHom core hcore _)
                  (MonoidAlgebra.mapDomainRingHom ℤ (pairInclusion core extra hpt).hom a)
              erw [mapDomainRingHom_comp_apply, mapDomainRingHom_comp_apply, (by
                apply MonoidHom.ext
                intro g
                induction g using QuotientGroup.induction_on with
                | H w =>
                    change (QuotientGroup.mk (FreeGroup.map id w) :
                      PresGroup (restrictedPresentation core hcore extra t)) =
                        QuotientGroup.mk (FreeGroup.map id w)
                    rfl : (normalizedInclusion core hcore extra hpt).hom.comp
              (slideGroupHom core hcore (restrictedExtra extra p)) =
            (slideGroupHom core hcore (restrictedExtra extra t)).comp
              (pairInclusion core extra hpt).hom)]
              rfl))

end FiniteChains.RelativeNormalForm
namespace FiniteChains.Davis.Genus
open BlockFamily
open scoped Classical
section
/-! The terminal fixed-core conclusions for arbitrary presentations and block
families.  No generator, relator, core or family is assumed finite.  The actual
genus blocks themselves are finite.  All chains have finite support.
Pending Lean verification. -/

variable {A K M S : Type} [DecidableEq A] [DecidableEq K] [DecidableEq S]
  (core : M → FreeGroup A) (q : S → ℕ) [∀ s, NeZero (q s)]
  (u : ∀ s, Fin (q s) × Bool → FreeGroup (A ⊕ K))

/-- Every stable cap is a distinct unit row in the exponent-sum matrix. -/
theorem terminalSpineCore_expMatrix_cap (c : (M ⊕ K) →₀ ℤ) (k : K) :
    expMatrix (terminalSpineCore (K := K) core) c (Sum.inr k) = c (Sum.inr k) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [map_add, Finsupp.add_apply, hc, hd]
  | single j n =>
      cases j with
      | inl m =>
          have hz : expEntry (terminalSpineCore (K := K) core)
              (Sum.inr k) (Sum.inl m) = 0 := by
            rw [← augPres_foxMatrixPres]
            change augPres (corePres core (fun k : K => FreeGroup.of (Sum.inr k)))
              (foxMatrixPres (corePres core (fun k : K => FreeGroup.of (Sum.inr k)))
                (Sum.inr k) (Sum.inl m)) = 0
            rw [CoreSignedCollapse.matrix_core, map_zero]
          simp only [expMatrix, Finsupp.linearCombination_single,
            Finsupp.smul_apply, smul_eq_mul, expVec_apply]
          change n * expEntry (terminalSpineCore (K := K) core) (Sum.inr k) (Sum.inl m) = _
          simp [hz]
      | inr l =>
          simp [expMatrix, terminalSpineCore, corePres, expVec_apply, expSum_of,
            Finsupp.single_apply, eq_comm, mul_ite]

/-- Actual addRels ordering, with no finiteness assumptions. -/
theorem terminalSpineQ_fsIsCockcroft (hcore : Function.Injective (expMatrix core)) :
    FSIsCockcroft (terminalSpineQ core q u) :=
  RelatorReindex.fsIsCockcroft_of _ _
    terminalCapReindex (terminalSpineQ_reindex core q u)
    (CoreSignedCollapse.fsIsCockcroft _ _
        _ _ (terminalSpine_collapse_word q u)
        (by
          intro c d h
          have hz : expMatrix (terminalSpineCore  core) (c - d) = 0 := by
            simp_all
          have hcap k : (c - d) (Sum.inr k) = 0 := by
            rw [← terminalSpineCore_expMatrix_cap core _ k, hz]
            rfl
          exact sub_eq_zero.mp (corePres_expMatrix_kernel_reflect core
            _ hcore _ hz hcap)) (fsIsCockcroft_sigmaWedgeRel _
            (fun s => cappedSpinePresentation_isCockcroft _)))

theorem actualTerminalSpineFS_isCockcroft
    (ρ : M ⊕ S → FreeGroup (A ⊕ K))
    (hretained : ∀ m, ρ (Sum.inl m) = FreeGroup.map Sum.inl (core m))
    (hcore : Function.Injective (expMatrix core)) :
    FSIsCockcroft (addRels (substPresF ρ (familyFiniteSpineWordBlock q u))
      (terminalSpineCaps (A := A) (K := K) q)) := by
  rw [← terminalSpineQ_eq_actual core q u ρ hretained]
  grind [terminalSpineQ_fsIsCockcroft]

variable (ρ : M ⊕ S → FreeGroup (A ⊕ K))
  (hrho : ∀ s, ρ (Sum.inr s) = commWord (u s) (finitePairs (q s)))

/-- The actual structural map with the equality instances of the terminal presentation. -/
def terminalStructuralMapFS :
    PresMorFS ρ (substPresF ρ (familyFiniteSpineWordBlock q u)) := by
  let dSrc : DecidableEq (A ⊕ K) := inferInstance
  let dTgt : DecidableEq ((A ⊕ K) ⊕ (Σ s, SpinePresentationGen (q s))) := inferInstance
  letI : DecidableEq (A ⊕ K) := Classical.decEq _
  letI : DecidableEq S := Classical.decEq _
  let dFamilyTgt : DecidableEq ((A ⊕ K) ⊕ (Σ s, SpinePresentationGen (q s))) :=
    @instDecidableEqSum _ _ (Classical.decEq _) inferInstance
  exact @PresMorFS.redecide _ _ _ _ (Classical.decEq _) dFamilyTgt _ _
    (finiteSpineFamilyStructuralMap ρ q u hrho) dSrc dTgt

/-- The actual terminal inclusion, with supported chain modules. -/
def actualTerminalSpineMorFS :
    PresMorFS (substPresF ρ (familyFiniteSpineWordBlock q u))
      (addRels (substPresF ρ (familyFiniteSpineWordBlock q u))
        (terminalSpineCaps (A := A) (K := K) q)) :=
  addRelsMorFS (substPresF ρ (familyFiniteSpineWordBlock q u))
    (terminalSpineCaps (A := A) (K := K) q)

include hrho in
theorem actualTerminalSpineFS_cells_zero (hP : FSIsCockcroft ρ)
    (hcoreTriv : ∀ a : A,
      (QuotientGroup.mk (FreeGroup.of (Sum.inl a)) : PresGroup ρ) = 1)
    (v : (M ⊕ (Σ s, NamedSpineRel (q s))) →₀
      MonoidAlgebra ℤ (PresGroup (substPresF ρ (familyFiniteSpineWordBlock q u))))
    (hv : FSIsFoxCycle (substPresF ρ (familyFiniteSpineWordBlock q u)) v) :
    (actualTerminalSpineMorFS q u ρ).cells v = 0 := by
  apply fsCells_eq_zero_of_generates_comp _
    _
    (by
      let dSrc : DecidableEq (A ⊕ K) := inferInstance
      let dTgt : DecidableEq ((A ⊕ K) ⊕ (Σ s, SpinePresentationGen (q s))) := inferInstance
      letI : DecidableEq (A ⊕ K) := Classical.decEq _
      letI : DecidableEq S := Classical.decEq _
      let dFamilyTgt : DecidableEq ((A ⊕ K) ⊕ (Σ s, SpinePresentationGen (q s))) :=
        @instDecidableEqSum _ _ _ inferInstance
      exact @FSGenerates.redecide _ _ _ _ _ dFamilyTgt _ _ _
        (finiteSpineFamilyStructuralMap_generates ρ q u hrho) dSrc dTgt) ?_ hv
  intro y hy
  exact fsCells_eq_zero_of_isCockcroft_of_hom_trivial
    _
    hP (by
      apply hom_eq_one_of_gens
      rintro (a | k)
      · grind
      · apply (QuotientGroup.eq_one_iff _).mpr
        exact Subgroup.subset_normalClosure ⟨Sum.inr k, rfl⟩ : ∀ g, ((actualTerminalSpineMorFS q u ρ).comp
      (terminalStructuralMapFS q u ρ hrho)).hom g = 1) y hy

include hrho in
/-- The arbitrary-core terminal step of Lemma 3.10.  The only core H2
assumption is injectivity of expMatrix on actual finitely supported chains.
Both the terminal Cockcroft and zero-pi2 conclusions are proved. -/
theorem actualTerminalSpineFS_conclusions
    (hretained : ∀ m, ρ (Sum.inl m) = FreeGroup.map Sum.inl (core m))
    (hcore : Function.Injective (expMatrix core)) (hP : FSIsCockcroft ρ)
    (hcoreTriv : ∀ a : A,
      (QuotientGroup.mk (FreeGroup.of (Sum.inl a)) : PresGroup ρ) = 1) :
    FSIsCockcroft (addRels (substPresF ρ (familyFiniteSpineWordBlock q u))
        (terminalSpineCaps (A := A) (K := K) q)) ∧
    (∀ v, FSIsFoxCycle (substPresF ρ (familyFiniteSpineWordBlock q u)) v →
      (actualTerminalSpineMorFS q u ρ).cells v = 0) :=
  by grind [actualTerminalSpineFS_isCockcroft, actualTerminalSpineFS_cells_zero]

end
end FiniteChains.Davis.Genus
namespace FiniteChains.RelativeNormalForm
open Davis Davis.Genus BlockFamily
open scoped Classical
/-! The actual fixed-core T/Q terminal step. Original extra words need not
already be products of commutators: normalization supplies them. No assumed
terminal Cockcroftness, generation, or pi1-killing conclusion remains.
Unverified proof source.
-/

variable {A C Z S : Type} (core : C → FreeGroup A)
  (hcore : Function.Surjective (expMatrix core))
  (extra : S → FreeGroup (A ⊕ Z))

/-- The original relative group maps to its actual normalized group by
the prescribed pair substitution. -/
def rawToNormalizedGroup : PresGroup (rawPresentation core extra) →*
    PresGroup (normalizedPresentation core hcore extra) :=
  QuotientGroup.lift _ ((QuotientGroup.mk' _).comp pairSubstitution) (by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨j, rfl⟩
    apply (QuotientGroup.eq_one_iff _).mpr
    rw [relSub_normalizedPresentation]
    cases j with
    | inl c =>
        change pairSubstitution (FreeGroup.map Sum.inl _) ∈ _
        rw [pairSubstitution_map_core]
        exact Subgroup.subset_normalClosure ⟨Sum.inl c, rfl⟩
    | inr s => exact Subgroup.subset_normalClosure ⟨Sum.inr s, rfl⟩)

theorem normalized_core_trivial
    (htriv : ∀ a : A,
      (QuotientGroup.mk (FreeGroup.of (Sum.inl a)) : PresGroup (rawPresentation core extra)) = 1)
    (a : A) :
    (QuotientGroup.mk (FreeGroup.of (Sum.inl a)) :
      PresGroup (normalizedPresentation core hcore extra)) = 1 := by
  have h := congrArg (rawToNormalizedGroup core hcore extra) (htriv a)
  change QuotientGroup.mk _ =
    _ at h
  simp_all

def terminalPresentation :=
  addRels (blockPresentation core hcore extra)
    (terminalSpineCaps (A := A) (K := Z × Bool) (normalizedGenus core hcore extra))

def relativeTerminalMap : PresMorFS (blockPresentation core hcore extra)
    (terminalPresentation core hcore extra) :=
  actualTerminalSpineMorFS (normalizedGenus core hcore extra)
    (normalizedLoops core hcore extra) (normalizedPresentation core hcore extra)

/-! One simultaneous replacement, returned in the same ambient-label
format as its input. The core labels are fixed. Earlier stages select
whole genus blocks and the new terminal stage adds the pair caps.
All algebraic chain assertions retain finite support. Unverified source. -/

def NextExtraGen := (Z × Bool) ⊕
  (Σ s, SpinePresentationGen (normalizedGenus core hcore extra s))

instance nextExtraGenDecidableEq : DecidableEq (NextExtraGen core hcore extra) :=
  Classical.decEq _

instance nextExtraGenFinite [Finite Z] [Finite S] : Finite (NextExtraGen core hcore extra) := by
  unfold NextExtraGen
  infer_instance

abbrev NextExtraCell :=
  (Σ s, NamedSpineRel (normalizedGenus core hcore extra s)) ⊕ (Z × Bool)

def flattenBlockGen :
    (PairGen A Z ⊕ (Σ s, SpinePresentationGen (normalizedGenus core hcore extra s))) ≃
      (A ⊕ NextExtraGen core hcore extra) := Equiv.sumAssoc _ _ _

def nextExtra : NextExtraCell core hcore extra → FreeGroup (A ⊕ NextExtraGen core hcore extra)
  | Sum.inl m => FreeGroup.map (flattenBlockGen core hcore extra)
      (blockPresentation core hcore extra (Sum.inr m))
  | Sum.inr k => FreeGroup.of (Sum.inr (Sum.inl k))

def nextPredicate (p : S → Prop) : NextExtraCell core hcore extra → Prop
  | Sum.inl m => p m.1
  | Sum.inr _ => False

theorem nextPredicate_mono {p t : S → Prop} (h : ∀ s, p s → t s) :
    ∀ s, nextPredicate core hcore extra p s → nextPredicate core hcore extra t s := by
  aesop

def stageNextGen (p : S → Prop) :
    (PairGen A Z ⊕ (Σ s : {s // p s}, SpinePresentationGen
      (restrictedGenus core hcore extra p s))) → A ⊕ NextExtraGen core hcore extra
  | Sum.inl (Sum.inl a) => Sum.inl a
  | Sum.inl (Sum.inr z) => Sum.inr (Sum.inl z)
  | Sum.inr s => Sum.inr (Sum.inr ⟨s.1.val, s.2⟩)

theorem stageNextGen_injective (p : S → Prop) :
    Function.Injective (stageNextGen core hcore extra p) := by
  rintro (a | ⟨s, x⟩) (b | ⟨t, y⟩) h
  all_goals grind [stageNextGen]

def stageNextCell (p : S → Prop) :
    (C ⊕ (Σ s : {s // p s}, NamedSpineRel (restrictedGenus core hcore extra p s))) ≃
      (C ⊕ {s // nextPredicate core hcore extra p s}) where
  toFun
    | Sum.inl c => Sum.inl c
    | Sum.inr ⟨s, m⟩ => Sum.inr ⟨Sum.inl ⟨s.val, m⟩, s.property⟩
  invFun
    | Sum.inl c => Sum.inl c
    | Sum.inr ⟨Sum.inl ⟨s, m⟩, hs⟩ => Sum.inr ⟨⟨s, hs⟩, m⟩
    | Sum.inr ⟨Sum.inr _, hs⟩ => hs.elim
  left_inv := by rintro (c | ⟨⟨s, hs⟩, m⟩) <;> rfl
  right_inv := by
    rintro (c | ⟨⟨s, m⟩ | k, hs⟩)
    · rfl
    · rfl
    trivial

def nextStage (p : S → Prop) :=
  rawPresentation core (restrictedExtra (nextExtra core hcore extra)
    (nextPredicate core hcore extra p))

theorem stageNext_rel (p : S → Prop)
    (j : C ⊕ (Σ s : {s // p s}, NamedSpineRel (restrictedGenus core hcore extra p s))) :
    nextStage core hcore extra p (stageNextCell core hcore extra p j) =
      FreeGroup.map (stageNextGen core hcore extra p)
        (restrictedBlockPresentation core hcore extra p j) := by
  cases j with
  | inl c =>
      exact (DFunLike.congr_fun (by
        aesop : ((FreeGroup.map _).comp
          _).comp _ = FreeGroup.map Sum.inl) _).symm
  | inr m =>
      have hm : (FreeGroup.map (stageNextGen core hcore extra p)).comp
          (FreeGroup.map (genEmb 
             m.1)) =
        (FreeGroup.map (flattenBlockGen core hcore extra)).comp
          (FreeGroup.map (genEmb 
             m.1.val)) := by
        aesop
      exact (DFunLike.congr_fun hm
        _).symm

def stageNextMap (p : S → Prop) :
    PresMorFS (restrictedBlockPresentation core hcore extra p) (nextStage core hcore extra p) :=
  PresInclusionFS.mor _ _ (stageNextGen core hcore extra p) (stageNextCell core hcore extra p)
    (stageNextGen_injective core hcore extra p) (stageNextCell core hcore extra p).injective
    (stageNext_rel core hcore extra p)

theorem stageNextMap_generates (p : S → Prop) : FSGenerates (stageNextMap core hcore extra p) :=
  PresInclusionFS.paddingRelabel_generates _ _ _
    _ _
    _

variable {p t : S → Prop} (hpt : ∀ s, p s → t s)

theorem nextStage_square
    (x : (C ⊕ (Σ s : {s // p s}, NamedSpineRel
      (restrictedGenus core hcore extra p s))) →₀
        MonoidAlgebra ℤ (PresGroup (restrictedBlockPresentation core hcore extra p))) :
    (rawInclusion core (nextExtra core hcore extra)
      (nextPredicate_mono core hcore extra hpt)).cells ((stageNextMap core hcore extra p).cells x) =
    (stageNextMap core hcore extra t).cells ((blockInclusion core hcore extra hpt).cells x) := by
  apply PresInclusionFS.square_cells
  all_goals aesop

end FiniteChains.RelativeNormalForm
namespace FiniteChains.RelativeNormalForm
open Davis Davis.Genus BlockFamily
open scoped Classical
/-! The appended terminal stage in the ambient indexing used for the
next iteration. No terminal vanishing or Cockcroft hypothesis is introduced.
Awaiting final Lean verification. -/

variable {A C Z S : Type} (core : C → FreeGroup A)
  (hcore : Function.Surjective (expMatrix core))
  (extra : S → FreeGroup (A ⊕ Z))

def fullNextCell :
    (C ⊕ (Σ s, NamedSpineRel (normalizedGenus core hcore extra s))) ≃
      (C ⊕ {s // nextPredicate core hcore extra (fun _ => True) s}) where
  toFun
    | Sum.inl c => Sum.inl c
    | Sum.inr m => Sum.inr ⟨Sum.inl m, trivial⟩
  invFun
    | Sum.inl c => Sum.inl c
    | Sum.inr ⟨Sum.inl m, _⟩ => Sum.inr m
    | Sum.inr ⟨Sum.inr _, h⟩ => h.elim
  left_inv := by rintro (c | m) <;> rfl
  right_inv := by rintro (c | ⟨m | k, h⟩); rfl; rfl; exact h.elim

theorem fullNext_rel (j : C ⊕ (Σ s, NamedSpineRel (normalizedGenus core hcore extra s))) :
    nextStage core hcore extra (fun _ => True) (fullNextCell core hcore extra j) =
      FreeGroup.map (flattenBlockGen core hcore extra) (blockPresentation core hcore extra j) := by
  cases j with
  | inr m => rfl
  | inl c =>
      exact (DFunLike.congr_fun (by
        aesop : ((FreeGroup.map _).comp
          _).comp _ = FreeGroup.map Sum.inl) _).symm

def fullNextMap : PresMorFS (blockPresentation core hcore extra)
    (nextStage core hcore extra (fun _ => True)) :=
  PresInclusionFS.mor _ _ (flattenBlockGen core hcore extra) (fullNextCell core hcore extra)
    (flattenBlockGen core hcore extra).injective (fullNextCell core hcore extra).injective
    (fullNext_rel core hcore extra)

def terminalNextCell :
    ((C ⊕ (Σ s, NamedSpineRel (normalizedGenus core hcore extra s))) ⊕ (Z × Bool)) ≃
      (C ⊕ NextExtraCell core hcore extra) := Equiv.sumAssoc _ _ _

theorem terminalNext_rel
    (j : (C ⊕ (Σ s, NamedSpineRel (normalizedGenus core hcore extra s))) ⊕ (Z × Bool)) :
    rawPresentation core (nextExtra core hcore extra) (terminalNextCell core hcore extra j) =
      FreeGroup.map (flattenBlockGen core hcore extra) (terminalPresentation core hcore extra j) := by
  rcases j with (c | m) | k
  · exact fullNext_rel core hcore extra (Sum.inl c)
  all_goals rfl

def terminalNextMap : PresMorFS (terminalPresentation core hcore extra)
    (rawPresentation core (nextExtra core hcore extra)) :=
  PresInclusionFS.mor _ _ (flattenBlockGen core hcore extra) (terminalNextCell core hcore extra)
    (flattenBlockGen core hcore extra).injective (terminalNextCell core hcore extra).injective
    (terminalNext_rel core hcore extra)

/-- A selected stage includes into the full presentation by forgetting
only the proof attached to its extra-cell labels. -/
def stageIntoFull {B T : Type} (r : T → FreeGroup (A ⊕ B)) (p : T → Prop) :
    PresMorFS (rawPresentation core (restrictedExtra r p)) (rawPresentation core r) :=
  PresInclusionFS.mor _ _ id (Sum.map id Subtype.val) Function.injective_id
    (Function.Injective.sumMap Function.injective_id Subtype.val_injective) (by
      aesop)

theorem nextTerminal_square
    (x : (C ⊕ (Σ s, NamedSpineRel (normalizedGenus core hcore extra s))) →₀
      MonoidAlgebra ℤ (PresGroup (blockPresentation core hcore extra))) :
    (stageIntoFull core (nextExtra core hcore extra)
      (nextPredicate core hcore extra (fun _ => True))).cells ((fullNextMap core hcore extra).cells x) =
    (terminalNextMap core hcore extra).cells ((relativeTerminalMap core hcore extra).cells x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
      rw [PresMorFS.cells_add, PresMorFS.cells_add, PresMorFS.cells_add,
        PresMorFS.cells_add, hx, hy]
  | single j a =>
      change PresInclusionFS.cells _ _ _ _ _
        (PresInclusionFS.cells _ _ _ _ _ (Finsupp.single j a)) =
        PresInclusionFS.cells _ _ _ _ _ (addRelsCellsFS _ _ (Finsupp.single j a))
      rw [PresInclusionFS.cells_single, PresInclusionFS.cells_single,
        addRelsCellsFS_single, PresInclusionFS.cells_single]
      have hj : Sum.map id Subtype.val (fullNextCell core hcore extra j) =
          terminalNextCell core hcore extra (Sum.inl j) := by aesop
      congr 1
      change _ =
        MonoidAlgebra.mapDomainRingHom ℤ (terminalNextMap core hcore extra).hom
          (MonoidAlgebra.mapDomainRingHom ℤ (relativeTerminalMap core hcore extra).hom a)
      erw [mapDomainRingHom_comp_apply, mapDomainRingHom_comp_apply, (by
    apply MonoidHom.ext
    intro g
    induction g using QuotientGroup.induction_on with
    | H w =>
        change QuotientGroup.mk _ =
          QuotientGroup.mk _
        simp : (stageIntoFull core _
      _).hom.comp _ =
    (terminalNextMap core hcore extra).hom.comp (relativeTerminalMap core hcore extra).hom)]

/-- The next ambient presentation is Cockcroft and the last replaced
stage maps to it by zero on every actual supported two-cycle. -/
theorem nextTerminal_conclusions
    (hinj : Function.Injective (expMatrix core))
    (hP : FSIsCockcroft (rawPresentation core extra))
    (htriv : ∀ a : A,
      (QuotientGroup.mk (FreeGroup.of (Sum.inl a)) : PresGroup (rawPresentation core extra)) = 1) :
    FSIsCockcroft (rawPresentation core (nextExtra core hcore extra)) ∧
      (∀ x, FSIsFoxCycle (nextStage core hcore extra (fun _ => True)) x →
        (stageIntoFull core (nextExtra core hcore extra)
          (nextPredicate core hcore extra (fun _ => True))).cells x = 0) := by
  obtain ⟨hc, hz⟩ := actualTerminalSpineFS_conclusions core _
      _ _
      (normalizedPresentation_surface core hcore extra) (fun _ => rfl)
      hinj (normalizedPresentation_cockcroft core hcore extra hP)
      (normalized_core_trivial core hcore extra htriv)
  refine ⟨fsIsCockcroft_of_generates _
    (PresInclusionFS.relabel_generates _ _ _
        _ _ : FSGenerates (terminalNextMap core hcore extra)) hc, ?_⟩
  intro x hx
  apply fsCells_eq_zero_of_generates _
    _ _
    _
    (nextTerminal_square core hcore extra) hz (PresInclusionFS.relabel_generates _ _ _
        _ _) hx

theorem block_core_trivial
    (htriv : ∀ a : A,
      (QuotientGroup.mk (FreeGroup.of (Sum.inl a)) : PresGroup (rawPresentation core extra)) = 1)
    (a : A) :
    (QuotientGroup.mk (FreeGroup.of (Sum.inl (Sum.inl a))) :
      PresGroup (blockPresentation core hcore extra)) = 1 := by
  have h := congrArg (blockStructuralMap core hcore extra).hom (normalized_core_trivial core hcore extra htriv a)
  change QuotientGroup.mk _ =
    (blockStructuralMap core hcore extra).hom 1 at h
  simp_all

def coreIntoRaw : PresMorFS core (rawPresentation core extra) :=
  PresInclusionFS.mor _ _ Sum.inl Sum.inl Sum.inl_injective Sum.inl_injective (fun _ => rfl)

end FiniteChains.RelativeNormalForm
namespace FiniteChains.RelativeNormalForm
open Davis Davis.Genus BlockFamily
open scoped Classical
/-! Concrete fixed-core chains in one ambient alphabet. Their fields
describe actual relators and actual coefficient maps; the replacement
and terminal conclusions used below are already proved constructions.
 -/

variable {A C : Type} (core : C → FreeGroup A)

def stageCellEquivFull {S : Type} (p : S → Prop) (hall : ∀ s, p s) :
    (C ⊕ {s // p s}) ≃ (C ⊕ S) where
  toFun := Sum.map id Subtype.val
  invFun := Sum.map id (fun s => ⟨s, hall s⟩)
  left_inv := by grind
  right_inv := by grind

def fullIntoStage {Z S : Type} (extra : S → FreeGroup (A ⊕ Z))
    (p : S → Prop) (hall : ∀ s, p s) :
    PresMorFS (rawPresentation core extra) (rawPresentation core (restrictedExtra extra p)) :=
  PresInclusionFS.mor _ _ id (stageCellEquivFull (C := C) p hall).symm
    Function.injective_id (stageCellEquivFull (C := C) p hall).symm.injective (by
      aesop)

theorem fullIntoStage_generates {Z S : Type} (extra : S → FreeGroup (A ⊕ Z))
    (p : S → Prop) (hall : ∀ s, p s) : FSGenerates (fullIntoStage core extra p hall) := PresInclusionFS.relabel_generates _ _ (Equiv.refl _)
    _ _

theorem rawInclusion_factor_full {Z S : Type} (extra : S → FreeGroup (A ⊕ Z))
    {p t : S → Prop} (hpt : ∀ s, p s → t s) (hall : ∀ s, t s)
    (x : (C ⊕ {s // p s}) →₀ MonoidAlgebra ℤ
      (PresGroup (rawPresentation core (restrictedExtra extra p)))) :
    (rawInclusion core extra hpt).cells x =
      (fullIntoStage core extra t hall).cells ((stageIntoFull core extra p).cells x) := by
  have hg : (rawInclusion core extra hpt).hom =
      (fullIntoStage core extra t hall).hom.comp (stageIntoFull core extra p).hom := by
    apply MonoidHom.ext
    intro z
    induction z using QuotientGroup.induction_on with
    | H w => change QuotientGroup.mk _ =
        QuotientGroup.mk _
             simp
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
      rw [PresMorFS.cells_add, PresMorFS.cells_add, PresMorFS.cells_add, hx, hy]
  | single j a =>
      change PresInclusionFS.cells _ _ _ _ _ (Finsupp.single j a) =
        PresInclusionFS.cells _ _ _ _ _ (PresInclusionFS.cells _ _ _ _ _ (Finsupp.single j a))
      rw [PresInclusionFS.cells_single, PresInclusionFS.cells_single, PresInclusionFS.cells_single]
      have hj : oldCellIncl hpt j = (stageCellEquivFull  t hall).symm
          (Sum.map id Subtype.val j) := by aesop
      congr 1
      change MonoidAlgebra.mapDomainRingHom ℤ (rawInclusion core extra hpt).hom a =
        MonoidAlgebra.mapDomainRingHom ℤ (fullIntoStage core extra t hall).hom
          (MonoidAlgebra.mapDomainRingHom ℤ (stageIntoFull core extra p).hom a)
      simp_all

/-- There are `n+1` positive stages after the unchanged core. The last
stage contains every ambient extra relator. All alphabets may be infinite. -/
structure AmbientChain (n : ℕ) where
  extraGen : Type
  extraCell : Type
  fresh : extraGen
  rel : extraCell → FreeGroup (A ⊕ extraGen)
  stage : ℕ → extraCell → Prop
  saturated : ∀ i, n ≤ i → ∀ s, stage i s
  mono : ∀ i s, stage i s → stage (i + 1) s
  strict : ∀ i, i < n → ∃ s, stage (i + 1) s ∧ ¬ stage i s
  cockcroft : ∀ i, FSIsCockcroft (rawPresentation core (restrictedExtra rel (stage i)))
  core_trivial : ∀ i a,
    (QuotientGroup.mk (FreeGroup.of (Sum.inl a)) :
      PresGroup (rawPresentation core (restrictedExtra rel (stage i)))) = 1
  zero : ∀ i, i < n → ∀ x,
    FSIsFoxCycle (rawPresentation core (restrictedExtra rel (stage i))) x →
      (rawInclusion core rel (mono i)).cells x = 0

namespace AmbientChain
variable {core} {n : ℕ} (c : AmbientChain core n)

theorem full_cockcroft : FSIsCockcroft (rawPresentation core c.rel) :=
  fsIsCockcroft_of_generates _
    (PresInclusionFS.relabel_generates _ _ (Equiv.refl _)
        (stageCellEquivFull (C := C) (c.stage n) (c.saturated n le_rfl)) (by
          aesop)) (c.cockcroft n)

theorem full_core_trivial (a : A) :
    (QuotientGroup.mk (FreeGroup.of (Sum.inl a)) : PresGroup (rawPresentation core c.rel)) = 1 := by
  have h := congrArg (stageIntoFull core c.rel _).hom (c.core_trivial n a)
  change QuotientGroup.mk _ =
    _ at h
  simp_all

/-- A literal initial pair, such as the actual FS `relY`, seeds the
induction. No replacement or terminal hypotheses are part of this input. -/
def initial {Z S : Type} (z : Z) (extra : S → FreeGroup (A ⊕ Z))
    (hc : FSIsCockcroft (rawPresentation core extra))
    (ht : ∀ a : A,
      (QuotientGroup.mk (FreeGroup.of (Sum.inl a)) : PresGroup (rawPresentation core extra)) = 1) :
    AmbientChain core 0 where
  extraGen := Z
  extraCell := S
  fresh := z
  rel := extra
  stage := fun _ _ => True
  saturated := by intros; trivial
  mono := by intros; trivial
  strict := by simp
  cockcroft := fun _ => fsIsCockcroft_of_generates (fullIntoStage core extra _ (fun _ => trivial))
    (fullIntoStage_generates core extra _ (fun _ => trivial)) hc
  core_trivial := by
    intro i a
    have h := congrArg (fullIntoStage core extra _ (fun _ => trivial)).hom (ht a)
    change QuotientGroup.mk _ =
      _ at h
    simp_all
  zero := by simp

variable (hcore : Function.Surjective (expMatrix core))

def stepStage (i : ℕ) : NextExtraCell core hcore c.rel → Prop :=
  if i ≤ n then nextPredicate core hcore c.rel (c.stage i) else fun _ => True

theorem stepStage_eq_of_le (i : ℕ) (hi : i ≤ n) :
    c.stepStage hcore i = nextPredicate core hcore c.rel (c.stage i) := if_pos hi

theorem stepStage_eq_of_not_le (i : ℕ) (hi : ¬ i ≤ n) :
    c.stepStage hcore i = fun _ => True := if_neg hi

theorem stepStage_mono (i : ℕ) : ∀ s,
    c.stepStage hcore i s → c.stepStage hcore (i + 1) s := by
  intro s hs
  by_cases hi : i + 1 ≤ n
  · simp only [stepStage, if_pos hi, if_pos (by omega : i ≤ n)] at *
    exact nextPredicate_mono core hcore c.rel (c.mono i) s hs
  grind [stepStage]

theorem stepStage_strict (i : ℕ) (hi : i < n + 1) :
    ∃ s, c.stepStage hcore (i + 1) s ∧ ¬ c.stepStage hcore i s := by
  by_cases hin : i < n
  · obtain ⟨s, hs, hsp⟩ := c.strict i hin
    simpa only [stepStage, if_pos (by omega : i ≤ n), if_pos (by omega : i + 1 ≤ n)] using
      by
        have hq := (surfaceChoice core hcore (c.rel s)).genus_ge_two
        let m : NamedSpineRel (normalizedGenus core hcore c.rel s) :=
          Sum.inr (⟨0, by grind [normalizedGenus]⟩, false)
        exact ⟨Sum.inl ⟨s, m⟩, hs, hsp⟩
  · have he : i = n := by omega
    subst i
    refine ⟨Sum.inr (c.fresh, false), ?_, ?_⟩
    all_goals simp [stepStage, nextPredicate]

/-- The simultaneous fixed-core step `(D,L₁,…,Lₘ)` to
`(D,T L₁,…,T Lₘ,Q Lₘ)`, in actual repeated-use ambient coordinates. -/
def step (hinj : Function.Injective (expMatrix core)) : AmbientChain core (n + 1) where
  extraGen := NextExtraGen core hcore c.rel
  extraCell := NextExtraCell core hcore c.rel
  fresh := Sum.inl (c.fresh, false)
  rel := nextExtra core hcore c.rel
  stage := c.stepStage hcore
  saturated := by
    grind [stepStage]
  mono := c.stepStage_mono hcore
  strict := c.stepStage_strict hcore
  cockcroft := by
    intro i
    by_cases hi : i ≤ n
    · rw [c.stepStage_eq_of_le hcore i hi]
      apply fsIsCockcroft_of_generates _
        (stageNextMap_generates core hcore c.rel (c.stage i))
      apply fsIsCockcroft_of_generates _
        (restrictedStructuralMap_generates core hcore c.rel (c.stage i))
      exact normalizedPresentation_cockcroft core hcore _ (c.cockcroft i)
    · rw [c.stepStage_eq_of_not_le hcore i hi]
      exact fsIsCockcroft_of_generates
        _
        (fullIntoStage_generates core _ _ (fun _ => trivial))
        (nextTerminal_conclusions core hcore c.rel hinj c.full_cockcroft c.full_core_trivial).1
  core_trivial := by
    intro i a
    by_cases hi : i ≤ n
    · rw [c.stepStage_eq_of_le hcore i hi]
      have h := congrArg (stageNextMap core hcore c.rel (c.stage i)).hom
        (block_core_trivial core hcore _ (c.core_trivial i) a)
      change QuotientGroup.mk _ = _ at h
      aesop
    · rw [c.stepStage_eq_of_not_le hcore i hi]
      have h := congrArg (fullIntoStage core _
        _ (fun _ => trivial)).hom
        (by
          have h := congrArg ((terminalNextMap core hcore c.rel).hom.comp
            (relativeTerminalMap core hcore c.rel).hom) (block_core_trivial core hcore c.rel (full_core_trivial c) a)
          change QuotientGroup.mk _ =
              _ at h
          aesop : (QuotientGroup.mk (FreeGroup.of (Sum.inl a)) :
      PresGroup (rawPresentation core (nextExtra core hcore c.rel))) = 1)
      change QuotientGroup.mk _ =
        _ at h
      aesop
  zero := fun i x => by
    let P (p t : NextExtraCell core hcore c.rel → Prop)  :=
      ∀ (hpt : ∀ s, p s → t s)
        y,
        FSIsFoxCycle _ y →
          (rawInclusion core (nextExtra core hcore c.rel) hpt).cells y = 0
    have hz : P (c.stepStage hcore i) (c.stepStage hcore (i + 1)) := by
      by_cases hin : i < n
      · rw [c.stepStage_eq_of_le hcore i (by omega),
          c.stepStage_eq_of_le hcore _ (by omega)]
        intro hpt y hy
        apply fsCells_eq_zero_of_generates _
          _ _
          _
          (nextStage_square core hcore c.rel (c.mono i)) ?_ (stageNextMap_generates core hcore c.rel (c.stage i)) hy
        intro y hy
        apply blockInclusion_preserves_zero core hcore c.rel (c.mono i) ?_ hy
        intro y hy
        apply fsCells_eq_zero_of_generates
            _
            _
            _ _
            (slide_chain_square core hcore c.rel (c.mono i)) ?_
            (normalizationSlideMap_generates core hcore _) hy
        intro z hz
        exact fsCells_eq_zero_of_generates
            _
            _
            _ _
            fun z => by
              induction z using Finsupp.induction_linear with
              | zero => simp
              | add z y hz hy =>
                  rw [PresMorFS.cells_add, PresMorFS.cells_add, PresMorFS.cells_add,
                    PresMorFS.cells_add, hz, hy]
              | single j a =>
                  rw [relativeRuleOneMap_cells, Finsupp.mapRange_single]
                  change Finsupp.mapDomain _
                    _ = _
                  rw [Finsupp.mapRange_single, Finsupp.mapDomain_single, relativeRuleOneMap_cells]
                  change _ = (Finsupp.mapDomain _
                    ((Finsupp.single j a).mapRange _ _)).mapRange _ _
                  rw [Finsupp.mapRange_single, Finsupp.mapDomain_single, Finsupp.mapRange_single]
                  congr 1
                  change MonoidAlgebra.mapDomainRingHom ℤ (pairInclusion core c.rel (c.mono i)).hom
                      _ =
                    MonoidAlgebra.mapDomainRingHom ℤ _
                      (MonoidAlgebra.mapDomainRingHom ℤ (rawInclusion core c.rel (c.mono i)).hom a)
                  rw [mapDomainRingHom_comp_apply, mapDomainRingHom_comp_apply,
                    (by
                      apply MonoidHom.ext
                      intro g
                      induction g using QuotientGroup.induction_on with
                      | H w =>
                          simp  
                          change QuotientGroup.mk _ =
                            (relativeRuleOneMap core _).hom
                              (QuotientGroup.mk _)
                          simp : (pairInclusion core c.rel (c.mono i)).hom.comp
                  (relativeRuleOneMap core (restrictedExtra c.rel (c.stage i))).hom =
                (relativeRuleOneMap core (restrictedExtra c.rel (c.stage (i + 1)))).hom.comp
                  (rawInclusion core c.rel (c.mono i)).hom)] (c.zero i hin)
            (relativeRuleOneMap_generates core _) hz
      · have he : i = n := by omega
        subst i
        rw [c.stepStage_eq_of_le hcore n le_rfl,
          c.stepStage_eq_of_not_le hcore _ (by omega), (by
            funext s
            exact propext ⟨fun _ => trivial, fun _ => c.saturated n le_rfl s⟩ : c.stage n = fun _ => True)]
        intro hpt y hy
        rw [rawInclusion_factor_full core _ hpt (fun _ => trivial)]
        have ht := (nextTerminal_conclusions core hcore c.rel hinj c.full_cockcroft
          c.full_core_trivial).2 y hy
        simp_all
    grind

end AmbientChain

/-- Iterating the actual construction produces all finite chain lengths
over the same core. Only the initial concrete relative presentation is
an argument; all replacement and terminal obligations are discharged. -/
def ambientChains (hcore : Function.Bijective (expMatrix core))
    (initial : AmbientChain core 0) : (n : ℕ) → AmbientChain core n
  | 0 => initial
  | n + 1 => (ambientChains hcore initial n).step hcore.2 hcore.1

end FiniteChains.RelativeNormalForm
section
/-! The concrete relative induction as `PresChainFS` and hence as actual
topological presentation chains. The zeroth presentation is the original
core itself, not a larger presentation merely containing it. Unverified. -/

noncomputable section
open scoped Classical

namespace FiniteChains.PresInclusionFS
variable {A B J K : Type} [DecidableEq A] [DecidableEq B]
  (ρ : J → FreeGroup A) (τ : K → FreeGroup B)
  (g : A → B) (f : J → K) (hg : Function.Injective g) (hf : Function.Injective f)
  (hrel : ∀ j, τ (f j) = FreeGroup.map g (ρ j))

end FiniteChains.PresInclusionFS

namespace FiniteChains.RelativeNormalForm.AmbientChain
variable {A C : Type} {core : C → FreeGroup A} {n : ℕ} (c : AmbientChain core n)

def chainGen : ℕ → Type
  | 0 => A
  | _ + 1 => A ⊕ c.extraGen

instance chainGenDecidableEq : (i : ℕ) → DecidableEq (c.chainGen i)
  | 0 => Classical.decEq _
  | _ + 1 => @instDecidableEqSum A c.extraGen (Classical.decEq _) (Classical.decEq _)

def chainCell : ℕ → Type
  | 0 => C
  | i + 1 => C ⊕ {s // c.stage i s}

def chainRel : ∀ i, c.chainCell i → FreeGroup (c.chainGen i)
  | 0 => core
  | i + 1 => rawPresentation core (restrictedExtra c.rel (c.stage i))

def chainGenIncl : ∀ i, c.chainGen i → c.chainGen (i + 1)
  | 0 => Sum.inl
  | _ + 1 => id

def chainCellIncl : ∀ i, c.chainCell i → c.chainCell (i + 1)
  | 0 => Sum.inl
  | i + 1 => oldCellIncl (c.mono i)

theorem chainGenIncl_injective (i : ℕ) : Function.Injective (c.chainGenIncl i) := by
  cases i
  · exact Sum.inl_injective
  · exact Function.injective_id

theorem chainCellIncl_injective (i : ℕ) : Function.Injective (c.chainCellIncl i) := by
  cases i with
  | zero => exact Sum.inl_injective
  | succ i => exact oldCellIncl_injective _

theorem chainRel_incl (i : ℕ) (j : c.chainCell i) :
    c.chainRel (i + 1) (c.chainCellIncl i j) = FreeGroup.map (c.chainGenIncl i) (c.chainRel i j) := by
  cases i with
  | zero => rfl
  | succ i =>
      cases j with
      | inl j => exact (FreeGroup.map.id _).symm
      | inr j => exact (FreeGroup.map.id _).symm

theorem chainMor_zero (hinj : Function.Injective (expMatrix core)) (i : ℕ) (hi : i < n + 1)
    (x : c.chainCell i →₀ MonoidAlgebra ℤ (PresGroup (c.chainRel i)))
    (hx : FSIsFoxCycle (c.chainRel i) x) :
    (PresInclusionFS.mor (c.chainRel i) (c.chainRel (i + 1))
      (c.chainGenIncl i) (c.chainCellIncl i) (c.chainGenIncl_injective i)
      (c.chainCellIncl_injective i) (c.chainRel_incl i)).cells x = 0 := by
  cases i with
  | zero =>
      apply fsCells_eq_zero_of_isCockcroft_of_hom_trivial _
        (fun x hx c => DFunLike.congr_fun (by
            apply hinj
            rw [expMatrix_augmentation, hx]
            exact Finsupp.mapRange_zero : x.mapRange (augPres core) _ = 0) c) ?_ x hx
      apply hom_eq_one_of_gens
      intro a
      exact (c.core_trivial 0) a
  | succ i => exact c.zero i (by omega) x hx

/-- Every hypothesis in the presentation-chain zero field is supplied by
the actual finite-support construction. -/
def toPresChainFS (hinj : Function.Injective (expMatrix core)) : PresChainFS core (n + 1) where
  gen := c.chainGen
  cell := c.chainCell
  decGen := c.chainGenDecidableEq
  rel := c.chainRel
  genIncl := c.chainGenIncl
  genIncl_injective := c.chainGenIncl_injective
  cellIncl := c.chainCellIncl
  cellIncl_injective := c.chainCellIncl_injective
  rel_incl := c.chainRel_incl
  baseGen := id
  baseGen_injective := Function.injective_id
  baseCell := id
  baseCell_injective := Function.injective_id
  rel_base := by intro j
                 exact (FreeGroup.map.id _).symm
  zero_pi2 := by
    intro i hi u hu
    apply (Comb.fs_univCover_zero_pi2_iff (c.chainRel i) _ (c.chainCellIncl i) (chainCellIncl_injective c i)).2 ?_ u hu
    intro v hv
    apply (c.chainMor_zero hinj i hi) v
    ext i : 1
    simpa  [fs_coverSecondBoundary_apply] using hv i

theorem chain_proper (i : ℕ) (hi : i < n + 1) :
    (∃ a : c.chainGen (i + 1), a ∉ Set.range (c.chainGenIncl i)) ∨
      ∃ j : c.chainCell (i + 1), j ∉ Set.range (c.chainCellIncl i) := by
  cases i with
  | zero =>
      left
      exact ⟨Sum.inr c.fresh, by rintro ⟨a, h⟩; exact Sum.inl_ne_inr h⟩
  | succ i =>
      obtain ⟨s, hs, hsp⟩ := c.strict i (by omega)
      right
      refine ⟨Sum.inr ⟨s, hs⟩, ?_⟩
      rintro ⟨j, hj⟩
      cases j with
      | inl j => exact Sum.inl_ne_inr hj
      | inr j =>
          have he : j.val = s := congrArg Subtype.val (Sum.inr.inj hj)
          exact hsp (he ▸ j.property)

end FiniteChains.RelativeNormalForm.AmbientChain

end
end
section
/-! The acyclic-core sufficiency construction with its explicit initial
pair, actual genus replacement, actual terminal extension, and actual
topological presentation realization all supplied. Unverified source. -/

noncomputable section
open scoped Classical

namespace FiniteChains

theorem FSIsCockcroft.redecide {A J : Type} [dA : DecidableEq A]
    {ρ : J → FreeGroup A} (h : FSIsCockcroft ρ) (dA' : DecidableEq A) :
    @FSIsCockcroft A J dA' ρ := by
  have hd : dA' = dA := Subsingleton.elim _ _
  grind

end FiniteChains

namespace FiniteChains.RelativeNormalForm
variable {A C : Type} (core : C → FreeGroup A)
  (hcore : Function.Bijective (expMatrix core))

def actualInitial : AmbientChain core 0 := by
  refine AmbientChain.initial (core := core) (InitialFS.fresh A) (InitialFS.extra core)
    ?_ (InitialFS.core_trivial core hcore.2)
  exact @FSIsCockcroft.redecide _ _ _ _ (InitialFS.isCockcroft core hcore) _

def actualAmbientChain (n : ℕ) : AmbientChain core n :=
  ambientChains core hcore (actualInitial core hcore) n

theorem actualAmbientChain_finite [Finite A] (n : ℕ) :
    Finite (actualAmbientChain core hcore n).extraGen ∧
      Finite (actualAmbientChain core hcore n).extraCell := by
  induction n with
  | zero =>
      change Finite (InitialFS.ExtraGen A) ∧ Finite (InitialFS.ExtraCell A)
      constructor
      · infer_instance
      · unfold InitialFS.ExtraCell
        infer_instance
  | succ n ih =>
      letI := ih.1
      letI := ih.2
      change Finite (NextExtraGen core hcore.2 (actualAmbientChain core hcore n).rel) ∧
        Finite (NextExtraCell core hcore.2 (actualAmbientChain core hcore n).rel)
      constructor <;> infer_instance

end FiniteChains.RelativeNormalForm

end
end
section
/-! Retain the actual maps and the triviality on fundamental groups in
the acyclic presentation construction. These data are needed by regular
cover descent and are lost if one retains only the existence of HasChain.
 -/

noncomputable section
open scoped Classical

namespace FiniteChains.RelativeNormalForm.AmbientChain
open Comb

variable {A C : Type} {core : C → FreeGroup A} {n : ℕ}
  (c : AmbientChain core n)

def cellComplex (i : ℕ) : Complex2 := presComplex (c.chainRel i)

def cellInclusion (i : ℕ) : Hom (c.cellComplex i) (c.cellComplex (i + 1)) :=
  presInclHom (c.chainGenIncl i) (c.chainGenIncl_injective i)
    (c.chainRel i) (c.chainRel (i + 1)) (c.chainCellIncl i) (c.chainRel_incl i)

theorem cellInclusion_zero (hinj : Function.Injective (expMatrix core))
    (i : ℕ) (hi : i < n + 1) : ZeroPi2 (c.cellInclusion i) := by
  apply (zeroPi2_presInclHom_iff (ρ := c.chainRel i) 
    _ _
    _ _).mpr
  exact (c.toPresChainFS hinj).zero_pi2 i hi

theorem first_cellInclusion_pi1Trivial : Pi1Trivial (c.cellInclusion 0) := by
  apply (pi1Trivial_presInclHom_iff (ρ := c.chainRel 0) 
    _ _
    _ _).mpr
  intro w
  induction w using QuotientGroup.induction_on with
  | H w =>
      let f  :=
        (QuotientGroup.mk' (relSub (c.chainRel 1))).comp (FreeGroup.map Sum.inl)
      exact DFunLike.congr_fun (by
        ext a
        exact c.core_trivial 0 a : f = 1) w

end FiniteChains.RelativeNormalForm.AmbientChain

namespace FiniteChains.RelativeNormalForm
open Comb
variable {A C : Type} (core : C → FreeGroup A)
  (hcore : Function.Bijective (expMatrix core))

end FiniteChains.RelativeNormalForm

end
end
