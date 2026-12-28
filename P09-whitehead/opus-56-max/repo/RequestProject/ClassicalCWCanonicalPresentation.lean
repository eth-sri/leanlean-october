module

public import RequestProject.ClassicalRoseWordNaturality
public import RequestProject.StabilizedDiskPresentation

@[expose] public noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace FiniteChains.ClassicalCW.ChainWords
open ClassicalSkeletonAttachment ClassicalGraphModel RelativeAttachment PresModel Set Topology
open scoped Classical
/-! Nonempty canonical presentation words for the entire original CW
filtration. Both generator and relator embeddings are actual injective
maps of the retained labels. Unverified source. -/

variable (K : Whitehead.TwoComplex) {n : ℕ}
  (C : Fin (n + 1) → CWComplex.Subcomplex (Set.univ : Set K))
  (hC : Monotone C) (hconn : ∀ i, ConnectedSpace (C i : Set K))
  [Choices C]
  [TreeChoice K C]

def roseWord i (j : RelCWComplex.cell (C i : Set K) 2) :
    BoundaryWords (roseAttaching (RoseGen K C hC hconn i)) := by
  letI := subcomplexZeroSkeleton_discrete (C i)
  exact (word C hC i j).eraseTree (skeletonAttachingMap (C i : Set K) 1)
    (chainTree K C hC hconn i)

abbrev CanonicalGen i := RoseGen K C hC hconn i ⊕ PUnit.{1}
abbrev CanonicalRel i := RelCWComplex.cell (C i : Set K) 2 ⊕ PUnit.{1}

def canonicalGenInclusion  (hik : i ≤ k) :
    CanonicalGen K C hC hconn i ↪ CanonicalGen K C hC hconn k :=
  StabilizedDiskPresentation.withDummy (roseGenInclusion K C hC hconn hik)

def canonicalCellInclusion  (hik : i ≤ k) :
    CanonicalRel K C i ↪ CanonicalRel K C k :=
  StabilizedDiskPresentation.withDummy (subcomplexCellInclusion (hC hik) 2)

def canonicalRelators i :
    CanonicalRel K C i → FreeGroup (CanonicalGen K C hC hconn i)
  | .inl j => FreeGroup.map Sum.inl (FreeGroup.mk (roseWord K C hC hconn i j).loopWord)
  | .inr _ => FreeGroup.of (Sum.inr PUnit.unit)

theorem canonicalRelators_natural {i k : Fin (n + 1)} (hik : i ≤ k)
    (j : CanonicalRel K C i) :
    canonicalRelators K C hC hconn k (canonicalCellInclusion K C hC hik j) =
      FreeGroup.map (canonicalGenInclusion K C hC hconn hik) (canonicalRelators K C hC hconn i j) := by
  cases j with
  | inl j =>
      simp only [canonicalRelators, canonicalCellInclusion, StabilizedDiskPresentation.withDummy,
        Function.Embedding.coeFn_mk, Sum.map_inl]
      erw [(by
        unfold roseWord
        erw [word_natural C hC hik j]
        exact BoundaryWords.eraseTree_loop_natural _ _ _ _
          _ (chainTree_compatible K C hC hconn hik) _ : (roseWord K C hC hconn k (subcomplexCellInclusion (hC hik) 2 j)).loopWord =
      ((roseWord K C hC hconn i j).loopWord).map
        (fun p => (roseGenInclusion K C hC hconn hik p.1, p.2)))]
      aesop
  | inr u =>
      rfl

def canonicalWords i :
    CanonicalRel K C i → List (CanonicalGen K C hC hconn i × Bool) :=
  presCanonicalWords (canonicalRelators K C hC hconn i) (Sum.inr PUnit.unit)

theorem canonicalWords_ne_nil i j :
    canonicalWords K C hC hconn i j ≠ [] := presCanonicalWords_ne_nil _ _ _

theorem canonicalWords_mk i j :
    FreeGroup.mk (canonicalWords K C hC hconn i j) = canonicalRelators K C hC hconn i j :=
  mk_presCanonicalWords _ _ _

def canonicalWordEmbedding  (hik : i ≤ k) :
    PresWordEmbedding (canonicalWords K C hC hconn i) (canonicalWords K C hC hconn k) :=
  canonicalPresWordEmbedding _ _ _
    _ (canonicalRelators_natural K C hC hconn hik)
    _

def stabilizedAttaching i :=
  StabilizedDiskPresentation.attaching (collapsedAttaching K C hC hconn i)

def stabilizedCellBoundary i j :=
  (stabilizedAttaching K C hC hconn i).comp
    (⟨fun a => ⟨j, a⟩, by
        exact continuous_sigmaMk (σ := fun _  => _) (i := j)⟩ : C(UnitBoundary _,
      BoundaryFamily (CanonicalRel K C i) (Fin 2 → ℝ)))

theorem stabilizedCellBoundary_natural  hik
    j :
    (diskRoseMap (canonicalGenInclusion K C hC hconn hik)).comp
        (stabilizedCellBoundary K C hC hconn i j) =
      stabilizedCellBoundary K C hC hconn k (canonicalCellInclusion K C hC hik j) := by
  ext a
  exact StabilizedDiskPresentation.attaching_natural
    _ _
    _ _
    (fun z => collapsedAttaching_natural K C hC hconn hik z.1 z.2) ⟨j, a⟩

theorem stabilizedCellBoundary_homotopic i j :
    (stabilizedCellBoundary K C hC hconn i j).Homotopic
      (classicalPresCellBoundary _ j
        (canonicalWords_ne_nil K C hC hconn i)) := by
  cases j with
  | inl j =>
      letI := subcomplexZeroSkeleton_discrete (C i)
      have H := (ContinuousMap.Homotopic.refl (diskRoseMap
        (Sum.inl : _ → CanonicalGen K C hC hconn i))).comp (((word C hC i j).collapse_homotopic_eraseTree
        _ (skeletonAttachingMap _ 1).continuous
        _).trans (boundaryWords_homotopic_classicalWord _))
      erw [classicalRoseWordBoundary_map] at H
      exact H.trans ((classicalRoseWordBoundary_homotopic_of_mk_eq (by
        erw [canonicalWords_mk]
        rfl)).trans
        (classicalPresWordAttaching_homotopic_read _
          _ _).symm)
  | inr u =>
      cases u
      have H := (ContinuousMap.Homotopic.refl (diskRoseMap
        (Sum.inr : PUnit → CanonicalGen K C hC hconn i))).comp
          dummyCircleBoundaryHomeomorph_homotopic_word
      erw [classicalRoseWordBoundary_map] at H
      exact H.trans ((classicalRoseWordBoundary_homotopic_of_mk_eq (canonicalWords_mk K C hC hconn i (Sum.inr PUnit.unit)).symm).trans
        (classicalPresWordAttaching_homotopic_read _
          _ _).symm)

open scoped unitInterval ContinuousMap
/-! Canonical attaching homotopies are chosen once, when a cell first
appears, and pushed through the later generator inclusions. Consequently
the actual disk-model comparisons form commuting squares. Unverified. -/

def canonicalCellBoundary i j :=
  classicalPresCellBoundary _ j
    (canonicalWords_ne_nil K C hC hconn i)

theorem canonicalCellBoundary_natural  hik
    j :
    (diskRoseMap (canonicalGenInclusion K C hC hconn hik)).comp
        (canonicalCellBoundary K C hC hconn i j) =
      canonicalCellBoundary K C hC hconn k (canonicalCellInclusion K C hC hik j) := by
  ext a
  exact (canonicalWordEmbedding K C hC hconn hik).classicalPresWordAttaching_natural
    _ _ ⟨j, a⟩

abbrev CanonicalTopCell := TopCell C ⊕ PUnit.{1}

def canonicalTopCell i : CanonicalRel K C i → CanonicalTopCell K C
  | .inl j => .inl (topCell C hC i j)
  | .inr u => .inr u

def canonicalBirth : CanonicalTopCell K C → Fin (n + 1)
  | .inl j => birth C j
  | .inr _ => 0

def canonicalBirthCell j : CanonicalRel K C (canonicalBirth K C j) :=
  match j with
  | .inl j => .inl (birthCell C j)
  | .inr u => .inr u

omit [Choices C] [TreeChoice K C] in
theorem canonicalBirth_le i j :
    canonicalBirth K C (canonicalTopCell K C hC i j) ≤ i := by
  cases j with
  | inl j => exact birth_le C _ i j.property
  | inr u => exact Fin.zero_le _

omit [Choices C] [TreeChoice K C] in
theorem canonicalBirthCell_image i j :
    canonicalCellInclusion K C hC (canonicalBirth_le K C hC i j)
      (canonicalBirthCell K C _) = j := by
  aesop

def canonicalBirthHomotopy j :
    (stabilizedCellBoundary K C hC hconn _ (canonicalBirthCell K C j)).Homotopy
      (canonicalCellBoundary K C hC hconn _ (canonicalBirthCell K C j)) :=
  Classical.choice (stabilizedCellBoundary_homotopic K C hC hconn
    _ _)

def canonicalCellHomotopy i j :
    (stabilizedCellBoundary K C hC hconn i j).Homotopy
      (canonicalCellBoundary K C hC hconn i j) where
  toContinuousMap := (diskRoseMap
    (canonicalGenInclusion K C hC hconn (canonicalBirth_le K C hC i j))).comp
      (canonicalBirthHomotopy K C hC hconn _).toContinuousMap
  map_zero_left a := by
    have H := congrArg (fun f => f a) (stabilizedCellBoundary_natural K C hC hconn
      (canonicalBirth_le K C hC i j) (canonicalBirthCell K C _))
    aesop
  map_one_left a := by
    change diskRoseMap _ (canonicalBirthHomotopy K C hC hconn _ (1, a)) = _
    erw [(canonicalBirthHomotopy K C hC hconn _).apply_one]
    have H := congrArg (fun f => f a) (canonicalCellBoundary_natural K C hC hconn
      (canonicalBirth_le K C hC i j) (canonicalBirthCell K C _))
    rwa [canonicalBirthCell_image] at H

def canonicalAttaching i :=
  classicalPresWordAttaching _ (canonicalWords_ne_nil K C hC hconn i)

def canonicalAttachingHomotopy i :
    (stabilizedAttaching K C hC hconn i).Homotopy (canonicalAttaching K C hC hconn i) := by
  let H j := canonicalCellHomotopy K C hC hconn i j
  exact .sigma H

def canonicalDiskChange i :
    DiskAttachment (stabilizedAttaching K C hC hconn i) ≃ₕ
      ClassicalPresWordDisks _ (canonicalWords_ne_nil K C hC hconn i) :=
  naturalDiskAttachingEquiv _ _ (canonicalAttachingHomotopy K C hC hconn i)

def stabilizedDiskInclusion {i k : Fin _} hik :=
  StabilizedDiskPresentation.map (roseGenInclusion K C hC hconn hik)
    _
    (collapsedAttaching K C hC hconn i) (collapsedAttaching K C hC hconn k)
    fun z => collapsedAttaching_natural K C hC hconn hik z.1 z.2

def canonicalDiskInclusion {i k : Fin _} hik :=
  (canonicalWordEmbedding K C hC hconn hik).classicalWordDiskMap
    (canonicalWords_ne_nil K C hC hconn i) (canonicalWords_ne_nil K C hC hconn k)

theorem canonicalDiskChange_natural {i k : Fin (n + 1)} (hik : i ≤ k) :
    (canonicalDiskInclusion K C hC hconn hik).comp (canonicalDiskChange K C hC hconn i).toFun =
      (canonicalDiskChange K C hC hconn k).toFun.comp (stabilizedDiskInclusion K C hC hconn hik) := by
  have H := naturalDiskAttachingEquiv_natural
    _ _
    (canonicalAttachingHomotopy K C hC hconn i)
    _ _
    (canonicalAttachingHomotopy K C hC hconn k)
    _
    _
    (fun j a => congrArg (fun f => f a) (stabilizedCellBoundary_natural K C hC hconn hik j))
    (fun j a => congrArg (fun f => f a) (canonicalCellBoundary_natural K C hC hconn hik j))
    (fun t j a => (by
      have H := congrArg (fun f => f (canonicalBirthHomotopy K C hC hconn
        _ (t, a)))
          ((diskRoseMap_comp _ _).trans (congrArg diskRoseMap (by
        aesop : (canonicalGenInclusion K C hC hconn hik ∘
          canonicalGenInclusion K C hC hconn (canonicalBirth_le K C hC i j)) =
          canonicalGenInclusion K C hC hconn ((canonicalBirth_le K C hC i j).trans hik))))
      cases j <;> aesop : diskRoseMap (canonicalGenInclusion K C hC hconn hik)
        (canonicalCellHomotopy K C hC hconn i j (t, a)) =
      canonicalCellHomotopy K C hC hconn k (canonicalCellInclusion K C hC hik j) (t, a)))
  aesop

end FiniteChains.ClassicalCW.ChainWords
namespace FiniteChains.ClassicalCW.ChainWords
open ClassicalSkeletonAttachment ClassicalGraphModel RelativeAttachment PresModel Set Topology
open scoped Classical
/-! The actual topological pi2 hypotheses of an original CW filtration
give a finite-support presentation chain. The initial presentation here
is the simultaneous model of this filtration's C0. Identifying it with
one fixed model across different ambient filtrations is a separate step.
Unverified source. -/

variable (K : Whitehead.TwoComplex) {n : ℕ}
  (C : Fin (n + 1) → CWComplex.Subcomplex (Set.univ : Set K))
  (hC : Monotone C) (hconn : ∀ i, ConnectedSpace (C i : Set K))
  [Choices C]
  [TreeChoice K C]

theorem canonicalInclusion_zeroPi2_iff {i k : Fin (n + 1)} (hik : i ≤ k) :
    Comb.ZeroPi2 (Comb.presInclHom (canonicalGenInclusion K C hC hconn hik)
      (canonicalGenInclusion K C hC hconn hik).injective
      (canonicalRelators K C hC hconn i) (canonicalRelators K C hC hconn k)
      (canonicalCellInclusion K C hC hik) (canonicalRelators_natural K C hC hconn hik)) ↔
      Whitehead.KillsPi2 (⟨Set.inclusion (hC hik), continuous_inclusion (hC hik)⟩ :
        C((C i : Set K), (C k : Set K))) := by
  let e := canonicalWordEmbedding K C hC hconn hik
  exact (e.killsPi2_iff_combPi2
    (fun j => List.length_pos_of_ne_nil (canonicalWords_ne_nil K C hC hconn i j))
    (fun j => List.length_pos_of_ne_nil (canonicalWords_ne_nil K C hC hconn k j))
    _ _
    (canonicalWords_mk K C hC hconn i) (canonicalWords_mk K C hC hconn k)).symm.trans ((e.classicalWordDiskMap_killsPi2_iff
    _ _).symm.trans ((by
        apply Whitehead.killsPi2_homotopyEquiv_square_iff
          _ _
        erw [canonicalDiskChange_natural] : _ ↔
          Whitehead.KillsPi2 (stabilizedDiskInclusion K C hC hconn hik)).trans ((StabilizedDiskPresentation.map_killsPi2_iff _ _ _ _ _).trans
        ((by
        apply hom_ext _ _
        · intro x
          rfl
        · intro d
          rfl : DiskPresentationExtension.sourceMap _
          _ _
          _
          (fun z => collapsedAttaching_natural K C hC hconn hik z.1 z.2) =
          _) ▸ collapsedDiskInclusion_killsPi2_iff K C hC hconn hik))))

def canonicalPresChainTopFS
    (hkill : ∀ i : Fin n, Whitehead.KillsPi2
      ⟨Set.inclusion (hC (show i.castSucc ≤ i.succ from Nat.le_succ i.val)),
        continuous_inclusion _⟩) :
    PresChainTopFS (canonicalRelators K C hC hconn 0) n where
  gen r := CanonicalGen K C hC hconn _
  cell r := CanonicalRel K C _
  decGen _ := inferInstance
  rel r := canonicalRelators K C hC hconn _
  genIncl r := canonicalGenInclusion K C hC hconn (boundedStage_monotone n (Nat.le_succ r))
  genIncl_injective r := (canonicalGenInclusion K C hC hconn
    _).injective
  cellIncl r := canonicalCellInclusion K C hC (boundedStage_monotone n (Nat.le_succ r))
  cellIncl_injective r := (canonicalCellInclusion K C hC
    _).injective
  rel_incl r := canonicalRelators_natural K C hC hconn _
  baseGen := id
  baseGen_injective := Function.injective_id
  baseCell := id
  baseCell_injective := Function.injective_id
  rel_base j := (FreeGroup.map.id _).symm
  zero_pi2 := by
    intro r hr
    let i : Fin n := ⟨r, hr⟩
    have H := (canonicalInclusion_zeroPi2_iff K C hC hconn
      (show i.castSucc ≤ i.succ from Nat.le_succ r)).mpr (hkill i)
    have hleft : boundedStage n r = i.castSucc := Fin.ext (Nat.min_eq_left (Nat.le_of_lt hr))
    have hright : boundedStage n (r + 1) = i.succ := Fin.ext (Nat.min_eq_left (Nat.succ_le_of_lt hr))
    have hh a b hab
        (ha : a = i.castSucc) (hb : b = i.succ) :
        Comb.ZeroPi2 (Comb.presInclHom _
          (canonicalGenInclusion K C hC hconn hab).injective
          (canonicalRelators K C hC hconn a) (canonicalRelators K C hC hconn b)
          _ (canonicalRelators_natural K C hC hconn hab)) := by
      aesop
    simp_all

end FiniteChains.ClassicalCW.ChainWords
section
/-! Prescribed original graph words are retained at stage zero. The
remaining cells still obtain actual words and homotopies from the graph
approximation theorem. Unverified source. -/

noncomputable section
namespace FiniteChains.ClassicalCW.ChainWords
open ClassicalSkeletonAttachment ClassicalGraphModel RelativeAttachment PresModel
open Set Topology
open scoped Classical
variable (K : Whitehead.TwoComplex) {n : ℕ}
  (C : Fin (n + 1) → CWComplex.Subcomplex (Set.univ : Set K))
  (hC : Monotone C)

def seededChoices
    (W : ∀ _j : RelCWComplex.cell (C 0 : Set K) 2,
      BoundaryWords _)
    (hW : ∀ j, (subcomplexCellBoundary _ j).Homotopic (W j).boundaryMap) : Choices C where
  cellWord i j := if hi : i = 0 then by subst i; exact W j
    else Classical.choose (subcomplexCellBoundary_word_exists _ j)
  cellWord_spec i j := by
    split_ifs with hi
    · aesop
    · exact Classical.choose_spec (subcomplexCellBoundary_word_exists _ j)

theorem seededChoices_zero
    W
    hW
    j :
    Choices.cellWord (self := seededChoices K C W hW) 0 j = W j := by
  rfl

theorem word_zero [Choices C] j :
    word C hC 0 j = Choices.cellWord 0 j := by
  have hh a ha hj :
      (Choices.cellWord a ⟨j.val, hj⟩).map (subcomplexGraphInclusion (hC ha)) =
        Choices.cellWord 0 j := by
    have hz  := le_antisymm ha (Fin.zero_le _)
    subst a
    rw [(by
      apply Comb.Hom.ext'
      · rfl
      · rfl
      · funext f
        trivial : subcomplexGraphInclusion _ = Comb.Hom.id _)]
    cases Choices.cellWord 0 j
    simp [BoundaryWords.map, Comb.Hom.id, Comb.mapPath]
  exact hh _
    (birth_le C _ 0 j.property) _

def seededTreeChoice (T : Comb.SpanningTree (subcomplexGraph (C 0))) : TreeChoice K C := ⟨some T⟩

end FiniteChains.ClassicalCW.ChainWords

namespace FiniteChains.ClassicalCW
open ClassicalGraphModel Comb Topology
open scoped Classical
variable (K : Whitehead.TwoComplex) (T : SpanningTree (originalGraph K))

abbrev FixedGen := SpanningTree.NonTree T ⊕ PUnit.{1}
abbrev FixedRel := RelCWComplex.cell (Set.univ : Set K) 2 ⊕ PUnit.{1}

def fixedRelators : FixedRel K → FreeGroup (FixedGen K T)
  | .inl j => FreeGroup.map Sum.inl (SpanningTree.pathWord T (fixedGraphWord K j).loopWord)
  | .inr _ => FreeGroup.of (Sum.inr PUnit.unit)

end FiniteChains.ClassicalCW

end
end
namespace FiniteChains.ClassicalCW.ChainWords
open ClassicalSkeletonAttachment ClassicalGraphModel RelativeAttachment PresModel Comb Set Topology
open scoped Classical
section
/-! Rebasing the constructed chain on prescribed original words and a
prescribed original tree. The base maps are genuine injective maps of
generators and two-cell labels, and their relator equation is proved.
Unverified source. -/

variable (D K : Whitehead.TwoComplex) {n : ℕ}
  (C : Fin (n + 1) → CWComplex.Subcomplex (Set.univ : Set K))
  (hC : Monotone C) (hconn : ∀ i, ConnectedSpace (C i : Set K))
  [Choices C] [TreeChoice K C]
  (T : SpanningTree (originalGraph D))
  (g : Hom (originalGraph D) (subcomplexGraph (C 0)))
  (hg : Function.Injective g.onE)
  (c : RelCWComplex.cell (Set.univ : Set D) 2 ↪ RelCWComplex.cell (C 0 : Set K) 2)
  (hw : ∀ j, Choices.cellWord 0 (c j) = (fixedGraphWord D j).map g)
  (ht : ∀ a, (chainTree K C hC hconn 0).isTree (g.onE a) ↔ T.isTree a)

def fixedBaseGen : FixedGen D T ↪ CanonicalGen K C hC hconn 0 :=
  StabilizedDiskPresentation.withDummy
    ⟨SpanningTree.nonTreeIncl ht, SpanningTree.nonTreeIncl_injective ht hg⟩

def fixedBaseCell : FixedRel D ↪ CanonicalRel K C 0 :=
  StabilizedDiskPresentation.withDummy c

def fixedPresChainTopFS
    (hkill : ∀ i : Fin n, Whitehead.KillsPi2
      (⟨Set.inclusion (hC (show i.castSucc ≤ i.succ from Nat.le_succ i.val)),
        continuous_inclusion _⟩ : C((C i.castSucc : Set K), (C i.succ : Set K)))) :
    PresChainTopFS (fixedRelators D T) n where
  gen r := CanonicalGen K C hC hconn (boundedStage n r)
  cell r := CanonicalRel K C (boundedStage n r)
  decGen _ := inferInstance
  rel r := canonicalRelators K C hC hconn (boundedStage n r)
  genIncl r := canonicalGenInclusion K C hC hconn (boundedStage_monotone n (Nat.le_succ r))
  genIncl_injective r := (canonicalGenInclusion K C hC hconn
    (boundedStage_monotone n (Nat.le_succ r))).injective
  cellIncl r := canonicalCellInclusion K C hC (boundedStage_monotone n (Nat.le_succ r))
  cellIncl_injective r := (canonicalCellInclusion K C hC
    (boundedStage_monotone n (Nat.le_succ r))).injective
  rel_incl r := canonicalRelators_natural K C hC hconn (boundedStage_monotone n (Nat.le_succ r))
  baseGen := fixedBaseGen D K C hC hconn T g hg ht
  baseGen_injective := (fixedBaseGen D K C hC hconn T g hg ht).injective
  baseCell := fixedBaseCell D K C c
  baseCell_injective := (fixedBaseCell D K C c).injective
  rel_base := fun j => by
    cases j with
    | inl j =>
        change FreeGroup.map Sum.inl (FreeGroup.mk
          (((word C hC 0 (c j)).eraseTree _
            _).loopWord)) = _
        erw [BoundaryWords.eraseTree_mk, word_zero, hw, BoundaryWords.loopWord_map,
          SpanningTree.pathWord_mapPath ht]
        erw [FreeGroup.map.comp, FreeGroup.map.comp]
        rfl
    | inr u =>
        rfl
  zero_pi2 := (canonicalPresChainTopFS K C hC hconn hkill).zero_pi2

def fixedPresChainFS
    (hkill : ∀ i : Fin n, Whitehead.KillsPi2
      ⟨Set.inclusion (hC (show i.castSucc ≤ i.succ from Nat.le_succ i.val)),
        continuous_inclusion _⟩) :
    PresChainFS (fixedRelators D T) n :=
  (fixedPresChainTopFS D K C hC hconn T g hg c hw ht hkill).toPresChainFS

end
end FiniteChains.ClassicalCW.ChainWords
section
/-! A fixed initial presentation for every ambient CW chain of the given
original complex. The original cellwise homeomorphism is upgraded by
recharacterization, and all stage-zero choices are transported from K.
There is no remaining fixed-C0 or characteristic-map premise. Unverified. -/

noncomputable section
namespace FiniteChains.ClassicalCW.ChainWords
open ClassicalSkeletonAttachment ClassicalGraphModel RelativeAttachment PresModel Comb
open Set Topology
open scoped Classical
variable (D K : Whitehead.TwoComplex) {n : ℕ}
  (C : Fin (n + 1) → CWComplex.Subcomplex (Set.univ : Set K))
  (hC : Monotone C) (hconn : ∀ i, ConnectedSpace (C i : Set K))
  (T : SpanningTree (originalGraph D))
  (e : Whitehead.CWCellEmbedding D K)
  (hchart : ∀ m (j : RelCWComplex.cell (Set.univ : Set D) m) (x : Fin m → ℝ),
    RelCWComplex.map (C := (Set.univ : Set K)) m (e.cellIndex m j) x =
      e.map (RelCWComplex.map (C := (Set.univ : Set D)) m j x))
  (h₀ : C 0 = e.imageSubcomplex)

def chartedGraphAt S
    (hS : S = e.imageSubcomplex) : Hom (originalGraph D) (subcomplexGraph S) :=
  hS.symm ▸ e.graphHom hchart

def chartedCellsAt S
    (hS : S = e.imageSubcomplex) m :
    RelCWComplex.cell (Set.univ : Set D) m ≃ RelCWComplex.cell (S : Set K) m :=
  hS.symm ▸ e.imageCellEquiv m

theorem chartedGraphAt_injective_V S
    hS : Function.Injective (chartedGraphAt D K e hchart S hS).onV := by
  subst S
  exact e.graphHom_injective_V hchart

theorem chartedGraphAt_injective_E S
    hS : Function.Injective (chartedGraphAt D K e hchart S hS).onE := by
  subst S
  exact e.graphHom_injective_E hchart

theorem chartedWordAt_spec S
    hS j :
    (subcomplexCellBoundary S (chartedCellsAt D K e S hS 2 j)).Homotopic
      ((fixedGraphWord D j).map (chartedGraphAt D K e hchart S hS)).boundaryMap := by
  subst S
  exact e.fixedGraphWord_transport hchart j

def chartedInitialGraph : Hom (originalGraph D) (subcomplexGraph (C 0)) :=
  chartedGraphAt D K e hchart _ h₀

def chartedInitialCells m :
    RelCWComplex.cell (Set.univ : Set D) m ≃ RelCWComplex.cell (C 0 : Set K) m :=
  chartedCellsAt D K e _ h₀ m

theorem chartedInitialGraph_injective_E : Function.Injective (chartedInitialGraph D K C e hchart h₀).onE :=
  chartedGraphAt_injective_E D K e hchart _ h₀

theorem chartedInitialWord_spec j :
    (subcomplexCellBoundary _ (chartedInitialCells D K C e h₀ 2 j)).Homotopic
      ((fixedGraphWord D j).map (chartedInitialGraph D K C e hchart h₀)).boundaryMap :=
  chartedWordAt_spec D K e hchart _ h₀ j

def chartedInitialChoices : Choices C :=
  seededChoices K C
    (fun j => (fixedGraphWord D ((chartedInitialCells D K C e h₀ 2).symm j)).map
      (chartedInitialGraph D K C e hchart h₀))
    fun j => by simpa only [Equiv.apply_symm_apply] using
      chartedInitialWord_spec D K C e hchart h₀ ((chartedInitialCells D K C e h₀ 2).symm j)

theorem chartedInitialChoices_old j :
    (chartedInitialChoices D K C e hchart h₀).cellWord 0 (chartedInitialCells D K C e h₀ 2 j) =
      (fixedGraphWord D j).map (chartedInitialGraph D K C e hchart h₀) := by
  simp [seededChoices_zero]

def chartedFixedPresChainFS
    (hkill : ∀ i : Fin n, Whitehead.KillsPi2
      (⟨Set.inclusion (hC (show i.castSucc ≤ i.succ from Nat.le_succ i.val)),
        continuous_inclusion _⟩ : C((C i.castSucc : Set K), (C i.succ : Set K)))) :
    PresChainFS (fixedRelators D T) n := by
  letI : Choices C := chartedInitialChoices D K C e hchart h₀
  let g := chartedInitialGraph D K C e hchart h₀
  let htree := SpanningTree.exists_extension g
    (graph_connected K C hC hconn 0) T.root T
    (chartedGraphAt_injective_V D K e hchart _ h₀)
    (chartedInitialGraph_injective_E D K C e hchart h₀)
  let U := Classical.choose htree
  have hU := (Classical.choose_spec htree).2
  letI : TreeChoice K C := seededTreeChoice K C U
  have ht : ∀ a, (chainTree K C hC hconn 0).isTree (g.onE a) ↔ T.isTree a := by
    rwa [chainTree_zero K C hC hconn U rfl]
  exact fixedPresChainFS D K C hC hconn T g
    (chartedInitialGraph_injective_E D K C e hchart h₀)
    (chartedInitialCells D K C e h₀ 2).toEmbedding
    (chartedInitialChoices_old D K C e hchart h₀) ht hkill

end FiniteChains.ClassicalCW.ChainWords

namespace Whitehead
open FiniteChains FiniteChains.ClassicalCW FiniteChains.ClassicalCW.ChainWords
open Set Topology
open scoped Classical
variable (K : TwoComplex) (T : Comb.SpanningTree (originalGraph K))

theorem fixedPresChainFS_of_hasChain   (h : HasChain K n finite) :
    Nonempty (PresChainFS (fixedRelators K T) n) := by
  obtain ⟨L, C, e, he, _hfin, hconn, hstep⟩ := h
  let f := initialCellEmbedding (C 0) e he
  let L' := f.recharacterizedComplex
  let C' i  := f.recharacterizedSubcomplex (C i)
  let f'  := f.recharacterizedEmbedding
  exact ⟨chartedFixedPresChainFS K L' C' (Fin.monotone_iff_le_succ.mpr fun i => (hstep i).choose) hconn T f' f.recharacterizedEmbedding_characteristic (by
    apply SetLike.coe_injective
    exact (initialCellEmbedding_range _ e he).symm) fun i => (hstep i).choose_spec.2⟩

end Whitehead

end
end
namespace FiniteChains.ClassicalCW
open ClassicalSkeletonAttachment ClassicalGraphModel RelativeAttachment PresModel Set Topology
open scoped Classical unitInterval ContinuousMap
/-! The fixed presentation used for necessity has an actual homotopy
equivalence with the original CW space. Its words and tree are independent
of every ambient chain, and the only stabilization is one filled loop.
Unverified source. -/

variable (K : Whitehead.TwoComplex) (T : Comb.SpanningTree (originalGraph K))

def fixedGraphAttaching :
    C(BoundaryFamily (RelCWComplex.cell (Set.univ : Set K) 2) (Fin 2 → ℝ),
      DiskAttachment (originalGraphAttaching K)) :=
  (skeletonAsDiskAttachment Set.univ 1).toContinuousMap.comp
    (skeletonAttachingMap Set.univ 2)

def fixedGraphWordAttaching :
    C(BoundaryFamily (RelCWComplex.cell (Set.univ : Set K) 2) (Fin 2 → ℝ),
      DiskAttachment (originalGraphAttaching K)) :=
  ⟨fun a => (fixedGraphWord K a.1).boundaryMap a.2,
    continuous_sigma fun j => (fixedGraphWord K j).boundaryMap.continuous⟩

def fixedGraphAttachingHomotopy : (fixedGraphAttaching K).Homotopy (fixedGraphWordAttaching K) := by
  let H j := Classical.choice (fixedGraphWord_spec K j)
  exact .sigma H

def fixedGraphWordDiskEquiv : K ≃ₕ DiskAttachment (fixedGraphWordAttaching K) :=
  ((originalAsDiskAttachment K).toHomotopyEquiv.trans
    (diskAttachmentBaseChangeHomotopyEquiv (skeletonAttachingMap (Set.univ : Set K) 2)
      (skeletonAsDiskAttachment (Set.univ : Set K) 1).toHomotopyEquiv)).trans
        (diskAttachingHomotopyEquiv _ _ (fixedGraphAttachingHomotopy K))

def fixedGraphCollapse : DiskAttachment (originalGraphAttaching K) ≃ₕ
    ClassicalGraphModel.Rose (Comb.SpanningTree.NonTree T) := by
  letI := zeroSkeleton_discrete (X := K)
  exact graphRoseHomotopyEquiv (originalGraphAttaching K) (originalGraphAttaching K).continuous T

def fixedRoseAttaching :
    C(BoundaryFamily (RelCWComplex.cell (Set.univ : Set K) 2) (Fin 2 → ℝ),
      ClassicalGraphModel.Rose (Comb.SpanningTree.NonTree T)) :=
  (fixedGraphCollapse K T).toFun.comp (fixedGraphWordAttaching K)

def fixedRoseDiskEquiv : K ≃ₕ DiskAttachment (fixedRoseAttaching K T) :=
  (fixedGraphWordDiskEquiv K).trans
    (diskAttachmentBaseChangeHomotopyEquiv _ (fixedGraphCollapse K T))

def fixedCanonicalWords : FixedRel K → List (FixedGen K T × Bool) :=
  presCanonicalWords (fixedRelators K T) (Sum.inr PUnit.unit)

theorem fixedCanonicalWords_ne_nil j : fixedCanonicalWords K T j ≠ [] :=
  presCanonicalWords_ne_nil _ _ _

theorem fixedCanonicalWords_mk j :
    FreeGroup.mk (fixedCanonicalWords K T j) = fixedRelators K T j := mk_presCanonicalWords _ _ _

def fixedStabilizedBoundary (j : FixedRel K) :
    C(UnitBoundary (Fin 2 → ℝ), ClassicalGraphModel.Rose (FixedGen K T)) :=
  (StabilizedDiskPresentation.attaching (fixedRoseAttaching K T)).comp
    (⟨fun a => ⟨j, a⟩, by
      exact continuous_sigmaMk («σ» := fun _  => _) (i := j)⟩ :
        C(UnitBoundary _, BoundaryFamily _ (Fin 2 → ℝ)))

def fixedCanonicalAttachingHomotopy :
    (StabilizedDiskPresentation.attaching (fixedRoseAttaching K T)).Homotopy
      (classicalPresWordAttaching (fixedCanonicalWords K T) (fixedCanonicalWords_ne_nil K T)) := by
  let H j := Classical.choice (by
    cases j with
    | inl j =>
        letI := zeroSkeleton_discrete (X := K)
        let W := (fixedGraphWord K j).eraseTree (originalGraphAttaching K) T
        have H₀ := (fixedGraphWord K j).collapse_homotopic_eraseTree
          (originalGraphAttaching K) (originalGraphAttaching K).continuous T
        have H₁ := H₀.trans (boundaryWords_homotopic_classicalWord W)
        have H := (ContinuousMap.Homotopic.refl (diskRoseMap
          (Sum.inl : Comb.SpanningTree.NonTree T → FixedGen K T))).comp H₁
        erw [classicalRoseWordBoundary_map] at H
        have he : FreeGroup.mk (W.loopWord.map (fun p => ((Sum.inl p.1 : FixedGen K T), p.2))) =
            FreeGroup.mk (fixedCanonicalWords K T (Sum.inl j)) := by
          erw [fixedCanonicalWords_mk]
          change FreeGroup.map Sum.inl (FreeGroup.mk W.loopWord) = _
          erw [BoundaryWords.eraseTree_mk]
          rfl
        exact H.trans ((classicalRoseWordBoundary_homotopic_of_mk_eq he).trans
          (classicalPresWordAttaching_homotopic_read (fixedCanonicalWords K T) (Sum.inl j)
            (fixedCanonicalWords_ne_nil K T)).symm)
    | inr u =>
        cases u
        have H := (ContinuousMap.Homotopic.refl (diskRoseMap
          (Sum.inr : PUnit → FixedGen K T))).comp dummyCircleBoundaryHomeomorph_homotopic_word
        erw [classicalRoseWordBoundary_map] at H
        have he : FreeGroup.mk ([(PUnit.unit, true)].map
            (fun p => ((Sum.inr p.1 : FixedGen K T), p.2))) =
            FreeGroup.mk (fixedCanonicalWords K T (Sum.inr PUnit.unit)) :=
          (fixedCanonicalWords_mk K T (Sum.inr PUnit.unit)).symm
        exact H.trans ((classicalRoseWordBoundary_homotopic_of_mk_eq he).trans
          (classicalPresWordAttaching_homotopic_read (fixedCanonicalWords K T) (Sum.inr PUnit.unit)
            (fixedCanonicalWords_ne_nil K T)).symm) : (fixedStabilizedBoundary K T j).Homotopic
      (classicalPresCellBoundary (fixedCanonicalWords K T) j (fixedCanonicalWords_ne_nil K T)))
  exact .sigma H

def fixedClassicalPresWordDiskEquiv : K ≃ₕ
    ClassicalPresWordDisks _ (fixedCanonicalWords_ne_nil K T) :=
  ((fixedRoseDiskEquiv K T).trans (StabilizedDiskPresentation.homotopyEquiv _)).trans
    (diskAttachingHomotopyEquiv _ _ (fixedCanonicalAttachingHomotopy K T))

def fixedCanonicalRealizationEquiv : K ≃ₕ Comb.orderNerveRealization (PresPos (fixedCanonicalWords K T)) :=
  (fixedClassicalPresWordDiskEquiv K T).trans
    (presClassicalDiskComparison _ _).symm

end FiniteChains.ClassicalCW
namespace FiniteChains.ClassicalCW
open RelativeAttachment ClassicalGraphModel PresModel
open scoped Classical unitInterval Topology
/-! Every original connected two-dimensional CW complex has an actual
homotopy equivalence to the canonical nonempty-word presentation model.
The generators are its non-tree edges plus one fresh filled circle; the
relators are its original two-cells plus the filling of that circle.
No finite-cell or acyclicity assumption is used. Pending verification. -/

variable (K : Whitehead.TwoComplex)

abbrev CanonicalGen := OriginalRoseGen K ⊕ PUnit
abbrev CanonicalRel := OriginalRoseRel K ⊕ PUnit

def canonicalDummy : CanonicalGen K := Sum.inr PUnit.unit

def canonicalRelators : CanonicalRel K → FreeGroup (CanonicalGen K)
  | Sum.inl j => FreeGroup.map Sum.inl (originalRelators K j)
  | Sum.inr _ => FreeGroup.of (canonicalDummy K)

/-- This is literally the selector used by the presentation-chain
construction, including its final cancelling pair. -/
def canonicalWords : CanonicalRel K → List (CanonicalGen K × Bool) :=
  presCanonicalWords (canonicalRelators K) (canonicalDummy K)

theorem canonicalWords_ne_nil j : canonicalWords K j ≠ [] :=
  presCanonicalWords_ne_nil _ _ j

theorem canonicalWords_mk j :
    FreeGroup.mk (canonicalWords K j) = canonicalRelators K j :=
  mk_presCanonicalWords _ _ j

def stabilizedOriginalCellBoundary (j : CanonicalRel K) :
    C(UnitBoundary (Fin 2 → ℝ), ClassicalGraphModel.Rose (CanonicalGen K)) :=
  (StabilizedDiskPresentation.attaching (originalRoseWordAttaching K)).comp
    ⟨Sigma.mk (β := fun _ : CanonicalRel K => UnitBoundary _) j,
      by exact continuous_sigmaMk⟩

/-- Disjoint-union topology assembles all the actual circle homotopies;
the original cell family is allowed to be infinite. -/
def originalCanonicalAttachingHomotopy :
    (StabilizedDiskPresentation.attaching (originalRoseWordAttaching K)).Homotopy
      (classicalPresWordAttaching (canonicalWords K) (canonicalWords_ne_nil K)) := by
  let H (j : CanonicalRel K) := Classical.choice (by
    cases j with
    | inl j => let f : OriginalRoseGen K → CanonicalGen K := Sum.inl
               have H := (ContinuousMap.Homotopic.refl (diskRoseMap f)).comp
                 (boundaryWords_homotopic_classicalWord (originalRoseWords K j))
               rw [classicalRoseWordBoundary_map] at H
               have he : FreeGroup.mk (((originalRoseWords K j).loopWord).map (fun p => (f p.1, p.2))) =
                   FreeGroup.mk (canonicalWords K (Sum.inl j)) := by
                 calc
                   _ = canonicalRelators K (Sum.inl j) := rfl
                   _ = _ := (canonicalWords_mk K (Sum.inl j)).symm
               have Hword := classicalRoseWordBoundary_homotopic_of_mk_eq he
               have Hcanonical := classicalPresWordAttaching_homotopic_read
                 (canonicalWords K) (Sum.inl j) (canonicalWords_ne_nil K)
               exact H.trans (Hword.trans Hcanonical.symm)
    | inr u => cases u
               let f : PUnit → CanonicalGen K := Sum.inr
               have H := (ContinuousMap.Homotopic.refl (diskRoseMap f)).comp
                 dummyCircleBoundaryHomeomorph_homotopic_word
               rw [classicalRoseWordBoundary_map] at H
               have he : FreeGroup.mk ([(PUnit.unit, true)].map (fun p => (f p.1, p.2))) =
                   FreeGroup.mk (canonicalWords K (Sum.inr PUnit.unit)) :=
                 (canonicalWords_mk K (Sum.inr PUnit.unit)).symm
               have Hword := classicalRoseWordBoundary_homotopic_of_mk_eq he
               have Hcanonical := classicalPresWordAttaching_homotopic_read
                 (canonicalWords K) (Sum.inr PUnit.unit) (canonicalWords_ne_nil K)
               exact H.trans (Hword.trans Hcanonical.symm) : (stabilizedOriginalCellBoundary K j).Homotopic
      (classicalPresCellBoundary (canonicalWords K) j (canonicalWords_ne_nil K)))
  exact .sigma H

/-- The original space itself, with no replacement hypothesis, is
homotopy equivalent to the literal canonical rose-and-word-disks model. -/
def originalClassicalPresWordDiskEquiv :
    ContinuousMap.HomotopyEquiv K
      (ClassicalPresWordDisks _
        (presCanonicalWords_ne_nil (canonicalRelators K) (canonicalDummy K))) :=
  ((originalWordDiskHomotopyEquiv K).trans
    (StabilizedDiskPresentation.homotopyEquiv _)).trans
      (diskAttachingHomotopyEquiv
        (StabilizedDiskPresentation.attaching _)
        (classicalPresWordAttaching _ (canonicalWords_ne_nil K))
        (originalCanonicalAttachingHomotopy K))

def originalCanonicalRealizationEquiv :
    ContinuousMap.HomotopyEquiv K (Comb.orderNerveRealization (PresPos (canonicalWords K))) :=
  (originalClassicalPresWordDiskEquiv K).trans
    (presClassicalDiskComparison _ (canonicalWords_ne_nil K)).symm

theorem canonicalGen_finite (hK : Whitehead.FiniteCells K) : Finite (CanonicalGen K) := by
  letI := originalRoseGen_finite K hK
  infer_instance

theorem canonicalRel_finite (hK : Whitehead.FiniteCells K) : Finite (CanonicalRel K) := by
  letI := originalRoseRel_finite K hK
  infer_instance

end FiniteChains.ClassicalCW
namespace Whitehead
open FiniteChains FiniteChains.ClassicalCW FiniteChains.PresModel
open scoped Classical
/-! The original necessity direction, with one fixed presentation chosen
before any chain length or ambient CW complex. The result is an actual
regular topological cover of the original space. Unverified source. -/
theorem hasAcyclicRegularCover_of_chains (K : TwoComplex)
    (h : ∀ n : ℕ, 1 ≤ n → HasChain K n false) : HasAcyclicRegularCover K := by
  let T := originalGraphTree K
  let w := fixedCanonicalWords K T
  let hpos : ∀ j, 0 < (w j).length :=
    fun j => List.length_pos_iff.mpr (fixedCanonicalWords_ne_nil K T j)
  let L := coveredPresentationTwoComplex w hpos
  let e  := fixedCanonicalRealizationEquiv K T
  exact hasAcyclicRegularCover_of_homotopyEquiv K L e (coveredPresentation_hasAcyclicRegularCover_of_presChains w hpos
      _ (fixedCanonicalWords_mk K T)
      (by
        intro n
        cases n with
        | zero =>
            obtain ⟨L, C, e, he, hf, hc, _hs⟩ := h 1 le_rfl
            apply fixedPresChainFS_of_hasChain K T 
            refine ⟨L, _, e, he, hf, (fun _ => hc 0), ?_⟩
            simp
        | succ n => exact fixedPresChainFS_of_hasChain K T (h _ (Nat.succ_pos n))))

end Whitehead
section
/-! The actual relative disk models turn an algebraic presentation chain
into a chain retaining the original CW cells. The only initial comparison
input is a homotopy equivalence of spaces; no homeomorphism of the original
CW structure with a canonical presentation model is required. -/

noncomputable section
namespace FiniteChains.PresModel
open Comb RelativeAttachment
open scoped Classical

variable {α J : ℕ → Type}

def successiveEmbedding (f : ∀ i, α i ↪ α (i + 1)) i j (hij : i ≤ j) : α i ↪ α j :=
  Nat.leRecOn  hij
    (fun {k} e => e.trans (f k)) (Function.Embedding.refl _)

variable [∀ i, DecidableEq (α i)]
  (w : ∀ i, J i → List (α i × Bool))
  (e : ∀ i, PresWordEmbedding (w i) (w (i + 1)))
  (ρ : ∀ i, J i → FreeGroup (α i))
  (hw : ∀ i j, FreeGroup.mk (w i j) = ρ i j)
  (hpos : ∀ i j, 0 < (w i j).length)

/-- This produces the challenge's original-cell-preserving HasChain on
the supplied K, including a genuinely finite ambient complex when asked. -/
theorem original_hasChain_of_word_embeddings (K : Whitehead.TwoComplex)
    (e₀ : ContinuousMap.HomotopyEquiv
      (ClassicalPresWordDisks _ fun j => List.length_pos_iff.mp (hpos 0 j)) K)
    n
    (hp : ∀ i, i < n → (∃ a : α _, a ∉ Set.range (e i).gen) ∨
      ∃ j : J _, j ∉ Set.range (e i).cell)
    (hz : ∀ i, i < n → ∀ c : PresGroup _ × J i →₀ ℤ,
      Comb.bdry2 (univCover _) c = 0 →
      Finsupp.mapDomain (Prod.map ((e i).groupHom _ _ (hw i) (hw _))
        (e i).cell) c = 0)
    finite
    (hfin : finite = true → Whitehead.FiniteCells K ∧ Finite (α n) ∧ Finite (J n)) :
    Whitehead.HasChain K n finite := by
  let hne i j := List.length_pos_iff.mp (hpos i j)
  let M i := (e i).classicalDiskExtension (hne i) (hne _)
  apply Whitehead.hasChain_of_diskExtensionModels M K e₀ n ?_ ?_ finite ?_
  · intro i hi
    rcases hp i hi with ⟨a, ha⟩ | ⟨j, hj⟩
    · exact Or.inl ((e i).classicalDiskExtension_nonempty_of_generator
        _ _ a ha)
    · exact Or.inr ((e i).classicalDiskExtension_nonempty_of_relator
        _ _ j hj)
  · intro i hi
    apply ((e i).classicalWordDiskMap_killsPi2_iff _ _).mpr
    exact ((e i).killsPi2_iff_univCover (hpos i) (hpos _)
      _ _ _ _).mpr (hz i hi)
  · intro hf
    obtain ⟨hK, hA, hJ⟩ := hfin hf
    refine ⟨hK, ?_⟩
    intro i hi
    letI  := Finite.of_injective
      _
      (successiveEmbedding (fun i => (e i).gen) _ n hi).injective
    letI  := Finite.of_injective
      _
      (successiveEmbedding (fun i => (e i).cell) _ n hi).injective
    exact (e i).classicalDiskExtension_finite _ _

end FiniteChains.PresModel

namespace FiniteChains.PresChainFS
open PresModel
open scoped Classical

variable {A C : Type} {core : C → FreeGroup A} {n : ℕ} (c : PresChainFS core n)

def stageWordDisks i (a : c.gen i) : Type :=
  letI := c.decGen i
  ClassicalPresWordDisks _ (presCanonicalWords_ne_nil (c.rel i) a)

instance stageWordDisks_topology i a : TopologicalSpace (c.stageWordDisks i a) := by
  unfold stageWordDisks
  infer_instance

theorem hasOriginalTopologicalChain (K : Whitehead.TwoComplex) a
    (e₀ : ContinuousMap.HomotopyEquiv (c.stageWordDisks 0 a) K)
    (hp : ∀ i, i < n → (∃ b : c.gen _, b ∉ Set.range (c.genIncl i)) ∨
      ∃ j : c.cell _, j ∉ Set.range (c.cellIncl i))
    finite
    (hfin : finite = true → Whitehead.FiniteCells K ∧ Finite (c.gen n) ∧ Finite (c.cell n)) :
    Whitehead.HasChain K n finite := by
  letI  := c.decGen
  let f i : c.gen i ↪ _ := ⟨c.genIncl i, c.genIncl_injective i⟩
  let g i : c.cell i ↪ _ := ⟨c.cellIncl i, c.cellIncl_injective i⟩
  exact original_hasChain_of_word_embeddings
    _
    (canonicalPresentationStep c.rel f g c.rel_incl a) c.rel
    (fun i => mk_presCanonicalWords _ _)
    (fun i => presCanonicalWords_positive _ _)
    K e₀ n hp c.zero_pi2 finite hfin

end FiniteChains.PresChainFS

end
end
namespace FiniteChains.Comb.TopChainFS
open SpanningTree
open scoped Classical
/-! Collapse a chain along compatible spanning trees, preserving the
initial tree literally and retaining strictness from fresh loops/faces.
The final topology comparison is displayed as an explicit input here;
it is not claimed to be constructed by this file. Pending Lean check. -/

variable {K : Complex2} {n : ℕ} (c : TopChainFS K n)
  (T₀ : SpanningTree (c.X 0))

def stageTree i : SpanningTree (c.X i) :=
  Nat.rec T₀ (fun i U =>
    (exists_extension _ (c.conn _) U.root U
      (c.incV i) (c.incE i)).choose) i

theorem stageTree_compatible i e :
    (c.stageTree T₀ _).isTree ((c.inc i).onE e) ↔
      (c.stageTree T₀ i).isTree e :=
  (exists_extension _ (c.conn _) (c.stageTree T₀ i).root
    _ (c.incV i) (c.incE i)).choose_spec.2 e

def treePresentationTopChain : PresChainTopFS (treeRel T₀) n where
  gen i := NonTree _
  cell i := (c.X i).F
  decGen _ := inferInstance
  rel i := treeRel _
  genIncl i := nonTreeIncl _
  genIncl_injective i := nonTreeIncl_injective _ (c.incE i)
  cellIncl i := (c.inc i).onF
  cellIncl_injective := c.incF
  rel_incl i := treeRel_onF _
  baseGen := id
  baseGen_injective := Function.injective_id
  baseCell := id
  baseCell_injective := Function.injective_id
  rel_base j := by
    change treeRel T₀ j = FreeGroup.map id _
    simp
  zero_pi2 i hi := zeroPi2_presInclHom_of_zeroPi2
    (c.stageTree_compatible T₀ i) (c.incE i) (c.zero_pi2 i hi)

def treePresentationChain : PresChainFS (treeRel T₀) n :=
  (c.treePresentationTopChain T₀).toPresChainFS

/-- All stages and their vanishing maps are now actual relative word-disk
extensions. Only the initial topological comparison remains to instantiate. -/
theorem hasOriginalChain_of_initial_tree_comparison (X : Whitehead.TwoComplex)
    (a : NonTree T₀)
    (e₀ : ContinuousMap.HomotopyEquiv
      (PresModel.ClassicalPresWordDisks (PresModel.presCanonicalWords (treeRel T₀) a)
        (PresModel.presCanonicalWords_ne_nil (treeRel T₀) a)) X)
    (hp : ∀ i, i < n → FreshLoopOrFace (c.inc i)) :
    Whitehead.HasChain X n false :=
  (c.treePresentationChain T₀).hasOriginalTopologicalChain X a e₀
    (fun i hi => nonTree_or_face_fresh (c.stageTree_compatible T₀ i) (hp i hi)) false (by simp)

end FiniteChains.Comb.TopChainFS
namespace FiniteChains.Comb.OrderTriangleWords
open RelativeAttachment ClassicalGraphModel PresModel SpanningTree OrderTriangleAttachment OrderEdgeAttachment CategoryTheory
open scoped Classical unitInterval Topology ContinuousMap
section
/-! The canonical presentation of a strict order complex is an actual
homotopy model of its realization. The prescribed spanning tree is
transported to the literal interval graph without changing edge labels.
Pending the final Lean verification. -/

variable (P : Type) [PartialOrder P]

local instance : DiscreteTopology (Vertices P) :=
  ClassicalCW.zeroSkeleton_discrete 

theorem graph_germSrc g :
    germSrc (graphSrc (graphAttaching P)) (graphTgt (graphAttaching P)) g =
      vertexEquiv P (germSrc (strictOrderCx P).src (strictOrderCx P).tgt g) := by
  rcases g with ⟨e, b⟩
  cases b <;> simp  [graphAttaching_source, graphAttaching_target] <;> rfl

theorem graph_germTgt g :
    germTgt (graphSrc (graphAttaching P)) (graphTgt (graphAttaching P)) g =
      vertexEquiv P (germTgt (strictOrderCx P).src (strictOrderCx P).tgt g) := by
  rcases g with ⟨e, b⟩
  cases b <;> simp  [graphAttaching_source, graphAttaching_target] <;> rfl

variable (T : SpanningTree (strictOrderCx P))

/-- Only the vertex names change. In particular the non-tree edge type
is definitionally the prescribed type `NonTree T`. -/
def graphTree : SpanningTree (graphCx (graphAttaching P)) where
  root := vertexEquiv P T.root
  ht v := T.ht ((vertexEquiv P).symm v)
  isTree := T.isTree
  up v hv := T.up ((vertexEquiv P).symm v) (by
    grind)
  ht_root := by simpa using T.ht_root
  ht_eq_zero := by
    intro v hv
    simpa using
      congrArg (vertexEquiv P) (T.ht_eq_zero _ hv)
  up_src := by
    intro v hv
    erw [graph_germSrc, T.up_src, Equiv.apply_symm_apply]
  up_ht := by
    intro v hv
    erw [graph_germTgt, Equiv.symm_apply_apply]
    exact T.up_ht _ _
  isTree_iff := by
    intro e
    constructor
    · intro he
      obtain ⟨v, hv, he⟩ := (T.isTree_iff e).mp he
      refine ⟨vertexEquiv P v, fun h => hv ((vertexEquiv P).injective h), ?_⟩
      simpa only [Equiv.symm_apply_apply] using he
    · rintro ⟨v, hv, he⟩
      refine (T.isTree_iff e).mpr ⟨(vertexEquiv P).symm v, ?_, he⟩
      intro h
      apply hv
      simpa only [Equiv.apply_symm_apply] using congrArg (vertexEquiv P) h

theorem graphTree_pathWord (l : List (StrictOrdEdge P × Bool)) :
    pathWord (graphTree P T) l = pathWord T l := rfl

def collapsedWords (t : StrictOrdTri P) : BoundaryWords (roseAttaching (NonTree T)) :=
  (words P t).eraseTree _ (graphTree P T)

def oneSkeletonRoseEquiv : OneSkeleton P ≃ₕ ClassicalGraphModel.Rose (NonTree T) :=
  (graphHomeomorph P).symm.toHomotopyEquiv.trans
    (graphRoseHomotopyEquiv _ (graphAttaching P).continuous (graphTree P T))

def collapsedAttaching :
    C(BoundaryFamily (StrictOrdTri P) (Fin 2 → ℝ), ClassicalGraphModel.Rose (NonTree T)) :=
  (oneSkeletonRoseEquiv P T).toFun.comp (triangleAttaching P)

def collapsedCellBoundary (t : StrictOrdTri P) :
    C(UnitBoundary (Fin 2 → ℝ), ClassicalGraphModel.Rose (NonTree T)) :=
  (collapsedAttaching P T).comp
    ⟨Sigma.mk (β := fun _ : StrictOrdTri P => UnitBoundary _) t,
      by exact continuous_sigmaMk⟩

variable (a : NonTree T)

def collapsedAttachingCanonicalHomotopy :
    (collapsedAttaching P T).Homotopy
      (classicalPresWordAttaching (presCanonicalWords (treeRel T) a)
        (presCanonicalWords_ne_nil (treeRel T) a)) := by
  let H (t : StrictOrdTri P) := Classical.choice
    (by
      have he : FreeGroup.mk (collapsedWords P T t).loopWord =
          FreeGroup.mk (presCanonicalWords (treeRel T) a t) :=
        (by
          change FreeGroup.mk ((words P t).eraseTree (graphAttaching P) (graphTree P T)).loopWord = _
          rw [BoundaryWords.eraseTree_mk, graphTree_pathWord, words_loopWord]
          rfl : FreeGroup.mk (collapsedWords P T t).loopWord = treeRel T t).trans (mk_presCanonicalWords (treeRel T) a t).symm
      exact (by
        have H := (ContinuousMap.Homotopic.refl
          (graphRoseHomotopyEquiv (graphAttaching P) (graphAttaching P).continuous
            (graphTree P T)).toFun).comp (graphBoundary_homotopic_words P t)
        exact H.trans ((words P t).collapse_homotopic_eraseTree
          (graphAttaching P) (graphAttaching P).continuous (graphTree P T)) : (collapsedCellBoundary P T t).Homotopic (collapsedWords P T t).boundaryMap).trans
        ((boundaryWords_homotopic_classicalWord (collapsedWords P T t)).trans
          ((classicalRoseWordBoundary_homotopic_of_mk_eq he).trans
            (classicalPresWordAttaching_homotopic_read (presCanonicalWords (treeRel T) a) t
              (presCanonicalWords_ne_nil (treeRel T) a)).symm)) : (collapsedCellBoundary P T t).Homotopic
      (classicalPresCellBoundary (presCanonicalWords (treeRel T) a) t
        (presCanonicalWords_ne_nil (treeRel T) a)))
  exact .sigma H

/-- The comparison uses the actual CW attaching maps of every triangle,
not a homology or fundamental-group surrogate for a homotopy equivalence. -/
def canonicalTreeDiskRealizationEquiv [Nonempty P] [(nerve P).HasDimensionLE 2]
    (hP : IsConnected (orderCx P)) :
    ClassicalPresWordDisks _
      (presCanonicalWords_ne_nil (treeRel T) a) ≃ₕ orderNerveRealization P :=
  (((triangleAttachmentRealizationHomeomorph P hP).symm.toHomotopyEquiv.trans
    (diskAttachmentBaseChangeHomotopyEquiv _
      (oneSkeletonRoseEquiv P T))).trans
    (diskAttachingHomotopyEquiv (collapsedAttaching P T)
      _
      (collapsedAttachingCanonicalHomotopy P T a))).symm

end
end FiniteChains.Comb.OrderTriangleWords
