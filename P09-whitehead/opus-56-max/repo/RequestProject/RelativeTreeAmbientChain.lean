module

public import RequestProject.AcyclicPresentationRelativeCellChains
public import RequestProject.ClassicalCWCanonicalPresentation

@[expose] public noncomputable section

universe v u
namespace FiniteChains.Comb.RelativeTreeAmbientChain
open SpanningTree RelativeNormalForm RelativeTreeExtension
open scoped Classical
/-! The actual acyclic-core ambient construction lifted back from its
spanning-tree presentation to the original combinatorial complex. All
original vertices, edges, and faces remain literal old cells. Pending
final Lean verification. -/

variable {D : Complex2} (T : SpanningTree D) {n : ℕ}
  (c : AmbientChain (treeRel T) n)

def stageEdges : ℕ → Type
  | 0 => D.E
  | _ + 1 => D.E ⊕ c.extraGen

def stageSource : ∀ i, stageEdges T c i → D.V
  | 0 => D.src
  | _ + 1 => source T

def stageTarget : ∀ i, stageEdges T c i → D.V
  | 0 => D.tgt
  | _ + 1 => target T

def stageBase : ∀ i, c.chainCell i → D.V
  | 0 => D.base
  | _ + 1 => Sum.elim D.base (fun _ => T.root)

def stageAttaching : ∀ i, c.chainCell i → List (stageEdges T c i × Bool)
  | 0 => D.att
  | i + 1 => Sum.elim (fun f => oldPath (D.att f))
      (fun s => readWord T (restrictedExtra c.rel (c.stage i) s).toWord)

/-- Keep the face family definitionally equal to the ambient chain's
family also at a variable index; this avoids transporting face labels. -/
def stages (i : ℕ) : Complex2 where
  V := D.V
  E := stageEdges T c i
  F := c.chainCell i
  src := stageSource T c i
  tgt := stageTarget T c i
  base := stageBase T c i
  att := stageAttaching T c i
  att_isLoop := by
    cases i with
    | zero => exact D.att_isLoop
    | succ i => exact (complex T _).att_isLoop

def trees : ∀ i, SpanningTree (stages T c i)
  | 0 => T
  | i + 1 => tree T (restrictedExtra c.rel (c.stage i))

def inclusions : ∀ i, Hom (stages T c i) (stages T c (i + 1))
  | 0 => oldInclusion T (restrictedExtra c.rel (c.stage 0))
  | i + 1 => inclusion T (restrictedExtra c.rel (c.stage i))
      (restrictedExtra c.rel (c.stage (i + 1))) (labelIncl (c.mono i)) (fun _ => rfl)

theorem inclusions_V (i : ℕ) : Function.Injective (inclusions T c i).onV := by
  cases i <;> exact Function.injective_id

theorem inclusions_E (i : ℕ) : Function.Injective (inclusions T c i).onE := by
  cases i
  · exact Sum.inl_injective
  · exact Function.injective_id

theorem inclusions_F (i : ℕ) : Function.Injective (inclusions T c i).onF := by
  cases i with
  | zero => exact Sum.inl_injective
  | succ i =>
      exact c.chainCellIncl_injective (i + 1)

theorem trees_inclusions (i : ℕ) (e : (stages T c i).E) :
    (trees T c (i + 1)).isTree ((inclusions T c i).onE e) ↔
      (trees T c i).isTree e := by
  cases i <;> exact Iff.rfl

def generatorCoordinates : ∀ i, NonTree (trees T c i) ≃ c.chainGen i
  | 0 => Equiv.refl _
  | i + 1 => generatorEquiv T (restrictedExtra c.rel (c.stage i))

theorem relatorCoordinates (i : ℕ) (f : (stages T c i).F) :
    c.chainRel i f = FreeGroup.map (generatorCoordinates T c i)
      (treeRel (trees T c i) f) := by
  cases i with
  | zero => exact (FreeGroup.map.id _).symm
  | succ i =>
      exact (treeRel_equation T _ f).symm

def presentationCoordinates (i : ℕ) :
    Hom (presComplex (treeRel (trees T c i))) (c.cellComplex i) :=
  PresGeneratorRelabel.forward (generatorCoordinates T c i) _ _ (relatorCoordinates T c i)

def collapsedInclusion (i : ℕ) :
    Hom (presComplex (treeRel (trees T c i)))
      (presComplex (treeRel (trees T c (i + 1)))) :=
  presInclHom (nonTreeIncl (trees_inclusions T c i))
    (nonTreeIncl_injective (trees_inclusions T c i) (inclusions_E T c i))
    _ _ (inclusions T c i).onF (treeRel_onF (trees_inclusions T c i))

theorem presentationCoordinates_square (i : ℕ) :
    (presentationCoordinates T c (i + 1)).comp (collapsedInclusion T c i) =
      (c.cellInclusion i).comp (presentationCoordinates T c i) := by
  apply Hom.ext'
  · rfl
  · exact funext (fun a => by
    cases i with
    | zero => rfl
    | succ i => rcases a with ⟨a | z, ha⟩ <;> rfl)
  · cases i <;> rfl

theorem zeroPi2_inclusions (hinj : Function.Injective (expMatrix (treeRel T)))
    (i : ℕ) (hi : i < n + 1) : ZeroPi2 (inclusions T c i) := by
  apply zeroPi2_of_zeroPi2_presInclHom _ (inclusions_E T c i)
  exact zeroPi2_of_retraction_square _ _
    _ _
    _
    (PresGeneratorRelabel.backward_forward_V _ _ _ _)
    (PresGeneratorRelabel.backward_forward_E _ _ _ _)
    (PresGeneratorRelabel.backward_forward_F _ _ _ _)
    (presentationCoordinates_square T c i) (c.cellInclusion_zero hinj i hi)

theorem first_inclusion_pi1Trivial : Pi1Trivial (inclusions T c 0) := by
  apply pi1Trivial_of_pi1Trivial_presInclHom _ (inclusions_E T c 0)
  exact pi1Trivial_of_retraction_square _ _
    _ _
    _
    (PresGeneratorRelabel.backward_forward_V _ _ _ _)
    (PresGeneratorRelabel.backward_forward_E _ _ _ _)
    (PresGeneratorRelabel.backward_forward_F _ _ _ _)
    (presentationCoordinates_square T c 0) c.first_cellInclusion_pi1Trivial

theorem inclFrom_pi1Trivial : ∀ i, 1 ≤ i →
    Pi1Trivial (inclFrom (stages T c) (inclusions T c) i)
  | 0, hi => by omega
  | 1, _ => fun a p hp => first_inclusion_pi1Trivial T c a p hp
  | i + 2, _ => Pi1Trivial.comp_left (inclusions T c (i + 1))
      (inclFrom_pi1Trivial (i + 1) (by omega))

theorem proper (i : ℕ) (hi : i < n + 1) :
    (¬ Function.Surjective (inclusions T c i).onE) ∨
      (¬ Function.Surjective (inclusions T c i).onF) := by
  cases i with
  | zero =>
      left
      intro hs
      obtain ⟨e, he⟩ := hs (Sum.inr c.fresh)
      trivial
  | succ i =>
      rcases c.chain_proper _ hi with ⟨a, ha⟩ | ⟨f, hf⟩
      · exact False.elim (ha ⟨a, rfl⟩)
      · right
        intro hs
        exact hf (hs f)

def relativeChain (hinj : Function.Injective (expMatrix (treeRel T))) :
    RelativeCellChain (stages T c) (n + 1) where
  inc := inclusions T c
  incV := inclusions_V T c
  incE := inclusions_E T c
  incF := inclusions_F T c
  conn := by
    intro i
    cases i with
    | zero =>
        intro a b
        exact ⟨_,
          (isPath_revPath (T.treePath_isPath a)).append (T.treePath_isPath b)⟩
    | succ i => exact connected T _
  zero := zeroPi2_inclusions T c hinj
  pi1 := fun i hi _ => inclFrom_pi1Trivial T c i hi
  proper := proper T c

/-- An explicit relative chain over D itself, from the bijective
exponent boundary of its tree presentation. No cells of D are collapsed
in the resulting chain. -/
def actualRelativeChain (h : Function.Bijective (expMatrix (treeRel T))) (n : ℕ) :
    RelativeCellChain (stages T (actualAmbientChain (treeRel T) h n)) (n + 1) :=
  relativeChain T (actualAmbientChain (treeRel T) h n) h.1

end FiniteChains.Comb.RelativeTreeAmbientChain
namespace FiniteChains.Comb
open SpanningTree RelativeNormalForm RelativeTreeAmbientChain
open scoped Classical
/-! Unconditional relative chains over any acyclic combinatorial
two-complex with a spanning tree. All original cells and the full
fundamental-group data are retained. Pending final Lean verification. -/

variable {D : Complex2.{0}} (T : SpanningTree D) (hD : IsAcyclic D)

def acyclicRelativeStages (n : ℕ) : ℕ → Complex2 :=
  stages T (actualAmbientChain (treeRel T) (expMatrix_bijective_of_acyclic T hD) n)

def acyclicRelativeCellChain (n : ℕ) :
    RelativeCellChain (acyclicRelativeStages T hD n) (n + 1) :=
  actualRelativeChain T (expMatrix_bijective_of_acyclic T hD) n

@[simp] theorem acyclicRelativeStages_zero (n : ℕ) :
    acyclicRelativeStages T hD n 0 = D := rfl

end FiniteChains.Comb
namespace FiniteChains.Comb
open scoped Classical
section
/-! The actual regular-cover sufficiency construction in the cellular
category: build relative chains upstairs and descend their particular
maps. No finite-cell or spherical-generation premise remains. The
topological realization of this result is a separate bridge. Pending
final Lean verification. -/

variable {D K : Complex2} (T : SpanningTree D) (hD : IsAcyclic D)
  (p : Hom D K)

def regularCoverChainStages (n : ℕ) : ℕ → Complex2 :=
  (acyclicRelativeCellChain T hD n).desc p

def regularCoverChainInclusion (n i : ℕ) :
    Hom (regularCoverChainStages T hD p n i) (regularCoverChainStages T hD p n (i + 1)) :=
  (acyclicRelativeCellChain T hD n).descInc p i

@[simp] theorem regularCoverChainStages_zero (n : ℕ) :
    regularCoverChainStages T hD p n 0 = K := rfl

variable (hp : IsCovering p) {Q : Type v} [Group Q]
  (a : DeckAction D Q) (hr : IsRegular p a)
  (he : ∀ q e, p.onE (a.smulE q e) = p.onE e)
  (hf : ∀ q f, p.onF (a.smulF q f) = p.onF f)

/-- The actual descended inclusions form an arbitrary-length cellular
chain beginning literally at K. Strictness is regularCoverChain_proper. -/
def regularCoverTopChain (n : ℕ) : TopChainFS K (n + 1) where
  X := regularCoverChainStages T hD p n
  inc := regularCoverChainInclusion T hD p n
  incV := fun i => (acyclicRelativeCellChain T hD n).descInc_injective_V p i
  incE := fun i => (acyclicRelativeCellChain T hD n).descInc_injective_E p i
  incF := fun i => (acyclicRelativeCellChain T hD n).descInc_injective_F p i
  conn := fun i => (acyclicRelativeCellChain T hD n).desc_connected p hp T.root i
  base := Hom.id K
  baseV := Function.injective_id
  baseE := Function.injective_id
  baseF := Function.injective_id
  zero_pi2 := fun i hi => (acyclicRelativeCellChain T hD n).descInc_zeroPi2 p hp a hr he hf hD T.root i hi

end
end FiniteChains.Comb
section
/-! The actual descended chains have stronger strictness than a generic
cellular chain: a fresh loop or a fresh face at every step. Thus tree
collapse cannot erase their strict inclusions. Pending final Lean check. -/

noncomputable section
open scoped Classical
namespace FiniteChains.Comb
namespace RelativeCellChain
variable {c : ℕ → Complex2.{u}} {n : ℕ} (R : RelativeCellChain c n)
  {K : Complex2.{u}} (p : Hom (c 0) K)

theorem descInc_freshLoopOrFace (i : ℕ) (h : FreshLoopOrFace (R.inc i)) :
    FreshLoopOrFace (R.descInc p i) := by
  rcases h with ⟨e, hloop, he⟩ | ⟨f, hf⟩
  · left
    cases i with
    | zero =>
        let w : OffE (inclFrom c R.inc 1) := ⟨e, (fun d hd => he ⟨d, hd⟩)⟩
        refine ⟨Sum.inr w, ?_, ?_⟩
        · change pushV p _ _ =
            pushV p _ _
          grind
        · rintro ⟨d, hd⟩
          trivial
    | succ i =>
        let w : OffE (inclFrom c R.inc (i + 2)) := ⟨e, (fun d hd => he ⟨_, hd⟩)⟩
        refine ⟨Sum.inr w, ?_, ?_⟩
        · change pushV p _ _ =
            pushV p _ _
          grind
        · rintro ⟨d, hd⟩
          cases d with
          | inl d => trivial
          | inr d =>
              exact he ⟨d.val, PushoutRelativeCopies.pushE_eq_inr_imp p _ (R.inclE _)
                _ w hd⟩
  · right
    cases i with
    | zero =>
        refine ⟨Sum.inr ⟨f, (fun d hd => hf ⟨d, hd⟩)⟩, ?_⟩
        rintro ⟨d, hd⟩
        trivial
    | succ i =>
        let w : OffF (inclFrom c R.inc (i + 2)) := ⟨f, (fun d hd => hf ⟨_, hd⟩)⟩
        refine ⟨Sum.inr w, ?_⟩
        rintro ⟨d, hd⟩
        cases d with
        | inl d => trivial
        | inr d =>
            exact hf ⟨d.val, pushF_eq_inr_imp p _ (R.inclF _)
              _ w hd⟩

end RelativeCellChain

namespace RelativeTreeAmbientChain
open SpanningTree RelativeNormalForm
variable {D : Complex2} (T : SpanningTree D) {n : ℕ}
  (c : AmbientChain (treeRel T) n)

end RelativeTreeAmbientChain

end FiniteChains.Comb

end
end
namespace FiniteChains.ClassicalCW
open Comb PresModel CategoryTheory
open scoped Classical
/-! Feed an acyclic regular covering of the original CW complex into
the actual cellular chain construction, through its constructed canonical
model. The remaining realization bridge must retain the original CW
cells when it turns these chains into Whitehead.HasChain. Pending final
Lean verification. -/

abbrev CanonicalPos (K : Whitehead.TwoComplex) := PresPos (canonicalWords K)

instance canonicalPos_nonempty (K : Whitehead.TwoComplex) : Nonempty (CanonicalPos K) :=
  ⟨Sum.inl (Sum.inl Rose.base)⟩

instance canonicalPos_dimension (K : Whitehead.TwoComplex) :
    (nerve (CanonicalPos K)).HasDimensionLE 2 :=
  orderNerve_hasDimensionLE (presPosDimension (canonicalWords K))
    (presPosDimension_strictMono (canonicalWords K)) 2
    (presPosDimension_le_two (canonicalWords K))

def canonicalTwoComplex (K : Whitehead.TwoComplex) : Whitehead.TwoComplex :=
  orderNerveTwoComplex (CanonicalPos K) (presPos_isConnected _ (canonicalWords_ne_nil K))

def originalCanonicalTwoComplexEquiv (K : Whitehead.TwoComplex) :
    ContinuousMap.HomotopyEquiv K (canonicalTwoComplex K) :=
  originalCanonicalRealizationEquiv K

end FiniteChains.ClassicalCW
section
/-! A triangle forces a non-tree edge, independently of the chosen
spanning tree. The canonical model always has such a triangle from its
dummy relator. This supplies a marked generator without another
stabilization of the descended chain. Awaiting final Lean verification. -/

noncomputable section
open scoped Classical
namespace FiniteChains.Comb.SpanningTree
variable {P : Type u} [PartialOrder P]

theorem nonempty_nonTree_of_strictTriangle (T : SpanningTree (strictOrderCx P))
    (t : StrictOrdTri P) : Nonempty (NonTree T) := by
  let e₀₁ : StrictOrdEdge P := ⟨(t.val.1, t.val.2.1), t.property.1⟩
  let e₁₂ : StrictOrdEdge P := ⟨(t.val.2.1, t.val.2.2), t.property.2⟩
  let e₀₂ : StrictOrdEdge P := ⟨(t.val.1, t.val.2.2), t.property.1.trans t.property.2⟩
  by_cases h₀₁ : T.isTree e₀₁
  · by_cases h₁₂ : T.isTree e₁₂
    · by_cases h₀₂ : T.isTree e₀₂
      · have h₁ := T.height_step_of_isTree h₀₁
        have h₂ := T.height_step_of_isTree h₁₂
        have h₃ := T.height_step_of_isTree h₀₂
        grind [strictOrderCx]
      · exact ⟨⟨e₀₂, h₀₂⟩⟩
    · exact ⟨⟨e₁₂, h₁₂⟩⟩
  · exact ⟨⟨e₀₁, h₀₁⟩⟩

end FiniteChains.Comb.SpanningTree

namespace FiniteChains.ClassicalCW
open Comb PresModel

def canonicalStrictTriangle (K : Whitehead.TwoComplex) : StrictOrdTri (CanonicalPos K) :=
  presCoverRelatorTriangle (canonicalWords K) id (IdentityChains.cover (canonicalWords K))
    (presCanonicalWords_positive (canonicalRelators K) (canonicalDummy K))
    ⟨(apexOf (canonicalWords K) (Sum.inr PUnit.unit), Sum.inr PUnit.unit), rfl⟩

def canonicalTreeGenerator (K : Whitehead.TwoComplex)
    (T : SpanningTree (strictOrderCx (CanonicalPos K))) : SpanningTree.NonTree T :=
  Classical.choice (T.nonempty_nonTree_of_strictTriangle (canonicalStrictTriangle K))

end FiniteChains.ClassicalCW

end
end
section
/-! Assemble all sufficiency steps after a specified initial tree-model
comparison. The displayed comparison is the outstanding geometric input;
no covering, matrix, strictness, or spherical-generation premise is hidden.
This is an intermediate theorem, not Whitehead.MainClaim. Pending Lean check. -/

noncomputable section
open scoped Classical
namespace FiniteChains.Comb
open CategoryTheory PresModel SpanningTree
variable (P : Type) [PartialOrder P] [Nonempty P] [(nerve P).HasDimensionLE 2]
  (hP : IsConnected (orderCx P))

theorem hasChain_of_topological_cover_tree_comparison (X : Whitehead.TwoComplex)
    (T₀ : SpanningTree (strictOrderCx P)) (a : NonTree T₀)
    (e₀ : ContinuousMap.HomotopyEquiv
      (ClassicalPresWordDisks (presCanonicalWords (treeRel T₀) a)
        (presCanonicalWords_ne_nil (treeRel T₀) a)) X)
    (h : Whitehead.HasAcyclicRegularCover (orderNerveTwoComplex P hP)) (n : ℕ) :
    Whitehead.HasChain X (n + 1) false := by
  obtain ⟨E, tE, p, hp, hs, hconn, hr, hac⟩ := h
  letI := tE
  letI := hconn
  obtain ⟨hcover, hregular, hconnected, hacyclic, hedge, hface⟩ :=
    TopologicalOrderCover.reconstructed_cover_conclusions p hp hs hr hac
  let proj := TopologicalOrderCover.strictProjection p hp hs
  let action := TopologicalOrderCover.strictDeckAction p hp
  obtain ⟨d, -⟩ := hcover.surjV (Classical.choice (inferInstance : Nonempty P))
  obtain ⟨T, -⟩ := SpanningTree.exists_of_isConnected hconnected d
  let c := regularCoverTopChain T hacyclic proj hcover action hregular hedge hface n
  exact c.hasOriginalChain_of_initial_tree_comparison T₀ X a e₀
    (fun i hi => (acyclicRelativeCellChain T hacyclic n).descInc_freshLoopOrFace proj i
        (by
          cases i with
          | zero =>
              left
              refine ⟨Sum.inr (RelativeNormalForm.actualAmbientChain T.treeRel (SpanningTree.expMatrix_bijective_of_acyclic T hacyclic) n).fresh, rfl, ?_⟩
              rintro ⟨d, hd⟩
              trivial
          | succ i =>
              rcases (RelativeNormalForm.actualAmbientChain T.treeRel (SpanningTree.expMatrix_bijective_of_acyclic T hacyclic) n).chain_proper _ hi with ⟨a, ha⟩ | ⟨f, hf⟩
              · exact False.elim (ha ⟨a, rfl⟩)
              · exact Or.inr ⟨f, hf⟩))

end FiniteChains.Comb

namespace FiniteChains.ClassicalCW
open Comb PresModel SpanningTree

end FiniteChains.ClassicalCW

end
end
namespace Whitehead
open FiniteChains FiniteChains.Comb FiniteChains.ClassicalCW FiniteChains.PresModel
open scoped Classical
/-! The unrestricted sufficiency direction of the original theorem:
an actual connected acyclic regular covering gives strict chains of
arbitrary positive length starting with the original CW cells.
Source assembled; final Lean verification remains outstanding. -/

theorem hasChain_of_acyclicRegularCover (K : TwoComplex)
    (h : HasAcyclicRegularCover K) (n : ℕ) (hn : 1 ≤ n) : HasChain K n false := by
  let hP := presPos_isConnected (canonicalWords K) (canonicalWords_ne_nil K)
  obtain ⟨T, -⟩ := SpanningTree.exists_of_isConnected
    (strictOrderCx_isConnected hP)
    (Classical.choice (inferInstance : Nonempty (CanonicalPos K)))
  let e₀ := OrderTriangleWords.canonicalTreeDiskRealizationEquiv
    (CanonicalPos K) T (canonicalTreeGenerator K T) hP
  cases n with
  | zero => omega
  | succ n => exact (hasChain_of_topological_cover_tree_comparison _
      _ K T _
      (e₀.trans (originalCanonicalTwoComplexEquiv K).symm)
      (Whitehead.hasAcyclicRegularCover_of_homotopyEquiv _ K
          (originalCanonicalTwoComplexEquiv K).symm h) n)

end Whitehead
namespace FiniteChains.RelativeNormalForm
open PresModel
open scoped Classical
section
/-! The actual algebraic acyclic-core construction yields chains in the
literal original CW complex. Acyclicity of the original space and its actual
word-disk homotopy equivalence supply the exponent-boundary isomorphism;
the final theorems have no independent matrix hypothesis. -/

variable {A C : Type} [dA : DecidableEq A] (core : C → FreeGroup A)
  (hcore : Function.Bijective (expMatrix core))

include hcore in
theorem actual_hasOriginalFiniteChain [Finite A] [Finite C]
    (K : Whitehead.TwoComplex) (hK : Whitehead.FiniteCells K) (a : A)
    (e₀ : ContinuousMap.HomotopyEquiv
      (ClassicalPresWordDisks (presCanonicalWords core a) (presCanonicalWords_ne_nil core a)) K)
    (n : ℕ) : Whitehead.HasChain K (n + 1) true := by
  have hd : dA = Classical.decEq A := Subsingleton.elim _ _
  subst dA
  let c := actualAmbientChain core hcore n
  apply (c.toPresChainFS hcore.1).hasOriginalTopologicalChain K a e₀ c.chain_proper true
  intro _
  have h := actualAmbientChain_finite core hcore n
  letI : Finite c.extraGen := h.1
  letI : Finite c.extraCell := h.2
  change Whitehead.FiniteCells K ∧ Finite (A ⊕ c.extraGen) ∧
    Finite (C ⊕ {s // c.stage n s})
  exact ⟨hK, inferInstance, inferInstance⟩

/-- The finite original-cell version also derives its matrix premise from
actual singular acyclicity; finiteness is used only for the finite conclusion. -/
theorem actual_hasOriginalFiniteChain_of_acyclic [Finite A] [Finite C]
    (K : Whitehead.TwoComplex) (hfinite : Whitehead.FiniteCells K)
    (hK : Whitehead.Acyclic K) (a : A)
    (e₀ : ContinuousMap.HomotopyEquiv
      (ClassicalPresWordDisks (presCanonicalWords core a) (presCanonicalWords_ne_nil core a)) K)
    (n : ℕ) : Whitehead.HasChain K (n + 1) true :=
  actual_hasOriginalFiniteChain core (by
    let e := (presClassicalDiskComparison (presCanonicalWords core a)
      (presCanonicalWords_ne_nil core a)).trans e₀
    have hmodel : Whitehead.Acyclic
        (Comb.orderNerveRealization (PresPos (presCanonicalWords core a))) :=
      (Whitehead.acyclic_iff_of_homotopyEquiv e).mpr hK
    exact expMatrix_bijective_of_presRealization_acyclic core (presCanonicalWords core a)
      (mk_presCanonicalWords core a) (presCanonicalWords_positive core a) hmodel)
    K hfinite a e₀ n

end
end FiniteChains.RelativeNormalForm
namespace Whitehead
open FiniteChains FiniteChains.ClassicalCW FiniteChains.RelativeNormalForm
open scoped Classical
/-! Original-cell-preserving chains for every acyclic connected CW
two-complex. The finite theorem is precisely the finite acyclic clause
of Whitehead.MainClaim. The original CW model, matrix condition, and
initial comparison are all supplied by constructions. This source has
not yet undergone the final Lean verification. -/

theorem hasFiniteChain_of_acyclic (K : TwoComplex) (hfinite : FiniteCells K)
    (hK : Acyclic K) (n : ℕ) (hn : 1 ≤ n) : HasChain K n true := by
  letI := canonicalGen_finite K hfinite
  letI := canonicalRel_finite K hfinite
  cases n with
  | zero => omega
  | succ n =>
      exact actual_hasOriginalFiniteChain_of_acyclic _ K hfinite hK
        _ (originalClassicalPresWordDiskEquiv K).symm n

end Whitehead
