module

public import RequestProject.CoverComparison
public import RequestProject.DiskChains
public import RequestProject.TopologicalChains

@[expose] public section

noncomputable section

open scoped Classical

namespace FiniteChains.RelativeNormalForm

open PresModel
variable {A C : Type} [dA : DecidableEq A] (core : C → FreeGroup A)
  (hcore : Function.Bijective (expMatrix core))

/-! The actual algebraic acyclic-core construction yields chains in the
literal original CW complex. Acyclicity of the original space and its actual
word-disk homotopy equivalence supply the exponent-boundary isomorphism;
the final theorems have no independent matrix hypothesis. -/

include hcore in
theorem actual_hasOriginalFiniteChain [Finite A] [Finite C]
    K (hK : Whitehead.FiniteCells K) a
    (e₀ : ContinuousMap.HomotopyEquiv
      (ClassicalPresWordDisks (presCanonicalWords core a) (presCanonicalWords_ne_nil core a)) K)
    n : Whitehead.HasChain K (n + 1) true := by
  have hd : dA = Classical.decEq A := Subsingleton.elim ..
  subst dA
  let c := actualAmbientChain core hcore n
  apply (c.toPresChainFS hcore.1).hasOriginalTopologicalChain K a e₀ c.chain_proper true
  intro _
  have h := actualAmbientChain_finite core hcore n
  letI := h.1
  letI := h.2
  change Whitehead.FiniteCells K ∧ Finite (A ⊕ c.extraGen) ∧
    Finite (C ⊕ {s // c.stage n s})
  exact ⟨hK, inferInstance, inferInstance⟩

/-- Transport the original singular acyclicity through the actual disk-model
comparison and extract the original presentation's exponent isomorphism. -/
theorem actual_expMatrix_bijective_of_acyclic
    (K : Whitehead.TwoComplex) (hK : Whitehead.Acyclic K) a
    (e₀ : ContinuousMap.HomotopyEquiv
      (ClassicalPresWordDisks (presCanonicalWords core a) (presCanonicalWords_ne_nil core a)) K) :
    Function.Bijective (expMatrix core) := by
  let e := (presClassicalDiskComparison (presCanonicalWords core a)
    (presCanonicalWords_ne_nil core a)).trans e₀
  have hmodel :=
    (Whitehead.acyclic_iff_of_homotopyEquiv e).mpr hK
  exact expMatrix_bijective_of_presRealization_acyclic core (presCanonicalWords core a)
    (mk_presCanonicalWords core a) (presCanonicalWords_positive core a) hmodel

/-- The finite original-cell version also derives its matrix premise from
actual singular acyclicity; finiteness is used only for the finite conclusion. -/
theorem actual_hasOriginalFiniteChain_of_acyclic [Finite A] [Finite C]
    K (hfinite : Whitehead.FiniteCells K)
    (hK : Whitehead.Acyclic K) a
    (e₀ : ContinuousMap.HomotopyEquiv
      (ClassicalPresWordDisks (presCanonicalWords core a) (presCanonicalWords_ne_nil core a)) K)
    n : Whitehead.HasChain K (n + 1) true :=
  actual_hasOriginalFiniteChain core (actual_expMatrix_bijective_of_acyclic core K hK a e₀)
    K hfinite a e₀ n

end FiniteChains.RelativeNormalForm

namespace Whitehead

/-! Original-cell-preserving chains for every acyclic connected CW
two-complex. -/

open FiniteChains FiniteChains.ClassicalCW FiniteChains.RelativeNormalForm in
theorem hasFiniteChain_of_acyclic K (hfinite : FiniteCells K)
    (hK : Acyclic K) n (hn : 1 ≤ n) : HasChain K n true := by
  letI := canonicalGen_finite K hfinite
  letI := canonicalRel_finite K hfinite
  cases n with
  | zero => omega
  | succ n =>
      exact actual_hasOriginalFiniteChain_of_acyclic (canonicalRelators K) K hfinite hK
        (canonicalDummy K) (originalClassicalPresWordDiskEquiv K).symm n

end Whitehead

namespace FiniteChains.Comb

/-! Assemble all sufficiency steps after a specified initial tree-model
comparison. -/

open CategoryTheory PresModel SpanningTree in
variable (P : Type) [PartialOrder P] [Nonempty P] [(nerve P).HasDimensionLE 2]
  (hP : IsConnected (orderCx P)) in
theorem hasChain_of_topological_cover_tree_comparison (X : Whitehead.TwoComplex)
    (T₀ : SpanningTree (strictOrderCx P)) a
    (e₀ : ContinuousMap.HomotopyEquiv
      (ClassicalPresWordDisks (presCanonicalWords (treeRel T₀) a)
        (presCanonicalWords_ne_nil (treeRel T₀) a)) X)
    (h : Whitehead.HasAcyclicRegularCover (orderNerveTwoComplex P hP)) n :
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
    fun i hi => regularCoverChain_freshLoopOrFace T hacyclic proj n i hi

end FiniteChains.Comb

namespace FiniteChains.ClassicalCW

open Comb PresModel SpanningTree in
/-- Reduction of the original sufficiency direction to one actual
homotopy equivalence for the initial strict order-complex tree model. -/
theorem hasChain_of_original_cover_tree_comparison K
    T₀
    (e₀ : ContinuousMap.HomotopyEquiv
      (ClassicalPresWordDisks (presCanonicalWords (treeRel T₀) (canonicalTreeGenerator K T₀))
        (presCanonicalWords_ne_nil (treeRel T₀) (canonicalTreeGenerator K T₀)))
      (orderNerveRealization (CanonicalPos K)))
    (h : Whitehead.HasAcyclicRegularCover K) n :
    Whitehead.HasChain K (n + 1) false :=
  hasChain_of_topological_cover_tree_comparison (CanonicalPos K)
    (presPos_isConnected _ (canonicalWords_ne_nil K)) K T₀ (canonicalTreeGenerator K T₀)
    (e₀.trans (originalCanonicalTwoComplexEquiv K).symm)
    (canonicalTwoComplex_hasCover K h) n

end FiniteChains.ClassicalCW

namespace Whitehead

/-! The unrestricted sufficiency direction of the original theorem:
an actual connected acyclic regular covering gives strict chains of
arbitrary positive length starting with the original CW cells. -/

open FiniteChains FiniteChains.Comb FiniteChains.ClassicalCW FiniteChains.PresModel in
theorem hasChain_of_acyclicRegularCover K
    (h : HasAcyclicRegularCover K) n (hn : 1 ≤ n) : HasChain K n false := by
  let hP := presPos_isConnected (canonicalWords K) (canonicalWords_ne_nil K)
  obtain ⟨T, -⟩ := SpanningTree.exists_of_isConnected
    (strictOrderCx_isConnected hP)
    (Classical.choice (inferInstance : Nonempty (CanonicalPos K)))
  let e₀ := OrderTriangleWords.canonicalTreeDiskRealizationEquiv
    (CanonicalPos K) T (canonicalTreeGenerator K T) hP
  cases n with
  | zero => omega
  | succ n => exact hasChain_of_original_cover_tree_comparison K T e₀ h n

/-! The original necessity direction, with one fixed presentation chosen
before any chain length or ambient CW complex. -/

open FiniteChains FiniteChains.ClassicalCW FiniteChains.PresModel in
theorem hasAcyclicRegularCover_of_chains K
    (h : ∀ n : ℕ, 1 ≤ n → HasChain K n false) : HasAcyclicRegularCover K := by
  let T := originalGraphTree K
  let w := fixedCanonicalWords K T
  let hpos :=
    fun j => List.length_pos_iff.mpr (fixedCanonicalWords_ne_nil K T j)
  let L := coveredPresentationTwoComplex w hpos
  have hL :=
    coveredPresentation_hasAcyclicRegularCover_of_presChains w hpos
      (fixedRelators K T) (fixedCanonicalWords_mk K T)
      (fixedPresChainsFS_of_original_chains K T h)
  let e := fixedCanonicalRealizationEquiv K T
  exact hasAcyclicRegularCover_of_homotopyEquiv K L e hL

/-! Proof of Theorem A. The definitions in the statement (`TwoComplex`, `KillsPi2`, `HasChain`,
...) come from `RequestProject.Statement`, whose text is identical to that of `Challenge.lean`;
Comparator checks that they and `TheoremA` agree with `Challenge.lean`. -/

/-- Theorem A, including its finite acyclic clause, without any sufficiency premise. -/
theorem TheoremA (K : TwoComplex) :
    ((∀ n : ℕ, 1 ≤ n → HasChain K n false) ↔
        HasAcyclicRegularCover K) ∧ (FiniteCells K → Acyclic K → ∀ n : ℕ, 1 ≤ n → HasChain K n true) := by
  refine ⟨⟨hasAcyclicRegularCover_of_chains K, ?_⟩, ?_⟩
  · intro h n hn
    exact hasChain_of_acyclicRegularCover K h n hn
  · intro hfinite hacyclic n hn
    exact hasFiniteChain_of_acyclic K hfinite hacyclic n hn

end Whitehead
