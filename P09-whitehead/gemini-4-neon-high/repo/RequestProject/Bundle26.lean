module

public import RequestProject.Bundle07
public import RequestProject.Bundle25
public import RequestProject.Bundle24
public import RequestProject.Bundle23

@[expose] public section
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false

/-! The original necessity direction, with one fixed presentation chosen
before any chain length or ambient CW complex. The result is an actual
regular topological cover of the original space. Unverified source. -/
namespace Whitehead
open FiniteChains.ClassicalCW FiniteChains.PresModel

theorem hasAcyclicRegularCover_of_chains K
    (h : ∀ n, 1 ≤ n → HasChain K n false) : HasAcyclicRegularCover K := by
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

end Whitehead

namespace FiniteChains.RelativeNormalForm
section
open PresModel
variable {A C : Type} [dA : DecidableEq A] (core : C → FreeGroup A)
  (hcore : Function.Bijective (expMatrix core))
include hcore in
theorem actual_hasOriginalFiniteChain [Finite A] [Finite C]
    K (hK : Whitehead.FiniteCells K) a
    (e₀ : ContinuousMap.HomotopyEquiv
      (ClassicalPresWordDisks (presCanonicalWords core a) (presCanonicalWords_ne_nil core a)) K)
    n : Whitehead.HasChain K (n + 1) true := by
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

/-- Transport the original singular acyclicity through the actual disk-model
comparison and extract the original presentation's exponent isomorphism. -/
theorem actual_expMatrix_bijective_of_acyclic
    (K : Whitehead.TwoComplex) (hK : Whitehead.Acyclic K) (a : A)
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
end

end FiniteChains.RelativeNormalForm

/-! Original-cell-preserving chains for every acyclic connected CW
two-complex. The finite theorem is precisely the finite acyclic clause
of Whitehead.MainClaim. The original CW model, matrix condition, and
initial comparison are all supplied by constructions. This source has
not yet undergone the final Lean verification. -/


namespace Whitehead
open FiniteChains.ClassicalCW FiniteChains.RelativeNormalForm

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

