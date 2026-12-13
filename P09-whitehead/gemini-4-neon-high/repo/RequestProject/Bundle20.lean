module

public import RequestProject.Bundle19
public import RequestProject.Bundle15
public import RequestProject.Bundle08
public import RequestProject.Bundle11
public import RequestProject.Bundle09
public import RequestProject.Bundle05
public import RequestProject.Bundle12
public import RequestProject.Bundle04
public import RequestProject.Bundle13
public import RequestProject.Bundle16
public import RequestProject.Bundle03
public import Mathlib.Logic.Equiv.Fin.Basic
public import RequestProject.Bundle10
public import Mathlib.Data.List.OfFn
public import RequestProject.Bundle01

@[expose] public section
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
universe u v

/-! Convert a geometrically normalized pre-substitution spine filling to the
full named Fox filling, preserving the marked coefficients and the original
face coordinates. The geometric choice is made by the surface construction;
this file supplies its exact algebraic interface. Awaiting Lean verification. -/

namespace FiniteChains.Davis.Genus
open Mirror Comb BlockFamily
variable (q : ℕ) [NeZero q]

theorem sum_namedSpineRel {M : Type*} [AddCommMonoid M]
    (f : NamedSpineRel q → M) :
    (∑ m, f m) = (∑ j : SpinePresentationRel q, f (Sum.inl j)) +
      ∑ i : Fin q × Bool, f (Sum.inr i) := by
  have hu : (Finset.univ : Finset (NamedSpineRel q)) =
      @Finset.univ (NamedSpineRel q)
        (instFintypeSum (SpinePresentationRel q) (Fin q × Bool)) :=
    congrArg (@Finset.univ (NamedSpineRel q)) (Subsingleton.elim _ _)
  simp_all

def namedSpineSurfaceWord : FreeGroup (NamedSpineGen q) :=
  commWord (fun i => FreeGroup.of (Sum.inr i)) (finitePairs q)

def namedSpineSurfaceMarkingCoefficient (i : Fin q × Bool) :
    MonoidAlgebra ℤ (PresGroup (namedSpinePresentation q)) :=
  quotRingHom ℤ (relSub (namedSpinePresentation q))
    (fox (Sum.inr i) (namedSpineSurfaceWord q))

def normalizedNamedSpineVector (d : (universalNamedSpineCover q).F →₀ ℤ) :
    NamedSpineRel q → MonoidAlgebra ℤ (PresGroup (namedSpinePresentation q)) :=
  Sum.elim (fun j => ReceivedTree.cellCoefficient j d) (namedSpineSurfaceMarkingCoefficient q)

theorem universalSpineWordCoefficient x :
    ReceivedTree.coefficientMap (markedSpineTree q) (universalSpineWordReceiver q) x =
      NamedPresentation.wordCoefficientMap (spinePresentation q) (spinePresentationMarkedWord q) x := by
  change MonoidAlgebra.mapDomainRingHom ℤ (universalSpineWordReceiver q)
      (MonoidAlgebra.mapDomainRingHom ℤ (QuotientGroup.mk' (relSub (spinePresentation q))) x) =
    MonoidAlgebra.mapDomainRingHom ℤ (QuotientGroup.mk' (relSub (namedSpinePresentation q)))
      (MonoidAlgebra.mapDomainRingHom ℤ (FreeGroup.map Sum.inl) x)
  simp only [BlockMor.mapDomainRingHom_comp']
  congr 1

theorem namedSpineSurfaceWord_fox_internal z :
    fox (Sum.inl z) (namedSpineSurfaceWord q) = 0 := by
  have hw : namedSpineSurfaceWord q = FreeGroup.map Sum.inr
      (commWord (fun i => FreeGroup.of i) (finitePairs q)) := by
    simp only [namedSpineSurfaceWord, map_commWord, FreeGroup.map.of]
  simp_all [fox_map_of_not_mem_range, Sum.inl_ne_inr]

/-- An initial filling with this exact boundary exists before geometric
normalization. Its arbitrary homology class will subsequently be adjusted to
the explicitly constructed degree-one polygon. -/
theorem exists_universalNamedSpine_markedFilling :
    ∃ d,
      Comb.bdry2 (universalNamedSpineCover q) d =
        ReceivedTree.markedChain (markedSpineTree q) (universalSpineWordReceiver q)
          (treeMarkedSpineLoop q) (namedSpineSurfaceMarkingCoefficient q) := by
  have hw : namedSpineSurfaceWord q ∈ relSub (namedSpinePresentation q) := by
    apply (QuotientGroup.eq_one_iff _).mp
    change (QuotientGroup.mk' (relSub (namedSpinePresentation q))) (namedSpineSurfaceWord q) = 1
    rw [namedSpineSurfaceWord, map_commWord]
    exact namedSpine_surface_filling q
  obtain ⟨c, hc⟩ := exists_coverSecondBoundary_of_mem_normalClosure
    (N := relSub (namedSpinePresentation q)) (ρ := namedSpinePresentation q)
    (fun m => Subgroup.subset_normalClosure ⟨m, rfl⟩) hw
  have hrow (a : NamedSpineGen q) :
      (∑ m, c m * foxMatrixPres (namedSpinePresentation q) a m) =
        quotRingHom ℤ (relSub (namedSpinePresentation q)) (fox a (namedSpineSurfaceWord q)) := by
    have h := congrArg (fun x => x a) hc
    rw [fsCoverSecondBoundary_apply, Finsupp.sum_fintype _ _ (fun _ => zero_mul _)] at h
    exact h
  have hm (i : Fin q × Bool) : c (Sum.inr i) = namedSpineSurfaceMarkingCoefficient q i := by
    have h := hrow (Sum.inr i)
    rw [sum_namedSpineRel] at h
    simpa [namedSpinePresentation,
      NamedPresentation.matrix_marked_relator, NamedPresentation.matrix_marked_name,
      namedSpineSurfaceMarkingCoefficient] using h
  let d :=
    (ReceivedTree.cellCoordinates (SpinePresentationRel q)).symm (fun j => c (Sum.inl j))
  refine ⟨d, ?_⟩
  apply ReceivedTree.bdry2_eq_markedChain_of_coordinates
    (markedSpineTree q) (universalSpineWordReceiver q)
    (treeMarkedSpineLoop q) (namedSpineSurfaceMarkingCoefficient q) d
  intro z
  rw [ReceivedTree.cellCoefficient_bdry2]
  simp only [d, ReceivedTree.cellCoefficient_coordinates_symm,
    universalSpineWordCoefficient, treeMarkedSpineLoop]
  have hz := hrow (Sum.inl z)
  rw [namedSpineSurfaceWord_fox_internal, map_zero] at hz
  rw [sum_namedSpineRel] at hz
  simp only [namedSpinePresentation, NamedPresentation.matrix_internal_relator,
    NamedPresentation.matrix_internal_name, mul_neg, Finset.sum_neg_distrib,
    ← sub_eq_add_neg] at hz
  refine (sub_eq_zero.mp hz).trans ?_
  apply Finset.sum_congr rfl
  intro i _
  tauto

/-- Every actual filling with the prescribed marked boundary gives all Fox
coordinates, including the name-relator coordinates, with their exact signs. -/
theorem normalizedNamedSpineVector_boundary
    (d : (universalNamedSpineCover q).F →₀ ℤ)
    (hd : Comb.bdry2 (universalNamedSpineCover q) d =
      ReceivedTree.markedChain (markedSpineTree q) (universalSpineWordReceiver q)
        (treeMarkedSpineLoop q) (namedSpineSurfaceMarkingCoefficient q))
    a :
    (∑ m, normalizedNamedSpineVector q d m * foxMatrixPres (namedSpinePresentation q) a m) =
      quotRingHom ℤ (relSub (namedSpinePresentation q)) (fox a (namedSpineSurfaceWord q)) := by
  cases a with
  | inl z =>
      have h := congrArg (ReceivedTree.cellCoefficient z.1) hd
      rw [ReceivedTree.cellCoefficient_bdry2, ReceivedTree.cellCoefficient_markedChain] at h
      simp [universalSpineWordCoefficient, treeMarkedSpineLoop] at h
      rw [namedSpineSurfaceWord_fox_internal, map_zero, sum_namedSpineRel]
      simp [namedSpinePresentation, NamedPresentation.matrix_internal_relator,
        NamedPresentation.matrix_internal_name, normalizedNamedSpineVector,
        Sum.elim_inl, Sum.elim_inr, mul_neg, Finset.sum_neg_distrib]
      convert sub_eq_zero.mpr h using 1 <;>
        simp [sub_eq_add_neg, spinePresentation, spinePresentationMarkedWord] <;> rfl
  | inr i =>
      rw [sum_namedSpineRel]
      simp [namedSpinePresentation, NamedPresentation.matrix_marked_relator,
        NamedPresentation.matrix_marked_name, normalizedNamedSpineVector,
        namedSpineSurfaceMarkingCoefficient]

theorem spineReorderHom_fox a w :
    MonoidAlgebra.mapDomainRingHom ℤ (spineReorderHom q)
      (quotRingHom ℤ (relSub (namedSpinePresentation q)) (fox a w)) =
    quotRingHom ℤ (relSub (markedSpineBeta q))
      (fox (Sum.swap a) (FreeGroup.map Sum.swap w)) := by
  simpa [fox_map Sum.swap (Equiv.sumComm _ _).injective] using
    spineReorderHom_coeff q (fox a w)

theorem spineReorderHom_matrix a m :
    MonoidAlgebra.mapDomainRingHom ℤ (spineReorderHom q)
      (foxMatrixPres (namedSpinePresentation q) a m) =
    foxMatrixPres (markedSpineBeta q) (Sum.swap a) m :=
  spineReorderHom_fox q a (namedSpinePresentation q m)

def normalizedMarkedSpineFilling (d : (universalNamedSpineCover q).F →₀ ℤ) :
    NamedSpineRel q →₀ MonoidAlgebra ℤ (PresGroup (markedSpineBeta q)) :=
  Finsupp.equivFunOnFinite.symm (fun m =>
    MonoidAlgebra.mapDomainRingHom ℤ (spineReorderHom q) (normalizedNamedSpineVector q d m))

@[simp] theorem normalizedMarkedSpineFilling_apply
    d m :
    normalizedMarkedSpineFilling q d m =
      MonoidAlgebra.mapDomainRingHom ℤ (spineReorderHom q) (normalizedNamedSpineVector q d m) := by
  simp [normalizedMarkedSpineFilling]

/-- This is the full pre-substitution B1 certificate for the normalized
reference; it can replace the arbitrary Crowell choice without changing any
of the later substitution or family arguments. -/
theorem normalizedMarkedSpineFilling_boundary
    d
    (hd : Comb.bdry2 (universalNamedSpineCover q) d =
      ReceivedTree.markedChain (markedSpineTree q) (universalSpineWordReceiver q)
        (treeMarkedSpineLoop q) (namedSpineSurfaceMarkingCoefficient q))
    a :
    (∑ m, normalizedMarkedSpineFilling q d m * foxMatrixPres (markedSpineBeta q) a m) =
      quotRingHom ℤ (relSub (markedSpineBeta q))
        (fox a (commWord (fun i => FreeGroup.of (Sum.inl i)) (finitePairs q))) := by
  have h := congrArg (MonoidAlgebra.mapDomainRingHom ℤ (spineReorderHom q))
    (normalizedNamedSpineVector_boundary q d hd (Sum.swap a))
  simp only [map_sum, map_mul, spineReorderHom_matrix, spineReorderHom_fox,
    Sum.swap_swap] at h
  have hw : FreeGroup.map Sum.swap (namedSpineSurfaceWord q) =
      commWord (fun i => FreeGroup.of (Sum.inl i)) (finitePairs q) := by
    simp only [namedSpineSurfaceWord, map_commWord, FreeGroup.map.of, Sum.swap_inr]
  simp_all

end FiniteChains.Davis.Genus

/-!
# The actual spine factors embed in the simultaneous substituted group

This specializes the wide-amalgam comparison to the constructed finite spines.
The single-factor fillings and injectivity are supplied by the established
geometric spine construction, rather than required as new hypotheses.

-/


namespace FiniteChains.Davis.Genus

open Mirror PresModel BlockFamily


variable {α Jr Sx : Type} (ρ : Jr ⊕ Sx → FreeGroup α)
  (q : Sx → ℕ) [∀ s, NeZero (q s)]
  (u : ∀ s, Fin (q s) × Bool → FreeGroup α)
  (hrho : ∀ s, ρ (Sum.inr s) = commWord (u s) (finitePairs (q s)))

include hrho in
/-- The genuine fillings in each individual substitution. -/
theorem finiteSpineIndividualFillings :
    ∀ s, FilledF (oneRel ρ s)
      (fun _ : PUnit.{1} => familyFiniteSpineWordBlock q u s) :=
  fun s => finiteSpineWordBlock_filled (oneRel ρ s) (q s) (u s) (hrho s)

/-- The concrete map of an individual spine substitution into the simultaneous one. -/
def finiteSpineFactorToFamily s :
    IndividualGroup ρ (familyFiniteSpineWordBlock q u) s →*
      PresGroup (substPresF ρ (familyFiniteSpineWordBlock q u)) :=
  factorToFamily ρ (familyFiniteSpineWordBlock q u)
    (familyFiniteSpineWordBlock_filled ρ q u hrho) s


/-- Every actual individual spine factor embeds, for an arbitrary family of genera. -/
theorem finiteSpineFactorToFamily_injective s :
    Function.Injective (finiteSpineFactorToFamily ρ q u hrho s) :=
  factorToFamily_injective ρ (familyFiniteSpineWordBlock q u)
    (familyFiniteSpineWordBlock_filled ρ q u hrho)
    (finiteSpineIndividualFillings ρ q u hrho)
    (fun t => finiteSpineWordBlock_injective (oneRel ρ t) (q t) (u t) (hrho t)) s

/-- The coefficient inclusion of an actual individual spine factor. -/
def finiteSpineFactorRingHom s :
    MonoidAlgebra ℤ (IndividualGroup ρ (familyFiniteSpineWordBlock q u) s) →+*
      MonoidAlgebra ℤ (PresGroup (substPresF ρ (familyFiniteSpineWordBlock q u))) :=
  MonoidAlgebra.mapDomainRingHom ℤ (finiteSpineFactorToFamily ρ q u hrho s)

end FiniteChains.Davis.Genus

/-! B3 for the actual terminal presentation.  The stable generators are capped,
the original core is retained, and every extra relation is replaced by its actual
named-spine block.  The quotient by the capped core is the wedge of the genuine
capped spines, with the marking cells carrying the opposite orientation.
No collapse map, Hurewicz injection or block Cockcroftness is assumed.
Written proof terms; not compiled in the current proof-first workflow. -/


namespace FiniteChains.Davis.Genus

open BlockFamily

variable {A K M S : Type} [Fintype A] [Fintype K] [Fintype M] [Fintype S]
  [DecidableEq A] [DecidableEq K] [DecidableEq S]
  (core : M → FreeGroup A) (q : S → ℕ) [∀ s, NeZero (q s)]
  (u : ∀ s, Fin (q s) × Bool → FreeGroup (A ⊕ K))

/-- The original core together with one disk on each stable generator. -/
def terminalSpineCore : M ⊕ K → FreeGroup (A ⊕ K) :=
  corePres core (fun k => FreeGroup.of (Sum.inr k))

/-- Each new internal generator belongs to exactly one spine. -/
def terminalSpineGen s (z : SpinePresentationGen (q s)) :
    (A ⊕ K) ⊕ (Σ s, SpinePresentationGen (q s)) := Sum.inr ⟨s, z⟩

/-- Actual substituted relators, written out to retain their orientation. -/
def terminalSpineExtra : (Σ s, NamedSpineRel (q s)) →
    FreeGroup ((A ⊕ K) ⊕ (Σ s, SpinePresentationGen (q s)))
  | ⟨s, .inl f⟩ => FreeGroup.map (terminalSpineGen (A := A) (K := K) q s)
      (spinePresentation (q s) f)
  | ⟨s, .inr x⟩ => FreeGroup.map Sum.inl (u s x) *
      (FreeGroup.map (terminalSpineGen (A := A) (K := K) q s)
        (spinePresentationMarkedWord (q s) x))⁻¹

/-- Q after capping the stable generators, with caps placed next to the core. -/
def terminalSpinePres : (M ⊕ K) ⊕ (Σ s, NamedSpineRel (q s)) →
    FreeGroup ((A ⊕ K) ⊕ (Σ s, SpinePresentationGen (q s))) :=
  corePres (terminalSpineCore (K := K) core) (terminalSpineExtra q u)

def terminalNamedWordMap s : FreeGroup (NamedSpineGen (q s)) →*
    FreeGroup ((A ⊕ K) ⊕ (Σ s, SpinePresentationGen (q s))) :=
  (FreeGroup.map (genEmb (Zt := fun s => SpinePresentationGen (q s)) s)).comp
    ((blockSubst (Zt := fun _ : PUnit.{1} => SpinePresentationGen (q s))
      (fun _ => u s) PUnit.unit).comp (FreeGroup.map Sum.swap))

omit [Fintype A] [Fintype K] [Fintype S] [DecidableEq A] [DecidableEq K] [DecidableEq S] in
theorem terminalNamedWordMap_old s
    w :
    terminalNamedWordMap q u s (FreeGroup.map Sum.inl w) =
      FreeGroup.map (terminalSpineGen (A := A) (K := K) q s) w := by
  have h : (terminalNamedWordMap q u s).comp (FreeGroup.map Sum.inl) =
      FreeGroup.map (terminalSpineGen (A := A) (K := K) q s) := by
    apply FreeGroup.ext_hom
    intro z
    simp [terminalNamedWordMap, terminalSpineGen]
  exact DFunLike.congr_fun h w

omit [Fintype A] [Fintype K] [Fintype S] [DecidableEq A] [DecidableEq K] [DecidableEq S] in
theorem terminalNamedWordMap_mark s x :
    terminalNamedWordMap q u s (FreeGroup.of (Sum.inr x)) =
      FreeGroup.map Sum.inl (u s x) := by
  change FreeGroup.map (genEmb (Zt := fun s => SpinePresentationGen (q s)) s)
    (blockSubst (Zt := fun _ : PUnit.{1} => SpinePresentationGen (q s))
      (fun _ => u s) PUnit.unit (FreeGroup.map Sum.swap (FreeGroup.of (Sum.inr x)))) = _
  simp
  have h : (FreeGroup.map (genEmb (Zt := fun s => SpinePresentationGen (q s)) s)).comp
      (FreeGroup.map (Sum.inl : A ⊕ K → (A ⊕ K) ⊕ SpinePresentationGen (q s))) =
      FreeGroup.map (Sum.inl : A ⊕ K → (A ⊕ K) ⊕ (Σ s, SpinePresentationGen (q s))) := by
    apply FreeGroup.ext_hom
    intro a
    simp [genEmb]
  exact DFunLike.congr_fun h (u s x)

omit [Fintype A] [Fintype K] [Fintype M] [Fintype S]
  [DecidableEq A] [DecidableEq K] [DecidableEq S] in
/-- The explicit terminal words are exactly the words used in actual B1/B2,
not a different block presentation. -/
theorem terminalSpineExtra_eq_family s m :
    terminalSpineExtra q u ⟨s, m⟩ =
      FreeGroup.map (genEmb (Zt := fun s => SpinePresentationGen (q s)) s)
        (familyFiniteSpineWordBlock q u s m) := by
  cases m with
  | inl f =>
      exact (terminalNamedWordMap_old q u s (spinePresentation (q s) f)).symm
  | inr x =>
      change FreeGroup.map Sum.inl (u s x) *
        (FreeGroup.map (terminalSpineGen (A := A) (K := K) q s)
          (spinePresentationMarkedWord (q s) x))⁻¹ =
        terminalNamedWordMap q u s (FreeGroup.of (Sum.inr x) *
          (FreeGroup.map Sum.inl (spinePresentationMarkedWord (q s) x))⁻¹)
      rw [map_mul, map_inv, terminalNamedWordMap_mark, terminalNamedWordMap_old]

/-- The target is the actual wedge of genuine capped-spine presentations. -/
def terminalSpineWedge : (Σ s, NamedSpineRel (q s)) →
    FreeGroup (Σ s, SpinePresentationGen (q s)) :=
  sigmaWedgeRel (fun s => cappedSpinePresentation (q s))

def terminalSpineReverse : (Σ s, NamedSpineRel (q s)) → Bool
  | ⟨_, .inl _⟩ => false
  | ⟨_, .inr _⟩ => true

omit [Fintype A] [Fintype K] [Fintype S] [DecidableEq A] [DecidableEq K] [DecidableEq S] in
theorem terminalSpineGen_drop s
    w :
    CoreSignedCollapse.dropCore
      (FreeGroup.map (terminalSpineGen (A := A) (K := K) q s) w) =
      FreeGroup.map (Sigma.mk s) w := by
  have h : (CoreSignedCollapse.dropCore (A := A ⊕ K)).comp
      (FreeGroup.map (terminalSpineGen (A := A) (K := K) q s)) =
      FreeGroup.map (Sigma.mk (β := fun s => SpinePresentationGen (q s)) s) := by
    apply FreeGroup.ext_hom
    intro z
    simp [terminalSpineGen]
  exact DFunLike.congr_fun h w

omit [Fintype A] [Fintype K] [Fintype M] [Fintype S]
  [DecidableEq A] [DecidableEq K] [DecidableEq S] in
theorem terminalSpine_collapse_word p :
    CoreSignedCollapse.dropCore (terminalSpineExtra q u p) =
      if terminalSpineReverse q p then (terminalSpineWedge q p)⁻¹
        else terminalSpineWedge q p := by
  obtain ⟨s, f | x⟩ := p
  · exact terminalSpineGen_drop q s (spinePresentation (q s) f)
  · change CoreSignedCollapse.dropCore
      (FreeGroup.map Sum.inl (u s x) *
        (FreeGroup.map (terminalSpineGen (A := A) (K := K) q s)
          (spinePresentationMarkedWord (q s) x))⁻¹) =
      (FreeGroup.map (Sigma.mk s) (spinePresentationMarkedWord (q s) x))⁻¹
    rw [map_mul, map_inv, CoreSignedCollapse.dropCore_map_inl,
      terminalSpineGen_drop, one_mul]

/-- The presentation just before rule 3: retain the core and replace the
specified products of commutators. -/
def terminalSpineSource : M ⊕ S → FreeGroup (A ⊕ K) :=
  Sum.elim (fun m => FreeGroup.map Sum.inl (core m))
    (fun s => commWord (u s) (finitePairs (q s)))

/-- The actual simultaneous rule-3 target, before the stable generators are capped. -/
def terminalSpineStructural : M ⊕ (Σ s, NamedSpineRel (q s)) →
    FreeGroup ((A ⊕ K) ⊕ (Σ s, SpinePresentationGen (q s))) :=
  substPresF (terminalSpineSource core q u) (familyFiniteSpineWordBlock q u)

/-- The stable loops capped at the terminal step. -/
def terminalSpineCaps (k : K) :
    FreeGroup ((A ⊕ K) ⊕ (Σ s, SpinePresentationGen (q s))) :=
  FreeGroup.of (Sum.inl (Sum.inr k))

/-- The terminal step in the literal `addRels` indexing. -/
def terminalSpineQ : (M ⊕ (Σ s, NamedSpineRel (q s))) ⊕ K →
    FreeGroup ((A ⊕ K) ⊕ (Σ s, SpinePresentationGen (q s))) :=
  addRels (terminalSpineStructural core q u) (terminalSpineCaps (A := A) (K := K) q)

/-- Move the stable cap labels next to the core labels, retaining every label. -/
def terminalCapReindex {J : Type} : (M ⊕ J) ⊕ K ≃ (M ⊕ K) ⊕ J where
  toFun
    | .inl (.inl m) => .inl (.inl m)
    | .inl (.inr j) => .inr j
    | .inr k => .inl (.inr k)
  invFun
    | .inl (.inl m) => .inl (.inl m)
    | .inl (.inr k) => .inr k
    | .inr j => .inl (.inr j)
  left_inv := by rintro ((m | j) | k) <;> rfl
  right_inv := by rintro ((m | k) | j) <;> rfl

omit [Fintype A] [Fintype K] [Fintype M] [Fintype S]
  [DecidableEq A] [DecidableEq K] [DecidableEq S] in
theorem terminalSpineQ_reindex
    j :
    terminalSpinePres core q u (terminalCapReindex j) = terminalSpineQ core q u j := by
  rcases j with (m | ⟨s, f⟩) | k
  · rfl
  · exact terminalSpineExtra_eq_family q u s f
  · rfl

omit [Fintype A] [Fintype K] [Fintype M] [Fintype S]
  [DecidableEq A] [DecidableEq K] [DecidableEq S] in
/-- The terminal presentation depends only on retained core relators: the
replaced source entries no longer occur in the result of rule 3. -/
theorem terminalSpineQ_eq_actual
    (ρ : M ⊕ S → FreeGroup (A ⊕ K))
    (hcore : ∀ m, ρ (Sum.inl m) = FreeGroup.map Sum.inl (core m)) :
    terminalSpineQ core q u =
      addRels (substPresF ρ (familyFiniteSpineWordBlock q u))
        (terminalSpineCaps (A := A) (K := K) q) := by
  funext j
  rcases j with (m | p) | k
  · change FreeGroup.map Sum.inl (FreeGroup.map Sum.inl (core m)) =
      FreeGroup.map Sum.inl (ρ (Sum.inl m))
    rw [hcore]
  · rfl
  · rfl

end FiniteChains.Davis.Genus

namespace FiniteChains.PresModel
section
open Comb
variable {α J : Type u} (w : J → List (α × Bool))
theorem tCirc_valid_down {x y : TCirc w} (hxy : x ≤ y)
    (hy : y.2.1 < (w y.1).length) :
    x.1 = y.1 ∧ x.2.1 < (w y.1).length := by
  rcases hxy with rfl | hxy
  · exact ⟨rfl, hy⟩
  obtain ⟨j, k, t⟩ := x
  obtain ⟨j', k', t'⟩ := y
  obtain ⟨hj, hk', htags⟩ := hxy
  subst j'
  refine ⟨rfl, ?_⟩
  rcases htags with ⟨_, _, hk⟩ | ⟨_, _, hk⟩ | ⟨_, _, hk⟩ | ⟨_, _, hk⟩
  · exact hk ▸ hk'
  · exact hk ▸ hk'
  · exact hk ▸ hk'
  · rw [hk]
    exact Nat.mod_lt _ (by omega)

/-- The strict old interval below a relator apex consists exactly of its genuine
valid attaching-circle cells; no rose cell lies in that interval. -/
theorem presPos_le_apex_iff j p :
    p ≤ apexOf w j ↔ p = apexOf w j ∨
      ∃ k t, k < (w j).length ∧ p = iCirc w (TCirc.pt w j k t) := by
  constructor
  · intro h
    cases p with
    | inr j' => tauto
    | inl p =>
      obtain ⟨r, ⟨k, t, hk, rfl⟩, hpr⟩ := h
      cases p with
      | inl r => exact hpr.elim
      | inr c =>
        have hc := tCirc_valid_down w hpr hk
        obtain ⟨j', k', t'⟩ := c
        obtain ⟨rfl, hc⟩ := hc
        exact Or.inr ⟨k', t', hc, rfl⟩
  · rintro (rfl | ⟨k, t, hk, rfl⟩)
    · exact le_refl _
    · exact iCirc_le_apexOf w t hk

theorem presPos_lt_apex_iff j p :
    p < apexOf w j ↔ ∃ k t, k < (w j).length ∧ p = iCirc w (TCirc.pt w j k t) := by
  constructor
  · intro h
    rcases (presPos_le_apex_iff w j p).mp h.le with he | he
    · simp_all
    · exact he
  · rintro ⟨k, t, hk, rfl⟩
    apply lt_of_le_of_ne (iCirc_le_apexOf w t hk)
    exact Sum.inl_ne_inr

theorem iCirc_strictMono : StrictMono (iCirc w) := by tauto

/-- The only strict circle edges are the four incidences for a valid letter position. -/
theorem tCirc_strict_edge_cases (e : StrictOrdEdge (TCirc w)) :
    ∃ j k, k < (w j).length ∧
      (e.1 = (TCirc.pt w j k CPos.cor, TCirc.pt w j k CPos.cedgL) ∨
       e.1 = (TCirc.pt w j k CPos.cmid, TCirc.pt w j k CPos.cedgL) ∨
       e.1 = (TCirc.pt w j k CPos.cmid, TCirc.pt w j k CPos.cedgR) ∨
       e.1 = (TCirc.pt w j (TCirc.csucc w j k) CPos.cor, TCirc.pt w j k CPos.cedgR)) := by
  rcases e with ⟨⟨⟨j, k, s⟩, ⟨j', k', s'⟩⟩, h⟩
  have hn := ne_of_lt h
  have hl := h.le
  rcases hl with he | hl
  · tauto
  obtain ⟨hj, hk', htags⟩ := hl
  subst j'
  refine ⟨j, k', hk', ?_⟩
  rcases htags with ⟨hs, hs', hk⟩ | ⟨hs, hs', hk⟩ | ⟨hs, hs', hk⟩ | ⟨hs, hs', hk⟩
  · aesop
  · aesop
  · aesop
  · aesop
end

section
open Comb
variable {α J : Type u} (w : J → List (α × Bool)) (j : J)
def RelatorCircle := {x : TCirc w // x.1 = j ∧ x.2.1 < (w j).length}
instance : PartialOrder (RelatorCircle w j) := Subtype.partialOrder _

def relatorCircleToBelow (x : RelatorCircle w j) : StrictBelow (apexOf w j) :=
  ⟨iCirc w x.1, (presPos_lt_apex_iff w j _).mpr
    ⟨x.1.2.1, x.1.2.2, x.2.2, by
      rcases x with ⟨⟨j', k, t⟩, hj, hk⟩
      change j' = j at hj
      subst j'
      rfl⟩⟩

theorem relatorCircleToBelow_injective : Function.Injective (relatorCircleToBelow w j) := by
  intro a b h
  apply Subtype.ext
  exact Sum.inr.inj (Sum.inl.inj (congrArg Subtype.val h))

theorem relatorCircleToBelow_surjective : Function.Surjective (relatorCircleToBelow w j) := by
  intro p
  obtain ⟨k, t, hk, he⟩ := (presPos_lt_apex_iff w j p.1).mp p.2
  refine ⟨⟨TCirc.pt w j k t, rfl, hk⟩, ?_⟩
  exact Subtype.ext he.symm

/-- The actual lower interval of a relator apex is its valid attaching circle. -/
def relatorCircleOrderIso : RelatorCircle w j ≃o StrictBelow (apexOf w j) where
  toEquiv := Equiv.ofBijective (relatorCircleToBelow w j)
    ⟨relatorCircleToBelow_injective w j, relatorCircleToBelow_surjective w j⟩
  map_rel_iff' := by rfl
end

section
open Comb
variable {α J P : Type u} [PartialOrder P] (w : J → List (α × Bool))
theorem presPos_apex_maximal j p (hp : apexOf w j ≤ p) :
    p = apexOf w j := by
  cases p with
  | inl p => exact hp.elim
  | inr k => exact congrArg Sum.inr hp.symm

theorem presCover_apex_maximal (f : P → PresPos w) (hf : IsPosetCover f)
    v j (hv : f v = apexOf w j) : ∀ p, v ≤ p → p = v := by
  intro p hp
  have hfp := hf.mono hp
  rw [hv] at hfp
  have he := presPos_apex_maximal w j (f p) hfp
  exact hf.up_inj hp (le_refl v) (he.trans hv.symm)

/-- The actual coefficients around every lifted relator apex form a genuine link one-cycle. -/
theorem presCover_cone_link_cycle (f : P → PresPos w) (hf : IsPosetCover f)
    v j (hv : f v = apexOf w j)
    (c : StrictOrdTri P →₀ ℤ) (hc : Comb.bdry2 (strictOrderCx P) c = 0) :
    Comb.bdry1 (strictOrderCx (StrictBelow v)) (strictTopLinkChain v c) = 0 :=
  strictTopLink_cycle v (presCover_apex_maximal w f hf v j hv) c hc
end

section
open Comb
variable {α J : Type u}
def roseDimension : Rose α → ℕ
  | Rose.base => 1
  | Rose.mid _ => 1
  | Rose.edg _ _ => 2

theorem roseDimension_monotone : Monotone (roseDimension (α := α)) := by
  intro x y h
  change Rose.le x y at h
  cases x <;> cases y <;> simp_all [Rose.le, roseDimension]

theorem roseDimension_strictMono : StrictMono (roseDimension (α := α)) := by
  intro x y h
  have hl := le_of_lt h
  change Rose.le x y at hl
  cases x <;> cases y <;> simp_all [Rose.le, roseDimension]

def circleDimension (w : J → List (α × Bool)) (x : TCirc w) : ℕ := by
  classical
  exact if x.2.1 < (w x.1).length ∧
    (x.2.2 = CPos.cedgL ∨ x.2.2 = CPos.cedgR) then 1 else 0

theorem circleDimension_le_one (w : J → List (α × Bool)) x :
    circleDimension w x ≤ 1 := by
  unfold circleDimension
  split <;> omega

theorem circleDimension_strictMono (w : J → List (α × Bool)) :
    StrictMono (circleDimension w) := by
  intro x y h
  have hn := ne_of_lt h
  have hl := le_of_lt h
  rcases hl with he | hl
  · tauto
  obtain ⟨j, k, t⟩ := x
  obtain ⟨j', k', t'⟩ := y
  obtain ⟨hj, hk, htags⟩ := hl
  subst j'
  grind [circleDimension]

theorem circleDimension_lt_aFun (w : J → List (α × Bool)) x :
    circleDimension w x < roseDimension (aFun w x) := by
  obtain ⟨j, k, t⟩ := x
  by_cases hk : k < (w j).length
  · obtain ⟨p, hp⟩ := exists_get_of_lt w hk
    cases t <;> simp_all [circleDimension, aFun, roseDimension]
  · have hp : (w j)[k]? = none := List.getElem?_eq_none (by omega)
    cases t <;> simp_all [circleDimension, aFun, roseDimension]

def cylinderDimension (w : J → List (α × Bool)) : CylBase w → ℕ :=
  Sum.elim roseDimension (circleDimension w)

theorem cylinderDimension_strictMono (w : J → List (α × Bool)) :
    StrictMono (cylinderDimension w) := by
  intro p q h
  have hn := ne_of_lt h
  have hl := le_of_lt h
  cases p with
  | inl p =>
    cases q with
    | inl q =>
      exact roseDimension_strictMono (lt_of_le_of_ne hl (by
        intro he; exact hn (congrArg Sum.inl he)))
    | inr q => exact hl.elim
  | inr p =>
    cases q with
    | inl q =>
      exact (circleDimension_lt_aFun w p).trans_le (roseDimension_monotone hl)
    | inr q =>
      exact circleDimension_strictMono w (lt_of_le_of_ne hl (by
        intro he; exact hn (congrArg Sum.inr he)))

def presPosDimension (w : J → List (α × Bool)) : PresPos w → ℕ :=
  Sum.elim (cylinderDimension w) (fun _ => 2)

theorem presPosDimension_le_two (w : J → List (α × Bool)) p :
    presPosDimension w p ≤ 2 := by
  cases p with
  | inl p =>
    cases p with
    | inl r => cases r <;> simp [presPosDimension, cylinderDimension, roseDimension]
    | inr c => exact (circleDimension_le_one w c).trans (by decide)
  | inr j => exact le_refl _

theorem presPosDimension_strictMono (w : J → List (α × Bool)) :
    StrictMono (presPosDimension w) := by
  intro p q h
  have hn := ne_of_lt h
  have hl := le_of_lt h
  cases p with
  | inl p =>
    cases q with
    | inl q =>
      exact cylinderDimension_strictMono w (lt_of_le_of_ne hl (by
        intro he; exact hn (congrArg Sum.inl he)))
    | inr j =>
      obtain ⟨r, hr, hpr⟩ := hl
      obtain ⟨k, t, _, he⟩ := hr
      subst r
      have hm := (cylinderDimension_strictMono w).monotone hpr
      have hb := circleDimension_le_one w (TCirc.pt w j k t)
      change cylinderDimension w p < 2
      change cylinderDimension w p ≤ circleDimension w (TCirc.pt w j k t) at hm
      omega
  | inr j =>
    cases q with
    | inl q => exact hl.elim
    | inr k => tauto
theorem rose_strict_triangles_empty : IsEmpty (StrictOrdTri (Rose α)) := by
  refine ⟨fun t => ?_⟩
  have h01 := roseDimension_strictMono t.2.1
  have h12 := roseDimension_strictMono t.2.2
  have hlo : 1 ≤ roseDimension t.1.1 := by cases t.1.1 <;> simp [roseDimension]
  have hhi : roseDimension t.1.2.2 ≤ 2 := by cases t.1.2.2 <;> simp [roseDimension]
  omega

theorem cylinder_strict_three_flags_empty (w : J → List (α × Bool)) :
    IsEmpty (StrictOrdTet (CylBase w)) := by
  refine ⟨fun t => ?_⟩
  have h01 := cylinderDimension_strictMono w t.2.1
  have h12 := cylinderDimension_strictMono w t.2.2.1
  have h23 := cylinderDimension_strictMono w t.2.2.2
  have hb := presPosDimension_le_two w (ConeAdj.inc (S := circSet w) t.1.2.2.2)
  change cylinderDimension w t.1.2.2.2 ≤ 2 at hb
  omega

end

section
open Comb
variable {α J P : Type u} [PartialOrder P] (w : J → List (α × Bool))
  {f : P → CylBase w} (hf : IsPosetCover f)
include hf

def cylinderCoverCollapse : P → P :=
  hf.upTransform (cylCollapse (aHom w)) (le_cylIn_cylRetr (aHom w))

theorem cylinderCoverCollapse_monotone : Monotone (cylinderCoverCollapse w hf) :=
  hf.upTransform_monotone _ (cylCollapse_monotone (aHom w)) _

theorem cylinderCoverCollapse_projection p :
    f (cylinderCoverCollapse w hf p) = cylCollapse (aHom w) (f p) :=
  (hf.upTransform_spec _ _ p).2

theorem cylinderCover_strict_three_flags_empty : IsEmpty (StrictOrdTet P) := by
  refine ⟨fun t => ?_⟩
  exact (cylinder_strict_three_flags_empty w).false (⟨(f t.1.1, f t.1.2.1, f t.1.2.2.1, f t.1.2.2.2),
    hf.strictMono t.2.1, hf.strictMono t.2.2.1, hf.strictMono t.2.2.2⟩ :
    StrictOrdTet (CylBase w))

theorem cylinderCover_normalized_collapse_triangle_zero t :
    normalizeOrdTriangle
      ((orderCxMap (cylinderCoverCollapse w hf)
        (cylinderCoverCollapse_monotone w hf)).onF t) = 0 := by
  unfold normalizeOrdTriangle
  split
  · rename_i h
    have h01 := hf.strictMono h.1
    have h12 := hf.strictMono h.2
    change f (cylinderCoverCollapse w hf t.1.1) <
      f (cylinderCoverCollapse w hf t.1.2.1) at h01
    erw [cylinderCoverCollapse_projection w hf, cylinderCoverCollapse_projection w hf] at h01 h12
    exact False.elim ((rose_strict_triangles_empty (α := α)).false (⟨(cylRetr (aHom w) (f t.1.1),
      cylRetr (aHom w) (f t.1.2.1), cylRetr (aHom w) (f t.1.2.2)), h01, h12⟩ :
      StrictOrdTri (Rose α)))
  · rfl

theorem cylinderCover_normalized_collapse_zero c :
    normalizedStrictChain2 (cylinderCoverCollapse w hf)
      (cylinderCoverCollapse_monotone w hf) c = 0 := by
  induction c using Finsupp.induction_linear with
  | single t n =>
    rw [normalizedStrictChain2_single, cylinderCover_normalized_collapse_triangle_zero,
      smul_zero]

  | _ => simp_all
/-- The genuine preimage of the presentation cylinder has no strict two-cycles
in any actual covering poset. -/
theorem cylinderCover_two_cycle_zero c
    (hc : Comb.bdry2 (strictOrderCx P) c = 0) : c = 0 := by
  obtain ⟨y, hy⟩ := strict_cycle_comparable_boundary id (cylinderCoverCollapse w hf)
    monotone_id (cylinderCoverCollapse_monotone w hf)
    (hf.le_upTransform (cylCollapse (aHom w)) (le_cylIn_cylRetr (aHom w))) c hc
  haveI := cylinderCover_strict_three_flags_empty w hf
  have hy0 : y = 0 := by
    ext t
    exact isEmptyElim t
  simp_all [map_zero, cylinderCover_normalized_collapse_zero, normalizedStrictChain2_id]
end

section
open Comb
variable {α J P : Type u} [PartialOrder P] (w : J → List (α × Bool))
  (f : P → PresPos w) (hf : IsPosetCover f)
include hf


/-- A genuine presentation-cover cycle whose triangles avoid the relator cone
vertices is zero. Thus relator-cone triangles detect every actual two-cycle. -/
theorem presCover_cycle_zero_of_cylinder_support c
    (hc : Comb.bdry2 (strictOrderCx P) c = 0)
    (hs : ∀ t ∈ c.support, f t.1.2.2 ∈ coneAdjBaseSet (S := circSet w)) : c = 0 := by
  let S := {p | f p ∈ coneAdjBaseSet (S := circSet w)}
  have hsup : ∀ t ∈ c.support, t.1.1 ∈ S ∧ t.1.2.1 ∈ S ∧ t.1.2.2 ∈ S := by
    intro t ht
    have hlast := hs t ht
    exact ⟨coneAdjBaseSet_down_closed hlast (hf.mono (t.2.1.le.trans t.2.2.le)),
      coneAdjBaseSet_down_closed hlast (hf.mono t.2.2.le), hlast⟩
  obtain ⟨d, hd, hdc⟩ := exists_strictSubposet_cycle S c hsup hc
  have hz := (fun c hc => cylinderCover_two_cycle_zero w (coneAdjCoverBaseEnd_isPosetCover f hf) c hc) d hdc
  simp_all

/-- Equality of relator-cone triangle coefficients detects equality of actual cover cycles. -/
theorem presCover_cycles_eq_of_cone_coefficients c d
    (hc : Comb.bdry2 (strictOrderCx P) c = 0)
    (hd : Comb.bdry2 (strictOrderCx P) d = 0)
    (he : ∀ t, f t.1.2.2 ∉ coneAdjBaseSet (S := circSet w) → c t = d t) : c = d := by
  have hcd : Comb.bdry2 (strictOrderCx P) (c - d) = 0 := by simp_all
  have hs : ∀ t ∈ (c - d).support, f t.1.2.2 ∈ coneAdjBaseSet (S := circSet w) := by
    intro t ht
    by_contra hn
    have hz : (c - d) t = 0 := by simp [Finsupp.sub_apply, he t hn, sub_self]
    exact (Finsupp.mem_support_iff.mp ht) hz
  exact sub_eq_zero.mp (presCover_cycle_zero_of_cylinder_support w f hf (c - d) hcd hs)
end

section
open Comb
variable {α J P : Type u} [PartialOrder P] (w : J → List (α × Bool))
  (f : P → CylBase w) (hf : IsPosetCover f)
def cylinderCoverRoseSet : Set P := {p | ∃ x, f p = cylIn (aHom w) x}

theorem cylinderCoverCollapse_mem_rose p :
    cylinderCoverCollapse w hf p ∈ cylinderCoverRoseSet w f :=
  ⟨cylRetr (aHom w) (f p), cylinderCoverCollapse_projection w hf p⟩

/-- Every surviving genuine edge of a collapsed finite chain lies in the actual rose preimage. -/
theorem cylinderCoverCollapsedChain_support_rose c :
    ∀ e ∈ (normalizedStrictChain1 (cylinderCoverCollapse w hf)
      (cylinderCoverCollapse_monotone w hf) c).support,
      e.1.1 ∈ cylinderCoverRoseSet w f ∧ e.1.2 ∈ cylinderCoverRoseSet w f := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd =>
    intro e he
    rw [map_add] at he
    rcases Finset.mem_union.mp (Finsupp.support_add he) with h | h
    · exact hc e h
    · exact hd e h
  | single t n =>
    intro e he
    rw [normalizedStrictChain1_single] at he
    by_cases h : cylinderCoverCollapse w hf t.1.1 = cylinderCoverCollapse w hf t.1.2
    · simp_all [normalizeOrdEdge]
    · simp only [normalizeOrdEdge, dif_neg h] at he
      let r : StrictOrdEdge P := ⟨(cylinderCoverCollapse w hf t.1.1,
        cylinderCoverCollapse w hf t.1.2),
        lt_of_le_of_ne (cylinderCoverCollapse_monotone w hf t.2.le) h⟩
      have hr : e = r := by
        by_contra hn
        have hz : (n • Finsupp.single r (1 : ℤ)) e = 0 := by simp [Ne.symm hn]
        exact (Finsupp.mem_support_iff.mp he) hz
      subst e
      exact ⟨cylinderCoverCollapse_mem_rose w f hf t.1.1,
        cylinderCoverCollapse_mem_rose w f hf t.1.2⟩
end

section
open Comb
open scoped Topology
variable {A J : Type} (w : J → List (A × Bool))
def presCylinderRealizationHomotopyEquiv :
    ContinuousMap.HomotopyEquiv (orderNerveRealization (CylBase w))
      (orderNerveRealization (Rose A)) :=
  rankOneCylinderRealizationHomotopyEquiv (aHom w) (circleDimension w)
    (circleDimension_strictMono w) (circleDimension_le_one w)
end

section
open Comb
variable {α J : Type u} (w : J → List (α × Bool))
def cylinderRoseSet : Set (CylBase w) := {p | ∃ x, p = cylIn (aHom w) x}

def cylinderRoseInclusion (x : Rose α) : cylinderRoseSet w :=
  ⟨cylIn (aHom w) x, x, rfl⟩

theorem cylinderRoseInclusion_injective : Function.Injective (cylinderRoseInclusion w) := by
  intro x y h
  exact Sum.inl.inj (congrArg Subtype.val h)

theorem cylinderRoseInclusion_surjective : Function.Surjective (cylinderRoseInclusion w) := by
  rintro ⟨p, x, hx⟩
  aesop

/-- The actual inner end of the cylinder is order isomorphic to the actual rose. -/
def cylinderRoseOrderIso : Rose α ≃o cylinderRoseSet w where
  toEquiv := Equiv.ofBijective (cylinderRoseInclusion w)
    ⟨cylinderRoseInclusion_injective w, cylinderRoseInclusion_surjective w⟩
  map_rel_iff' := by intro x y; rfl

variable {P : Type u} [PartialOrder P] (f : P → CylBase w)

/-- The actual projection from the actual rose preimage to the actual rose. -/
def cylinderCoverRoseEnd (p : cylinderCoverRoseSet w f) : Rose α :=
  (cylinderRoseOrderIso w).symm ⟨f p.val, p.property⟩

theorem cylinderCoverRoseEnd_isPosetCover (hf : IsPosetCover f) :
    IsPosetCover (cylinderCoverRoseEnd w f) :=
  (hf.restriction f (cylinderRoseSet w)).postcompose_orderIso (cylinderRoseOrderIso w).symm

theorem cylinderCoverRoseEnd_projection p :
    cylIn (aHom w) (cylinderCoverRoseEnd w f p) = f p.val :=
  congrArg Subtype.val ((cylinderRoseOrderIso w).apply_symm_apply ⟨f p.val, p.property⟩)
end

section
open Comb
variable {α J P : Type u} [PartialOrder P] (w : J → List (α × Bool))
  (f : P → PresPos w)
def presCoverRoseFibreEquiv x :
    {p : cylinderCoverRoseSet w (coneAdjCoverBaseEnd f) //
      cylinderCoverRoseEnd w (coneAdjCoverBaseEnd f) p = x} ≃
    {p : P // f p = iRose w x} where
  toFun p := ⟨p.val.val.val, by
    have h := cylinderCoverRoseEnd_projection w (coneAdjCoverBaseEnd f) p.val
    rw [p.property] at h
    exact (coneAdjCoverBaseEnd_spec f p.val.val).symm.trans (congrArg ConeAdj.inc h.symm)⟩
  invFun p := by
    let b : {p : P // f p ∈ coneAdjBaseSet (S := circSet w)} :=
      ⟨p.val, cylIn (aHom w) x, p.property.symm⟩
    have hb : coneAdjCoverBaseEnd f b = cylIn (aHom w) x :=
      Sum.inl.inj ((coneAdjCoverBaseEnd_spec f b).trans p.property)
    let q : cylinderCoverRoseSet w (coneAdjCoverBaseEnd f) := ⟨b, x, hb⟩
    refine ⟨q, ?_⟩
    exact cylIn_injective (aHom w)
      ((cylinderCoverRoseEnd_projection w (coneAdjCoverBaseEnd f) q).trans hb)
  left_inv p := by rfl
  right_inv p := by rfl
end

section
variable {α J : Type u}
def presNonemptyWords (ρ : J → FreeGroup α) (a : α) (j : J) :
    List (α × Bool) := presWords ρ j ++ [(a, true), (a, false)]

theorem presNonemptyWords_ne_nil (ρ : J → FreeGroup α) a j :
    presNonemptyWords ρ a j ≠ [] := by
  simp [presNonemptyWords]

theorem mk_presNonemptyWords (ρ : J → FreeGroup α) a j :
    FreeGroup.mk (presNonemptyWords ρ a j) = ρ j := by
  have hc : FreeGroup.mk [(a, true), (a, false)] = (1 : FreeGroup α) := by
    change FreeGroup.of a * (FreeGroup.of a)⁻¹ = 1
    exact mul_inv_cancel _
  rw [presNonemptyWords, ← FreeGroup.mul_mk, hc, mul_one, mk_presWords]
end

section
open Comb
variable {α J : Type u}
theorem rose_isConnected : IsConnected (orderCx (Rose α)) := by
  have h : ∀ x : Rose α, orderComponentLabel _ x = orderComponentLabel _ Rose.base := by
    intro x
    cases x with
    | base => rfl
    | mid i =>
        exact (orderComponentLabel_eq_of_le (Rose.mid_le_edg i false)).trans
          (orderComponentLabel_eq_of_le (Rose.base_le_edg i false)).symm
    | edg i b => grind [orderComponentLabel_eq_of_le, Rose.base_le_edg]
  intro x y
  exact (orderComponentLabel_eq_iff _ _).mp ((h x).trans (h y).symm)

/-- Nonempty attaching words give connected genuine presentation poset models. -/
theorem presPos_isConnected (w : J → List (α × Bool)) (hw : ∀ j, w j ≠ []) :
    IsConnected (orderCx (PresPos w)) := by
  apply coneAdj_isConnected (circSet w)
    (cylP_isConnected (aHom w) rose_isConnected)
  intro j
  exact ⟨cylOuter (aHom w) (TCirc.pt w j 0 CPos.cor),
    0, CPos.cor, List.length_pos_iff.mpr (hw j), rfl⟩
end

section
variable {α J : Type u} (ρ : J → FreeGroup α) (w : J → List (α × Bool))
  (hw : ∀ j, FreeGroup.mk (w j) = ρ j)
theorem readingPresW_surjective : Function.Surjective (readingPresW ρ w hw) := by
  intro x
  exact ⟨alphaHomW ρ w hw x, readingPresW_alphaHomW ρ w hw x⟩
end

section
variable {α J : Type u} {G : Type v} [Group G]
  (w : J → List (α × Bool)) (gen : α → G)
theorem trivVal_cmid_of_get j k a
    (ha : (w j)[k]? = some a) :
    trivVal w gen j k CPos.cmid =
      (if a.2 then (1 : G) else gen a.1) * (prefixVal w gen j k)⁻¹ := by
  unfold trivVal
  rw [aFun_cedgL_of_get w ha]
  cases a.2 <;> simp [roseVal]

/-- Inverting the actual midpoint trivialization yields the positive prefix or negative-letter Fox prefix. -/
theorem trivVal_cmid_inv_of_get j k a
    (ha : (w j)[k]? = some a) :
    (trivVal w gen j k CPos.cmid)⁻¹ =
      prefixVal w gen j k * (if a.2 then (1 : G) else (gen a.1)⁻¹) := by grind [trivVal_cmid_of_get, mul_inv_rev, inv_inv]
end

section
open Comb
variable {α J : Type u} {G : Type v} [Group G]
  (w : J → List (α × Bool)) (gen : α → G)
  (hrel : ∀ j, wordVal gen (w j) = 1) (a : PresPos w)
theorem presUniversal_midpoint_reading j k b
    (hb : (w j)[k]? = some b) p q (hle : p ≤ q)
    (hp : uOrderEnd p = iCirc w (TCirc.pt w j k CPos.cmid))
    (hq : uOrderEnd q = apexOf w j) :
    (presCoc w gen hrel).readVertex a p =
      (presCoc w gen hrel).readVertex a q *
        (prefixVal w gen j k * (if b.2 then 1 else (gen b.1)⁻¹)) := by
  rw [(presCoc w gen hrel).readVertex_lower_of_le a p q hle, hp, hq]
  erw [trivVal_cmid_inv_of_get w gen j k b hb]
end

section
instance cPos_finite : Finite CPos := by
  let index : CPos → Fin 4
    | .cor => 0
    | .cmid => 1
    | .cedgL => 2
    | .cedgR => 3
  exact Finite.of_injective index (by
    intro a b h
    cases a <;> cases b <;> simp_all [index])

instance rose_finite {α : Type u} [Finite α] : Finite (Rose α) := by
  let decode : Option (α × Option Bool) → Rose α
    | none => .base
    | some (a, none) => .mid a
    | some (a, some b) => .edg a b
  apply Finite.of_surjective decode
  intro r
  cases r with
  | base => exact ⟨none, rfl⟩
  | mid a => exact ⟨some (a, none), rfl⟩
  | edg a b => exact ⟨some (a, some b), rfl⟩
end

section
open Comb CategoryTheory
variable {α : Type}
def roseCopy (a : α) : Rose PUnit.{1} ↪o Rose α where
  toFun
    | .base => .base
    | .mid _ => .mid a
    | .edg _ b => .edg a b
  inj' := by
    intro p q h
    cases p <;> cases q <;> simp_all
  map_rel_iff' := by
    intro p q
    change Rose.le _ _ ↔ Rose.le p q
    cases p <;> cases q <;> simp [Rose.le]

def roseCopyRealization (a : α) : C(orderNerveRealization (Rose PUnit),
    orderNerveRealization (Rose α)) :=
  (orderNerveRealizationMap (roseCopy a) (roseCopy a).monotone).hom

def orderRoseBase (α : Type) : orderNerveRealization (Rose α) :=
  orderNerveRealizationVertex Rose.base

theorem realizedMap_vertex {P Q : Type} [PartialOrder P] [PartialOrder Q]
    (f : P → Q) hf p :
    orderNerveRealizationMap f hf (orderNerveRealizationVertex p) =
      orderNerveRealizationVertex (f p) := by
  have h := congrArg (fun k => k default)
    (orderNerveRealizationSimplex_natural f hf (ComposableArrows.mk₀ p))
  exact h

@[simp] theorem roseCopyRealization_base a :
    roseCopyRealization a (orderRoseBase PUnit) = orderRoseBase α :=
  realizedMap_vertex (roseCopy a) (roseCopy a).monotone Rose.base

theorem roseCopyRealization_injective (a : α) : Function.Injective (roseCopyRealization a) :=
  orderNerveRealizationMap_injective (roseCopy a) (roseCopy a).monotone (roseCopy a).injective

theorem rose_le_base (p : Rose α) (hp : p ≤ .base) : p = .base := by
  cases p with
  | base => rfl
  | mid a => exact hp.elim
  | edg a b => exact hp.elim

theorem rose_le_mid_has_copy (a : α) (p : Rose α) (hp : p ≤ .mid a) :
    ∃ q, roseCopy a q = p := by
  cases p with
  | base => exact hp.elim
  | mid b => exact ⟨.mid PUnit.unit, congrArg Rose.mid hp.symm⟩
  | edg b s => exact hp.elim

theorem rose_le_edg_has_copy (a : α) (b : Bool) (p : Rose α)
    (hp : p ≤ .edg a b) : ∃ q, roseCopy a q = p := by
  cases p with
  | base => tauto
  | mid c => exact ⟨.mid PUnit.unit, congrArg Rose.mid hp.symm⟩
  | edg c s =>
      exact ⟨.edg PUnit.unit s, congrArg (fun c => Rose.edg c s) hp.1.symm⟩

theorem roseSimplex_copy_lift {n : SimplexCategory}
    (s : (nerve (Rose α)).obj (Opposite.op n)) (a : α)
    (hs : ∀ i, ∃ p, roseCopy a p = s.obj i) :
    ∃ t,
      (nerveMap (roseCopy a).monotone.functor).app _ t = s := by
  choose p hp using hs
  let t :=
    (show Monotone p from fun i j hij =>
      (roseCopy a).le_iff_le.mp (by
        rw [hp i, hp j]
        exact leOfHom (s.map (homOfLE hij)))).functor
  exact ⟨t, CategoryTheory.Functor.ext hp⟩

theorem roseSimplex_cases {n : SimplexCategory}
    (s : (nerve (Rose α)).obj (Opposite.op n)) :
    (∀ i, s.obj i = .base) ∨
      ∃ (a : α) (t : (nerve (Rose PUnit)).obj (Opposite.op n)),
        (nerveMap (roseCopy a).monotone.functor).app _ t = s := by
  let last := Fin.last n.len
  have hle (i : Fin (n.len + 1)) : s.obj i ≤ s.obj last :=
    leOfHom (s.map (homOfLE (Fin.le_last i)))
  cases he : s.obj last with
  | base => simp_all [rose_le_base]
  | mid a =>
      obtain ⟨t, ht⟩ := roseSimplex_copy_lift s a
        (fun i => rose_le_mid_has_copy a _ (he ▸ hle i))
      tauto
  | edg a b =>
      obtain ⟨t, ht⟩ := roseSimplex_copy_lift s a
        (fun i => rose_le_edg_has_copy a b _ (he ▸ hle i))
      tauto

theorem constantSimplex_vertex {P : Type} [PartialOrder P]
    {n : SimplexCategory} (s : (nerve P).obj (Opposite.op n)) (p : P)
    (hs : ∀ i, s.obj i = p) (z : SimplexCategory.toTop.obj n) :
    orderNerveRealizationSimplex P s z = orderNerveRealizationVertex p := by
  apply orderNerveRealizationCoordinates_injective P
  funext q
  rw [orderNerveRealizationCoordinates_simplex, orderNerveRealizationCoordinates_vertex]
  change (∑ i, z.down.weights i * (if s.obj i = q then 1 else 0)) = _
  simp [hs, z.down.total_of_fintype]

theorem orderRoseRealization_continuous_iff {X : Type*} [TopologicalSpace X]
    (f : orderNerveRealization (Rose α) → X) :
    Continuous f ↔ ∀ a, Continuous (f ∘ roseCopyRealization a) := by
  constructor
  · fun_prop
  · intro hf
    apply (orderNerveRealization_continuous_iff (Rose α) f).mpr
    intro n s
    rcases roseSimplex_cases s with hs | ⟨a, t, ht⟩
    · have he : f ∘ orderNerveRealizationSimplex (Rose α) s =
          fun _ => f (orderRoseBase α) :=
        funext (fun z => congrArg f (constantSimplex_vertex s .base hs z))
      rw [he]
      exact continuous_const
    · have he : roseCopyRealization a ∘ orderNerveRealizationSimplex (Rose PUnit) t =
          orderNerveRealizationSimplex (Rose α) s := by
        funext z
        have h := congrArg (fun k => k z)
          (orderNerveRealizationSimplex_natural (roseCopy a) (roseCopy a).monotone t)
        simpa [ht, roseCopyRealization, TopCat.comp_app, Function.comp_apply] using h
      rw [← he]
      exact (hf a).comp (orderNerveRealizationSimplex (Rose PUnit) t).hom.continuous

theorem orderRoseRealization_cases x :
    x = orderRoseBase α ∨ ∃ a u, roseCopyRealization a u = x := by
  obtain ⟨n, s, z, rfl⟩ := orderNerveRealizationSimplex_jointly_surjective (Rose α) x
  rcases roseSimplex_cases s with hs | ⟨a, t, ht⟩
  · exact Or.inl (constantSimplex_vertex s .base hs z)
  · right
    refine ⟨a, orderNerveRealizationSimplex (Rose PUnit) t z, ?_⟩
    have h := congrArg (fun k => k z)
      (orderNerveRealizationSimplex_natural (roseCopy a) (roseCopy a).monotone t)
    simpa [ht, roseCopyRealization, TopCat.comp_app, Function.comp_apply] using h

theorem roseCopy_outside {a b : α} (hab : a ≠ b) (q : Rose PUnit)
    (hq : q ≠ .base) : roseCopy a q ∉ Set.range (roseCopy b) := by
  rintro ⟨p, hp⟩
  cases q <;> cases p <;> simp_all [roseCopy, RelEmbedding.coe_mk]

theorem smallRose_eq_base x
    (hx : ∀ q, q ≠ .base → orderNerveRealizationCoordinates (Rose PUnit) x q = 0) :
    x = orderRoseBase PUnit := by
  letI : Fintype (Rose PUnit) := Fintype.ofFinite _
  have hb : orderNerveRealizationCoordinates (Rose PUnit) x .base = 1 := by
    calc
      orderNerveRealizationCoordinates (Rose PUnit) x .base =
          ∑ q : Rose PUnit, orderNerveRealizationCoordinates (Rose PUnit) x q :=
        (Fintype.sum_eq_single Rose.base hx).symm
      _ = 1 := orderNerveRealizationCoordinates_sum x
  apply orderNerveRealizationCoordinates_injective (Rose PUnit)
  funext q
  rw [orderRoseBase, orderNerveRealizationCoordinates_vertex]
  grind

theorem roseCopyRealization_intersection {a b : α} (hab : a ≠ b)
    (x y : orderNerveRealization (Rose PUnit))
    (h : roseCopyRealization a x = roseCopyRealization b y) :
    x = orderRoseBase PUnit ∧ y = orderRoseBase PUnit := by
  have oneSide {a b : α} (hab : a ≠ b) (x y : orderNerveRealization (Rose PUnit))
      (h : roseCopyRealization a x = roseCopyRealization b y) :
      x = orderRoseBase PUnit := by
    apply smallRose_eq_base
    intro q hq
    have hc := congrArg (fun z => orderNerveRealizationCoordinates (Rose α) z (roseCopy a q)) h
    dsimp only [roseCopyRealization] at hc
    rw [orderNerveRealizationCoordinates_map_injective (roseCopy a)
      (roseCopy a).monotone (roseCopy a).injective] at hc
    exact hc.trans (orderNerveRealizationCoordinates_map_outside
      (roseCopy b) (roseCopy b).monotone y (roseCopy a q) (roseCopy_outside hab q hq))
  tauto
end

section
def roseFourVertex : Fin 4 → Rose PUnit :=
  ![.base, .edg PUnit.unit false, .mid PUnit.unit, .edg PUnit.unit true]

theorem roseFourVertex_injective : Function.Injective roseFourVertex := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [roseFourVertex]

theorem roseFourVertex_surjective : Function.Surjective roseFourVertex := by
  intro p
  cases p with
  | base => exact ⟨0, rfl⟩
  | mid a => cases a; exact ⟨2, rfl⟩
  | edg a b =>
      cases a
      cases b
      · exact ⟨1, rfl⟩
      · exact ⟨3, rfl⟩

def roseFourVertexEquiv : Fin 4 ≃ Rose PUnit :=
  Equiv.ofBijective roseFourVertex ⟨roseFourVertex_injective, roseFourVertex_surjective⟩
end

section
variable {α β γ J K L : Type u}
structure PresWordEmbedding (w : J → List (α × Bool)) (v : K → List (β × Bool)) where
  gen : α ↪ β
  cell : J ↪ K
  word : ∀ j, v (cell j) = (w j).map (fun p => (gen p.1, p.2))

namespace PresWordEmbedding
variable {w : J → List (α × Bool)} {v : K → List (β × Bool)}
  {z : L → List (γ × Bool)} (h : PresWordEmbedding w v)

def roseMap : Rose α ↪o Rose β where
  toFun
    | .base => .base
    | .mid a => .mid (h.gen a)
    | .edg a b => .edg (h.gen a) b
  inj' := by
    intro x y he
    cases x <;> cases y <;> simp_all [h.gen.injective.eq_iff]
  map_rel_iff' := by
    intro x y
    change Rose.le _ _ ↔ Rose.le x y
    cases x <;> cases y <;> simp [Rose.le, h.gen.injective.eq_iff, Function.Embedding.coeFn_mk]

def circleFun (c : TCirc w) : TCirc v := (h.cell c.1, c.2)

theorem word_length j : (v (h.cell j)).length = (w j).length := by
  simp [h.word, List.length_map]

theorem circleFun_injective : Function.Injective h.circleFun := by
  rintro ⟨j, k, t⟩ ⟨j', k', t'⟩ he
  exact Prod.ext (h.cell.injective (congrArg Prod.fst he))
    (congrArg (Prod.snd : K × ℕ × CPos → ℕ × CPos) he)

theorem circleFun_le_iff c d : h.circleFun c ≤ h.circleFun d ↔ c ≤ d := by
  rcases c with ⟨j, k, t⟩
  rcases d with ⟨j', k', t'⟩
  change h.circleFun _ = h.circleFun _ ∨ TCirc.lt v _ _ ↔
    (j, k, t) = (j', k', t') ∨ TCirc.lt w _ _
  rw [h.circleFun_injective.eq_iff]
  simp only [circleFun, TCirc.lt, TCirc.csucc, h.cell.injective.eq_iff, h.word_length]

def circleMap : TCirc w ↪o TCirc v where
  toFun := h.circleFun
  inj' := h.circleFun_injective
  map_rel_iff' := h.circleFun_le_iff _ _

theorem attaching_map c : aFun v (h.circleFun c) = h.roseMap (aFun w c) := by
  rcases c with ⟨j, k, t⟩
  have he : (v (h.cell j))[k]? = ((w j)[k]?).map (fun p => (h.gen p.1, p.2)) := by
    rw [h.word, List.getElem?_map]
  cases t <;> simp [circleFun, aFun, he] <;>
    cases hg : (w j)[k]? <;> rfl

def posFun : PresPos w → PresPos v
  | .inl (.inl r) => iRose v (h.roseMap r)
  | .inl (.inr c) => iCirc v (h.circleFun c)
  | .inr j => apexOf v (h.cell j)

theorem circle_le_apex_iff c j :
    iCirc w c ≤ apexOf w j ↔ c.1 = j ∧ c.2.1 < (w j).length := by
  constructor
  · intro hc
    rcases (presPos_le_apex_iff w j _).mp hc with he | ⟨k, t, hk, he⟩
    · cases he
    · have he' := Sum.inr.inj (Sum.inl.inj he)
      rw [he']
      exact ⟨rfl, hk⟩
  · rintro ⟨hj, hk⟩
    rcases c with ⟨j', k, t⟩
    change j' = j at hj
    subst j'
    exact iCirc_le_apexOf w t hk

theorem rose_not_le_apex r j : ¬ iRose w r ≤ apexOf w j := by
  intro hr
  rcases (presPos_le_apex_iff w j _).mp hr with he | ⟨k, t, hk, he⟩ <;> cases he

theorem posFun_injective : Function.Injective h.posFun := by
  intro p q he
  cases p with
  | inr j =>
    cases q with
    | inr k => exact congrArg Sum.inr (h.cell.injective (Sum.inr.inj he))
    | inl q => cases q <;> cases he
  | inl p =>
    cases q with
    | inr k => cases p <;> cases he
    | inl q =>
      cases p with
      | inl r =>
        cases q with
        | inl s => exact congrArg (iRose w) (h.roseMap.injective (Sum.inl.inj (Sum.inl.inj he)))
        | inr c => cases he
      | inr c =>
        cases q with
        | inl r => cases he
        | inr d => exact congrArg (iCirc w) (h.circleFun_injective (Sum.inr.inj (Sum.inl.inj he)))

theorem posFun_le_iff p q : h.posFun p ≤ h.posFun q ↔ p ≤ q := by
  cases p with
  | inr j =>
    cases q with
    | inr k => exact h.cell.injective.eq_iff
    | inl q => cases q <;> exact Iff.rfl
  | inl p =>
    cases q with
    | inr j =>
      cases p with
      | inl r => exact iff_of_false (rose_not_le_apex _ _) (rose_not_le_apex _ _)
      | inr c =>
        erw [circle_le_apex_iff, circle_le_apex_iff]
        simp [circleFun, h.cell.injective.eq_iff, h.word_length]
    | inl q =>
      cases p with
      | inl r =>
        cases q with
        | inl s => exact h.roseMap.le_iff_le
        | inr c => exact Iff.rfl
      | inr c =>
        cases q with
        | inl r =>
          change aFun v (h.circleFun c) ≤ h.roseMap r ↔ aFun w c ≤ r
          rw [h.attaching_map]
          exact h.roseMap.le_iff_le
        | inr d => exact h.circleFun_le_iff c d

def posMap : PresPos w ↪o PresPos v where
  toFun := h.posFun
  inj' := h.posFun_injective
  map_rel_iff' := h.posFun_le_iff _ _

end PresWordEmbedding
end

section
variable {α β J K : Type u} [DecidableEq α] [DecidableEq β]
def presCanonicalWords (ρ : J → FreeGroup α) (a : α) (j : J) : List (α × Bool) :=
  (ρ j).toWord ++ [(a, true), (a, false)]

theorem presCanonicalWords_ne_nil (ρ : J → FreeGroup α) a j :
    presCanonicalWords ρ a j ≠ [] := by
  simp [presCanonicalWords]

theorem presCanonicalWords_positive (ρ : J → FreeGroup α) a j :
    0 < (presCanonicalWords ρ a j).length := by
  simp [presCanonicalWords]

theorem mk_presCanonicalWords (ρ : J → FreeGroup α) a j :
    FreeGroup.mk (presCanonicalWords ρ a j) = ρ j := by
  have hc : FreeGroup.mk [(a, true), (a, false)] = (1 : FreeGroup α) := by
    change FreeGroup.of a * (FreeGroup.of a)⁻¹ = 1
    exact mul_inv_cancel _
  rw [presCanonicalWords, ← FreeGroup.mul_mk, hc, mul_one, FreeGroup.mk_toWord]

theorem presCanonicalWords_map (ρ : J → FreeGroup α) (σ : K → FreeGroup β)
    (f : α ↪ β) (g : J ↪ K) (h : ∀ j, σ (g j) = FreeGroup.map f (ρ j))
    (a : α) (j : J) :
    presCanonicalWords σ (f a) (g j) =
      (presCanonicalWords ρ a j).map (fun p => (f p.1, p.2)) := by
  simp [presCanonicalWords, h, FiniteChains.toWord_map f f.injective,
    List.map_append, List.map_cons, List.map_nil]

/-- A labelled inclusion of group presentations now gives a literal word embedding,
with no independent compatibility assumption on the representatives. -/
def canonicalPresWordEmbedding (ρ : J → FreeGroup α) (σ : K → FreeGroup β)
    (f : α ↪ β) (g : J ↪ K) (h : ∀ j, σ (g j) = FreeGroup.map f (ρ j)) (a : α) :
    PresWordEmbedding (presCanonicalWords ρ a) (presCanonicalWords σ (f a)) where
  gen := f
  cell := g
  word := presCanonicalWords_map ρ σ f g h a
end

section
open Comb
variable {α J : Type u} (w : J → List (α × Bool)) (j : J)
theorem tCirc_strict_of_lt_relation {x y} (h : TCirc.lt w x y) : x < y := by
  apply lt_of_le_of_ne (show x ≤ y from Or.inr h)
  intro he
  have hl := TCirc.lt_left_tag w h
  have hr := TCirc.lt_right_tag w h
  grind

def relatorCirclePoint (k : Fin (w j).length) (s : CPos) : RelatorCircle w j :=
  ⟨TCirc.pt w j k s, rfl, k.isLt⟩

def relatorCircleNext (k : Fin (w j).length) : Fin (w j).length :=
  ⟨TCirc.csucc w j k, Nat.mod_lt _ (by have := k.isLt; omega)⟩

def relatorCircleEdge0 (k : Fin (w j).length) : StrictOrdEdge (RelatorCircle w j) :=
  ⟨(relatorCirclePoint w j k CPos.cor, relatorCirclePoint w j k CPos.cedgL),
    tCirc_strict_of_lt_relation w ⟨rfl, k.isLt, Or.inl ⟨rfl, rfl, rfl⟩⟩⟩

def relatorCircleEdge1 (k : Fin (w j).length) : StrictOrdEdge (RelatorCircle w j) :=
  ⟨(relatorCirclePoint w j k CPos.cmid, relatorCirclePoint w j k CPos.cedgL),
    tCirc_strict_of_lt_relation w ⟨rfl, k.isLt, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩⟩

def relatorCircleEdge2 (k : Fin (w j).length) : StrictOrdEdge (RelatorCircle w j) :=
  ⟨(relatorCirclePoint w j k CPos.cmid, relatorCirclePoint w j k CPos.cedgR),
    tCirc_strict_of_lt_relation w ⟨rfl, k.isLt, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))⟩⟩

def relatorCircleEdge3 (k : Fin (w j).length) : StrictOrdEdge (RelatorCircle w j) :=
  ⟨(relatorCirclePoint w j (relatorCircleNext w j k) CPos.cor,
      relatorCirclePoint w j k CPos.cedgR),
    tCirc_strict_of_lt_relation w ⟨rfl, k.isLt, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))⟩⟩

def relatorCircleEdgeForget (e : StrictOrdEdge (RelatorCircle w j)) : StrictOrdEdge (TCirc w) :=
  ⟨(e.1.1.1, e.1.2.1), e.2⟩

theorem relatorCircleEdgeForget_injective : Function.Injective (relatorCircleEdgeForget w j) := by
  intro e d h
  apply Subtype.ext
  apply Prod.ext <;> apply Subtype.ext
  · exact congrArg (fun e => e.1.1) h
  · exact congrArg (fun e => e.1.2) h

/-- The four explicit incidences exhaust the actual valid attaching-circle edges. -/
theorem relatorCircle_edge_cases e :
    ∃ k, e = relatorCircleEdge0 w j k ∨
      e = relatorCircleEdge1 w j k ∨ e = relatorCircleEdge2 w j k ∨
      e = relatorCircleEdge3 w j k := by
  let e' := relatorCircleEdgeForget w j e
  obtain ⟨j', k, hk, he⟩ := tCirc_strict_edge_cases w e'
  have hj' : e'.1.2.1 = j' := by aesop
  have hj := hj'.symm.trans e.1.2.2.1
  rw [hj] at hk he
  refine ⟨⟨k, hk⟩, ?_⟩
  rcases he with he | he | he | he
  · left
    apply relatorCircleEdgeForget_injective w j
    exact Subtype.ext he
  · right; left
    apply relatorCircleEdgeForget_injective w j
    exact Subtype.ext he
  · right; right; left
    apply relatorCircleEdgeForget_injective w j
    exact Subtype.ext he
  · right; right; right
    apply relatorCircleEdgeForget_injective w j
    exact Subtype.ext he
theorem relatorCircleAttaching_strictMono :
    StrictMono (fun x : RelatorCircle w j => aFun w x.val) := by
  have he : ∀ e : StrictOrdEdge (RelatorCircle w j),
      aFun w e.val.1.val < aFun w e.val.2.val := by
    intro e
    obtain ⟨k, he⟩ := relatorCircle_edge_cases w j e
    obtain ⟨a, ha⟩ := exists_get_of_lt w k.isLt
    rcases he with rfl | rfl | rfl | rfl
    · change aFun w (TCirc.pt w j k.val CPos.cor) <
        aFun w (TCirc.pt w j k.val CPos.cedgL)
      rw [aFun_pt_cor, aFun_pt_cedgL_of_get w ha]
      exact (roseBaseEdge a.1 (!a.2)).property
    · change aFun w (TCirc.pt w j k.val CPos.cmid) <
        aFun w (TCirc.pt w j k.val CPos.cedgL)
      rw [aFun_pt_cmid_of_get w ha, aFun_pt_cedgL_of_get w ha]
      exact (roseMidEdge a.1 (!a.2)).property
    · change aFun w (TCirc.pt w j k.val CPos.cmid) <
        aFun w (TCirc.pt w j k.val CPos.cedgR)
      rw [aFun_pt_cmid_of_get w ha, aFun_pt_cedgR_of_get w ha]
      exact (roseMidEdge a.1 a.2).property
    · change aFun w (TCirc.pt w j (relatorCircleNext w j k).val CPos.cor) <
        aFun w (TCirc.pt w j k.val CPos.cedgR)
      rw [aFun_pt_cor, aFun_pt_cedgR_of_get w ha]
      exact (roseBaseEdge a.1 a.2).property
  intro x y h
  exact he ⟨(x, y), h⟩

theorem relatorCircle_boundary_left
    (c : StrictOrdEdge (RelatorCircle w j) →₀ ℤ) k :
    (Comb.bdry1 (strictOrderCx (RelatorCircle w j)) c)
      (relatorCirclePoint w j k CPos.cedgL) =
        c (relatorCircleEdge0 w j k) + c (relatorCircleEdge1 w j k) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp [map_add, Finsupp.add_apply, hc, hd]; ring
  | single e n =>
    obtain ⟨l, he⟩ := relatorCircle_edge_cases w j e
    rcases he with rfl | rfl | rfl | rfl <;>
      simp [Comb.bdry1, strictOrderCx, relatorCircleEdge0, relatorCircleEdge1,
        relatorCircleEdge2, relatorCircleEdge3, relatorCirclePoint, TCirc.pt,
        Finsupp.single_apply, RelatorCircle, StrictOrdEdge, TCirc]

theorem relatorCircle_boundary_mid
    (c : StrictOrdEdge (RelatorCircle w j) →₀ ℤ) k :
    (Comb.bdry1 (strictOrderCx (RelatorCircle w j)) c)
      (relatorCirclePoint w j k CPos.cmid) =
        -c (relatorCircleEdge1 w j k) - c (relatorCircleEdge2 w j k) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp [map_add, Finsupp.add_apply, hc, hd]; ring
  | single e n =>
    obtain ⟨l, he⟩ := relatorCircle_edge_cases w j e
    rcases he with rfl | rfl | rfl | rfl <;>
      simp [Comb.bdry1, strictOrderCx, relatorCircleEdge0, relatorCircleEdge1,
        relatorCircleEdge2, relatorCircleEdge3, relatorCirclePoint, TCirc.pt,
        Finsupp.single_apply, RelatorCircle, StrictOrdEdge, TCirc]

theorem relatorCircle_boundary_right
    (c : StrictOrdEdge (RelatorCircle w j) →₀ ℤ) k :
    (Comb.bdry1 (strictOrderCx (RelatorCircle w j)) c)
      (relatorCirclePoint w j k CPos.cedgR) =
        c (relatorCircleEdge2 w j k) + c (relatorCircleEdge3 w j k) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp [map_add, Finsupp.add_apply, hc, hd]; ring
  | single e n =>
    obtain ⟨l, he⟩ := relatorCircle_edge_cases w j e
    rcases he with rfl | rfl | rfl | rfl <;>
      simp [Comb.bdry1, strictOrderCx, relatorCircleEdge0, relatorCircleEdge1,
        relatorCircleEdge2, relatorCircleEdge3, relatorCirclePoint, TCirc.pt,
        Finsupp.single_apply, RelatorCircle, StrictOrdEdge, TCirc]
    grind

theorem relatorCircleNext_injective : Function.Injective (relatorCircleNext w j) := by
  intro k l he
  have he' := congrArg Fin.val he
  change (k.val + 1) % (w j).length = (l.val + 1) % (w j).length at he'
  have hk := k.isLt
  have hl := l.isLt
  apply Fin.ext
  by_cases hks : k.val + 1 < (w j).length <;>
    by_cases hls : l.val + 1 < (w j).length
  · simp_all [Nat.mod_eq_of_lt]
  · have hs : l.val + 1 = (w j).length := by omega
    rw [Nat.mod_eq_of_lt hks, hs, Nat.mod_self] at he'
    omega
  · have hs : k.val + 1 = (w j).length := by omega
    rw [hs, Nat.mod_self, Nat.mod_eq_of_lt hls] at he'
    omega
  · omega

theorem relatorCircle_boundary_corner
    (c : StrictOrdEdge (RelatorCircle w j) →₀ ℤ) k :
    (Comb.bdry1 (strictOrderCx (RelatorCircle w j)) c)
      (relatorCirclePoint w j (relatorCircleNext w j k) CPos.cor) =
        -c (relatorCircleEdge0 w j (relatorCircleNext w j k)) -
          c (relatorCircleEdge3 w j k) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp [map_add, Finsupp.add_apply, hc, hd]; ring
  | single e n =>
    obtain ⟨l, he⟩ := relatorCircle_edge_cases w j e
    rcases he with rfl | rfl | rfl | rfl <;>
      simp [Comb.bdry1, strictOrderCx, relatorCircleEdge0, relatorCircleEdge1,
        relatorCircleEdge2, relatorCircleEdge3, relatorCirclePoint, TCirc.pt,
        Finsupp.single_apply, RelatorCircle, StrictOrdEdge, TCirc]
    by_cases h : l = k
    · simp_all
    · have hn : (relatorCircleNext w j l).val ≠ (relatorCircleNext w j k).val := by
        intro he
        exact h (relatorCircleNext_injective w j (Fin.ext he))
      simp [hn]

theorem relatorCircle_cycle_coefficients
    (c : StrictOrdEdge (RelatorCircle w j) →₀ ℤ)
    (hc : Comb.bdry1 (strictOrderCx (RelatorCircle w j)) c = 0)
    k :
    c (relatorCircleEdge1 w j k) = -c (relatorCircleEdge0 w j k) ∧
    c (relatorCircleEdge2 w j k) = c (relatorCircleEdge0 w j k) ∧
    c (relatorCircleEdge3 w j k) = -c (relatorCircleEdge0 w j k) ∧
    c (relatorCircleEdge0 w j (relatorCircleNext w j k)) =
      c (relatorCircleEdge0 w j k) := by
  have hl := relatorCircle_boundary_left w j c k
  have hm := relatorCircle_boundary_mid w j c k
  have hr := relatorCircle_boundary_right w j c k
  have hk := relatorCircle_boundary_corner w j c k
  grind

theorem relatorCircle_successor_invariant_constant
    (a : Fin (w j).length → ℤ)
    (ha : ∀ k, a (relatorCircleNext w j k) = a k)
    (hpos : 0 < (w j).length) k :
    a k = a ⟨0, hpos⟩ := by
  have hi : ∀ n (hn : n < (w j).length), a ⟨n, hn⟩ = a ⟨0, hpos⟩ := by
    intro n
    induction n with
    | zero => intro hn; rfl
    | succ n ih =>
      intro hn
      have hp : n < (w j).length := by omega
      have hs : relatorCircleNext w j ⟨n, hp⟩ = ⟨n + 1, hn⟩ := by
        apply Fin.ext
        exact Nat.mod_eq_of_lt hn
      grind
  exact hi k.val k.isLt

theorem relatorCircle_cycle_coefficient_constant
    (c : StrictOrdEdge (RelatorCircle w j) →₀ ℤ)
    (hc : Comb.bdry1 (strictOrderCx (RelatorCircle w j)) c = 0)
    (hpos : 0 < (w j).length) k :
    c (relatorCircleEdge0 w j k) = c (relatorCircleEdge0 w j ⟨0, hpos⟩) := by
  apply relatorCircle_successor_invariant_constant w j
    (fun l => c (relatorCircleEdge0 w j l)) _ hpos k
  intro l
  simp_all [relatorCircle_cycle_coefficients]

theorem relatorCircle_cycle_all_coefficients
    (c : StrictOrdEdge (RelatorCircle w j) →₀ ℤ)
    (hc : Comb.bdry1 (strictOrderCx (RelatorCircle w j)) c = 0)
    (hpos : 0 < (w j).length) (k : Fin (w j).length) :
    let a := c (relatorCircleEdge0 w j ⟨0, hpos⟩)
    c (relatorCircleEdge0 w j k) = a ∧
    c (relatorCircleEdge1 w j k) = -a ∧
    c (relatorCircleEdge2 w j k) = a ∧
    c (relatorCircleEdge3 w j k) = -a := by simp_all [relatorCircle_cycle_coefficients, relatorCircle_cycle_coefficient_constant, Neg.neg]

/-- Agreement at one genuine circle edge determines an entire one-cycle. -/
theorem relatorCircle_cycle_ext
    (c d : StrictOrdEdge (RelatorCircle w j) →₀ ℤ)
    (hc : Comb.bdry1 (strictOrderCx (RelatorCircle w j)) c = 0)
    (hd : Comb.bdry1 (strictOrderCx (RelatorCircle w j)) d = 0)
    (hpos : 0 < (w j).length)
    (he : c (relatorCircleEdge0 w j ⟨0, hpos⟩) =
      d (relatorCircleEdge0 w j ⟨0, hpos⟩)) : c = d := by
  ext e
  obtain ⟨k, hk⟩ := relatorCircle_edge_cases w j e
  have hck := relatorCircle_cycle_all_coefficients w j c hc hpos k
  have hdk := relatorCircle_cycle_all_coefficients w j d hd hpos k
  grind

end

section
open Comb
variable {α J P : Type u} [PartialOrder P] (w : J → List (α × Bool))
  (f : P → PresPos w) (hf : IsPosetCover f) (v : P) (j : J) (hv : f v = apexOf w j)
def presCoverConeCircleOrderIso : StrictBelow v ≃o RelatorCircle w j :=
  (hf.lowerIntervalOrderIso v).trans
    ((strictBelowCongr hv).trans (relatorCircleOrderIso w j).symm)

def presCoverConeCircleHom :
    Hom (strictOrderCx (StrictBelow v)) (strictOrderCx (RelatorCircle w j)) :=
  strictOrderCxMap (presCoverConeCircleOrderIso w f hf v j hv)
    (presCoverConeCircleOrderIso w f hf v j hv).strictMono

def presCoverConeCircleChain (c : StrictOrdTri P →₀ ℤ) :
    StrictOrdEdge (RelatorCircle w j) →₀ ℤ :=
  chain1 (presCoverConeCircleHom w f hf v j hv) (strictTopLinkChain v c)

/-- Actual presentation-cover two-cycles yield actual finite attaching-circle one-cycles. -/
theorem presCoverConeCircleChain_cycle (c : StrictOrdTri P →₀ ℤ)
    (hc : Comb.bdry2 (strictOrderCx P) c = 0) :
    Comb.bdry1 (strictOrderCx (RelatorCircle w j))
      (presCoverConeCircleChain w f hf v j hv c) = 0 := by
  erw [bdry1_chain1, presCover_cone_link_cycle w f hf v j hv c hc, map_zero]

/-- The transported circle coefficient is the coefficient of the genuine lifted triangle. -/
theorem presCoverConeCircleChain_apply (c : StrictOrdTri P →₀ ℤ)
    e :
    presCoverConeCircleChain w f hf v j hv c
      ((presCoverConeCircleHom w f hf v j hv).onE e) =
        c (strictConeTriangle v e) := by
  exact (strictOrderCxMap_chain1_apply
    (presCoverConeCircleOrderIso w f hf v j hv)
    (presCoverConeCircleOrderIso w f hf v j hv).strictMono
    (presCoverConeCircleOrderIso w f hf v j hv).injective
    (strictTopLinkChain v c) e).trans (strictTopLinkChain_apply v c e)

/-- One actual coefficient determines all triangles at a lifted relator apex in a two-cycle. -/
theorem presCoverConeTriangles_eq_of_first_coefficient
    (c d : StrictOrdTri P →₀ ℤ)
    (hc : Comb.bdry2 (strictOrderCx P) c = 0)
    (hd : Comb.bdry2 (strictOrderCx P) d = 0)
    (hpos : 0 < (w j).length)
    (he : presCoverConeCircleChain w f hf v j hv c
      (relatorCircleEdge0 w j ⟨0, hpos⟩) =
        presCoverConeCircleChain w f hf v j hv d
          (relatorCircleEdge0 w j ⟨0, hpos⟩))
    e :
    c (strictConeTriangle v e) = d (strictConeTriangle v e) := by
  have hcd := relatorCircle_cycle_ext w j
    (presCoverConeCircleChain w f hf v j hv c)
    (presCoverConeCircleChain w f hf v j hv d)
    (presCoverConeCircleChain_cycle w f hf v j hv c hc)
    (presCoverConeCircleChain_cycle w f hf v j hv d hd) hpos he
  have heq := congrArg
    (fun z => z ((presCoverConeCircleHom w f hf v j hv).onE e)) hcd
  simpa [presCoverConeCircleChain_apply] using heq
end

section
open Comb
variable {α J P : Type u} [PartialOrder P] (w : J → List (α × Bool))
  (f : P → PresPos w) (hf : IsPosetCover f)
theorem presCover_cycles_eq_of_first_coefficients
    (hpos : ∀ j, 0 < (w j).length) (c d : StrictOrdTri P →₀ ℤ)
    (hc : Comb.bdry2 (strictOrderCx P) c = 0)
    (hd : Comb.bdry2 (strictOrderCx P) d = 0)
    (he : ∀ (v : P) (j : J) (hv : f v = apexOf w j),
      presCoverConeCircleChain w f hf v j hv c
        (relatorCircleEdge0 w j ⟨0, hpos j⟩) =
      presCoverConeCircleChain w f hf v j hv d
        (relatorCircleEdge0 w j ⟨0, hpos j⟩)) : c = d := by
  apply presCover_cycles_eq_of_cone_coefficients w f hf c d hc hd
  intro t ht
  cases hft : f t.1.2.2 with
  | inl x => tauto
  | inr j =>
    let e : StrictOrdEdge (StrictBelow t.1.2.2) :=
      ⟨(⟨t.1.1, t.2.1.trans t.2.2⟩, ⟨t.1.2.1, t.2.2⟩), t.2.1⟩
    exact presCoverConeTriangles_eq_of_first_coefficient w f hf t.1.2.2 j hft
      c d hc hd (hpos j) (he _ j hft) e
end

section
open Comb
variable {α J P : Type u} [PartialOrder P] (w : J → List (α × Bool))
  (f : P → PresPos w) (hf : IsPosetCover f) (hpos : ∀ j, 0 < (w j).length)
def PresCoverRelator := {p : P × J // f p.1 = apexOf w p.2}

/-- The distinguished actual cone triangle over the first left attaching-circle incidence. -/
def presCoverRelatorTriangle (p : PresCoverRelator w f) : StrictOrdTri P :=
  strictConeTriangle p.1.1
    ((strictOrderEdgeEquiv
      (presCoverConeCircleOrderIso w f hf p.1.1 p.1.2 p.2)).symm
      (relatorCircleEdge0 w p.1.2 ⟨0, hpos p.1.2⟩))

theorem presCoverRelatorTriangle_injective :
    Function.Injective (presCoverRelatorTriangle w f hf hpos) := by
  intro p q he
  have hv := congrArg (fun t => t.1.2.2) he
  have hj : p.1.2 = q.1.2 := by
    apply Sum.inr_injective
    exact p.2.symm.trans ((congrArg f hv).trans q.2)
  apply Subtype.ext
  exact Prod.ext hv hj

/-- A genuine finite triangle chain yields a genuine finitely supported relator chain. -/
def presCoverRelatorChain :
    (StrictOrdTri P →₀ ℤ) →ₗ[ℤ] (PresCoverRelator w f →₀ ℤ) :=
  (Finsupp.comapDomain.addMonoidHom
    (presCoverRelatorTriangle_injective w f hf hpos)).toIntLinearMap

theorem presCoverRelatorChain_apply c
    p :
    presCoverRelatorChain w f hf hpos c p = c (presCoverRelatorTriangle w f hf hpos p) := rfl

theorem presCoverRelatorChain_circle c
    p :
    presCoverRelatorChain w f hf hpos c p =
      presCoverConeCircleChain w f hf p.1.1 p.1.2 p.2 c
        (relatorCircleEdge0 w p.1.2 ⟨0, hpos p.1.2⟩) := by
  let e := strictOrderEdgeEquiv (presCoverConeCircleOrderIso w f hf p.1.1 p.1.2 p.2)
  have he := presCoverConeCircleChain_apply w f hf p.1.1 p.1.2 p.2 c
    (e.symm (relatorCircleEdge0 w p.1.2 ⟨0, hpos p.1.2⟩))
  erw [presCoverRelatorChain_apply, ← he]
  change presCoverConeCircleChain w f hf p.1.1 p.1.2 p.2 c
    (e (e.symm (relatorCircleEdge0 w p.1.2 ⟨0, hpos p.1.2⟩))) = _
  grind

/-- The actual relator coordinates detect genuine two-cycles. -/
theorem presCoverRelatorChain_cycle_injective (c d : StrictOrdTri P →₀ ℤ)
    (hc : Comb.bdry2 (strictOrderCx P) c = 0)
    (hd : Comb.bdry2 (strictOrderCx P) d = 0)
    (he : presCoverRelatorChain w f hf hpos c = presCoverRelatorChain w f hf hpos d) :
    c = d := by
  apply presCover_cycles_eq_of_first_coefficients w f hf hpos c d hc hd
  intro v j hv
  simpa [presCoverRelatorChain_circle] using congrArg (fun z => z (⟨(v, j), hv⟩ : PresCoverRelator w f)) he

/-- The genuine strict two-cycle module embeds linearly in actual lifted-relator chains. -/
def presCoverCycleRelatorLinear :
    LinearMap.ker (Comb.bdry2 (strictOrderCx P)) →ₗ[ℤ] (PresCoverRelator w f →₀ ℤ) :=
  (presCoverRelatorChain w f hf hpos).comp
    (LinearMap.ker (Comb.bdry2 (strictOrderCx P))).subtype

theorem presCoverCycleRelatorLinear_injective :
    Function.Injective (presCoverCycleRelatorLinear w f hf hpos) := by
  intro c d he
  apply Subtype.ext
  exact presCoverRelatorChain_cycle_injective w f hf hpos c.val d.val
    (LinearMap.mem_ker.mp c.property) (LinearMap.mem_ker.mp d.property) he
end

section
open Comb
variable {α J : Type u} (w : J → List (α × Bool)) (j : J)
theorem relatorCircle_corner_component_next k :
    orderComponentLabel (RelatorCircle w j)
      (relatorCirclePoint w j (relatorCircleNext w j k) CPos.cor) =
    orderComponentLabel (RelatorCircle w j) (relatorCirclePoint w j k CPos.cor) :=
  (orderComponentLabel_eq_of_le (relatorCircleEdge3 w j k).property.le).trans
    ((orderComponentLabel_eq_of_le (relatorCircleEdge2 w j k).property.le).symm.trans
      ((orderComponentLabel_eq_of_le (relatorCircleEdge1 w j k).property.le).trans
        (orderComponentLabel_eq_of_le (relatorCircleEdge0 w j k).property.le).symm))

/-- Every actual circle corner is connected to the actual initial corner. -/
theorem relatorCircle_corner_component_zero hpos
    k :
    orderComponentLabel (RelatorCircle w j) (relatorCirclePoint w j k CPos.cor) =
      orderComponentLabel (RelatorCircle w j) (relatorCirclePoint w j ⟨0, hpos⟩ CPos.cor) := by
  have h : ∀ n (hn : n < (w j).length),
      orderComponentLabel (RelatorCircle w j) (relatorCirclePoint w j ⟨n, hn⟩ CPos.cor) =
        orderComponentLabel (RelatorCircle w j) (relatorCirclePoint w j ⟨0, hpos⟩ CPos.cor) := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn
      have hn' : n < (w j).length := by omega
      have he : relatorCircleNext w j ⟨n, hn'⟩ = ⟨n + 1, hn⟩ := by
        apply Fin.ext
        exact Nat.mod_eq_of_lt hn
      grind [relatorCircle_corner_component_next]
  exact h k.val k.isLt

/-- Each nonempty genuine relator circle is connected by actual order-complex edge paths. -/
theorem relatorCircle_isConnected (hpos : 0 < (w j).length) :
    IsConnected (orderCx (RelatorCircle w j)) := by
  have h : ∀ x,
      orderComponentLabel (RelatorCircle w j) x =
        orderComponentLabel (RelatorCircle w j) (relatorCirclePoint w j ⟨0, hpos⟩ CPos.cor) := by
    rintro ⟨⟨j', k, t⟩, hj, hk⟩
    change j' = j at hj
    subst j'
    let n : Fin (w j).length := ⟨k, hk⟩
    have hc := relatorCircle_corner_component_zero w j hpos n
    cases t with
    | cor => exact hc
    | cmid =>
        exact (orderComponentLabel_eq_of_le (relatorCircleEdge1 w j n).property.le).trans
          ((orderComponentLabel_eq_of_le (relatorCircleEdge0 w j n).property.le).symm.trans hc)
    | cedgL =>
        exact (orderComponentLabel_eq_of_le (relatorCircleEdge0 w j n).property.le).symm.trans hc
    | cedgR =>
        exact (orderComponentLabel_eq_of_le (relatorCircleEdge2 w j n).property.le).symm.trans
          ((orderComponentLabel_eq_of_le (relatorCircleEdge1 w j n).property.le).trans
            ((orderComponentLabel_eq_of_le (relatorCircleEdge0 w j n).property.le).symm.trans hc))
  intro x y
  exact (orderComponentLabel_eq_iff _ _).mp ((h x).trans (h y).symm)
end

section
variable {α J : Type u} (w : J → List (α × Bool)) (j : J)
instance relatorCircle_finite : Finite (RelatorCircle w j) := by
  let f : RelatorCircle w j → Fin (w j).length × CPos :=
    fun x => (⟨x.val.2.1, x.property.2⟩, x.val.2.2)
  apply Finite.of_injective f
  intro x y h
  apply Subtype.ext
  apply Prod.ext
  · grind
  · grind

theorem relatorCircle_nonempty (hw : w j ≠ []) : Nonempty (RelatorCircle w j) := by
  have hn := List.length_pos_of_ne_nil hw
  exact ⟨⟨TCirc.pt w j 0 CPos.cor, rfl, hn⟩⟩
end

section
open Comb
variable {α J : Type u} (w : J → List (α × Bool)) (j : J)
def relatorCircleLetterChain (k : Fin (w j).length) :
    StrictOrdEdge (RelatorCircle w j) →₀ ℤ :=
  Finsupp.single (relatorCircleEdge0 w j k) 1 -
    Finsupp.single (relatorCircleEdge1 w j k) 1 +
    Finsupp.single (relatorCircleEdge2 w j k) 1 -
    Finsupp.single (relatorCircleEdge3 w j k) 1

theorem relatorCircleLetterChain_boundary k :
    Comb.bdry1 (strictOrderCx (RelatorCircle w j)) (relatorCircleLetterChain w j k) =
      Finsupp.single (relatorCirclePoint w j (relatorCircleNext w j k) CPos.cor) 1 -
      Finsupp.single (relatorCirclePoint w j k CPos.cor) 1 := by
  simp [relatorCircleLetterChain, map_add, map_sub, Comb.bdry1_single (X := strictOrderCx (RelatorCircle w j)), one_smul]
  simp [strictOrderCx,
    relatorCircleEdge0, relatorCircleEdge1, relatorCircleEdge2, relatorCircleEdge3]

/-- The genuine finite attaching-circle fundamental chain. -/
def relatorCircleFundamentalChain : StrictOrdEdge (RelatorCircle w j) →₀ ℤ :=
  ∑ k : Fin (w j).length, relatorCircleLetterChain w j k

theorem relatorCircleLetterChain_edge0 l k :
    relatorCircleLetterChain w j l (relatorCircleEdge0 w j k) = if l = k then 1 else 0 := by
  by_cases h : l = k
  · subst l
    simp [relatorCircleLetterChain, relatorCircleEdge0, relatorCircleEdge1,
      relatorCircleEdge2, relatorCircleEdge3, relatorCirclePoint, TCirc.pt,
      RelatorCircle, StrictOrdEdge, TCirc]
  · have hv : l.val ≠ k.val := fun he => h (Fin.ext he)
    simp [relatorCircleLetterChain, relatorCircleEdge0, relatorCircleEdge1,
      relatorCircleEdge2, relatorCircleEdge3, relatorCirclePoint, TCirc.pt,
      RelatorCircle, StrictOrdEdge, TCirc, hv, h]

theorem relatorCircleFundamentalChain_cycle :
    Comb.bdry1 (strictOrderCx (RelatorCircle w j)) (relatorCircleFundamentalChain w j) = 0 := by
  rw [relatorCircleFundamentalChain, map_sum]
  simp_rw [relatorCircleLetterChain_boundary]
  rw [Finset.sum_sub_distrib]
  let e := Equiv.ofBijective
    (relatorCircleNext w j) ⟨relatorCircleNext_injective w j,
      Finite.surjective_of_injective (relatorCircleNext_injective w j)⟩
  have he := e.sum_comp (fun k =>
    Finsupp.single (relatorCirclePoint w j k CPos.cor) (1 : ℤ))
  aesop

theorem relatorCircleFundamentalChain_edge0 k :
    relatorCircleFundamentalChain w j (relatorCircleEdge0 w j k) = 1 := by
  simp [relatorCircleFundamentalChain, relatorCircleLetterChain_edge0]

/-- Every actual attaching-circle cycle is the corresponding integer multiple of
its genuine fundamental chain. -/
theorem relatorCircle_cycle_eq_smul_fundamental
    (c : StrictOrdEdge (RelatorCircle w j) →₀ ℤ)
    (hc : Comb.bdry1 (strictOrderCx (RelatorCircle w j)) c = 0)
    (hpos : 0 < (w j).length) :
    c = c (relatorCircleEdge0 w j ⟨0, hpos⟩) • relatorCircleFundamentalChain w j := by
  refine relatorCircle_cycle_ext w j c _ hc ?_ hpos ?_
  · rw [map_smul, relatorCircleFundamentalChain_cycle, smul_zero]
  · simp [relatorCircleFundamentalChain_edge0]
end

section
open Comb
variable {A J : Type u}
def roseIntegerBaseEdge (a : A) (b : Bool) : StrictOrdEdge (Rose A) :=
  ⟨(Rose.base, Rose.edg a b), lt_of_le_of_ne (Rose.base_le_edg a b) (by simp)⟩

def roseIntegerMidEdge (a : A) (b : Bool) : StrictOrdEdge (Rose A) :=
  ⟨(Rose.mid a, Rose.edg a b), lt_of_le_of_ne (Rose.mid_le_edg a b) (by simp)⟩

def roseIntegerGeneratorChain (a : A) : StrictOrdEdge (Rose A) →₀ ℤ :=
  Finsupp.single (roseIntegerBaseEdge a false) 1 -
    Finsupp.single (roseIntegerMidEdge a false) 1 +
    Finsupp.single (roseIntegerMidEdge a true) 1 -
    Finsupp.single (roseIntegerBaseEdge a true) 1

def roseIntegerRealize : (A →₀ ℤ) →ₗ[ℤ] (StrictOrdEdge (Rose A) →₀ ℤ) :=
  Finsupp.linearCombination ℤ roseIntegerGeneratorChain

theorem roseIntegerGeneratorChain_selected (a b : A) :
    roseIntegerGeneratorChain a (roseIntegerMidEdge b true) = if a = b then 1 else 0 := by
  have hb (s : Bool) : roseIntegerBaseEdge a s ≠ roseIntegerMidEdge b true := by
    intro h
    have he := congrArg (fun e => e.val.1) h
    cases he
  have hm : roseIntegerMidEdge a false ≠ roseIntegerMidEdge b true := by
    intro h
    have he := congrArg (fun e => e.val.2) h
    cases he
  have he : roseIntegerMidEdge a true = roseIntegerMidEdge b true ↔ a = b := by
    constructor
    · intro h
      exact Rose.mid.inj (congrArg (fun e => e.val.1) h)
    · simp_all
  simp_all [roseIntegerGeneratorChain, Finsupp.single_apply]

theorem roseIntegerRealize_selected (c : A →₀ ℤ) (a : A) :
    roseIntegerRealize c (roseIntegerMidEdge a true) = c a := by
  induction c using Finsupp.induction_linear with
  | single b n =>
    simp only [roseIntegerRealize, Finsupp.linearCombination_single, Finsupp.smul_apply,
      roseIntegerGeneratorChain_selected, Finsupp.single_apply]
    split_ifs <;> simp_all

  | _ => simp_all
theorem roseIntegerRealize_injective : Function.Injective (roseIntegerRealize (A := A)) := by
  intro c d h
  apply Finsupp.ext
  intro a
  simpa [roseIntegerRealize_selected] using congrArg (fun z => z (roseIntegerMidEdge a true)) h

theorem roseIntegerGeneratorChain_cycle a :
    Comb.bdry1 (strictOrderCx (Rose A)) (roseIntegerGeneratorChain a) = 0 := by
  simp [roseIntegerGeneratorChain, map_sub, map_add, Comb.bdry1_single (X := strictOrderCx (Rose A)),
    one_smul]
  change (Finsupp.single (Rose.edg a false) 1 - Finsupp.single Rose.base 1) -
      (Finsupp.single (Rose.edg a false) 1 - Finsupp.single (Rose.mid a) 1) +
      (Finsupp.single (Rose.edg a true) 1 - Finsupp.single (Rose.mid a) 1) -
      (Finsupp.single (Rose.edg a true) 1 - Finsupp.single Rose.base 1) = 0
  abel

theorem roseIntegerRealize_cycle c :
    Comb.bdry1 (strictOrderCx (Rose A)) (roseIntegerRealize c) = 0 := by
  induction c using Finsupp.induction_linear with
  | single a n =>
    rw [roseIntegerRealize, Finsupp.linearCombination_single, map_smul,
      roseIntegerGeneratorChain_cycle, smul_zero]

  | _ => simp_all
theorem mapOne_single_of_endpoints {P Q : Type u} [PartialOrder P] [PartialOrder Q]
    (f : P → Q) hf e d
    (he : (f e.val.1, f e.val.2) = d.val) :
    StrictNormalized.mapOne f hf (Finsupp.single e 1) = Finsupp.single d 1 := by
  rw [StrictNormalized.mapOne_single, one_smul]
  have hn : f e.val.1 ≠ f e.val.2 := by grind
  unfold normalizeOrdEdge
  rw [dif_neg hn]
  congr 1
  exact Subtype.ext he

variable (w : J → List (A × Bool)) (j : J)

theorem relatorCircleLetterChain_exponent k :
    StrictNormalized.mapOne (fun x : RelatorCircle w j => aFun w x.val)
      ((aFun_monotone w).comp (fun _ _ h => h)) (relatorCircleLetterChain w j k) =
        if (w j)[k.val].2 then roseIntegerGeneratorChain (w j)[k.val].1
          else -roseIntegerGeneratorChain (w j)[k.val].1 := by
  let f := fun x : RelatorCircle w j => aFun w x.val
  let hf : Monotone f := (aFun_monotone w).comp (fun _ _ h => h)
  have hp := List.getElem?_eq_getElem k.isLt
  have hmid :=
    aFun_pt_cmid_of_get w hp
  have hL :=
    aFun_pt_cedgL_of_get w hp
  have hR :=
    aFun_pt_cedgR_of_get w hp
  have h₀ := mapOne_single_of_endpoints f hf (relatorCircleEdge0 w j k)
    (roseIntegerBaseEdge (w j)[k.val].1 (!(w j)[k.val].2)) (Prod.ext rfl hL)
  have h₁ := mapOne_single_of_endpoints f hf (relatorCircleEdge1 w j k)
    (roseIntegerMidEdge (w j)[k.val].1 (!(w j)[k.val].2)) (Prod.ext hmid hL)
  have h₂ := mapOne_single_of_endpoints f hf (relatorCircleEdge2 w j k)
    (roseIntegerMidEdge (w j)[k.val].1 (w j)[k.val].2) (Prod.ext hmid hR)
  have h₃ := mapOne_single_of_endpoints f hf (relatorCircleEdge3 w j k)
    (roseIntegerBaseEdge (w j)[k.val].1 (w j)[k.val].2) (Prod.ext rfl hR)
  rw [relatorCircleLetterChain, map_sub, map_add, map_sub, h₀, h₁, h₂, h₃]
  cases (w j)[k.val].2 <;> simp [Bool.not_false, Bool.not_true, Bool.false_eq_true, roseIntegerGeneratorChain]
  abel

theorem pathChain_eq_sum_get (l : List (A × Bool)) :
    pathChain l = ∑ k : Fin l.length,
      if l[k.val].2 then Finsupp.single l[k.val].1 (1 : ℤ) else -Finsupp.single l[k.val].1 1 := by
  induction l with
  | nil => simp
  | cons p l ih => simp_all [pathChain_cons, Fin.sum_univ_succ, Finsupp.single]

theorem expVec_mk_eq_pathChain (l : List (A × Bool)) :
    FiniteChains.expVec (FreeGroup.mk l) = pathChain l := by
  exact congrArg Multiplicative.toAdd (Comb.expVec_pathChain l)

/-- Exact exponent-vector formula for the normalized image of the genuine
attaching-circle fundamental chain; valid also for the empty circle. -/
theorem relatorCircleFundamentalChain_exponent :
    StrictNormalized.mapOne (fun x : RelatorCircle w j => aFun w x.val)
      ((aFun_monotone w).comp (fun _ _ h => h)) (relatorCircleFundamentalChain w j) =
        roseIntegerRealize (FiniteChains.expVec (FreeGroup.mk (w j))) := by
  rw [relatorCircleFundamentalChain, map_sum]
  simp_rw [relatorCircleLetterChain_exponent]
  rw [expVec_mk_eq_pathChain, pathChain_eq_sum_get, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  cases (w j)[k.val].2 <;>
    simp [Bool.false_eq_true, map_neg, roseIntegerRealize, Finsupp.linearCombination_single, one_smul]
end

section
open Comb
variable {α J P : Type u} [PartialOrder P] (w : J → List (α × Bool)) (j : J)
  (f : P → Rose α) (hf : IsPosetCover f) (m : RelatorCircle w j → P)
  (hm : StrictMono m) (hp : ∀ x, f (m x) = aFun w x.val)
def roseCoverLetterMidpoint (k : Fin (w j).length) a
    (ha : (w j)[k.val]? = some a) : roseCoverMidpoints f :=
  ⟨(m (relatorCirclePoint w j k CPos.cmid), a.1),
    (hp _).trans (aFun_pt_cmid_of_get w ha)⟩

/-- Each actual lifted letter chain is the appropriately signed genuine generator chain. -/
theorem roseCoverLetterChain_map k a
    ha :
    chain1 (strictOrderCxMap m hm) (relatorCircleLetterChain w j k) =
      (if a.2 then (1 : ℤ) else -1) •
        roseCoverGeneratorChain f hf (roseCoverLetterMidpoint w j f m hp k a ha) := by
  let p := roseCoverLetterMidpoint w j f m hp k a ha
  let M := strictOrderCxMap m hm
  have h1 : M.onE (relatorCircleEdge1 w j k) = roseCoverMidpointEndEdge f hf p (!a.2) := by
    apply hf.strictEdgeLiftFrom_unique
    · apply Subtype.ext
      exact Prod.ext ((hp _).trans (aFun_pt_cmid_of_get w ha))
        ((hp _).trans (aFun_pt_cedgL_of_get w ha))
    · rfl
  have h2 : M.onE (relatorCircleEdge2 w j k) = roseCoverMidpointEndEdge f hf p a.2 := by
    apply hf.strictEdgeLiftFrom_unique
    · apply Subtype.ext
      exact Prod.ext ((hp _).trans (aFun_pt_cmid_of_get w ha))
        ((hp _).trans (aFun_pt_cedgR_of_get w ha))
    · rfl
  have h0 : M.onE (relatorCircleEdge0 w j k) = roseCoverMidpointBaseEdge f hf p (!a.2) := by
    apply hf.strictEdgeLiftTo_unique
    · apply Subtype.ext
      exact Prod.ext ((hp _).trans (aFun_pt_cor w j k.val))
        ((hp _).trans (aFun_pt_cedgL_of_get w ha))
    · grind [strictOrderCxMap, relatorCircleEdge0, relatorCircleEdge1]
  have h3 : M.onE (relatorCircleEdge3 w j k) = roseCoverMidpointBaseEdge f hf p a.2 := by
    apply hf.strictEdgeLiftTo_unique
    · apply Subtype.ext
      exact Prod.ext ((hp _).trans (aFun_pt_cor w j (relatorCircleNext w j k).val))
        ((hp _).trans (aFun_pt_cedgR_of_get w ha))
    · grind [strictOrderCxMap, relatorCircleEdge2, relatorCircleEdge3]
  unfold relatorCircleLetterChain
  rw [map_sub, map_add, map_sub]
  change Finsupp.mapDomain M.onE (Finsupp.single _ 1) -
    Finsupp.mapDomain M.onE (Finsupp.single _ 1) +
    Finsupp.mapDomain M.onE (Finsupp.single _ 1) -
    Finsupp.mapDomain M.onE (Finsupp.single _ 1) = _
  rw [Finsupp.mapDomain_single, Finsupp.mapDomain_single,
    Finsupp.mapDomain_single, Finsupp.mapDomain_single, h0, h1, h2, h3]
  change _ = (if a.2 then (1 : ℤ) else -1) • roseCoverGeneratorChain f hf p
  cases hb : a.2 <;> simp [Bool.not_false, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte, one_smul, neg_smul, roseCoverGeneratorChain]; abel

/-- The genuine lifted attaching-circle chain is the signed sum of its actual generator chains. -/
theorem roseCoverFundamentalChain_map :
    chain1 (strictOrderCxMap m hm) (relatorCircleFundamentalChain w j) =
      ∑ k : Fin (w j).length,
        (if ((w j)[k.val]).2 then (1 : ℤ) else -1) •
          roseCoverGeneratorChain f hf
            (roseCoverLetterMidpoint w j f m hp k ((w j)[k.val])
              (List.getElem?_eq_getElem k.isLt)) := by
  rw [relatorCircleFundamentalChain, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  exact roseCoverLetterChain_map w j f hf m hm hp k _ (List.getElem?_eq_getElem k.isLt)

/-- The actual generator coefficients of the attaching circle are the signed sum of its lifted letters. -/
theorem roseCoverFundamentalChain_coordinates :
    roseCoverGeneratorCoordinates f hf
      (chain1 (strictOrderCxMap m hm) (relatorCircleFundamentalChain w j)) =
      ∑ k : Fin (w j).length,
        (if ((w j)[k.val]).2 then (1 : ℤ) else -1) •
          Finsupp.single (roseCoverMidpointEdge f hf
            (roseCoverLetterMidpoint w j f m hp k ((w j)[k.val])
              (List.getElem?_eq_getElem k.isLt))) 1 := by grind [roseCoverFundamentalChain_map, map_sum, map_smul, roseCoverGeneratorChain_coordinates, Finset.sum_congr]
end

end FiniteChains.PresModel

namespace FiniteChains.Comb
variable {P : Type u} [PartialOrder P]

theorem strictBelowCongr_val {a b : P} (h : a = b) (p : StrictBelow a) :
    (strictBelowCongr h p).val = p.val := by
  cases h
  rfl
end FiniteChains.Comb

namespace FiniteChains.PresModel
open Comb
variable {α J P : Type u} [PartialOrder P] (w : J → List (α × Bool))
  (f : P → PresPos w) (hf : IsPosetCover f) (v : P) (j : J) (hv : f v = apexOf w j)

/-- The actual inverse circle coordinates project to the actual attaching-circle vertex. -/
theorem presCoverConeCircleOrderIso_symm_projection (x : RelatorCircle w j) :
    f ((presCoverConeCircleOrderIso w f hf v j hv).symm x).val = iCirc w x.val := by
  have hx := congrArg (fun y => (relatorCircleOrderIso w j y).val)
    ((presCoverConeCircleOrderIso w f hf v j hv).apply_symm_apply x)
  erw [OrderIso.apply_symm_apply, strictBelowCongr_val] at hx
  exact hx

/-- The actual first incidence triangle of a nonempty presentation relator. -/
def presRelatorFirstTriangle (hpos : ∀ j, 0 < (w j).length) (j : J) :
    StrictOrdTri (PresPos w) :=
  strictConeTriangle (apexOf w j)
    ((strictOrderEdgeEquiv (relatorCircleOrderIso w j))
      (relatorCircleEdge0 w j ⟨0, hpos j⟩))

/-- The coordinate triangle lies over the genuine first relator incidence triangle. -/
theorem presCoverRelatorTriangle_projection hpos
    p :
    (strictOrderCxMap f hf.strictMono).onF (presCoverRelatorTriangle w f hf hpos p) =
      presRelatorFirstTriangle w hpos p.1.2 := by
  apply Subtype.ext
  apply Prod.ext
  · exact presCoverConeCircleOrderIso_symm_projection w f hf p.1.1 p.1.2 p.2
      (relatorCirclePoint w p.1.2 ⟨0, hpos p.1.2⟩ CPos.cor)
  · apply Prod.ext
    · exact presCoverConeCircleOrderIso_symm_projection w f hf p.1.1 p.1.2 p.2
        (relatorCirclePoint w p.1.2 ⟨0, hpos p.1.2⟩ CPos.cedgL)
    · exact p.2

end FiniteChains.PresModel

namespace FiniteChains.Comb
variable {P Q : Type u} [PartialOrder P] [PartialOrder Q]
theorem strictOrderCxMap_onF_injective (k : P → Q) hm
    (hi : Function.Injective k) : Function.Injective (strictOrderCxMap k hm).onF := by
  intro t s he
  apply Subtype.ext
  apply Prod.ext
  · exact hi (congrArg (fun r => r.1.1) he)
  · apply Prod.ext
    · exact hi (congrArg (fun r => r.1.2.1) he)
    · exact hi (congrArg (fun r => r.1.2.2) he)
end FiniteChains.Comb

namespace FiniteChains.PresModel
open Comb
variable {α J P Q : Type u} [PartialOrder P] [PartialOrder Q]
  (w : J → List (α × Bool)) (f : P → PresPos w) (hf : IsPosetCover f)
  (hpos : ∀ j, 0 < (w j).length)

/-- The distinguished coordinate triangle is the unique triangle over its actual
first incidence with its actual apex. -/
theorem presCoverRelatorTriangle_unique p t
    (ht : (strictOrderCxMap f hf.strictMono).onF t = presRelatorFirstTriangle w hpos p.1.2)
    (hv : t.1.2.2 = p.1.1) : t = presCoverRelatorTriangle w f hf hpos p := by
  let r := presCoverRelatorTriangle w f hf hpos p
  have he :=
    ht.trans (presCoverRelatorTriangle_projection w f hf hpos p).symm
  have hfa := congrArg (fun s => s.1.1) he
  have hfb := congrArg (fun s => s.1.2.1) he
  have ha := hf.down_inj (a := p.1.1)
    (hv ▸ (t.2.1.le.trans t.2.2.le)) (r.2.1.le.trans r.2.2.le) hfa
  have hb := hf.down_inj (a := p.1.1) (hv ▸ t.2.2.le) r.2.2.le hfb
  exact Subtype.ext (Prod.ext ha (Prod.ext hb hv))

end FiniteChains.PresModel

namespace FiniteChains.Comb
variable {P : Type u} [PartialOrder P]

/-- Actual collapse normalization commutes with the edge boundary. -/
theorem bdry1_normalizedStrictChain1 g hg
    c :
    Comb.bdry1 (strictOrderCx P) (normalizedStrictChain1 g hg c) =
      Finsupp.mapDomain g (Comb.bdry1 (strictOrderCx P) c) := by
  erw [bdry1_normalizeOrdChain1, bdry1_chain1, bdry1_chain1]
  change Finsupp.mapDomain g (Finsupp.mapDomain id _) = _
  rw [Finsupp.mapDomain_id]

end FiniteChains.Comb

namespace FiniteChains.PresModel
open Comb
variable {α J P : Type u} [PartialOrder P] (w : J → List (α × Bool))
  (f : P → CylBase w) (hf : IsPosetCover f)

/-- The actual collapsed finite edge chain, linearly pulled back to the actual rose preimage. -/
def cylinderCoverCollapsedRoseChain :
    (StrictOrdEdge P →₀ ℤ) →ₗ[ℤ] (StrictOrdEdge (cylinderCoverRoseSet w f) →₀ ℤ) :=
  (Finsupp.lcomapDomain (strictSubposetIncl (cylinderCoverRoseSet w f)).onE
    (strictSubposetIncl_onE_injective _)).comp
      (normalizedStrictChain1 (cylinderCoverCollapse w hf) (cylinderCoverCollapse_monotone w hf))

/-- Including the actual rose chain recovers exactly the genuine normalized collapsed chain. -/
theorem cylinderCoverCollapsedRoseChain_inclusion c :
    chain1 (strictSubposetIncl (cylinderCoverRoseSet w f))
      (cylinderCoverCollapsedRoseChain w f hf c) =
        normalizedStrictChain1 (cylinderCoverCollapse w hf) (cylinderCoverCollapse_monotone w hf) c := by
  apply Finsupp.mapDomain_comapDomain _ (strictSubposetIncl_onE_injective _)
  intro e he
  have hs := cylinderCoverCollapsedChain_support_rose w f hf c e he
  exact ⟨⟨(⟨e.val.1, hs.1⟩, ⟨e.val.2, hs.2⟩), e.property⟩, Subtype.ext rfl⟩

/-- An actual collapsed one-cycle is a genuine one-cycle on the actual rose preimage. -/
theorem cylinderCoverCollapsedRoseChain_cycle c
    (hc : Comb.bdry1 (strictOrderCx P) c = 0) :
    Comb.bdry1 (strictOrderCx (cylinderCoverRoseSet w f))
      (cylinderCoverCollapsedRoseChain w f hf c) = 0 := by
  apply Finsupp.mapDomain_injective (f := Subtype.val) Subtype.val_injective
  change chain0 (strictSubposetIncl (cylinderCoverRoseSet w f))
    (Comb.bdry1 (strictOrderCx (cylinderCoverRoseSet w f))
      (cylinderCoverCollapsedRoseChain w f hf c)) = _
  erw [← bdry1_chain1, cylinderCoverCollapsedRoseChain_inclusion,
    bdry1_normalizedStrictChain1, hc, Finsupp.mapDomain_zero]

/-- The actual surviving generator-incidence coordinates of a collapsed cylinder chain. -/
def cylinderCoverCollapsedGeneratorCoordinates :
    (StrictOrdEdge P →₀ ℤ) →ₗ[ℤ]
      (roseCoverGeneratorEdges (cylinderCoverRoseEnd w f)
        (cylinderCoverRoseEnd_isPosetCover w f hf) →₀ ℤ) :=
  (roseCoverGeneratorCoordinates (cylinderCoverRoseEnd w f)
    (cylinderCoverRoseEnd_isPosetCover w f hf)).comp
      (cylinderCoverCollapsedRoseChain w f hf)

/-- For genuine one-cycles the collapsed chain vanishes exactly when its actual generator coordinates vanish. -/
theorem cylinderCoverCollapsedChain_eq_zero_iff_coordinates c
    (hc : Comb.bdry1 (strictOrderCx P) c = 0) :
    normalizedStrictChain1 (cylinderCoverCollapse w hf) (cylinderCoverCollapse_monotone w hf) c = 0 ↔
      cylinderCoverCollapsedGeneratorCoordinates w f hf c = 0 := by
  have hi := cylinderCoverCollapsedRoseChain_inclusion w f hf c
  have he : normalizedStrictChain1 (cylinderCoverCollapse w hf)
      (cylinderCoverCollapse_monotone w hf) c = 0 ↔ cylinderCoverCollapsedRoseChain w f hf c = 0 := by
    constructor
    · intro h
      apply Finsupp.mapDomain_injective (strictSubposetIncl_onE_injective (cylinderCoverRoseSet w f))
      change chain1 (strictSubposetIncl (cylinderCoverRoseSet w f))
        (cylinderCoverCollapsedRoseChain w f hf c) = Finsupp.mapDomain _ 0
      rw [hi, h, Finsupp.mapDomain_zero]
    · aesop
  exact he.trans (roseCover_cycle_eq_zero_iff_coordinates (cylinderCoverRoseEnd w f)
    (cylinderCoverRoseEnd_isPosetCover w f hf) (cylinderCoverCollapsedRoseChain w f hf c)
      (cylinderCoverCollapsedRoseChain_cycle w f hf c hc))

end FiniteChains.PresModel

namespace FiniteChains.Comb
variable {P : Type u} [PartialOrder P] {a : P}

/-- The genuine universal-cover endpoint strictly raises comparable vertices. -/
theorem uOrderEnd_strictMono : StrictMono (uOrderEnd (P := P) (a := a)) := by
  intro v w h
  apply lt_of_le_of_ne (uOrderEnd_monotone h.le)
  intro he
  exact (ne_of_lt h) (uOrder_up_injective (le_refl v) h.le he)

end FiniteChains.Comb

namespace FiniteChains.PresModel
open Comb
variable {α J : Type u}

/-- Dimension two persists in the actual path-class universal cover. -/
theorem presPos_cover_strict_three_flags_empty (w : J → List (α × Bool)) a :
    IsEmpty (StrictOrdTet (UOrder (PresPos w) a)) := by
  refine ⟨fun t => ?_⟩
  have h01 := presPosDimension_strictMono w (uOrderEnd_strictMono t.2.1)
  have h12 := presPosDimension_strictMono w (uOrderEnd_strictMono t.2.2.1)
  have h23 := presPosDimension_strictMono w (uOrderEnd_strictMono t.2.2.2)
  grind [presPosDimension_le_two]

theorem presPos_cover_normalized_three_boundary_zero (w : J → List (α × Bool))
    a (y : OrdTet (UOrder (PresPos w) a) →₀ ℤ) :
    normalizeOrdChain2 (ordBoundary3 y) = 0 := by
  haveI := presPos_cover_strict_three_flags_empty w a
  have hy : normalizeOrdChain3 y = 0 := by
    ext t
    exact isEmptyElim t
  rw [normalizeOrdChain2_ordBoundary3, hy, map_zero]

end FiniteChains.PresModel

section
/-! The actual valid relator-circle realization is homeomorphic to the
normed-circle boundary. Its traversal visits cor, cedgL, cmid, cedgR for
each letter, in that order. Only word length and positions enter the
parametrization. Pending Lean verification. -/

open scoped unitInterval
open Set Topology

namespace FiniteChains.PresModel
open Comb RelativeAttachment

def cPosCyclicIndex : CPos ≃ Fin 4 where
  toFun
    | .cor => 0
    | .cedgL => 1
    | .cmid => 2
    | .cedgR => 3
  invFun i := ![CPos.cor, CPos.cedgL, CPos.cmid, CPos.cedgR] i
  left_inv t := by cases t <;> rfl
  right_inv i := by fin_cases i <;> rfl

variable {A J : Type} (w : J → List (A × Bool)) (j : J)

def relatorCircleProductEquiv : RelatorCircle w j ≃ Fin (w j).length × CPos where
  toFun x := (⟨x.val.2.1, x.property.2⟩, x.val.2.2)
  invFun x := relatorCirclePoint w j x.1 x.2
  left_inv x := by
    apply Subtype.ext
    exact Prod.ext x.property.1.symm rfl
  right_inv _ := rfl

def relatorCircleIndexEquiv : RelatorCircle w j ≃ Fin ((w j).length * 4) :=
  (relatorCircleProductEquiv w j).trans
    ((Equiv.prodCongr (Equiv.refl _) cPosCyclicIndex).trans finProdFinEquiv)

variable (hn : 0 < (w j).length)

theorem relatorCircleIndex_symm_pair k t :
    (relatorCircleIndexEquiv w j).symm (finProdFinEquiv (k, t)) =
      relatorCirclePoint w j k (cPosCyclicIndex.symm t) := by
  apply (relatorCircleIndexEquiv w j).injective
  rw [Equiv.apply_symm_apply]
  change finProdFinEquiv (k, t) = finProdFinEquiv (k, cPosCyclicIndex (cPosCyclicIndex.symm t))
  grind

def relatorCircleSuccessor (x : RelatorCircle w j) : RelatorCircle w j :=
  let k : Fin (w j).length := ⟨x.val.2.1, x.property.2⟩
  match x.val.2.2 with
  | .cor => relatorCirclePoint w j k .cedgL
  | .cedgL => relatorCirclePoint w j k .cmid
  | .cmid => relatorCirclePoint w j k .cedgR
  | .cedgR => relatorCirclePoint w j
      ⟨(k.val + 1) % (w j).length, Nat.mod_lt _ hn⟩ .cor

theorem relatorCircleSuccessor_comparable x :
    x ≤ relatorCircleSuccessor w j hn x ∨ relatorCircleSuccessor w j hn x ≤ x := by
  rcases x with ⟨⟨j', k, t⟩, hj, hk⟩
  change j' = j at hj
  subst j'
  cases t
  · exact Or.inl (TCirc.cor_le_cedgL w hk)
  · exact Or.inl (TCirc.cmid_le_cedgR w hk)
  · exact Or.inr (TCirc.cmid_le_cedgL w hk)
  · exact Or.inr (TCirc.cor_csucc_le_cedgR w hk)

theorem relatorCircle_le_neighbors a b (hne : a ≠ b) (hab : a ≤ b) :
    relatorCircleSuccessor w j hn a = b ∨ relatorCircleSuccessor w j hn b = a := by
  rcases hab with he | he
  · grind [Subtype.ext]
  rcases a with ⟨⟨ja, ka, ta⟩, hja, hka⟩
  rcases b with ⟨⟨jb, kb, tb⟩, hjb, hkb⟩
  change ja = j at hja
  change jb = j at hjb
  subst ja
  subst jb
  obtain ⟨_, _, ht⟩ := he
  rcases ht with ⟨rfl, rfl, hk⟩ | ⟨rfl, rfl, hk⟩ |
    ⟨rfl, rfl, hk⟩ | ⟨rfl, rfl, hk⟩
  · aesop
  · aesop
  · aesop
  · aesop

theorem relatorCircle_neighbors a b (hne : a ≠ b)
    (hab : a ≤ b ∨ b ≤ a) :
    relatorCircleSuccessor w j hn a = b ∨ relatorCircleSuccessor w j hn b = a := by
  rcases hab with hab | hba
  · simp_all [relatorCircle_le_neighbors]
  · grind [relatorCircle_le_neighbors, hne.symm]

theorem relatorCircleSuccessor_index x :
    (relatorCircleIndexEquiv w j (relatorCircleSuccessor w j hn x)).val =
      if (relatorCircleIndexEquiv w j x).val + 1 < (w j).length * 4 then
        (relatorCircleIndexEquiv w j x).val + 1 else 0 := by
  rcases x with ⟨⟨j', k, t⟩, hj, hk⟩
  change j' = j at hj
  subst j'
  change k < (w j).length at hk
  cases t
  · change 1 + 4 * k = if 0 + 4 * k + 1 < (w j).length * 4 then 0 + 4 * k + 1 else 0
    split_ifs <;> omega
  · change 3 + 4 * k = if 2 + 4 * k + 1 < (w j).length * 4 then 2 + 4 * k + 1 else 0
    split_ifs <;> omega
  · change 2 + 4 * k = if 1 + 4 * k + 1 < (w j).length * 4 then 1 + 4 * k + 1 else 0
    split_ifs <;> omega
  · change 0 + 4 * ((k + 1) % (w j).length) =
      if 3 + 4 * k + 1 < (w j).length * 4 then 3 + 4 * k + 1 else 0
    by_cases hnext : k + 1 < (w j).length
    · rw [Nat.mod_eq_of_lt hnext]
      split_ifs <;> omega
    · have he : k + 1 = (w j).length := by omega
      rw [he, Nat.mod_self]
      split_ifs <;> omega

def relatorCircleSize : ℕ := (w j).length * 4 - 2

include hn in
theorem relatorCircleSize_add_two : relatorCircleSize w j + 2 = (w j).length * 4 := by
  dsimp [relatorCircleSize]
  omega

def relatorCircleEnumeration : Fin (relatorCircleSize w j + 2) ≃ RelatorCircle w j :=
  (finCongr (relatorCircleSize_add_two w j hn)).trans (relatorCircleIndexEquiv w j).symm

theorem relatorCircleEnumeration_index i :
    (relatorCircleIndexEquiv w j (relatorCircleEnumeration w j hn i)).val = i.val := by
  change (relatorCircleIndexEquiv w j
    ((relatorCircleIndexEquiv w j).symm (Fin.cast (relatorCircleSize_add_two w j hn) i))).val = i.val
  grind

theorem relatorCircleEnumeration_next (i : Fin (relatorCircleSize w j + 1)) :
    relatorCircleSuccessor w j hn (relatorCircleEnumeration w j hn i.castSucc) =
      relatorCircleEnumeration w j hn i.succ := by
  apply (relatorCircleIndexEquiv w j).injective
  apply Fin.ext
  rw [relatorCircleSuccessor_index, relatorCircleEnumeration_index, relatorCircleEnumeration_index]
  have hi := i.isLt
  have hN := relatorCircleSize_add_two w j hn
  grind

theorem relatorCircleEnumeration_last_next :
    relatorCircleSuccessor w j hn
      (relatorCircleEnumeration w j hn (Fin.last (relatorCircleSize w j + 1))) =
        relatorCircleEnumeration w j hn 0 := by
  apply (relatorCircleIndexEquiv w j).injective
  apply Fin.ext
  rw [relatorCircleSuccessor_index, relatorCircleEnumeration_index, relatorCircleEnumeration_index]
  have hN := relatorCircleSize_add_two w j hn
  simp_all

theorem relatorCircle_next_edge a :
    (∃ i : Fin (relatorCircleSize w j + 1),
      a = relatorCircleEnumeration w j hn i.castSucc ∧
        relatorCircleSuccessor w j hn a = relatorCircleEnumeration w j hn i.succ) ∨
    (a = relatorCircleEnumeration w j hn (Fin.last (relatorCircleSize w j + 1)) ∧
      relatorCircleSuccessor w j hn a = relatorCircleEnumeration w j hn 0) := by
  obtain ⟨k, rfl⟩ := (relatorCircleEnumeration w j hn).surjective a
  refine Fin.lastCases ?_ ?_ k
  · simp [relatorCircleEnumeration_last_next]
  · simp [relatorCircleEnumeration_next]

def relatorCircleCycle : FinitePosetCycle (RelatorCircle w j) (relatorCircleSize w j) where
  positive := by dsimp [relatorCircleSize]; omega
  vertex := relatorCircleEnumeration w j hn
  consecutive i := by grind [relatorCircleEnumeration_next, relatorCircleSuccessor_comparable]
  closing := by grind [relatorCircleEnumeration_last_next, relatorCircleSuccessor_comparable, Fin.last]
  edges a b hne hab := by
    rcases relatorCircle_neighbors w j hn a b hne hab with h | h
    · rcases relatorCircle_next_edge w j hn a with ⟨i, ha, hb⟩ | ⟨ha, hb⟩
      · exact Or.inl ⟨i, Or.inl ⟨ha, h.symm.trans hb⟩⟩
      · exact Or.inr (Or.inl ⟨ha, h.symm.trans hb⟩)
    · rcases relatorCircle_next_edge w j hn b with ⟨i, hb, ha⟩ | ⟨hb, ha⟩
      · exact Or.inl ⟨i, Or.inr ⟨hb, h.symm.trans ha⟩⟩
      · exact Or.inr (Or.inr ⟨hb, h.symm.trans ha⟩)
  height x := circleDimension w x.val
  height_strict := fun _ _ h => circleDimension_strictMono w h
  height_le x := circleDimension_le_one w x.val

def relatorCircleTraversal := (relatorCircleCycle w j hn).traversal

/-- The actual valid relator-circle realization, with the explicit
once-around parametrization retained by the exported traversal lemmas. -/
def relatorCircleBoundaryHomeomorph :
    orderNerveRealization (RelatorCircle w j) ≃ₜ UnitBoundary (Fin 2 → ℝ) :=
  (relatorCircleCycle w j hn).boundaryHomeomorph

end FiniteChains.PresModel
end

namespace FiniteChains.Davis.Genus
section
open Mirror Comb PresModel
variable {α Jr : Type} (ρ : Jr ⊕ PUnit → FreeGroup α)
  (a b : ℕ → α) (q : ℕ) [NeZero q]
def genusNonemptyW : Jr ⊕ PUnit → List (α × Bool) :=
  Sum.elim (fun j => presNonemptyWords ρ (a 0) (Sum.inl j)) (fun _ => surfWord a b q)

theorem genusNonemptyW_ne_nil j : genusNonemptyW ρ a b q j ≠ [] := by
  cases j with
  | inl j => exact presNonemptyWords_ne_nil ρ (a 0) (Sum.inl j)
  | inr s =>
    intro h
    have hl := congrArg List.length h
    change (surfWord a b q).length = 0 at hl
    rw [surfWord_length] at hl
    have := Nat.pos_of_neZero q
    omega

theorem mk_genusNonemptyW
    (hr : ρ (Sum.inr PUnit.unit) = FreeGroup.mk (surfWord a b q)) :
    ∀ j, FreeGroup.mk (genusNonemptyW ρ a b q j) = ρ j := by
  rintro (j | s)
  · exact mk_presNonemptyWords ρ (a 0) (Sum.inl j)
  · aesop

theorem genusNonemptyW_isConnected :
    IsConnected (orderCx (PresPos (genusNonemptyW ρ a b q))) :=
  presPos_isConnected _ (genusNonemptyW_ne_nil ρ a b q)

abbrev genusNonemptyAtt :
    NeSpx (cmpRel (SCell (gvc q) (gec q) (gc q))) →o PresPos (genusNonemptyW ρ a b q) :=
  surfAtt (w := genusNonemptyW ρ a b q) (j₀ := Sum.inr PUnit.unit)
    (genus_hM a b q) (genus_hvlab a b q) (genus_helb a b q) (gc q)

theorem genusNonemptyAtt_base :
    genusNonemptyAtt ρ a b q (gBase q) = ptBase (genusNonemptyW ρ a b q) := by
  rw [gBase, att_V, vertLab_of_even (by rw [cyc_mod_two])]
  rfl
theorem genusNonempty_hread s x :
    Htpy (orderCx (PresPos (genusNonemptyW ρ a b q)))
      (ptBase (genusNonemptyW ρ a b q)) (ptBase (genusNonemptyW ρ a b q))
      ([] ++ mapPath (orderCxMap (genusNonemptyAtt ρ a b q)
        (genusNonemptyAtt ρ a b q).monotone) (gSig q x) ++ revPath [])
      (wordLoop (genusNonemptyW ρ a b q) (genusLw a b q s x)) := by
  set k : ℕ := 4 * (x.1 % q) + (if x.2 then 1 else 0) with hkdef
  have hk :=
    genus_index_lt a b q x
  have hsig : gSig q x = bdEdge (gc q) (cyc (8 * q) (2 * k)) ++
      bdEdge (gc q) (cyc (8 * q) (2 * k + 1)) := by
    have h1 : gSig q x = gPath q (2 * k) := by
      rw [gSig_eq, genus_index]
    rw [h1]
    exact pPath_eq (gc q) (2 * k)
  have hlet : (genusNonemptyW ρ a b q (Sum.inr PUnit.unit))[k]'hk = sLet a b k := by
    have h := surfWord_getElem? a b q k (by
      have := genus_index_lt a b q x
      rw [surfWord_length] at this
      exact this)
    have h' := h
    rw [List.getElem?_eq_getElem hk] at h'
    exact Option.some.inj h'
  have hmain := htpy_mapPath_letter (w := genusNonemptyW ρ a b q)
    (j₀ := Sum.inr PUnit.unit) (genus_hM a b q) (genus_hvlab a b q)
    (genus_helb a b q) (gc q) k hk
  rw [hlet] at hmain
  rw [hsig]
  have hword : wordLoop (genusNonemptyW ρ a b q) (genusLw a b q s x) =
      letterLoop (genusNonemptyW ρ a b q) (sLet a b k) := by
    simp [genusLw, wordLoop, hkdef]
  rw [hword]
  simpa using hmain

end

end FiniteChains.Davis.Genus

namespace FiniteChains.PresModel
section
open Comb
variable {α J P : Type u} [PartialOrder P] (w : J → List (α × Bool)) (j : J)
  (f : P → CylBase w) (hf : IsPosetCover f) (m : RelatorCircle w j → P)
  (hm : StrictMono m) (hp : ∀ x, f (m x) = cylOuter (aHom w) x.val)
def cylinderCoverCollapsedCircle (x : RelatorCircle w j) : cylinderCoverRoseSet w f :=
  ⟨cylinderCoverCollapse w hf (m x), cylinderCoverCollapse_mem_rose w f hf (m x)⟩

include hp in
/-- Actual collapse projects to the actual letter attaching map. -/
theorem cylinderCoverCollapsedCircle_projection x :
    cylinderCoverRoseEnd w f (cylinderCoverCollapsedCircle w j f hf m x) = aFun w x.val := by
  have h := cylinderCoverRoseEnd_projection w f (cylinderCoverCollapsedCircle w j f hf m x)
  erw [cylinderCoverCollapse_projection w hf (m x), hp x] at h
  exact Sum.inl.inj h

include hm hp in
/-- The actual collapsed circle map is strict because its actual attaching projection is strict. -/
theorem cylinderCoverCollapsedCircle_strictMono :
    StrictMono (cylinderCoverCollapsedCircle w j f hf m) := by
  intro x y h
  apply lt_of_le_of_ne ((cylinderCoverCollapse_monotone w hf) (hm h).le)
  intro he
  have hs : cylinderCoverCollapsedCircle w j f hf m x = cylinderCoverCollapsedCircle w j f hf m y := Subtype.ext he
  have hp' := congrArg (cylinderCoverRoseEnd w f) hs
  rw [cylinderCoverCollapsedCircle_projection w j f hf m hp,
    cylinderCoverCollapsedCircle_projection w j f hf m hp] at hp'
  exact (relatorCircleAttaching_strictMono w j h).ne hp'

include hm hp in
/-- Actual collapsed circle chains include as the normalized collapse of the original lifted chains. -/
theorem cylinderCoverCollapsedCircle_chain_inclusion
    c :
    chain1 (strictSubposetIncl (cylinderCoverRoseSet w f))
      (chain1 (strictOrderCxMap (cylinderCoverCollapsedCircle w j f hf m)
        (cylinderCoverCollapsedCircle_strictMono w j f hf m hm hp)) c) =
      normalizedStrictChain1 (cylinderCoverCollapse w hf) (cylinderCoverCollapse_monotone w hf)
        (chain1 (strictOrderCxMap m hm) c) := by
  induction c using Finsupp.induction_linear with
  | single e n =>
    change Finsupp.mapDomain (strictSubposetIncl (cylinderCoverRoseSet w f)).onE
      (Finsupp.mapDomain (strictOrderCxMap (cylinderCoverCollapsedCircle w j f hf m)
        (cylinderCoverCollapsedCircle_strictMono w j f hf m hm hp)).onE (Finsupp.single e n)) =
      normalizedStrictChain1 _ _ (Finsupp.mapDomain (strictOrderCxMap m hm).onE (Finsupp.single e n))
    rw [Finsupp.mapDomain_single, Finsupp.mapDomain_single, Finsupp.mapDomain_single,
      normalizedStrictChain1_single]
    have hn : cylinderCoverCollapse w hf (m e.val.1) ≠ cylinderCoverCollapse w hf (m e.val.2) :=
      fun he => (cylinderCoverCollapsedCircle_strictMono w j f hf m hm hp e.property).ne
        (Subtype.ext he)
    change Finsupp.single _ n = n • normalizeOrdEdge
      ⟨(cylinderCoverCollapse w hf (m e.val.1), cylinderCoverCollapse w hf (m e.val.2)), _⟩
    simp [normalizeOrdEdge, dif_neg hn, Finsupp.smul_single, mul_one]
    rfl

  | _ => simp_all
include hm hp in
/-- The actual linear rose pullback equals the actual collapsed circle chain map. -/
theorem cylinderCoverCollapsedCircle_chain
    c :
    cylinderCoverCollapsedRoseChain w f hf (chain1 (strictOrderCxMap m hm) c) =
      chain1 (strictOrderCxMap (cylinderCoverCollapsedCircle w j f hf m)
        (cylinderCoverCollapsedCircle_strictMono w j f hf m hm hp)) c := by
  apply Finsupp.mapDomain_injective (strictSubposetIncl_onE_injective (cylinderCoverRoseSet w f))
  exact (cylinderCoverCollapsedRoseChain_inclusion w f hf _).trans
    (cylinderCoverCollapsedCircle_chain_inclusion w j f hf m hm hp c).symm
def cylinderCoverCollapsedLetterMidpoint (k : Fin (w j).length) :=
  roseCoverLetterMidpoint w j (cylinderCoverRoseEnd w f)
    (cylinderCoverCollapsedCircle w j f hf m)
    (cylinderCoverCollapsedCircle_projection w j f hf m hp) k ((w j)[k.val])
      (List.getElem?_eq_getElem k.isLt)

/-- Actual collapsed attaching coefficients are the signed sum of actual lifted letter incidences. -/
theorem cylinderCoverCollapsedCircle_coordinates :
    cylinderCoverCollapsedGeneratorCoordinates w f hf
      (chain1 (strictOrderCxMap m hm) (relatorCircleFundamentalChain w j)) =
      ∑ k : Fin (w j).length,
        (if ((w j)[k.val]).2 then (1 : ℤ) else -1) •
          Finsupp.single (roseCoverMidpointEdge (cylinderCoverRoseEnd w f)
            (cylinderCoverRoseEnd_isPosetCover w f hf)
            (cylinderCoverCollapsedLetterMidpoint w j f hf m hp k)) 1 := by
  change roseCoverGeneratorCoordinates (cylinderCoverRoseEnd w f)
    (cylinderCoverRoseEnd_isPosetCover w f hf)
      (cylinderCoverCollapsedRoseChain w f hf
        (chain1 (strictOrderCxMap m hm) (relatorCircleFundamentalChain w j))) = _
  rw [cylinderCoverCollapsedCircle_chain w j f hf m hm hp]
  exact roseCoverFundamentalChain_coordinates w j (cylinderCoverRoseEnd w f)
    (cylinderCoverRoseEnd_isPosetCover w f hf) (cylinderCoverCollapsedCircle w j f hf m)
    (cylinderCoverCollapsedCircle_strictMono w j f hf m hm hp)
    (cylinderCoverCollapsedCircle_projection w j f hf m hp)

end

section
open Comb RelativeAttachment
variable {α J : Type} (w : J → List (α × Bool)) (j : J)
    (hn : 0 < (w j).length)
instance relatorCircle_fintype : Fintype (RelatorCircle w j) :=
  Fintype.ofFinite _

def presConeBallHomeomorph :
    orderNerveRealization (Set.Iic (apexOf w j)) ≃ₜ ClosedUnitBall (Fin 2 → ℝ) := by
  letI : Nonempty (RelatorCircle w j) := relatorCircle_nonempty w j (List.ne_nil_of_length_pos hn)
  exact lowerConeBallHomeomorph (apexOf w j) (relatorCircleOrderIso w j)
    (relatorCircleBoundaryHomeomorph w j hn)
end

section
open Comb
variable {α J P : Type u} [PartialOrder P] (w : J → List (α × Bool))
  (f : P → PresPos w) (hf : IsPosetCover f) (hpos : ∀ j, 0 < (w j).length)
theorem presCoverRelatorChain_single_triangle p n :
    presCoverRelatorChain w f hf hpos
      (Finsupp.single (presCoverRelatorTriangle w f hf hpos p) n) = Finsupp.single p n := by
  exact Finsupp.comapDomain_single (presCoverRelatorTriangle w f hf hpos) p n
    (presCoverRelatorTriangle_injective w f hf hpos).injOn

/-- Actual triangles outside all coordinate-triangle fibres contribute no relator coefficients. -/
theorem presCoverRelatorChain_single_off_coordinates t n
    (ht : ∀ j, (strictOrderCxMap f hf.strictMono).onF t ≠ presRelatorFirstTriangle w hpos j) :
    presCoverRelatorChain w f hf hpos (Finsupp.single t n) = 0 := by
  grind [presCoverRelatorChain_apply, presCoverRelatorTriangle_projection]
end

section
open Comb
variable {α J : Type u} (w : J → List (α × Bool))
  (hpos : ∀ j, 0 < (w j).length)
include hpos

/-- The actual path-class cover projection of the nonempty-word presentation model. -/
theorem presUniversalEnd_isPosetCover :
    IsPosetCover (uOrderEnd (P := PresPos w) (a := ptBase w)) := by
  apply uOrderEnd_isPosetCover
  apply presPos_isConnected w
  grind
end

section
open Comb
variable {A J : Type} (w : J → List (A × Bool)) (j : J)
def circleSegmentGerm (k : Fin (w j).length) (t : Fin 4) :
    (orderCx (TCirc w)).E × Bool :=
  ![ordPos (TCirc.cor_le_cedgL w k.isLt),
    ordNeg (TCirc.cmid_le_cedgL w k.isLt),
    ordPos (TCirc.cmid_le_cedgR w k.isLt),
    ordNeg (TCirc.cor_csucc_le_cedgR w k.isLt)] t

def circleIndexedGerm (i : Fin ((w j).length * 4)) : (orderCx (TCirc w)).E × Bool :=
  circleSegmentGerm w j (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

@[simp] theorem circleIndexedGerm_pair k t :
    circleIndexedGerm w j (finProdFinEquiv (k, t)) = circleSegmentGerm w j k t := by
  simp [circleIndexedGerm, Equiv.symm_apply_apply]

theorem circleIndexedGerm_src i :
    germSrc (orderCx (TCirc w)).src (orderCx (TCirc w)).tgt (circleIndexedGerm w j i) =
      ((relatorCircleIndexEquiv w j).symm i).val := by
  obtain ⟨⟨k, t⟩, rfl⟩ := finProdFinEquiv.surjective i
  rw [circleIndexedGerm_pair, relatorCircleIndex_symm_pair]
  fin_cases t <;> rfl

theorem circleIndexedGerm_tgt hn i :
    germTgt (orderCx (TCirc w)).src (orderCx (TCirc w)).tgt (circleIndexedGerm w j i) =
      (relatorCircleSuccessor w j hn ((relatorCircleIndexEquiv w j).symm i)).val := by
  obtain ⟨⟨k, t⟩, rfl⟩ := finProdFinEquiv.surjective i
  rw [circleIndexedGerm_pair, relatorCircleIndex_symm_pair]
  fin_cases t <;> rfl


theorem circleSegments_flatten m :
    (List.ofFn (fun k : Fin m => segAt w j k.val)).flatten = circPath w j m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.ofFn_succ', List.concat_eq_append, List.flatten_append]
    simpa [List.flatten_cons, List.flatten_nil, List.append_nil, circPath, Fin.val_castSucc, Fin.val_last] using
      congrArg (fun l => l ++ segAt w j m) ih

theorem circleIndexedGerm_ofFn : List.ofFn (circleIndexedGerm w j) = circLoop w j := by
  rw [List.ofFn_mul]
  have hblock (k : Fin (w j).length) :
      List.ofFn (fun t : Fin 4 => circleIndexedGerm w j
        ⟨k.val * 4 + t.val, by omega⟩) = segAt w j k.val := by
    have he (t : Fin 4) :
        (⟨k.val * 4 + t.val, by omega⟩ : Fin ((w j).length * 4)) =
          finProdFinEquiv (k, t) := by
      apply Fin.ext
      change k.val * 4 + t.val = t.val + 4 * k.val
      omega
    simp_rw [he, circleIndexedGerm_pair]
    exact (fun w j k => by simp [segAt, circleSegmentGerm]) w j k
  simp_rw [hblock]
  exact circleSegments_flatten w j (w j).length
end

section
open Comb
variable {α J : Type u} (w : J → List (α × Bool)) (j : J)
def relatorCirclePresInclusion (x : RelatorCircle w j) : PresPos w := iCirc w x.val

theorem relatorCirclePresInclusion_strictMono : StrictMono (relatorCirclePresInclusion w j) :=
  fun _ _ h => iCirc_strictMono w h

theorem relatorCirclePresInclusion_lt_apex x :
    relatorCirclePresInclusion w j x < apexOf w j := (relatorCircleToBelow w j x).property
theorem relatorCirclePath_below_apex l :
    PathIn (fun p => p ≤ apexOf w j)
      (mapPath (orderCxMap (relatorCirclePresInclusion w j)
        (relatorCirclePresInclusion_strictMono w j).monotone) l) := by
  intro e he
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp he
  exact ⟨(relatorCirclePresInclusion_lt_apex w j r.1.val.1).le,
    (relatorCirclePresInclusion_lt_apex w j r.1.val.2).le⟩

/-- Actual mapped circle paths stay in the actual cylinder part of the presentation poset. -/
theorem relatorCirclePath_in_cylinder l :
    PathIn (fun p => p ∈ coneAdjBaseSet (S := circSet w))
      (mapPath (orderCxMap (relatorCirclePresInclusion w j)
        (relatorCirclePresInclusion_strictMono w j).monotone) l) := by
  intro e he
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp he
  exact ⟨⟨cylOuter (aHom w) r.1.val.1.val, rfl⟩,
    ⟨cylOuter (aHom w) r.1.val.2.val, rfl⟩⟩

/-- An actual two-edge apex excursion can be replaced by an actual path in the cylinder. -/
theorem exists_presCone_excursion_replacement (hpos : 0 < (w j).length)
    x y :
    ∃ l,
      IsPath (orderCx (PresPos w)).src (orderCx (PresPos w)).tgt l (iCirc w x.val) (iCirc w y.val) ∧
      PathIn (fun p => p ∈ coneAdjBaseSet (S := circSet w)) l ∧
      Htpy (orderCx (PresPos w)) (iCirc w x.val) (iCirc w y.val)
        [ordPos (relatorCirclePresInclusion_lt_apex w j x).le,
          ordNeg (relatorCirclePresInclusion_lt_apex w j y).le] l := by
  obtain ⟨l, hl⟩ := relatorCircle_isConnected w j hpos x y
  let I := orderCxMap (relatorCirclePresInclusion w j)
    (relatorCirclePresInclusion_strictMono w j).monotone
  refine ⟨mapPath I l, isPath_mapPath I hl, relatorCirclePath_in_cylinder w j l, ?_⟩
  exact (htpy_path_through_upper_bound (apexOf w j)
    (relatorCirclePresInclusion_lt_apex w j x).le
    (relatorCirclePresInclusion_lt_apex w j y).le
    (isPath_mapPath I hl) (relatorCirclePath_below_apex w j l)).symm

/-- Every genuine apex excursion, with arbitrary actual strict lower endpoints, has a cylinder replacement. -/
theorem exists_presCone_strict_excursion_replacement (hpos : 0 < (w j).length)
    x y (hx : x < apexOf w j) (hy : y < apexOf w j) :
    ∃ l,
      IsPath (orderCx (PresPos w)).src (orderCx (PresPos w)).tgt l x y ∧
      PathIn (fun p => p ∈ coneAdjBaseSet (S := circSet w)) l ∧
      Htpy (orderCx (PresPos w)) x y [ordPos hx.le, ordNeg hy.le] l := by
  obtain ⟨a, ha⟩ := relatorCircleToBelow_surjective w j ⟨x, hx⟩
  obtain ⟨b, hb⟩ := relatorCircleToBelow_surjective w j ⟨y, hy⟩
  have hax : iCirc w a.val = x := congrArg Subtype.val ha
  have hby : iCirc w b.val = y := congrArg Subtype.val hb
  subst x
  subst y
  exact exists_presCone_excursion_replacement w j hpos a b

theorem presCone_apex_maximal p (h : apexOf w j ≤ p) : p = apexOf w j := by
  cases p with
  | inl p => exact h.elim
  | inr k => exact congrArg Sum.inr h.symm

/-- A strict actual incidence cannot have an apex as its lower endpoint. -/
theorem presCone_strictEdge_source_ne_apex (e : StrictOrdEdge (PresPos w)) :
    e.val.1 ≠ apexOf w j := by
  intro h
  have ht := presCone_apex_maximal w j e.val.2 (h ▸ e.property.le)
  grind

/-- Every actual strict germ leaving an apex is a reversed incoming incidence. -/
theorem presCone_strictGerm_from_apex e
    (h : germSrc (strictOrderCx (PresPos w)).src (strictOrderCx (PresPos w)).tgt e = apexOf w j) :
    e.2 = false ∧ e.1.val.2 = apexOf w j := by
  rcases e with ⟨e, b⟩
  cases b with
  | false => exact ⟨rfl, h⟩
  | true => exact (presCone_strictEdge_source_ne_apex w j e h).elim

/-- Every actual strict germ entering an apex is a positive incoming incidence. -/
theorem presCone_strictGerm_to_apex e
    (h : germTgt (strictOrderCx (PresPos w)).src (strictOrderCx (PresPos w)).tgt e = apexOf w j) :
    e.2 = true ∧ e.1.val.2 = apexOf w j := by
  rcases e with ⟨e, b⟩
  cases b with
  | false => exact (presCone_strictEdge_source_ne_apex w j e h).elim
  | true => exact ⟨rfl, h⟩

theorem exists_presCone_strictEdge_excursion_replacement (hpos : 0 < (w j).length)
    e d (he : e.val.2 = apexOf w j) (hd : d.val.2 = apexOf w j) :
    ∃ l,
      IsPath (orderCx (PresPos w)).src (orderCx (PresPos w)).tgt l e.val.1 d.val.1 ∧
      PathIn (fun p => p ∈ coneAdjBaseSet (S := circSet w)) l ∧
      Htpy (orderCx (PresPos w)) e.val.1 d.val.1
        (mapPath (strictOrderIncl (PresPos w)) [(e, true), (d, false)]) l := by
  have hx := he ▸ e.property
  have hy := hd ▸ d.property
  obtain ⟨l, hl, hc, hh⟩ := exists_presCone_strict_excursion_replacement w j hpos e.val.1 d.val.1 hx hy
  refine ⟨l, hl, hc, ?_⟩
  have hE : (strictOrderIncl (PresPos w)).onE e =
      (⟨(e.val.1, apexOf w j), hx.le⟩ : OrdEdge (PresPos w)) :=
    Subtype.ext (Prod.ext rfl he)
  have hD : (strictOrderIncl (PresPos w)).onE d =
      (⟨(d.val.1, apexOf w j), hy.le⟩ : OrdEdge (PresPos w)) :=
    Subtype.ext (Prod.ext rfl hd)
  simp_all [mapPath, List.map_cons, List.map_nil, ordPos, ordNeg]

end

section
open Comb
variable {α J P : Type u} [PartialOrder P] (w : J → List (α × Bool))
  (f : P → PresPos w) (hf : IsPosetCover f)
def presCoverCircleInclusion (p : PresCoverRelator w f)
    (x : RelatorCircle w p.1.2) : P :=
  ((presCoverConeCircleOrderIso w f hf p.1.1 p.1.2 p.2).symm x).val

theorem presCoverCircleInclusion_strictMono p :
    StrictMono (presCoverCircleInclusion w f hf p) :=
  fun _ _ h => (presCoverConeCircleOrderIso w f hf p.1.1 p.1.2 p.2).symm.strictMono h

theorem presCoverCircleInclusion_injective p :
    Function.Injective (presCoverCircleInclusion w f hf p) := by
  intro x y h
  exact (presCoverConeCircleOrderIso w f hf p.1.1 p.1.2 p.2).symm.injective (Subtype.ext h)

theorem presCoverCircleInclusion_lt_apex p
    x : presCoverCircleInclusion w f hf p x < p.1.1 :=
  ((presCoverConeCircleOrderIso w f hf p.1.1 p.1.2 p.2).symm x).property

/-- The genuine finite triangle fan at an actual lifted relator apex. -/
def presCoverRelatorFan (p : PresCoverRelator w f) : StrictOrdTri P →₀ ℤ :=
  strictTopConeEdgeChain (presCoverCircleInclusion w f hf p)
    (presCoverCircleInclusion_strictMono w f hf p) p.1.1
    (presCoverCircleInclusion_lt_apex w f hf p) (relatorCircleFundamentalChain w p.1.2)

theorem presCoverRelatorFan_boundary p :
    Comb.bdry2 (strictOrderCx P) (presCoverRelatorFan w f hf p) =
      chain1 (strictOrderCxMap (presCoverCircleInclusion w f hf p)
        (presCoverCircleInclusion_strictMono w f hf p)) (relatorCircleFundamentalChain w p.1.2) :=
  strictTopConeEdgeChain_cycle_boundary _ _ _ _ _
    (relatorCircleFundamentalChain_cycle w p.1.2)

theorem presCoverRelatorFan_first hpos
    p :
    presCoverRelatorFan w f hf p (presCoverRelatorTriangle w f hf hpos p) = 1 := by
  rw [presCoverRelatorFan, strictTopConeEdgeChain_eq_mapDomain]
  have he := Finsupp.mapDomain_apply_of_injective
    (strictTopConeEdgeTriangle_injective (presCoverCircleInclusion w f hf p)
      (presCoverCircleInclusion_strictMono w f hf p) p.1.1
      (presCoverCircleInclusion_lt_apex w f hf p) (presCoverCircleInclusion_injective w f hf p))
    (relatorCircleFundamentalChain w p.1.2)
    (relatorCircleEdge0 w p.1.2 ⟨0, hpos p.1.2⟩)
  exact he.trans (relatorCircleFundamentalChain_edge0 w p.1.2 _)

/-- A genuine lifted fan has precisely the corresponding single relator coordinate. -/
theorem presCoverRelatorChain_fan hpos
    p :
    presCoverRelatorChain w f hf hpos (presCoverRelatorFan w f hf p) = Finsupp.single p 1 := by
  ext q
  rw [presCoverRelatorChain_apply]
  by_cases h : q = p
  · simp_all [presCoverRelatorFan_first]
  · have hv : q.1.1 ≠ p.1.1 := by
      intro he
      apply h
      apply Subtype.ext
      apply Prod.ext he
      apply Sum.inr_injective
      exact q.2.symm.trans ((congrArg f he).trans p.2)
    have hz := strictTopConeEdgeChain_eq_zero_off_top (presCoverCircleInclusion w f hf p)
      (presCoverCircleInclusion_strictMono w f hf p) p.1.1
      (presCoverCircleInclusion_lt_apex w f hf p) (relatorCircleFundamentalChain w p.1.2)
      (presCoverRelatorTriangle w f hf hpos q) hv
    rw [show presCoverRelatorFan w f hf p (presCoverRelatorTriangle w f hf hpos q) = 0 from hz]
    simp [h]

/-- A genuine integer-linear realization of finite lifted-relator chains by actual cone fans. -/
def presCoverRelatorFanChain :
    (PresCoverRelator w f →₀ ℤ) →ₗ[ℤ] (StrictOrdTri P →₀ ℤ) :=
  Finsupp.linearCombination ℤ (presCoverRelatorFan w f hf)

/-- Actual finite cone-fan realization is a section of actual relator coordinates. -/
theorem presCoverRelatorChain_fanChain hpos
    c :
    presCoverRelatorChain w f hf hpos (presCoverRelatorFanChain w f hf c) = c := by
  induction c using Finsupp.induction_linear with
  | single p n =>
    rw [presCoverRelatorFanChain, Finsupp.linearCombination_single, map_smul,
      presCoverRelatorChain_fan]
    simp
  | _ => simp_all
theorem presCoverRelatorFan_circle p :
    presCoverConeCircleChain w f hf p.1.1 p.1.2 p.2 (presCoverRelatorFan w f hf p) =
      relatorCircleFundamentalChain w p.1.2 := by
  ext e
  let E := strictOrderEdgeEquiv (presCoverConeCircleOrderIso w f hf p.1.1 p.1.2 p.2)
  have he : (presCoverConeCircleHom w f hf p.1.1 p.1.2 p.2).onE (E.symm e) = e :=
    E.apply_symm_apply e
  have hc := presCoverConeCircleChain_apply w f hf p.1.1 p.1.2 p.2
    (presCoverRelatorFan w f hf p) (E.symm e)
  rw [he] at hc
  rw [hc, presCoverRelatorFan, strictTopConeEdgeChain_eq_mapDomain]
  exact Finsupp.mapDomain_apply_of_injective
    (strictTopConeEdgeTriangle_injective (presCoverCircleInclusion w f hf p)
      (presCoverCircleInclusion_strictMono w f hf p) p.1.1
      (presCoverCircleInclusion_lt_apex w f hf p) (presCoverCircleInclusion_injective w f hf p))
    (relatorCircleFundamentalChain w p.1.2) e

theorem presCoverRelatorFan_circle_off p q (h : q ≠ p) :
    presCoverConeCircleChain w f hf q.1.1 q.1.2 q.2 (presCoverRelatorFan w f hf p) = 0 := by
  have hv : q.1.1 ≠ p.1.1 := by
    intro he
    apply h
    apply Subtype.ext
    apply Prod.ext he
    apply Sum.inr_injective
    exact q.2.symm.trans ((congrArg f he).trans p.2)
  ext e
  let E := strictOrderEdgeEquiv (presCoverConeCircleOrderIso w f hf q.1.1 q.1.2 q.2)
  have he : (presCoverConeCircleHom w f hf q.1.1 q.1.2 q.2).onE (E.symm e) = e :=
    E.apply_symm_apply e
  have hc := presCoverConeCircleChain_apply w f hf q.1.1 q.1.2 q.2
    (presCoverRelatorFan w f hf p) (E.symm e)
  rw [he] at hc
  rw [hc, Finsupp.zero_apply]
  exact strictTopConeEdgeChain_eq_zero_off_top (presCoverCircleInclusion w f hf p)
    (presCoverCircleInclusion_strictMono w f hf p) p.1.1
    (presCoverCircleInclusion_lt_apex w f hf p) (relatorCircleFundamentalChain w p.1.2)
    (strictConeTriangle q.1.1 (E.symm e)) hv

/-- Every finite sum of genuine relator fans has its prescribed actual circle link. -/
theorem presCoverRelatorFanChain_circle c
    q :
    presCoverConeCircleChain w f hf q.1.1 q.1.2 q.2 (presCoverRelatorFanChain w f hf c) =
      c q • relatorCircleFundamentalChain w q.1.2 := by
  induction c using Finsupp.induction_linear with
  | zero => simp [presCoverConeCircleChain]
  | add c d hc hd =>
    have ha : presCoverConeCircleChain w f hf q.1.1 q.1.2 q.2
        (presCoverRelatorFanChain w f hf (c + d)) =
        presCoverConeCircleChain w f hf q.1.1 q.1.2 q.2 (presCoverRelatorFanChain w f hf c) +
        presCoverConeCircleChain w f hf q.1.1 q.1.2 q.2 (presCoverRelatorFanChain w f hf d) := by
      simp only [presCoverConeCircleChain, map_add]
    simp_all [Finsupp.add_apply, add_smul]
  | single p n =>
    rw [presCoverRelatorFanChain, Finsupp.linearCombination_single]
    have hs : presCoverConeCircleChain w f hf q.1.1 q.1.2 q.2
        (n • presCoverRelatorFan w f hf p) =
        n • presCoverConeCircleChain w f hf q.1.1 q.1.2 q.2 (presCoverRelatorFan w f hf p) := by
      simp only [presCoverConeCircleChain, map_smul]
    rw [hs]
    by_cases h : p = q
    · simp_all [presCoverRelatorFan_circle]
    · rw [presCoverRelatorFan_circle_off w f hf p q (Ne.symm h)]
      simp [h]

end

section
open Comb
variable {α J P : Type u} [PartialOrder P] (w : J → List (α × Bool))
  (f : P → PresPos w) (hf : IsPosetCover f) (hpos : ∀ j, 0 < (w j).length)
theorem presCover_cycle_fan_circle c
    (hc : Comb.bdry2 (strictOrderCx P) c = 0) (p : PresCoverRelator w f) :
    presCoverConeCircleChain w f hf p.1.1 p.1.2 p.2 c =
      presCoverConeCircleChain w f hf p.1.1 p.1.2 p.2
        (presCoverRelatorFanChain w f hf (presCoverRelatorChain w f hf hpos c)) := by
  rw [presCoverRelatorFanChain_circle, presCoverRelatorChain_circle]
  exact relatorCircle_cycle_eq_smul_fundamental w p.1.2 _
    (presCoverConeCircleChain_cycle w f hf p.1.1 p.1.2 p.2 c hc) (hpos p.1.2)

/-- Subtracting the explicit fan realization of its coordinates leaves a genuine
finite chain entirely in the cylinder preimage. -/
theorem presCover_cycle_minus_fans_cylinder_support (c : StrictOrdTri P →₀ ℤ)
    (hc : Comb.bdry2 (strictOrderCx P) c = 0) :
    ∀ t ∈ (c - presCoverRelatorFanChain w f hf (presCoverRelatorChain w f hf hpos c)).support,
      f t.1.2.2 ∈ coneAdjBaseSet (S := circSet w) := by
  intro t ht
  by_contra hn
  cases hft : f t.1.2.2 with
  | inl x => tauto
  | inr j =>
    let p : PresCoverRelator w f := ⟨(t.1.2.2, j), hft⟩
    let e : StrictOrdEdge (StrictBelow t.1.2.2) :=
      ⟨(⟨t.1.1, t.2.1.trans t.2.2⟩, ⟨t.1.2.1, t.2.2⟩), t.2.1⟩
    have he := congrArg
      (fun z => z ((presCoverConeCircleHom w f hf p.1.1 p.1.2 p.2).onE e))
      (presCover_cycle_fan_circle w f hf hpos c hc p)
    rw [presCoverConeCircleChain_apply, presCoverConeCircleChain_apply] at he
    have hz : (c - presCoverRelatorFanChain w f hf (presCoverRelatorChain w f hf hpos c)) t = 0 := by
      rw [Finsupp.sub_apply]
      exact sub_eq_zero.mpr he
    simp_all

/-- Every actual cover two-cycle is its explicit finite relator fan plus an actual
finite triangle chain in the cylinder preimage. -/
theorem exists_presCover_cycle_cone_cylinder_decomposition (c : StrictOrdTri P →₀ ℤ)
    (hc : Comb.bdry2 (strictOrderCx P) c = 0) :
    ∃ d : StrictOrdTri {p : P // f p ∈ coneAdjBaseSet (S := circSet w)} →₀ ℤ,
      Finsupp.mapDomain
        (fun t : StrictOrdTri {p : P // f p ∈ coneAdjBaseSet (S := circSet w)} =>
          ((strictSubposetIncl {p : P | f p ∈ coneAdjBaseSet (S := circSet w)}).onF t :
            StrictOrdTri P)) d =
      c - presCoverRelatorFanChain w f hf (presCoverRelatorChain w f hf hpos c) := by
  let S := {p | f p ∈ coneAdjBaseSet (S := circSet w)}
  let r := c - presCoverRelatorFanChain w f hf (presCoverRelatorChain w f hf hpos c)
  have hs : ∀ t ∈ r.support, t.1.1 ∈ S ∧ t.1.2.1 ∈ S ∧ t.1.2.2 ∈ S := by
    intro t ht
    have hlast := presCover_cycle_minus_fans_cylinder_support w f hf hpos c hc t ht
    exact ⟨coneAdjBaseSet_down_closed hlast (hf.mono (t.2.1.le.trans t.2.2.le)),
      coneAdjBaseSet_down_closed hlast (hf.mono t.2.2.le), hlast⟩
  let d := Finsupp.comapDomain (strictSubposetIncl S).onF r
    (strictSubposetIncl_onF_injective S).injOn
  refine ⟨d, ?_⟩
  exact Finsupp.mapDomain_comapDomain _ (strictSubposetIncl_onF_injective S) r
    (fun t ht => (strictSubposetIncl_onF_range S t).mpr (hs t ht))

/-- The actual finite cylinder remainder has boundary equal to the negative actual
attaching-circle boundary of the coordinate fans. -/
theorem exists_presCover_cycle_cylinder_boundary (c : StrictOrdTri P →₀ ℤ)
    (hc : Comb.bdry2 (strictOrderCx P) c = 0) :
    ∃ d : StrictOrdTri {p : P // f p ∈ coneAdjBaseSet (S := circSet w)} →₀ ℤ,
      chain2 (strictSubposetIncl {p : P | f p ∈ coneAdjBaseSet (S := circSet w)}) d =
        c - presCoverRelatorFanChain w f hf (presCoverRelatorChain w f hf hpos c) ∧
      chain1 (strictSubposetIncl {p : P | f p ∈ coneAdjBaseSet (S := circSet w)})
        (Comb.bdry2 (strictOrderCx {p : P // f p ∈ coneAdjBaseSet (S := circSet w)}) d) =
          -Comb.bdry2 (strictOrderCx P)
            (presCoverRelatorFanChain w f hf (presCoverRelatorChain w f hf hpos c)) := by
  obtain ⟨d, hd⟩ := exists_presCover_cycle_cone_cylinder_decomposition w f hf hpos c hc
  refine ⟨d, hd, ?_⟩
  exact (bdry2_chain2
    (strictSubposetIncl {p : P | f p ∈ coneAdjBaseSet (S := circSet w)}) d).symm.trans (by
      change Comb.bdry2 (strictOrderCx P)
        (Finsupp.mapDomain (strictSubposetIncl {p : P | f p ∈ coneAdjBaseSet (S := circSet w)}).onF d) = _
      rw [hd, map_sub, hc, zero_sub])
end

section
open Comb
variable {α J P : Type u} [PartialOrder P] (w : J → List (α × Bool))
theorem cylinderCover_collapse_boundary_zero {f : P → CylBase w}
    (hf : IsPosetCover f) (c : StrictOrdTri P →₀ ℤ) :
    normalizedStrictChain1 (cylinderCoverCollapse w hf) (cylinderCoverCollapse_monotone w hf)
      (Comb.bdry2 (strictOrderCx P) c) = 0 := by
  rw [← bdry2_normalizedStrictChain2, cylinderCover_normalized_collapse_zero, map_zero]

variable (f : P → PresPos w) (hf : IsPosetCover f)

/-- The genuine collapse on the actual cylinder preimage in a presentation cover. -/
def presCoverCylinderCollapse :
    {p : P // f p ∈ coneAdjBaseSet (S := circSet w)} →
      {p : P // f p ∈ coneAdjBaseSet (S := circSet w)} :=
  cylinderCoverCollapse w (coneAdjCoverBaseEnd_isPosetCover f hf)

theorem presCoverCylinderCollapse_monotone : Monotone (presCoverCylinderCollapse w f hf) :=
  cylinderCoverCollapse_monotone w (coneAdjCoverBaseEnd_isPosetCover f hf)

/-- The actual fan boundary of an actual cover two-cycle has a genuine cylinder
edge-chain lift whose actual collapsed chain is zero. -/
theorem exists_presCover_cycle_collapsed_fan_boundary
    (hpos : ∀ j, 0 < (w j).length) (c : StrictOrdTri P →₀ ℤ)
    (hc : Comb.bdry2 (strictOrderCx P) c = 0) :
    ∃ b : StrictOrdEdge {p : P // f p ∈ coneAdjBaseSet (S := circSet w)} →₀ ℤ,
      chain1 (strictSubposetIncl {p : P | f p ∈ coneAdjBaseSet (S := circSet w)}) b =
        Comb.bdry2 (strictOrderCx P)
          (presCoverRelatorFanChain w f hf (presCoverRelatorChain w f hf hpos c)) ∧
      normalizedStrictChain1 (presCoverCylinderCollapse w f hf)
        (presCoverCylinderCollapse_monotone w f hf) b = 0 := by
  obtain ⟨d, _, hb⟩ := exists_presCover_cycle_cylinder_boundary w f hf hpos c hc
  refine ⟨-Comb.bdry2 (strictOrderCx {p : P // f p ∈ coneAdjBaseSet (S := circSet w)}) d,
    ?_, ?_⟩
  · simp_all
  · have hz := cylinderCover_collapse_boundary_zero w
      (coneAdjCoverBaseEnd_isPosetCover f hf) d
    exact (map_neg _ _).trans ((congrArg Neg.neg hz).trans (neg_zero))
end

section
open Comb
variable {α J P : Type u} [PartialOrder P] (w : J → List (α × Bool))
  (f : P → PresPos w) (hf : IsPosetCover f)
def presCoverCircleCylinderInclusion (p : PresCoverRelator w f)
    (x : RelatorCircle w p.1.2) : {p : P // f p ∈ coneAdjBaseSet (S := circSet w)} :=
  ⟨presCoverCircleInclusion w f hf p x,
    ⟨Sum.inr x.val, (presCoverConeCircleOrderIso_symm_projection w f hf p.1.1 p.1.2 p.2 x).symm⟩⟩

theorem presCoverCircleCylinderInclusion_strictMono p :
    StrictMono (presCoverCircleCylinderInclusion w f hf p) :=
  fun _ _ h => presCoverCircleInclusion_strictMono w f hf p h

/-- The actual attaching-circle boundary as a genuine chain in the cylinder preimage. -/
def presCoverCylinderRelatorBoundary (p : PresCoverRelator w f) :
    StrictOrdEdge {p : P // f p ∈ coneAdjBaseSet (S := circSet w)} →₀ ℤ :=
  chain1 (strictOrderCxMap (presCoverCircleCylinderInclusion w f hf p)
    (presCoverCircleCylinderInclusion_strictMono w f hf p)) (relatorCircleFundamentalChain w p.1.2)

theorem presCoverCylinderRelatorBoundary_inclusion p :
    chain1 (strictSubposetIncl {p : P | f p ∈ coneAdjBaseSet (S := circSet w)})
      (presCoverCylinderRelatorBoundary w f hf p) =
      Comb.bdry2 (strictOrderCx P) (presCoverRelatorFan w f hf p) := by
  rw [presCoverRelatorFan_boundary]
  change Finsupp.mapDomain (strictSubposetIncl {p : P | f p ∈ coneAdjBaseSet (S := circSet w)}).onE
    (Finsupp.mapDomain (strictOrderCxMap (presCoverCircleCylinderInclusion w f hf p)
      (presCoverCircleCylinderInclusion_strictMono w f hf p)).onE
      (relatorCircleFundamentalChain w p.1.2)) = _
  rw [← Finsupp.mapDomain_comp]
  rfl

/-- The actual attaching-boundary map on genuine finite lifted-relator chains. -/
def presCoverCylinderRelatorBoundaryChain :
    (PresCoverRelator w f →₀ ℤ) →ₗ[ℤ]
      (StrictOrdEdge {p : P // f p ∈ coneAdjBaseSet (S := circSet w)} →₀ ℤ) :=
  Finsupp.linearCombination ℤ (presCoverCylinderRelatorBoundary w f hf)

theorem presCoverCylinderRelatorBoundaryChain_inclusion c :
    chain1 (strictSubposetIncl {p : P | f p ∈ coneAdjBaseSet (S := circSet w)})
      (presCoverCylinderRelatorBoundaryChain w f hf c) =
      Comb.bdry2 (strictOrderCx P) (presCoverRelatorFanChain w f hf c) := by
  induction c using Finsupp.induction_linear with
  | single p n =>
    rw [presCoverCylinderRelatorBoundaryChain, Finsupp.linearCombination_single,
      map_smul, presCoverCylinderRelatorBoundary_inclusion, presCoverRelatorFanChain,
      Finsupp.linearCombination_single, map_smul]

  | _ => simp_all
/-- Actual cover two-cycle coordinates satisfy the actual collapsed attaching-boundary equation. -/
theorem presCover_cycle_collapsed_relator_boundary_zero
    hpos c
    (hc : Comb.bdry2 (strictOrderCx P) c = 0) :
    normalizedStrictChain1 (presCoverCylinderCollapse w f hf)
      (presCoverCylinderCollapse_monotone w f hf)
      (presCoverCylinderRelatorBoundaryChain w f hf (presCoverRelatorChain w f hf hpos c)) = 0 := by
  obtain ⟨b, hb, hz⟩ := exists_presCover_cycle_collapsed_fan_boundary w f hf hpos c hc
  have he :=
    Finsupp.mapDomain_injective
      (strictSubposetIncl_onE_injective {p : P | f p ∈ coneAdjBaseSet (S := circSet w)})
      ((presCoverCylinderRelatorBoundaryChain_inclusion w f hf _).trans hb.symm)
  grind
theorem presCoverCylinderRelatorBoundary_cycle p :
    Comb.bdry1 (strictOrderCx {p : P // f p ∈ coneAdjBaseSet (S := circSet w)})
      (presCoverCylinderRelatorBoundary w f hf p) = 0 := by
  erw [bdry1_chain1, relatorCircleFundamentalChain_cycle, map_zero]

theorem presCoverCylinderRelatorBoundaryChain_cycle c :
    Comb.bdry1 (strictOrderCx {p : P // f p ∈ coneAdjBaseSet (S := circSet w)})
      (presCoverCylinderRelatorBoundaryChain w f hf c) = 0 := by
  induction c using Finsupp.induction_linear with
  | single p n =>
    rw [presCoverCylinderRelatorBoundaryChain, Finsupp.linearCombination_single,
      map_smul, presCoverCylinderRelatorBoundary_cycle, smul_zero]

  | _ => simp_all
/-- A relator vector with actual collapsed boundary zero has an actual finite cylinder filling. -/
theorem exists_presCover_relator_cylinder_filling c
    (hc : normalizedStrictChain1 (presCoverCylinderCollapse w f hf)
      (presCoverCylinderCollapse_monotone w f hf)
      (presCoverCylinderRelatorBoundaryChain w f hf c) = 0) :
    ∃ d : StrictOrdTri {p : P // f p ∈ coneAdjBaseSet (S := circSet w)} →₀ ℤ,
      Comb.bdry2 (strictOrderCx {p : P // f p ∈ coneAdjBaseSet (S := circSet w)}) d =
        presCoverCylinderRelatorBoundaryChain w f hf c := by
  obtain ⟨d, hd⟩ := strict_oneCycle_comparable_boundary id (presCoverCylinderCollapse w f hf)
    monotone_id (presCoverCylinderCollapse_monotone w f hf)
    ((coneAdjCoverBaseEnd_isPosetCover f hf).le_upTransform
      (cylCollapse (aHom w)) (le_cylIn_cylRetr (aHom w)))
    (presCoverCylinderRelatorBoundaryChain w f hf c)
    (presCoverCylinderRelatorBoundaryChain_cycle w f hf c)
  rw [hc, normalizedStrictChain1_id, zero_sub] at hd
  exact ⟨-d, by rw [map_neg, hd, neg_neg]⟩

/-- Actual cylinder triangle chains have zero genuine relator coordinates. -/
theorem presCoverRelatorChain_cylinder_zero hpos
    (c : StrictOrdTri {p : P // f p ∈ coneAdjBaseSet (S := circSet w)} →₀ ℤ) :
    presCoverRelatorChain w f hf hpos
      (chain2 (strictSubposetIncl {p : P | f p ∈ coneAdjBaseSet (S := circSet w)}) c) = 0 := by
  induction c using Finsupp.induction_linear with
  | single t n =>
    change presCoverRelatorChain w f hf hpos
      (Finsupp.mapDomain (strictSubposetIncl {p : P | f p ∈ coneAdjBaseSet (S := circSet w)}).onF
        (Finsupp.single t n)) = 0
    rw [Finsupp.mapDomain_single]
    ext p
    rw [presCoverRelatorChain_apply, Finsupp.zero_apply]
    have hn : (strictSubposetIncl {p : P | f p ∈ coneAdjBaseSet (S := circSet w)}).onF t ≠
        presCoverRelatorTriangle w f hf hpos p := by
      intro he
      have hv := congrArg (fun r => f r.1.2.2) he
      have hp := t.1.2.2.property
      erw [hv, p.2] at hp
      simp [coneAdjBaseSet, ConeAdj.inc, apexOf, ConeAdj.apex] at hp
    simp [hn]

  | _ => simp_all
/-- Actual collapsed-boundary cycles are realized by genuine finite cover two-cycles. -/
theorem exists_presCover_cycle_of_collapsed_relator_boundary
    hpos c
    (hc : normalizedStrictChain1 (presCoverCylinderCollapse w f hf)
      (presCoverCylinderCollapse_monotone w f hf)
      (presCoverCylinderRelatorBoundaryChain w f hf c) = 0) :
    ∃ z, Comb.bdry2 (strictOrderCx P) z = 0 ∧
      presCoverRelatorChain w f hf hpos z = c := by
  obtain ⟨d, hd⟩ := exists_presCover_relator_cylinder_filling w f hf c hc
  let I := strictSubposetIncl {p : P | f p ∈ coneAdjBaseSet (S := circSet w)}
  let L : StrictOrdTri {p : P // f p ∈ coneAdjBaseSet (S := circSet w)} → StrictOrdTri P :=
    fun t => ⟨(t.1.1.val, t.1.2.1.val, t.1.2.2.val), t.2⟩
  let u := Finsupp.mapDomain L d
  have hb :=
    (bdry2_chain2 I d).trans ((congrArg (chain1 I) hd).trans
      (presCoverCylinderRelatorBoundaryChain_inclusion w f hf c))
  have hu :=
    presCoverRelatorChain_cylinder_zero w f hf hpos d
  refine ⟨presCoverRelatorFanChain w f hf c - u, ?_, ?_⟩
  · erw [map_sub, hb, sub_self]
  · erw [map_sub, presCoverRelatorChain_fanChain, hu, sub_zero]

end

section
open Comb
variable {α J P : Type u} [PartialOrder P] (w : J → List (α × Bool))
  (f : P → PresPos w) (hf : IsPosetCover f) (hpos : ∀ j, 0 < (w j).length)
def presCoverCollapsedRelatorBoundary :
    (PresCoverRelator w f →₀ ℤ) →ₗ[ℤ]
      (StrictOrdEdge {p : P // f p ∈ coneAdjBaseSet (S := circSet w)} →₀ ℤ) :=
  (normalizedStrictChain1 (presCoverCylinderCollapse w f hf)
    (presCoverCylinderCollapse_monotone w f hf)).comp
      (presCoverCylinderRelatorBoundaryChain w f hf)

/-- Actual genuine two-cycle coordinates take values in the proved collapsed-boundary kernel. -/
def presCoverCycleRelatorKernelMap :
    LinearMap.ker (Comb.bdry2 (strictOrderCx P)) →ₗ[ℤ]
      LinearMap.ker (presCoverCollapsedRelatorBoundary w f hf) :=
  (presCoverCycleRelatorLinear w f hf hpos).codRestrict
    (LinearMap.ker (presCoverCollapsedRelatorBoundary w f hf))
    (fun c => LinearMap.mem_ker.mpr
      (presCover_cycle_collapsed_relator_boundary_zero w f hf hpos c.val
        (LinearMap.mem_ker.mp c.property)))

theorem presCoverCycleRelatorKernelMap_injective :
    Function.Injective (presCoverCycleRelatorKernelMap w f hf hpos) := by
  intro c d he
  apply presCoverCycleRelatorLinear_injective w f hf hpos
  exact congrArg Subtype.val he

theorem presCoverCycleRelatorKernelMap_surjective :
    Function.Surjective (presCoverCycleRelatorKernelMap w f hf hpos) := by
  intro c
  obtain ⟨z, hz, he⟩ := exists_presCover_cycle_of_collapsed_relator_boundary w f hf hpos c.val
    (LinearMap.mem_ker.mp c.property)
  aesop

/-- Genuine presentation-cover two-cycles are linearly equivalent to the kernel of
its actual collapsed attaching-boundary map, with no assumed comparison premise. -/
def presCoverCycleRelatorKernelEquiv :
    LinearMap.ker (Comb.bdry2 (strictOrderCx P)) ≃ₗ[ℤ]
      LinearMap.ker (presCoverCollapsedRelatorBoundary w f hf) :=
  LinearEquiv.ofBijective (presCoverCycleRelatorKernelMap w f hf hpos)
    ⟨presCoverCycleRelatorKernelMap_injective w f hf hpos,
      presCoverCycleRelatorKernelMap_surjective w f hf hpos⟩
end

section
open Comb
variable {α J P : Type u} [PartialOrder P] (w : J → List (α × Bool))
  (f : P → PresPos w) (hf : IsPosetCover f)
def presCoverRelatorGeneratorBoundary :=
  (cylinderCoverCollapsedGeneratorCoordinates w (coneAdjCoverBaseEnd f)
    (coneAdjCoverBaseEnd_isPosetCover f hf)).comp
      (presCoverCylinderRelatorBoundaryChain w f hf)

/-- Vanishing of the genuine collapsed relator boundary is equivalent to its actual generator equation. -/
theorem presCoverCollapsedRelatorBoundary_eq_zero_iff_generator
    c :
    presCoverCollapsedRelatorBoundary w f hf c = 0 ↔
      presCoverRelatorGeneratorBoundary w f hf c = 0 :=
  cylinderCoverCollapsedChain_eq_zero_iff_coordinates w (coneAdjCoverBaseEnd f)
    (coneAdjCoverBaseEnd_isPosetCover f hf) (presCoverCylinderRelatorBoundaryChain w f hf c)
      (presCoverCylinderRelatorBoundaryChain_cycle w f hf c)


/-- Genuine presentation-cover two-cycles are equivalent to the actual generator-boundary kernel. -/
def presCoverCycleRelatorGeneratorKernelEquiv (hpos : ∀ j, 0 < (w j).length) :
    LinearMap.ker (Comb.bdry2 (strictOrderCx P)) ≃ₗ[ℤ]
      LinearMap.ker (presCoverRelatorGeneratorBoundary w f hf) :=
  (presCoverCycleRelatorKernelEquiv w f hf hpos).trans
    (LinearEquiv.ofEq _ _ ((by
                             ext c
                             exact presCoverCollapsedRelatorBoundary_eq_zero_iff_generator w f hf c)))
end

section
open Comb
variable {α J P : Type u} [PartialOrder P] (w : J → List (α × Bool))
  (f : P → PresPos w) (hf : IsPosetCover f) (hpos : ∀ j, 0 < (w j).length)
theorem presCoverConeCircleChain_cycle_of_cylinder_boundary
    c
    (b : StrictOrdEdge {p : P // f p ∈ coneAdjBaseSet (S := circSet w)} →₀ ℤ)
    (hb : Comb.bdry2 (strictOrderCx P) c =
      chain1 (strictSubposetIncl {p : P | f p ∈ coneAdjBaseSet (S := circSet w)}) b)
    (p : PresCoverRelator w f) :
    Comb.bdry1 (strictOrderCx (RelatorCircle w p.1.2))
      (presCoverConeCircleChain w f hf p.1.1 p.1.2 p.2 c) = 0 := by
  have hr : strictRayChain p.1.1
      (chain1 (strictSubposetIncl {q : P | f q ∈ coneAdjBaseSet (S := circSet w)}) b) = 0 := by
    clear hb
    induction b using Finsupp.induction_linear with
    | single e n =>
      have hn : e.1.2.val ≠ p.1.1 := by
        intro he
        have hm := e.1.2.property
        rw [he, p.2] at hm
        rcases hm with ⟨a, ha⟩
        cases ha
      simp [chain1, strictSubposetIncl, strictOrderCxMap, strictRayChain, strictRayEdge, hn]
    | _ => simp_all
  erw [bdry1_chain1, ← strictTopLink_boundary p.1.1
    (presCover_apex_maximal w f hf p.1.1 p.1.2 p.2), hb, hr, map_zero]

/-- A chain with boundary in the cylinder has exactly one coefficient at each
actual relator apex, just as an absolute two-cycle does. -/
theorem presCover_relative_fan_circle
    c
    (b : StrictOrdEdge {p : P // f p ∈ coneAdjBaseSet (S := circSet w)} →₀ ℤ)
    (hb : Comb.bdry2 (strictOrderCx P) c =
      chain1 (strictSubposetIncl {p : P | f p ∈ coneAdjBaseSet (S := circSet w)}) b)
    (p : PresCoverRelator w f) :
    presCoverConeCircleChain w f hf p.1.1 p.1.2 p.2 c =
      presCoverConeCircleChain w f hf p.1.1 p.1.2 p.2
        (presCoverRelatorFanChain w f hf (presCoverRelatorChain w f hf hpos c)) := by grind [presCoverRelatorFanChain_circle, presCoverRelatorChain_circle, relatorCircle_cycle_eq_smul_fundamental, presCoverConeCircleChain_cycle_of_cylinder_boundary]

/-- Subtracting the actual coordinate fans leaves an actual finite cylinder chain. -/
theorem exists_presCover_relative_cone_cylinder_decomposition
    (c : StrictOrdTri P →₀ ℤ)
    (b : StrictOrdEdge {p : P // f p ∈ coneAdjBaseSet (S := circSet w)} →₀ ℤ)
    (hb : Comb.bdry2 (strictOrderCx P) c =
      chain1 (strictSubposetIncl {p : P | f p ∈ coneAdjBaseSet (S := circSet w)}) b) :
    ∃ d : StrictOrdTri {p : P // f p ∈ coneAdjBaseSet (S := circSet w)} →₀ ℤ,
      chain2 (strictSubposetIncl {p : P | f p ∈ coneAdjBaseSet (S := circSet w)}) d =
        c - presCoverRelatorFanChain w f hf (presCoverRelatorChain w f hf hpos c) := by
  let S := {p | f p ∈ coneAdjBaseSet (S := circSet w)}
  let r := c - presCoverRelatorFanChain w f hf (presCoverRelatorChain w f hf hpos c)
  have hs : ∀ t ∈ r.support, t.1.1 ∈ S ∧ t.1.2.1 ∈ S ∧ t.1.2.2 ∈ S := by
    intro t ht
    have hlast : t.1.2.2 ∈ S := by
      by_contra hn
      cases hft : f t.1.2.2 with
      | inl x => tauto
      | inr j =>
        let p : PresCoverRelator w f := ⟨(t.1.2.2, j), hft⟩
        let e : StrictOrdEdge (StrictBelow t.1.2.2) :=
          ⟨(⟨t.1.1, t.2.1.trans t.2.2⟩, ⟨t.1.2.1, t.2.2⟩), t.2.1⟩
        have he := congrArg
          (fun z => z ((presCoverConeCircleHom w f hf p.1.1 p.1.2 p.2).onE e))
          (presCover_relative_fan_circle w f hf hpos c b hb p)
        rw [presCoverConeCircleChain_apply, presCoverConeCircleChain_apply] at he
        exact (Finsupp.mem_support_iff.mp ht) (sub_eq_zero.mpr he)
    exact ⟨coneAdjBaseSet_down_closed hlast (hf.mono (t.2.1.le.trans t.2.2.le)),
      coneAdjBaseSet_down_closed hlast (hf.mono t.2.2.le), hlast⟩
  refine ⟨Finsupp.comapDomain (strictSubposetIncl S).onF r
    (strictSubposetIncl_onF_injective S).injOn, ?_⟩
  exact Finsupp.mapDomain_comapDomain _ (strictSubposetIncl_onF_injective S) r
    (fun t ht => (strictSubposetIncl_onF_range S t).mpr (hs t ht))

/-- Relative fillings recover exactly the collapsed attaching boundary of their
actual relator coefficients. -/
theorem presCover_relative_collapsed_boundary
    (c : StrictOrdTri P →₀ ℤ)
    (b : StrictOrdEdge {p : P // f p ∈ coneAdjBaseSet (S := circSet w)} →₀ ℤ)
    (hb : Comb.bdry2 (strictOrderCx P) c =
      chain1 (strictSubposetIncl {p : P | f p ∈ coneAdjBaseSet (S := circSet w)}) b) :
    normalizedStrictChain1 (presCoverCylinderCollapse w f hf)
      (presCoverCylinderCollapse_monotone w f hf) b =
    normalizedStrictChain1 (presCoverCylinderCollapse w f hf)
      (presCoverCylinderCollapse_monotone w f hf)
      (presCoverCylinderRelatorBoundaryChain w f hf (presCoverRelatorChain w f hf hpos c)) := by
  obtain ⟨d, hd⟩ := exists_presCover_relative_cone_cylinder_decomposition w f hf hpos c b hb
  have he : Comb.bdry2 (strictOrderCx _) d =
      b - presCoverCylinderRelatorBoundaryChain w f hf (presCoverRelatorChain w f hf hpos c) := by
    apply Finsupp.mapDomain_injective (strictSubposetIncl_onE_injective
      {p : P | f p ∈ coneAdjBaseSet (S := circSet w)})
    change chain1 (strictSubposetIncl {p : P | f p ∈ coneAdjBaseSet (S := circSet w)})
      (Comb.bdry2 (strictOrderCx {p : P // f p ∈ coneAdjBaseSet (S := circSet w)}) d) =
      chain1 (strictSubposetIncl {p : P | f p ∈ coneAdjBaseSet (S := circSet w)}) _
    calc
      _ = Comb.bdry2 (strictOrderCx P)
          (chain2 (strictSubposetIncl {p : P | f p ∈ coneAdjBaseSet (S := circSet w)}) d) :=
        (bdry2_chain2 (strictSubposetIncl {p : P | f p ∈ coneAdjBaseSet (S := circSet w)}) d).symm
      _ = _ := by
        rw [hd, map_sub, hb, map_sub, presCoverCylinderRelatorBoundaryChain_inclusion]
  have hz := cylinderCover_collapse_boundary_zero w (coneAdjCoverBaseEnd_isPosetCover f hf) d
  rw [he, map_sub] at hz
  exact sub_eq_zero.mp hz
end

section
open Comb
variable {α J P : Type u} [PartialOrder P] (w : J → List (α × Bool))
  (f : P → PresPos w) (hf : IsPosetCover f)
theorem presCoverCircleCylinderInclusion_projection p
    x :
    coneAdjCoverBaseEnd f (presCoverCircleCylinderInclusion w f hf p x) =
      cylOuter (aHom w) x.val := by
  apply Sum.inl.inj
  exact (coneAdjCoverBaseEnd_spec f _).trans
    (presCoverConeCircleOrderIso_symm_projection w f hf p.val.1 p.val.2 p.property x)

/-- Actual collapsed lifted-letter midpoints for a genuine lifted relator. -/
def presCoverRelatorLetterMidpoint (p : PresCoverRelator w f)
    (k : Fin (w p.val.2).length) :=
  cylinderCoverCollapsedLetterMidpoint w p.val.2 (coneAdjCoverBaseEnd f)
    (coneAdjCoverBaseEnd_isPosetCover f hf) (presCoverCircleCylinderInclusion w f hf p)
      (presCoverCircleCylinderInclusion_projection w f hf p) k

/-- The actual relator generator-boundary column is its signed actual lifted-letter sum. -/
theorem presCoverRelatorGeneratorBoundary_single p :
    presCoverRelatorGeneratorBoundary w f hf (Finsupp.single p 1) =
      ∑ k : Fin (w p.val.2).length,
        (if ((w p.val.2)[k.val]).2 then (1 : ℤ) else -1) •
          Finsupp.single (roseCoverMidpointEdge
            (cylinderCoverRoseEnd w (coneAdjCoverBaseEnd f))
            (cylinderCoverRoseEnd_isPosetCover w (coneAdjCoverBaseEnd f)
              (coneAdjCoverBaseEnd_isPosetCover f hf))
            (presCoverRelatorLetterMidpoint w f hf p k)) 1 := by
  change cylinderCoverCollapsedGeneratorCoordinates w (coneAdjCoverBaseEnd f)
    (coneAdjCoverBaseEnd_isPosetCover f hf)
      (presCoverCylinderRelatorBoundaryChain w f hf (Finsupp.single p 1)) = _
  rw [presCoverCylinderRelatorBoundaryChain, Finsupp.linearCombination_single, one_smul]
  exact cylinderCoverCollapsedCircle_coordinates w p.val.2 (coneAdjCoverBaseEnd f)
    (coneAdjCoverBaseEnd_isPosetCover f hf) (presCoverCircleCylinderInclusion w f hf p)
    (presCoverCircleCylinderInclusion_strictMono w f hf p)
    (presCoverCircleCylinderInclusion_projection w f hf p)
end

section
open Comb
variable {α J : Type u} (w : J → List (α × Bool))
theorem presCone_lower_mem_cylinder j x (hx : x < apexOf w j) :
    x ∈ coneAdjBaseSet (S := circSet w) := by
  obtain ⟨k, t, _, he⟩ := (presPos_lt_apex_iff w j x).mp hx
  exact ⟨cylOuter (aHom w) (TCirc.pt w j k t), he.symm⟩

/-- An included strict germ with cylinder endpoints lies in the actual cylinder. -/
theorem presStrictGerm_in_cylinder e
    (hs : germSrc (strictOrderCx (PresPos w)).src (strictOrderCx (PresPos w)).tgt e ∈ coneAdjBaseSet (S := circSet w))
    (ht : germTgt (strictOrderCx (PresPos w)).src (strictOrderCx (PresPos w)).tgt e ∈ coneAdjBaseSet (S := circSet w)) :
    PathIn (fun p => p ∈ coneAdjBaseSet (S := circSet w))
      (mapPath (strictOrderIncl (PresPos w)) [e]) := by
  rcases e with ⟨e, b⟩
  cases b <;> exact pathIn_cons (by constructor <;> assumption) (pathIn_nil _)

/-- Every actual strict presentation path with cylinder endpoints reduces to an actual cylinder path. -/
theorem exists_presStrictPath_cylinder_reduction (hpos : ∀ j, 0 < (w j).length)
    p
    a b (ha : a ∈ coneAdjBaseSet (S := circSet w)) (hb : b ∈ coneAdjBaseSet (S := circSet w))
    (hp : IsPath (strictOrderCx (PresPos w)).src (strictOrderCx (PresPos w)).tgt p a b) :
    ∃ q,
      IsPath (orderCx (PresPos w)).src (orderCx (PresPos w)).tgt q a b ∧
      PathIn (fun x => x ∈ coneAdjBaseSet (S := circSet w)) q ∧
      Htpy (orderCx (PresPos w)) a b (mapPath (strictOrderIncl (PresPos w)) p) q := by
  induction p using (measure List.length).wf.induction generalizing a b with
  | h p ih =>
    cases p with
    | nil =>
      subst b
      exact ⟨[], rfl, pathIn_nil _, Htpy.refl _⟩
    | cons e p =>
      obtain ⟨hea, hp⟩ := hp
      have hsingle : IsPath (strictOrderCx (PresPos w)).src (strictOrderCx (PresPos w)).tgt
          [e] a (germTgt (strictOrderCx (PresPos w)).src (strictOrderCx (PresPos w)).tgt e) := ⟨hea, rfl⟩
      cases ht : germTgt (strictOrderCx (PresPos w)).src (strictOrderCx (PresPos w)).tgt e with
      | inl t =>
        have hm : germTgt (strictOrderCx (PresPos w)).src (strictOrderCx (PresPos w)).tgt e ∈ coneAdjBaseSet (S := circSet w) :=
          ⟨t, ht.symm⟩
        obtain ⟨q, hq, hqc, hh⟩ := ih p (by change p.length < _; simp) _ b hm hb hp
        have hec := presStrictGerm_in_cylinder w e (hea ▸ ha) hm
        refine ⟨mapPath (strictOrderIncl (PresPos w)) [e] ++ q,
          (isPath_mapPath _ hsingle).append hq, pathIn_append hec hqc, ?_⟩
        simpa [mapPath, List.map_cons, List.map_nil, List.singleton_append, strictOrderIncl, id_eq] using
          Htpy.append_congr (isPath_mapPath (strictOrderIncl (PresPos w)) hsingle)
            (isPath_mapPath (strictOrderIncl (PresPos w)) hp) (Htpy.refl _) hh
      | inr j =>
        cases p with
        | nil =>
          have hbe := hp.symm.trans ht
          obtain ⟨t, htb⟩ := hb
          have hn := htb.trans hbe
          cases hn
        | cons d p =>
          obtain ⟨hds, hp⟩ := hp
          have hed := presCone_strictGerm_to_apex w j e ht
          have hdd := presCone_strictGerm_from_apex w j d (hds.symm.trans ht)
          rcases e with ⟨e, es⟩
          rcases d with ⟨d, ds⟩
          obtain ⟨rfl, he⟩ := hed
          obtain ⟨rfl, hd⟩ := hdd
          have hdc : d.val.1 ∈ coneAdjBaseSet (S := circSet w) := presCone_lower_mem_cylinder w j d.val.1 (hd ▸ d.property)
          obtain ⟨q, hq, hqc, hh⟩ := ih p (by change p.length < _; simp) d.val.1 b hdc hb hp
          obtain ⟨r, hr, hrc, hhr⟩ := exists_presCone_strictEdge_excursion_replacement w j (hpos j) e d he hd
          subst a
          refine ⟨r ++ q, hr.append hq, pathIn_append hrc hqc, ?_⟩
          simpa [mapPath, List.map_cons, List.map_nil, List.cons_append, List.nil_append, strictOrderIncl, strictOrderCx, germSrc, if_true, id_eq] using
            Htpy.append_congr
              (isPath_mapPath (strictOrderIncl (PresPos w))
                (show IsPath (strictOrderCx (PresPos w)).src (strictOrderCx (PresPos w)).tgt
                  [(e, true), (d, false)] e.val.1 d.val.1 from ⟨rfl, he.trans hd.symm, rfl⟩))
              (isPath_mapPath (strictOrderIncl (PresPos w)) hp) hhr hh

/-- Every actual weak presentation path with cylinder endpoints reduces to an actual cylinder path. -/
theorem exists_presPath_cylinder_reduction (hpos : ∀ j, 0 < (w j).length)
    p
    a b (ha : a ∈ coneAdjBaseSet (S := circSet w))
    (hb : b ∈ coneAdjBaseSet (S := circSet w))
    (hp : IsPath (orderCx (PresPos w)).src (orderCx (PresPos w)).tgt p a b) :
    ∃ q,
      IsPath (orderCx (PresPos w)).src (orderCx (PresPos w)).tgt q a b ∧
      PathIn (fun x => x ∈ coneAdjBaseSet (S := circSet w)) q ∧
      Htpy (orderCx (PresPos w)) a b p q := by
  obtain ⟨q, hq, hc, hh⟩ := exists_presStrictPath_cylinder_reduction w hpos
    (normalizeOrdPath p) a b ha hb (normalizeOrdPath_isPath hp)
  exact ⟨q, hq, hc, (normalizeOrdPath_htpy hp).symm.trans hh⟩
end

section
open Comb
variable {α J : Type u} (w : J → List (α × Bool)) (hpos : ∀ j, 0 < (w j).length)
include hpos in
/-- The actual cylinder inclusion is surjective on the actual presentation fundamental group. -/
theorem presCylinder_pi1_surjective
    (a : {p : PresPos w // p ∈ coneAdjBaseSet (S := circSet w)}) :
    Function.Surjective (pi1Map (subposetHom (coneAdjBaseSet (S := circSet w))) a) := by
  intro z
  induction z using Quotient.inductionOn with
  | h p =>
    obtain ⟨q, hq, hqc, hh⟩ := exists_presPath_cylinder_reduction w hpos p.val a.val a.val
      a.property a.property p.property
    let r := liftPathIn q hqc
    have hr :=
      isPath_liftPathIn q hqc a.property a.property hq
    refine ⟨Pi1.mk ⟨r, hr⟩, Quotient.sound ?_⟩
    change Htpy (orderCx (PresPos w)) a.val a.val
      (mapPath (subposetHom (coneAdjBaseSet (S := circSet w))) (liftPathIn q hqc)) p.val
    rw [mapPath_liftPathIn]
    exact hh.symm
include hpos in
/-- The concrete cylinder inclusion surjects onto the presentation fundamental group. -/
theorem presCylinderInclusion_pi1_surjective a :
    Function.Surjective (pi1Map
      (orderCxMap (ConeAdj.inc (S := circSet w)) (fun _ _ h => h)) a) := by
  let e : coneAdjBaseSet (S := circSet w) ≃o CylP (aHom w) := coneAdjBaseOrderIso
  let b := e.symm a
  intro z
  obtain ⟨q, hq⟩ := presCylinder_pi1_surjective w hpos b z
  obtain ⟨p, hp⟩ := orderIso_pi1_surjective e.symm a q
  refine ⟨p, ?_⟩
  rw [← hp] at hq
  have hmap : pi1Map (orderCxMap (ConeAdj.inc (S := circSet w)) (fun _ _ h => h)) a p =
      pi1Map (subposetHom (coneAdjBaseSet (S := circSet w))) b
        (pi1Map (orderCxMap e.symm e.symm.monotone) a p) := by
    induction p using Quotient.inductionOn with
    | h r =>
      apply Quotient.sound
      have heq : mapPath (orderCxMap (ConeAdj.inc (S := circSet w)) (fun _ _ h => h)) r.val =
          mapPath (subposetHom (coneAdjBaseSet (S := circSet w)))
            (mapPath (orderCxMap e.symm e.symm.monotone) r.val) := by
        simp only [mapPath, List.map_map, Function.comp_def, orderCxMap]
        rfl
      simp_all
  grind

include hpos in
/-- Every actual presentation loop class comes from the actual rose. -/
theorem presRoseInclusion_pi1_surjective x :
    Function.Surjective (pi1Map (orderCxMap (iRose w)
      (iRose_monotone w)) x) := by
  intro z
  obtain ⟨q, hq⟩ := presCylinderInclusion_pi1_surjective w hpos (cylIn (aHom w) x) z
  obtain ⟨p, hp⟩ := cylinder_pi1_surjective (aHom w) x q
  refine ⟨p, ?_⟩
  rw [← hp] at hq
  have he : pi1Map (orderCxMap (iRose w)
      (iRose_monotone w)) x p =
      pi1Map (orderCxMap (ConeAdj.inc (S := circSet w)) (fun _ _ h => h))
        (cylIn (aHom w) x)
        (pi1Map (orderCxMap (cylIn (aHom w)) (cylIn_monotone (aHom w))) x p) := by
    induction p using Quotient.inductionOn with
    | h r =>
      apply Quotient.sound
      change Htpy (orderCx (PresPos w)) (iRose w x) (iRose w x)
        (mapPath (orderCxMap (iRose w) _) r.val)
        (mapPath (orderCxMap (ConeAdj.inc (S := circSet w)) _)
          (mapPath (orderCxMap (cylIn (aHom w)) _) r.val))
      simpa [mapPath, List.map_map, Function.comp_def, orderCxMap, iRose] using
        (Htpy.refl (X := orderCx (PresPos w)) (a := iRose w x) (b := iRose w x)
          (mapPath (orderCxMap (iRose w)
            (iRose_monotone w)) r.val))
  exact he.trans hq

end

section
open Comb
variable {α J : Type u} (w : J → List (α × Bool))
theorem roseLoopHom_inclusion :
    (pi1Map (orderCxMap (iRose w) (iRose_monotone w)) Rose.base).comp
      (loopHom (roseGeneratorLoop (α := α))) = alphaFree w := by aesop

/-- The actual free-group marking surjects onto the presentation fundamental group. -/
theorem alphaFree_surjective (hpos : ∀ j, 0 < (w j).length) :
    Function.Surjective (alphaFree w) := by
  intro z
  obtain ⟨q, hq⟩ := presRoseInclusion_pi1_surjective w hpos Rose.base z
  obtain ⟨p, hp⟩ := roseLoopHom_surjective q
  refine ⟨p, ?_⟩
  have h := DFunLike.congr_fun (roseLoopHom_inclusion w) p
  aesop

variable (ρ : J → FreeGroup α) (hw : ∀ j, FreeGroup.mk (w j) = ρ j)

/-- The marked presentation comparison is surjective for actual nonempty relator words. -/
theorem alphaHomW_surjective (hpos : ∀ j, 0 < (w j).length) :
    Function.Surjective (alphaHomW ρ w hw) := by
  intro z
  obtain ⟨p, hp⟩ := alphaFree_surjective w hpos z
  exact ⟨QuotientGroup.mk p, hp⟩

/-- Reading and marking are actual inverse maps on the presentation fundamental group. -/
theorem alphaHomW_readingPresW (hpos : ∀ j, 0 < (w j).length)
    z :
    alphaHomW ρ w hw (readingPresW ρ w hw z) = z := by
  obtain ⟨p, rfl⟩ := alphaHomW_surjective w ρ hw hpos z
  rw [readingPresW_alphaHomW]

/-- The actual presentation reading is injective, without a group-comparison premise. -/
theorem readingPresW_injective (hpos : ∀ j, 0 < (w j).length) :
    Function.Injective (readingPresW ρ w hw) :=
  Function.LeftInverse.injective (alphaHomW_readingPresW w ρ hw hpos)
end

section
open Comb
variable {α J : Type u} (ρ : J → FreeGroup α) (w : J → List (α × Bool))
  (hw : ∀ j, FreeGroup.mk (w j) = ρ j)
theorem presGroup_wordVal l :
    wordVal (fun i => (QuotientGroup.mk (FreeGroup.of i) : PresGroup ρ)) l =
      QuotientGroup.mk (FreeGroup.mk l) := by
  have h : (FreeGroup.lift fun i =>
      (QuotientGroup.mk (FreeGroup.of i) : PresGroup ρ)) = QuotientGroup.mk' (relSub ρ) := by
    apply FreeGroup.ext_hom
    intro i
    simp
  exact DFunLike.congr_fun h (FreeGroup.mk l)

include hw in
/-- The relator words evaluate to one in their actual presentation group. -/
theorem presGroup_wordVal_eq_one j :
    wordVal (fun i => (QuotientGroup.mk (FreeGroup.of i) : PresGroup ρ)) (w j) = 1 := by
  have hlift : (FreeGroup.lift fun i =>
      (QuotientGroup.mk (FreeGroup.of i) : PresGroup ρ)) = QuotientGroup.mk' (relSub ρ) := by
    apply FreeGroup.ext_hom
    intro i
    simp
  change FreeGroup.lift _ (FreeGroup.mk (w j)) = 1
  rw [hlift, hw j]
  exact (QuotientGroup.eq_one_iff _).2
    (Subgroup.subset_normalClosure (Set.mem_range.2 ⟨j, rfl⟩))

/-- The genuine presentation cocycle with values in its actual presentation group. -/
def presGroupCocycle : OrdCocycle (PresPos w) (PresGroup ρ) :=
  presCoc w (fun i => QuotientGroup.mk (FreeGroup.of i)) (presGroup_wordVal_eq_one ρ w hw)

@[simp] theorem presGroupCocycle_monodromy :
    (presGroupCocycle ρ w hw).monodromy (ptBase w) = readingPresW ρ w hw := rfl

/-- The actual universal-cover reading separates vertices in every endpoint fibre. -/
theorem presUniversal_reading_injective (hpos : ∀ j, 0 < (w j).length)
    p q (he : endV p = endV q)
    (hr : (presGroupCocycle ρ w hw).readVertex (ptBase w) p =
      (presGroupCocycle ρ w hw).readVertex (ptBase w) q) : p = q :=
  (presGroupCocycle ρ w hw).readVertex_fibre_injective (ptBase w)
    (readingPresW_injective w ρ hw hpos) p q he hr

/-- Reading gives genuine group coordinates on every actual endpoint fibre of the universal cover. -/
def presUniversalFibreGroupEquiv (hpos : ∀ j, 0 < (w j).length)
    v :
    {p : UV (orderCx (PresPos w)) (ptBase w) // endV p = v} ≃ PresGroup ρ :=
  Equiv.ofBijective (fun p => (presGroupCocycle ρ w hw).readVertex (ptBase w) p.val) ⟨by
    intro p q h
    apply Subtype.ext
    exact presUniversal_reading_injective ρ w hw hpos p.val q.val
      (p.property.trans q.property.symm) h, by
    intro z
    obtain ⟨p, hp⟩ := endV_surjective
      (presPos_isConnected w (fun j => List.length_pos_iff.mp (hpos j))) v
    obtain ⟨q, hq, hz⟩ := (presGroupCocycle ρ w hw).readVertex_fibre_surjective
      (ptBase w) (readingPresW_surjective ρ w hw) p z
    exact ⟨⟨q, hq.trans hp⟩, hz⟩⟩
end

section
open Comb
variable {α J : Type u} (ρ : J → FreeGroup α) (w : J → List (α × Bool))
  (hw : ∀ j, FreeGroup.mk (w j) = ρ j) (hpos : ∀ j, 0 < (w j).length)
def presUniversalRoseMidpointFibreEquiv i :
    {p : cylinderCoverRoseSet w
      (coneAdjCoverBaseEnd (uOrderEnd (P := PresPos w) (a := ptBase w))) //
      cylinderCoverRoseEnd w (coneAdjCoverBaseEnd uOrderEnd) p = Rose.mid i} ≃ PresGroup ρ :=
  (presCoverRoseFibreEquiv w uOrderEnd (Rose.mid i)).trans
    (presUniversalFibreGroupEquiv ρ w hw hpos (iRose w (Rose.mid i)))

/-- Actual universal lifted midpoints are indexed by their reading and generator label. -/
def presUniversalMidpointGroupEquiv :
    roseCoverMidpoints (cylinderCoverRoseEnd w
      (coneAdjCoverBaseEnd (uOrderEnd (P := PresPos w) (a := ptBase w)))) ≃ PresGroup ρ × α where
  toFun p := (presUniversalRoseMidpointFibreEquiv ρ w hw hpos p.val.2
    ⟨p.val.1, p.property⟩, p.val.2)
  invFun q :=
    let p := (presUniversalRoseMidpointFibreEquiv ρ w hw hpos q.2).symm q.1
    ⟨(p.val, q.2), p.property⟩
  left_inv p := by simp
  right_inv q := by simp

/-- Selected actual universal rose edges have the same genuine group-generator coordinates. -/
def presUniversalGeneratorGroupEquiv :
    roseCoverGeneratorEdges (cylinderCoverRoseEnd w
      (coneAdjCoverBaseEnd (uOrderEnd (P := PresPos w) (a := ptBase w))))
      (cylinderCoverRoseEnd_isPosetCover w _
        (coneAdjCoverBaseEnd_isPosetCover _ (presUniversalEnd_isPosetCover w hpos))) ≃
      PresGroup ρ × α :=
  (roseCoverMidpointEdgeEquiv _
    (cylinderCoverRoseEnd_isPosetCover w _
      (coneAdjCoverBaseEnd_isPosetCover _ (presUniversalEnd_isPosetCover w hpos)))).symm.trans
    (presUniversalMidpointGroupEquiv ρ w hw hpos)

/-- Finite selected-edge coefficients in actual group-generator coordinates. -/
def presUniversalGeneratorGroupChainEquiv :
    (roseCoverGeneratorEdges (cylinderCoverRoseEnd w
      (coneAdjCoverBaseEnd (uOrderEnd (P := PresPos w) (a := ptBase w))))
      (cylinderCoverRoseEnd_isPosetCover w _
        (coneAdjCoverBaseEnd_isPosetCover _ (presUniversalEnd_isPosetCover w hpos))) →₀ ℤ) ≃ₗ[ℤ]
      (PresGroup ρ × α →₀ ℤ) :=
  Finsupp.domLCongr (R := ℤ) (M := ℤ) (presUniversalGeneratorGroupEquiv ρ w hw hpos)
def presUniversalRelatorGroupEquiv :
    PresCoverRelator w (uOrderEnd (P := PresPos w) (a := ptBase w)) ≃ PresGroup ρ × J where
  toFun p := ((presGroupCocycle ρ w hw).readVertex (ptBase w) p.val.1, p.val.2)
  invFun q :=
    let p := (presUniversalFibreGroupEquiv ρ w hw hpos (apexOf w q.2)).symm q.1
    ⟨(p.val, q.2), p.property⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg Subtype.val
        ((presUniversalFibreGroupEquiv ρ w hw hpos (apexOf w p.val.2)).symm_apply_apply
          ⟨p.val.1, p.property⟩)
    · rfl
  right_inv q := by
    apply Prod.ext
    · exact (presUniversalFibreGroupEquiv ρ w hw hpos (apexOf w q.2)).apply_symm_apply q.1
    · rfl

/-- Finite actual relator coefficients expressed in actual presentation-group coordinates. -/
def presUniversalRelatorGroupChainEquiv :
    (PresCoverRelator w (uOrderEnd (P := PresPos w) (a := ptBase w)) →₀ ℤ) ≃ₗ[ℤ]
      (PresGroup ρ × J →₀ ℤ) :=
  Finsupp.domLCongr (R := ℤ) (M := ℤ) (presUniversalRelatorGroupEquiv ρ w hw hpos)

end

section
open Comb
variable {α J : Type u} {G : Type v} [Group G]
  (w : J → List (α × Bool)) (hpos : ∀ j, 0 < (w j).length)
  (gen : α → G) (hrel : ∀ j, wordVal gen (w j) = 1)
theorem presUniversalRelator_midpoint_reading
    (p : PresCoverRelator w (uOrderEnd (P := PresPos w) (a := ptBase w)))
    k :
    (presCoc w gen hrel).readVertex (ptBase w)
      (presCoverCircleInclusion (P := UOrder (PresPos w) (ptBase w)) w uOrderEnd (presUniversalEnd_isPosetCover w hpos) p
        (relatorCirclePoint w p.val.2 k CPos.cmid)) =
      (presCoc w gen hrel).readVertex (ptBase w) p.val.1 *
        (prefixVal w gen p.val.2 k.val *
          (if ((w p.val.2)[k.val]).2 then 1 else (gen ((w p.val.2)[k.val]).1)⁻¹)) := by
  apply presUniversal_midpoint_reading w gen hrel (ptBase w) p.val.2 k.val _
    (List.getElem?_eq_getElem k.isLt)
  · grind [presCoverCircleInclusion_lt_apex, presUniversalEnd_isPosetCover]
  · exact presCoverConeCircleOrderIso_symm_projection (P := UOrder (PresPos w) (ptBase w)) w uOrderEnd
      (presUniversalEnd_isPosetCover w hpos) p.val.1 p.val.2 p.property _
  · exact p.property
theorem presUniversalCylinderCollapse_reading
    (p : {p : UOrder (PresPos w) (ptBase w) //
      uOrderEnd p ∈ coneAdjBaseSet (S := circSet w)}) :
    (presCoc w gen hrel).readVertex (ptBase w)
      (presCoverCylinderCollapse w uOrderEnd (presUniversalEnd_isPosetCover w hpos) p).val =
        (presCoc w gen hrel).readVertex (ptBase w) p.val := by
  let f := uOrderEnd (P := PresPos w) (a := ptBase w)
  let hf := presUniversalEnd_isPosetCover w hpos
  let q := presCoverCylinderCollapse w f hf p
  have hle :=
    (coneAdjCoverBaseEnd_isPosetCover f hf).le_upTransform
      (cylCollapse (aHom w)) (le_cylIn_cylRetr (aHom w)) p
  rw [(presCoc w gen hrel).readVertex_of_le (ptBase w) p.val q.val hle]
  change (presCoc w gen hrel).readVertex (ptBase w) p.val *
    (presCoc w gen hrel).val (f p.val) (f q.val) = _
  rw [← coneAdjCoverBaseEnd_spec f p, ← coneAdjCoverBaseEnd_spec f q]
  have hq : coneAdjCoverBaseEnd f q = cylCollapse (aHom w) (coneAdjCoverBaseEnd f p) :=
    cylinderCoverCollapse_projection w (coneAdjCoverBaseEnd_isPosetCover f hf) p
  rw [hq]
  change (presCoc w gen hrel).readVertex (ptBase w) p.val *
    roseVal gen (cylRetr (aHom w) (coneAdjCoverBaseEnd f p))
      (cylRetr (aHom w) (coneAdjCoverBaseEnd f p)) = _
  rw [roseVal_self, mul_one]

/-- The actual collapsed lifted-relator midpoint has the same signed prefix reading. -/
theorem presUniversalRelator_collapsed_midpoint_reading
    (p : PresCoverRelator w (uOrderEnd (P := PresPos w) (a := ptBase w)))
    k :
    (presCoc w gen hrel).readVertex (ptBase w)
      (presCoverCylinderCollapse (P := UOrder (PresPos w) (ptBase w)) w uOrderEnd
        (presUniversalEnd_isPosetCover w hpos)
        (presCoverCircleCylinderInclusion (P := UOrder (PresPos w) (ptBase w)) w uOrderEnd
          (presUniversalEnd_isPosetCover w hpos) p
          (relatorCirclePoint w p.val.2 k CPos.cmid))).val =
      (presCoc w gen hrel).readVertex (ptBase w) p.val.1 *
        (prefixVal w gen p.val.2 k.val *
          (if ((w p.val.2)[k.val]).2 then 1 else (gen ((w p.val.2)[k.val]).1)⁻¹)) := by
  rw [presUniversalCylinderCollapse_reading w hpos gen hrel]
  exact presUniversalRelator_midpoint_reading w hpos gen hrel p k

end

section
open Comb
variable {α J : Type u} (ρ : J → FreeGroup α) (w : J → List (α × Bool))
  (hw : ∀ j, FreeGroup.mk (w j) = ρ j) (hpos : ∀ j, 0 < (w j).length)
theorem presUniversalLetter_midpoint_coordinates
    (p : PresCoverRelator w (uOrderEnd (P := PresPos w) (a := ptBase w)))
    k :
    presUniversalMidpointGroupEquiv ρ w hw hpos
      (presCoverRelatorLetterMidpoint (P := UOrder (PresPos w) (ptBase w)) w uOrderEnd
        (presUniversalEnd_isPosetCover w hpos) p k) =
      ((presGroupCocycle ρ w hw).readVertex (ptBase w) p.val.1 *
        (prefixVal w (fun i => (QuotientGroup.mk (FreeGroup.of i) : PresGroup ρ))
          p.val.2 k.val *
          (if ((w p.val.2)[k.val]).2 then 1 else
            (QuotientGroup.mk (FreeGroup.of ((w p.val.2)[k.val]).1) : PresGroup ρ)⁻¹)),
        ((w p.val.2)[k.val]).1) := by
  apply Prod.ext
  · exact presUniversalRelator_collapsed_midpoint_reading w hpos
      (fun i => (QuotientGroup.mk (FreeGroup.of i) : PresGroup ρ))
      (presGroup_wordVal_eq_one ρ w hw) p k
  · rfl

/-- The selected incidence of an actual midpoint has that midpoint's group coordinates. -/
theorem presUniversalGeneratorGroupEquiv_midpoint
    (m : roseCoverMidpoints (cylinderCoverRoseEnd w
      (coneAdjCoverBaseEnd (uOrderEnd (P := PresPos w) (a := ptBase w))))) :
    presUniversalGeneratorGroupEquiv ρ w hw hpos
      (roseCoverMidpointEdge _ (cylinderCoverRoseEnd_isPosetCover w _
        (coneAdjCoverBaseEnd_isPosetCover _ (presUniversalEnd_isPosetCover w hpos))) m) =
      presUniversalMidpointGroupEquiv ρ w hw hpos m := by
  change presUniversalMidpointGroupEquiv ρ w hw hpos
    ((roseCoverMidpointEdgeEquiv _ (cylinderCoverRoseEnd_isPosetCover w _
      (coneAdjCoverBaseEnd_isPosetCover _ (presUniversalEnd_isPosetCover w hpos)))).symm
      ((roseCoverMidpointEdgeEquiv _ (cylinderCoverRoseEnd_isPosetCover w _
        (coneAdjCoverBaseEnd_isPosetCover _ (presUniversalEnd_isPosetCover w hpos)))) m)) = _
  grind
def presUniversalGroupBoundary :
    (PresGroup ρ × J →₀ ℤ) →ₗ[ℤ] (PresGroup ρ × α →₀ ℤ) :=
  (presUniversalGeneratorGroupChainEquiv ρ w hw hpos).toLinearMap.comp
    ((presCoverRelatorGeneratorBoundary (P := UOrder (PresPos w) (ptBase w)) w uOrderEnd
      (presUniversalEnd_isPosetCover w hpos)).comp
        (presUniversalRelatorGroupChainEquiv ρ w hw hpos).symm.toLinearMap)

/-- An actual relator boundary column is the sum of its signed prefix group-generator incidences. -/
theorem presUniversalGroupBoundary_actual_column
    (p : PresCoverRelator w (uOrderEnd (P := PresPos w) (a := ptBase w))) :
    presUniversalGroupBoundary ρ w hw hpos
      (Finsupp.single (presUniversalRelatorGroupEquiv ρ w hw hpos p) 1) =
      ∑ k : Fin (w p.val.2).length,
        (if ((w p.val.2)[k.val]).2 then (1 : ℤ) else -1) •
          Finsupp.single
            ((presGroupCocycle ρ w hw).readVertex (ptBase w) p.val.1 *
              (prefixVal w (fun i => (QuotientGroup.mk (FreeGroup.of i) : PresGroup ρ))
                p.val.2 k.val *
                (if ((w p.val.2)[k.val]).2 then 1 else
                  (QuotientGroup.mk (FreeGroup.of ((w p.val.2)[k.val]).1) : PresGroup ρ)⁻¹)),
              ((w p.val.2)[k.val]).1) 1 := by
  simp only [presUniversalGroupBoundary, LinearMap.comp_apply,
    LinearEquiv.coe_coe, presUniversalRelatorGroupChainEquiv,
    Finsupp.domLCongr_symm, Finsupp.domLCongr_single, Equiv.symm_apply_apply]
  rw [presCoverRelatorGeneratorBoundary_single, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_smul]
  congr 1
  rw [presUniversalGeneratorGroupChainEquiv, Finsupp.domLCongr_single,
    presUniversalGeneratorGroupEquiv_midpoint, presUniversalLetter_midpoint_coordinates]

def presUniversalGroupRingBoundary :
    (J →₀ MonoidAlgebra ℤ (PresGroup ρ)) →ₗ[ℤ]
      (α →₀ MonoidAlgebra ℤ (PresGroup ρ)) :=
  groupCellChainEquiv.toLinearMap.comp
    ((presUniversalGroupBoundary ρ w hw hpos).comp groupCellChainEquiv.symm.toLinearMap)

/-- Actual geometric columns in generator-indexed group-ring coefficients. -/
theorem presUniversalGroupRingBoundary_actual_column
    (p : PresCoverRelator w (uOrderEnd (P := PresPos w) (a := ptBase w))) :
    presUniversalGroupRingBoundary ρ w hw hpos
      (Finsupp.single p.val.2 (MonoidAlgebra.single
        ((presGroupCocycle ρ w hw).readVertex (ptBase w) p.val.1) 1)) =
      ∑ k : Fin (w p.val.2).length,
        (if ((w p.val.2)[k.val]).2 then (1 : ℤ) else -1) •
          Finsupp.single ((w p.val.2)[k.val]).1
            (MonoidAlgebra.single
              ((presGroupCocycle ρ w hw).readVertex (ptBase w) p.val.1 *
                ((QuotientGroup.mk (FreeGroup.mk ((w p.val.2).take k.val)) : PresGroup ρ) *
                  (if ((w p.val.2)[k.val]).2 then 1 else
                    (QuotientGroup.mk (FreeGroup.of ((w p.val.2)[k.val]).1) : PresGroup ρ)⁻¹))) 1) := by
  have hs := groupCellChainEquiv_single
    ((presGroupCocycle ρ w hw).readVertex (ptBase w) p.val.1) p.val.2 (1 : ℤ)
  rw [← hs]
  change groupCellChainEquiv (presUniversalGroupBoundary ρ w hw hpos
    (groupCellChainEquiv.symm (groupCellChainEquiv
      (Finsupp.single (presUniversalRelatorGroupEquiv ρ w hw hpos p) 1)))) = _
  rw [LinearEquiv.symm_apply_apply, presUniversalGroupBoundary_actual_column, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_smul, groupCellChainEquiv_single]
  congr 3
  rw [prefixVal, presGroup_wordVal]

end

section
open Comb
variable {α J : Type u} [DecidableEq α] (ρ : J → FreeGroup α) (w : J → List (α × Bool))
  (hw : ∀ j, FreeGroup.mk (w j) = ρ j) (hpos : ∀ j, 0 < (w j).length)
theorem presUniversalGroupRingBoundary_actual_fox
    (p : PresCoverRelator w (uOrderEnd (P := PresPos w) (a := ptBase w))) i :
    presUniversalGroupRingBoundary ρ w hw hpos
      (Finsupp.single p.val.2 (MonoidAlgebra.single
        ((presGroupCocycle ρ w hw).readVertex (ptBase w) p.val.1) 1)) i =
      MonoidAlgebra.single ((presGroupCocycle ρ w hw).readVertex (ptBase w) p.val.1) 1 *
        proj (relSub ρ) (fox i (ρ p.val.2)) := by
  rw [presUniversalGroupRingBoundary_actual_column, ← hw p.val.2,
    coverFox_translated_prefix_sum]
  rw [Finsupp.finset_sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finsupp.smul_apply]
  by_cases hi : i = ((w p.val.2)[k.val]).1
  · aesop
  · simp [hi]

/-- Every group-translated geometric basis column is the corresponding Fox column. -/
theorem presUniversalGroupRingBoundary_fox_single g j i :
    presUniversalGroupRingBoundary ρ w hw hpos
      (Finsupp.single j (MonoidAlgebra.single g 1)) i =
      MonoidAlgebra.single g 1 * proj (relSub ρ) (fox i (ρ j)) := by
  let p := (presUniversalRelatorGroupEquiv ρ w hw hpos).symm (g, j)
  have he := (presUniversalRelatorGroupEquiv ρ w hw hpos).apply_symm_apply (g, j)
  have hg : (presGroupCocycle ρ w hw).readVertex (ptBase w) p.val.1 = g :=
    congrArg Prod.fst he
  have hj : p.val.2 = j := congrArg Prod.snd he
  grind [presUniversalGroupRingBoundary_actual_fox]

/-- The genuine universal geometric boundary equals the actual algebraic Fox boundary. -/
theorem presUniversalGroupRingBoundary_eq_fox :
    presUniversalGroupRingBoundary ρ w hw hpos =
      (coverSecondBoundary (relSub ρ) ρ).restrictScalars ℤ := by
  apply Finsupp.lhom_ext
  intro j r
  induction r using MonoidAlgebra.induction_linear with
  | single g n =>
    have hn : MonoidAlgebra.single g n = n • MonoidAlgebra.single g (1 : ℤ) := by simp_all
    rw [hn, ← Finsupp.smul_single, map_smul, map_smul]
    congr 1
    ext i
    rw [presUniversalGroupRingBoundary_fox_single]
    simp [coverSecondBoundary, coverFoxGradient, foxGradient_apply,
      Finsupp.linearCombination_single, Finsupp.smul_apply, smul_eq_mul]
  | _ => simp_all
def presUniversalRelatorRingEquiv :=
  (presUniversalRelatorGroupChainEquiv ρ w hw hpos).trans
    (groupCellChainEquiv (I := J))

/-- Actual generator-chain coordinates in the cell-indexed presentation group ring. -/
def presUniversalGeneratorRingEquiv :=
  (presUniversalGeneratorGroupChainEquiv ρ w hw hpos).trans
    (groupCellChainEquiv (I := α))

/-- The actual geometric boundary commutes with the proved Fox coordinate equivalences. -/
theorem presUniversalFox_coordinates_commute
    (c : PresCoverRelator w (uOrderEnd (P := PresPos w) (a := ptBase w)) →₀ ℤ) :
    presUniversalGeneratorRingEquiv ρ w hw hpos
      (presCoverRelatorGeneratorBoundary (P := UOrder (PresPos w) (ptBase w)) w uOrderEnd
        (presUniversalEnd_isPosetCover w hpos) c) =
      coverSecondBoundary (relSub ρ) ρ (presUniversalRelatorRingEquiv ρ w hw hpos c) := by
  have h := LinearMap.congr_fun (presUniversalGroupRingBoundary_eq_fox ρ w hw hpos)
    (presUniversalRelatorRingEquiv ρ w hw hpos c)
  simpa [presUniversalGroupRingBoundary, presUniversalGroupBoundary,
    presUniversalRelatorRingEquiv, presUniversalGeneratorRingEquiv,
    LinearEquiv.trans_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, LinearMap.restrictScalars_apply] using h

/-- The genuine universal geometric generator-boundary kernel is the actual Fox kernel. -/
def presUniversalGeneratorFoxKernelEquiv :
    LinearMap.ker (presCoverRelatorGeneratorBoundary (P := UOrder (PresPos w) (ptBase w))
      w uOrderEnd (presUniversalEnd_isPosetCover w hpos)) ≃ₗ[ℤ]
    LinearMap.ker ((coverSecondBoundary (relSub ρ) ρ).restrictScalars ℤ) where
  toFun c := ⟨presUniversalRelatorRingEquiv ρ w hw hpos c.val, by
    change coverSecondBoundary (relSub ρ) ρ _ = 0
    rw [← presUniversalFox_coordinates_commute]
    rw [c.property, map_zero]⟩
  invFun c := ⟨(presUniversalRelatorRingEquiv ρ w hw hpos).symm c.val, by
    apply (presUniversalGeneratorRingEquiv ρ w hw hpos).injective
    rw [map_zero, presUniversalFox_coordinates_commute, LinearEquiv.apply_symm_apply]
    exact c.property⟩
  left_inv c := Subtype.ext ((presUniversalRelatorRingEquiv ρ w hw hpos).symm_apply_apply c.val)
  right_inv c := Subtype.ext ((presUniversalRelatorRingEquiv ρ w hw hpos).apply_symm_apply c.val)
  map_add' c d := Subtype.ext (map_add _ c.val d.val)
  map_smul' n c := Subtype.ext (map_smul _ n c.val)

/-- Actual strict universal presentation two-cycles have the genuine algebraic Fox kernel coordinates. -/
def presUniversalTwoCycleFoxKernelEquiv :
    LinearMap.ker (Comb.bdry2 (strictOrderCx (UOrder (PresPos w) (ptBase w)))) ≃ₗ[ℤ]
      LinearMap.ker ((coverSecondBoundary (relSub ρ) ρ).restrictScalars ℤ) :=
  (presCoverCycleRelatorGeneratorKernelEquiv w uOrderEnd
    (presUniversalEnd_isPosetCover w hpos) hpos).trans
      (presUniversalGeneratorFoxKernelEquiv ρ w hw hpos)

end

end FiniteChains.PresModel

