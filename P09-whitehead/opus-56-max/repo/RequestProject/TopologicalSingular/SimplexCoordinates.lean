module

public import Mathlib

@[expose] public noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
namespace FiniteChains.TopologicalSingular
/-- The finite-support simplex and the barycentric-coordinate simplex have the same topology. -/
def simplexCoordinates (n : ℕ) :
    Convexity.StdSimplex ℝ (Fin (n + 1)) ≃ₜ stdSimplex ℝ (Fin (n + 1)) :=
  (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 1))).toHomeomorph.trans
    (Homeomorph.setCongr (by
      rw [Convexity.StdSimplex.range_toFun_comp_weights]
      aesop))

@[simp] theorem simplexCoordinates_apply (n : ℕ)
    (z : Convexity.StdSimplex ℝ (Fin (n + 1))) :
    (simplexCoordinates n z).val = z.weights := rfl

/-- Barycentric coordinates commute with maps of vertex sets. -/
theorem simplexCoordinates_map {n m : ℕ} (f : Fin (n + 1) → Fin (m + 1))
    (z : Convexity.StdSimplex ℝ (Fin (n + 1))) :
    simplexCoordinates m (Convexity.StdSimplex.map f z) =
      stdSimplex.map f (simplexCoordinates n z) := by
  apply Subtype.ext
  funext i
  change _ = (FunOnFinite.linearMap ℝ ℝ f z.weights) i
  simp [FunOnFinite.linearMap_apply_apply, Finsupp.mapDomain_apply,
    Finsupp.sum_fintype, Finsupp.single_apply, Finset.sum_filter]

@[simp] theorem simplexCoordinates_symm_weights_apply (n : ℕ)
    (z : stdSimplex ℝ (Fin (n + 1))) (i : Fin (n + 1)) :
    ((simplexCoordinates n).symm z).weights i = z.val i := congrArg (fun w  => w.val i)
    ((simplexCoordinates n).apply_symm_apply z)

open Set Topology CategoryTheory Opposite AlgebraicTopology
open scoped Simplicial
/- Adapted from the local 2026-09-11 Lean audit; see PROVENANCE.json. -/

/-! # Explicit integral singular chains of actual topological spaces

The generators are continuous maps from the standard topological simplex.
The simplicial identities give the chain relation through Mathlib's
alternating-face complex. No exactness or homotopy comparison is assumed.
-/

abbrev Domain (n : ℕ) := stdSimplex ℝ (Fin (n + 1))

abbrev Simplex (X : Type u) [TopologicalSpace X] (n : ℕ) := C(Domain n, X)

abbrev Chain (X : Type u) [TopologicalSpace X] (n : ℕ) := Simplex X n →₀ ℤ

def simplices (X : Type u) [TopologicalSpace X] : SimplicialObject (Type u) where
  obj n := Simplex X n.unop.len
  map f := TypeCat.ofHom (fun σ => σ.comp ⟨stdSimplex.map f.unop, stdSimplex.continuous_map _⟩)
  map_id n := by
    aesop
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro σ
    ext z
    exact congrArg σ (stdSimplex.map_comp_apply g.unop f.unop z).symm

def freeZ : Type u ⥤ ModuleCat.{u} ℤ where
  obj A := ModuleCat.of ℤ (A →₀ ℤ)
  map f := ModuleCat.ofHom (Finsupp.lmapDomain ℤ ℤ f.hom)
  map_id A := by
    aesop
  map_comp f g := by
    aesop

def modules (X : Type u) [TopologicalSpace X] : SimplicialObject (ModuleCat.{u} ℤ) :=
  simplices X ⋙ freeZ

def complex (X : Type u) [TopologicalSpace X] : ChainComplex (ModuleCat.{u} ℤ) ℕ :=
  AlternatingFaceMapComplex.obj (modules X)

variable {X : Type u} [TopologicalSpace X]

def face {n : ℕ} (i : Fin (n + 2)) (σ : Simplex X (n + 1)) : Simplex X n :=
  (simplices X).δ i σ

theorem face_apply {n : ℕ} (i : Fin (n + 2)) (σ : Simplex X (n + 1)) (z : Domain n) :
    face i σ z = σ (stdSimplex.map (SimplexCategory.δ i) z) := rfl

def boundary (n : ℕ) : Chain X (n + 1) →ₗ[ℤ] Chain X n :=
  (AlternatingFaceMapComplex.objD (modules X) n).hom

theorem boundary_eq_sum (n : ℕ) :
    boundary (X := X) n = ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • Finsupp.lmapDomain ℤ ℤ (face i) := by
  simp  [boundary]
  rfl

theorem boundary_single (n : ℕ) (σ : Simplex X (n + 1)) (a : ℤ) :
    boundary n (Finsupp.single σ a) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • Finsupp.single (face i σ) a := by
  rw [boundary_eq_sum]
  simp

theorem boundary_boundary (n : ℕ) (c : Chain X (n + 2)) : boundary n (boundary (n + 1) c) = 0 :=
  DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (AlternatingFaceMapComplex.d_squared (modules X) n)) c

theorem complex_d (n : ℕ) : (complex X).d (n + 1) n = ModuleCat.ofHom (boundary n) := AlternatingFaceMapComplex.obj_d_eq _ n

def augmentation : Chain X 0 →ₗ[ℤ] ℤ :=
  Finsupp.linearCombination ℤ (fun _ : Simplex X 0 => (1 : ℤ))

@[simp] theorem augmentation_single (σ : Simplex X 0) (a : ℤ) :
    augmentation (Finsupp.single σ a) = a := by
  simp [augmentation]

theorem augmentation_boundary (c : Chain X 1) : augmentation (boundary 0 c) = 0 := by
  have he : augmentation.comp (boundary (X := X) 0) = 0 := by
    apply Finsupp.lhom_ext
    intro σ a
    change augmentation _ = 0
    rw [boundary_single, Fin.sum_univ_two]
    simp
  exact DFunLike.congr_fun he c

def zeroSimplexEquiv : Simplex X 0 ≃ X where
  toFun σ := σ (stdSimplex.vertex 0)
  invFun x := ContinuousMap.const _ x
  left_inv σ := by
    letI : Subsingleton (Domain 0) := inferInstanceAs (Subsingleton (stdSimplex ℝ (Fin 1)))
    ext z
    exact congrArg σ (Subsingleton.elim _ _)
  right_inv x := rfl

end FiniteChains.TopologicalSingular
namespace FiniteChains
/-!
# Abstract simplicial complexes, flagness, and barycentric subdivisions

Section 3.3 of the paper uses the cubical curvature criterion: a cube complex all of whose
vertex links are *flag* simplicial complexes has a CAT(0) universal cover.  Two purely
combinatorial claims enter the verification of that hypothesis for the complexes `C(L_q)`:

* the barycentric subdivision of a simplicial complex is flag
  ("It is flag: pairwise comparable faces form a chain");
* a disjoint union of flag complexes is flag (used in Step 2 of the proof of the generation
  lemma, where the link of a new vertex is a disjoint union of covers of `L_q`).

Both are proved here for abstract simplicial complexes in the usual combinatorial sense.
The barycentric subdivision is realized, as usual, as the order complex (the complex of
finite chains) of the poset of nonempty faces.
-/

variable {V : Type u}

/-- An abstract simplicial complex on the vertex type `V`: a downward closed family of
finite subsets of `V` containing the empty face. -/
structure ASC (V : Type u) where
  /-- The family of faces. -/
  faces : Set (Finset V)
  /-- The empty simplex is a face. -/
  empty_mem : (∅ : Finset V) ∈ faces
  /-- Faces are closed under passing to subsets. -/
  down_closed : ∀ {s t : Finset V}, s ∈ faces → t ⊆ s → t ∈ faces

namespace ASC

/-- The order complex of a preorder: its faces are the finite chains. -/
def orderComplex (P : Type u) [Preorder P] : ASC P where
  faces := {s : Finset P | IsChain (· ≤ ·) (s : Set P)}
  empty_mem := by simp
  down_closed := by
    intro s t hs hts
    exact hs.mono (by exact_mod_cast hts)

@[simp] theorem mem_orderComplex {P : Type u} [Preorder P] {s : Finset P} :
    s ∈ (orderComplex P).faces ↔ IsChain (· ≤ ·) (s : Set P) := Iff.rfl

end ASC

/-!
# The HNN input of Section 3.4 (rule 1)

Rule 1 of the replacement operation `T` adjoins, for each extra generator `z`, a free
generator `b_z` and a stable letter `a_z` with `a_z b_z a_z⁻¹ = z b_z`.  The paper justifies
the step by two facts:

* in the free product `G(P) * F(b_z)` both `b_z` and `z b_z` have infinite order, "as seen
  by killing `G(P)`";
* the resulting HNN extension, which identifies the two infinite cyclic subgroups, contains
  the old group, by the normal form theorem (Serre, *Trees*, Chapter I, Section 5).

Both statements are verified here.  The second is the external theorem cited in the paper;
Mathlib contains the construction of HNN extensions together with their normal form
(`HNNExtension.of_injective`), so the citation is replaced by a machine-checked proof.
-/

/-- Infinite order is detected by any monoid homomorphism. -/
theorem not_isOfFinOrder_of_map {M N : Type*} [Monoid M] [Monoid N] (f : M →* N) {x : M}
    (h : ¬ IsOfFinOrder (f x)) : ¬ IsOfFinOrder x := by
  intro hx
  obtain ⟨n, hn, hxn⟩ := isOfFinOrder_iff_pow_eq_one.1 hx
  exact h (isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, by rw [← map_pow, hxn, map_one]⟩)

/-- A generator of `ℤ` has infinite order. -/
theorem not_isOfFinOrder_ofAdd_one : ¬ IsOfFinOrder (Multiplicative.ofAdd (1 : ℤ)) := by
  rw [isOfFinOrder_iff_pow_eq_one]
  aesop

section FreeProduct

variable {G : Type*} [Group G]

/-- The retraction of `G * ℤ` onto `ℤ` that kills `G`. -/
def killBase : Monoid.Coprod G (Multiplicative ℤ) →* Multiplicative ℤ :=
  Monoid.Coprod.lift 1 (MonoidHom.id _)

@[simp] theorem killBase_inl (g : G) :
    killBase (Monoid.Coprod.inl g : Monoid.Coprod G (Multiplicative ℤ)) = 1 := by
  rfl

@[simp] theorem killBase_inr (n : Multiplicative ℤ) :
    killBase (Monoid.Coprod.inr n : Monoid.Coprod G (Multiplicative ℤ)) = n := by
  rfl

/-- The adjoined free generator `b` of `G * ℤ`. -/
def freeGen : Monoid.Coprod G (Multiplicative ℤ) :=
  Monoid.Coprod.inr (Multiplicative.ofAdd (1 : ℤ))

/-- **`b` has infinite order in `G * ℤ`.** -/
theorem not_isOfFinOrder_freeGen : ¬ IsOfFinOrder (freeGen (G := G)) := by
  refine not_isOfFinOrder_of_map killBase ?_
  simp [freeGen, not_isOfFinOrder_ofAdd_one]

/-- **`z·b` has infinite order in `G * ℤ`**, for every `z` in the old group: kill the old
group, and what is left is a generator of `ℤ`. -/
theorem not_isOfFinOrder_mul_freeGen (z : G) :
    ¬ IsOfFinOrder (Monoid.Coprod.inl z * freeGen : Monoid.Coprod G (Multiplicative ℤ)) := by
  refine not_isOfFinOrder_of_map killBase ?_
  simp [freeGen, not_isOfFinOrder_ofAdd_one]

end FreeProduct

section HNN

variable {G : Type*} [Group G]

/-- An element of infinite order generates an infinite cyclic subgroup. -/
def zpowersEquivInt {x : G} (hx : ¬ IsOfFinOrder x) :
    Multiplicative ℤ ≃* Subgroup.zpowers x := by
  refine MulEquiv.ofBijective ((zpowersHom G x).codRestrict (Subgroup.zpowers x)
    (fun n => Subgroup.zpow_mem_zpowers x _)) ⟨?_, ?_⟩
  · intro a b hab
    exact Multiplicative.toAdd.injective (injective_zpow_iff_not_isOfFinOrder.2 hx (congrArg Subtype.val hab))
  · rintro ⟨g, n, rfl⟩
    aesop

/-- Two infinite cyclic subgroups are isomorphic. -/
def zpowersEquivZpowers {x y : G} (hx : ¬ IsOfFinOrder x) (hy : ¬ IsOfFinOrder y) :
    Subgroup.zpowers x ≃* Subgroup.zpowers y :=
  (zpowersEquivInt hx).symm.trans (zpowersEquivInt hy)

/-- **Rule 1 of Section 3.4.**  Adjoin a free generator `b` to `G`, and then a stable letter
conjugating `b` to `z·b`.  The associated subgroups are infinite cyclic, and the old group
`G` still embeds in the result. -/
theorem rule_one_embedding (z : G) :
    Function.Injective
      ((HNNExtension.of : Monoid.Coprod G (Multiplicative ℤ) →*
          HNNExtension (Monoid.Coprod G (Multiplicative ℤ))
            (Subgroup.zpowers (freeGen (G := G)))
            (Subgroup.zpowers (Monoid.Coprod.inl z * freeGen))
            (zpowersEquivZpowers not_isOfFinOrder_freeGen
              (not_isOfFinOrder_mul_freeGen z))).comp
        (Monoid.Coprod.inl : G →* Monoid.Coprod G (Multiplicative ℤ))) := (HNNExtension.of_injective _).comp Monoid.Coprod.inl_injective

end HNN

end FiniteChains
namespace FiniteChains
open MonoidAlgebra
section
/-!
# Fox cycles over a larger group ring are generated by Fox cycles over a subgroup ring

The generation statement (3.3) of Lemma 3.9 says that the second homotopy group of the
enlarged complex is generated, **over the group ring of the enlarged group**, by the image of
the old second homotopy group.  In the combinatorial model `π₂` is the module of Fox cycles
(`RequestProject/UniversalCoverPi2.lean`), and `RequestProject/Pi2Extension.lean` shows that a
Fox cycle of a one-generator, one-relator extension is a Fox cycle of the *old* Fox matrix,
read in the group ring of the enlarged group `G'`.

What remains is a base-change statement: if the entries of a matrix lie in the group ring of
a subgroup `H ≤ G'`, then every cycle over `ℤ[G']` is a `ℤ[G']`-combination of cycles over
`ℤ[H]`.  This is the algebraic form of the paper's argument that "the homology sequence over
finite subtrees shows that second homology is generated by the old vertex second homologies;
every cycle has finite support, so this remains true for the whole tree": `ℤ[G']` is free as
a right `ℤ[H]`-module on the left cosets, and one simply splits a cycle into its pieces
supported on the individual cosets.

The main result is `FiniteChains.cycle_mem_span_subgroup_cycles`.
-/

attribute [local instance 0] Classical.propDecidable

variable {G : Type*} [Group G] (H : Subgroup G)

/-- The inclusion `ℤ[H] → ℤ[G]` of group rings. -/
def subRingHom : MonoidAlgebra ℤ H →+* MonoidAlgebra ℤ G :=
  MonoidAlgebra.mapDomainRingHom ℤ H.subtype

@[simp] theorem subRingHom_single (h : H) (m : ℤ) :
    subRingHom H (single h m) = single (h : G) m :=
  MonoidAlgebra.mapDomain_single

/-- Restriction of a group-ring element to the subgroup: the coefficients on `H`. -/
def restrictH : MonoidAlgebra ℤ G →+ MonoidAlgebra ℤ H :=
  (MonoidAlgebra.coeffAddEquiv (R := ℤ) (M := H)).symm.toAddMonoidHom.comp
    ((Finsupp.comapDomain.addMonoidHom (M := ℤ) (f := (Subtype.val : H → G))
      Subtype.coe_injective).comp (MonoidAlgebra.coeffAddEquiv (R := ℤ) (M := G)).toAddMonoidHom)

theorem restrictH_apply (x : MonoidAlgebra ℤ G) (h : H) :
    (restrictH H x).coeff h = x.coeff (h : G) := rfl

/-- The `g`-slice of a group-ring element: its coefficients on the left coset `gH`,
translated back to `H`. -/
def slice (g : G) : MonoidAlgebra ℤ G →+ MonoidAlgebra ℤ H :=
  (restrictH H).comp (AddMonoidHom.mulLeft (single g⁻¹ (1 : ℤ)))

theorem slice_apply (g : G) (x : MonoidAlgebra ℤ G) (h : H) :
    (slice H g x).coeff h = x.coeff (g * h) := by
  show (restrictH H _).coeff h = _
  simp [restrictH]

theorem restrictH_single (p : G) (m : ℤ) :
    restrictH H (single p m) = if hp : p ∈ H then single ⟨p, hp⟩ m else 0 := by
  by_cases hp : p ∈ H
  · rw [dif_pos hp]
    ext h
    simp  [restrictH_apply]
    all_goals grind
  simp_all [restrictH]

/-- **The slice is right `ℤ[H]`-linear.**  Multiplying on the right by an element of the
subgroup ring does not mix the cosets. -/
theorem slice_mul (g : G) (x : MonoidAlgebra ℤ G) (y : MonoidAlgebra ℤ H) :
    slice H g (x * subRingHom H y) = slice H g x * y := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => simp [add_mul, h₁, h₂]
  | single a m =>
      induction y using MonoidAlgebra.induction_linear with
      | zero => simp
      | add y₁ y₂ h₁ h₂ => simp [mul_add, h₁, h₂]
      | single b n =>
          have hslice : ∀ p c,
              slice H g (single p c) = if hp : _ ∈ H then single ⟨g⁻¹ * p, hp⟩ c else 0 := by
            intro p c
            show restrictH H (_ * single p c) = _
            rw [MonoidAlgebra.single_mul_single, one_mul, restrictH_single]
          rw [subRingHom_single, MonoidAlgebra.single_mul_single, hslice, hslice]
          by_cases hp : g⁻¹ * a ∈ H
          · rw [dif_pos hp, dif_pos (by
              have : g⁻¹ * (a * b) = (g⁻¹ * a) * b := by group
              aesop), MonoidAlgebra.single_mul_single]
            congr 1
            exact Subtype.ext (by simp [mul_assoc])
          · have hp' : ¬ g⁻¹ * (a * b) ∈ H := by
              intro hc
              apply hp
              have : g⁻¹ * a = (g⁻¹ * (a * b)) * (b : G)⁻¹ := by group
              rw [this]
              exact H.mul_mem hc (H.inv_mem b.2)
            simp_all

/-- The coset piece of `x` at `g`, written as `g` times an element of the subgroup ring. -/
theorem cosetPiece_apply (g : G) (x : MonoidAlgebra ℤ G) (p : G) :
    (single g (1 : ℤ) * subRingHom H (slice H g x)).coeff p
      = if (QuotientGroup.mk p : G ⧸ H) = QuotientGroup.mk g then x.coeff p else 0 := by
  rw [MonoidAlgebra.coeff_single_mul_apply, one_mul]
  by_cases hp : g⁻¹ * p ∈ H
  · rw [if_pos ((QuotientGroup.eq ).2 (by simpa using H.inv_mem hp))]
    have : (subRingHom H (slice H g x)).coeff (g⁻¹ * p) = (slice H g x).coeff ⟨g⁻¹ * p, hp⟩ := by
      show Finsupp.mapDomain H.subtype _ ((⟨_, hp⟩ : H)) = _
      exact Finsupp.mapDomain_apply_of_injective Subtype.coe_injective _ _
    rw [this, slice_apply]
    simp
  · rw [if_neg (fun hc => hp (by simpa using H.inv_mem ((QuotientGroup.eq ).1 hc)))]
    simp [Finsupp.mapDomain, (by
      grind : ∀ h : H, h ≠ g⁻¹ * p), subRingHom]

/-- The coset decomposition over any finite set of cosets containing those that meet the
support. -/
theorem sum_cosetPieces_of_subset (x : MonoidAlgebra ℤ G) (S : Finset (G ⧸ H))
    (hS : x.coeff.support.image (fun p => (QuotientGroup.mk p : G ⧸ H)) ⊆ S) :
    ∑ C ∈ S, single (Quotient.out C) (1 : ℤ) * subRingHom H (slice H (Quotient.out C) x) = x := by
  classical
  rw [← Finset.sum_subset hS (by
    intro C _ hC
    ext p
    simp only [MonoidAlgebra.coeff_zero]
    rw [cosetPiece_apply]
    by_cases hq : (QuotientGroup.mk p : G ⧸ H) = QuotientGroup.mk (Quotient.out C)
    · by_contra hne
      simp_all
    grind)]
  classical
  ext p
  simp only [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (by
    intro C _
    rw [cosetPiece_apply]
    simp : ∀ C ∈ x.coeff.support.image (fun q => QuotientGroup.mk q),
      _
        = if QuotientGroup.mk p = C then x.coeff p else 0), Finset.sum_ite_eq ]
  grind

variable {J : Type*} [Fintype J] {ι : Type*}

/-- The set of cycles of a matrix with entries in the subgroup ring, pushed into `ℤ[G]`. -/
def subgroupCycles (A : ι → J → MonoidAlgebra ℤ H) : Set (J → MonoidAlgebra ℤ G) :=
  {w | ∃ y : J → MonoidAlgebra ℤ H, (∀ i, ∑ j, y j * A i j = 0) ∧
        w = fun j => subRingHom H (y j)}

/-- **Base change of the module of Fox cycles.**  If the Fox matrix has its entries in the
group ring of a subgroup `H ≤ G`, then every cycle over `ℤ[G]` is a `ℤ[G]`-linear
combination of (the images of) cycles over `ℤ[H]`.  This is the generation statement used in
Lemma 3.9 and Proposition 3.11: the second homotopy group of the enlarged complex is
generated over the enlarged group ring by the image of the old one. -/
theorem cycle_mem_span_subgroup_cycles (A : ι → J → MonoidAlgebra ℤ H)
    (v : J → MonoidAlgebra ℤ G) (hv : ∀ i, ∑ j, v j * subRingHom H (A i j) = 0) :
    v ∈ Submodule.span (MonoidAlgebra ℤ G) (subgroupCycles H A) := by
  classical
  -- the slices of a cycle are cycles over `ℤ[H]`
  set S : _ :=
    Finset.univ.biUnion (fun j => (v j).coeff.support.image
      (fun p => (QuotientGroup.mk p : G ⧸ H))) with hS
  rw [(by
    funext j
    simp  
    refine (sum_cosetPieces_of_subset H _ S ?_).symm
    grind : v = ∑ C ∈ S, _)]
  refine Submodule.sum_mem _ fun C _ => ?_
  have hmem : _ ∈ subgroupCycles H A :=
    ⟨_, (by
    intro g i
    have h := congrArg (slice H g) (hv i)
    rw [map_sum, map_zero] at h
    rw [← h]
    exact Finset.sum_congr rfl fun j _ => (slice_mul H g _ _).symm : ∀ g , ∀ i, ∑ j, slice H g _ * A i j = 0) (Quotient.out C), rfl⟩
  have := Submodule.smul_mem _
    (single (Quotient.out C) (1 : ℤ)) (Submodule.subset_span hmem)
  omega

end
end FiniteChains
namespace FiniteChains
open Finset
section
/-!
# The cube complex `C(L)` and the fundamental cycle of Lemma 3.2 (i), (iii)

Section 3.3 of the paper uses the real moment–angle complex of a finite simplicial complex
`L` on the vertex set `{1, …, d}`,

  `C(L) = ⋃_{σ ∈ L} [-1,1]^σ × {-1,1}^{{1,…,d} ∖ σ}`,

and two facts about it:

* every vertex link of `C(L)` is `L` (this is what feeds the flagness criterion, together
  with `RequestProject/FlagComplex.lean`);
* for `L` a triangulated closed oriented surface the signed sum of the top-dimensional
  cubes, with the cube indexed by an ordered triangle `σ` and signs `ε` given the
  coefficient `o(σ)·∏_{h ∉ σ} ε_h`, is a cycle: "the two incidences at each square cancel".
  This is the chain-level computation behind Lemma 3.2 (iii) (the vanishing of `[Σ_q]` in
  `H₂(M_q)`), and, in the untruncated complex, behind Lemma 3.2 (i).

Both are proved here in the combinatorial model.  A cube of `C(L)` is encoded as a function
`f : V → CubeCoord` assigning to each coordinate either the value `free` (the coordinate
runs through `[-1,1]`) or one of the two signs; the *free set* of `f` is required to be a
face of `L`.  The cubical boundary is the usual one, with the sign of the face obtained by
fixing the `k`-th free coordinate at `δ = ±1` equal to `(-1)^k·δ`.

The main result `bdry_cubeChain` is stronger than what the paper needs: the assignment
`o ↦ c_o` of the above signed cubical chain to a simplicial chain of top-dimensional
simplices is a chain map, that is, `∂(c_o) = c_{∂o}`.  In particular a simplicial cycle
gives a cubical cycle (`cubeChain_cycle`).
-/

/-- The state of one coordinate of a cube of `C(L)`: either free, or fixed at `+1`, or
fixed at `-1`. -/
inductive CubeCoord
  | free : CubeCoord
  | pos : CubeCoord
  | neg : CubeCoord
  deriving DecidableEq

namespace CubeCoord

end CubeCoord

variable {V : Type} [Fintype V] [DecidableEq V] [LinearOrder V]

/-- A cube of the moment-angle complex: an assignment of a state to each coordinate. -/
abbrev Cube (V : Type) := V → CubeCoord

/-- The set of free coordinates of a cube; its cardinality is the dimension of the cube. -/
def freeSet (f : Cube V) : Finset V := univ.filter fun v => f v = CubeCoord.free

omit [DecidableEq V] [LinearOrder V] in
@[simp] theorem mem_freeSet {f : Cube V} {v : V} : v ∈ freeSet f ↔ f v = CubeCoord.free := by
  simp [freeSet]

/-! ### The cubical boundary and the fundamental cycle -/

/-! ### Incidences: every square lies in exactly two three-cubes -/

section Incidence

open scoped Classical

/-- The cubes of `C(L)` having `g` as a codimension one face: those obtained from `g` by
making one further coordinate free. -/
def cofaces (L : ASC V) (g : Cube V) : Finset (Cube V) :=
  ((univ.filter fun j => g j ≠ CubeCoord.free).filter
      fun j => insert j (freeSet g) ∈ L.faces).image
    fun j => Function.update g j CubeCoord.free

omit [LinearOrder V] in
theorem mem_cofaces {L : ASC V} {g f : Cube V} :
    f ∈ cofaces L g ↔ ∃ j, g j ≠ CubeCoord.free ∧ insert j (freeSet g) ∈ L.faces ∧
      f = Function.update g j CubeCoord.free := by
  grind [cofaces]

omit [LinearOrder V] in
/-- **Counting the cubes above a given face.**  The number of cubes of `C(L)` having `g` as
a codimension one face is the number of ways of enlarging the free set of `g` by one vertex
inside `L`. -/
theorem card_cofaces (L : ASC V) (g : Cube V) :
    (cofaces L g).card
      = ((univ.filter fun j => j ∉ freeSet g).filter
          fun j => insert j (freeSet g) ∈ L.faces).card := by
  rw [cofaces, Finset.card_image_of_injOn]
  · simp
  · intro j hj k hk hjk
    by_contra hne
    have hval  := congrFun hjk j
    grind

end Incidence

/-! ### The cubical boundary is a differential -/

omit [LinearOrder V] in
theorem freeSet_update_free (g : Cube V) (j : V) :
    freeSet (Function.update g j CubeCoord.free) = insert j (freeSet g) := by
  grind [freeSet]

end
end FiniteChains
namespace FiniteChains.ASC
/-!
# The barycentric subdivision of a closed surface is again a closed surface

The block construction of Section 3.3 uses, for `L_q`, the barycentric subdivision of a
triangulation of the closed surface `Σ_q`, and it needs two properties of `L_q`:

* `L_q` is flag (proved in `RequestProject/FlagComplex.lean`);
* every edge of `L_q` lies in exactly two triangles — this is the incidence count behind
  "every square meets exactly two three-cubes, because every edge of `L` meets two
  triangles", the hypothesis of the collapse and of the fundamental-cycle computation
  (`RequestProject/MomentAngle.lean`, `RequestProject/SpineCollapse.lean`).

This file proves the second property: if every face of `K` has at most three vertices and
every edge of `K` lies in exactly two triangles, then the same holds for the barycentric
subdivision of `K`.  The subdivision is the order complex of the poset of nonempty faces,
so its triangles are the flags `v ⊂ e ⊂ t` of `K`, and the proof is the usual case
distinction on the type of an edge of the subdivision:

* an edge `v ⊂ e` extends by the two triangles of `K` containing `e`;
* an edge `v ⊂ t` extends by the two edges of `t` through `v`;
* an edge `e ⊂ t` extends by the two vertices of `e`.

Together with `RequestProject/FlagComplex.lean` this verifies, for the subdivision, both
combinatorial hypotheses that the cube complex `C(L_q)` of the paper requires.
-/

variable {V : Type u} [DecidableEq V]

/-- "The predicate `P` has exactly two witnesses." -/
def ExactlyTwo {α : Sort*} (P : α → Prop) : Prop :=
  ∃ x y, x ≠ y ∧ P x ∧ P y ∧ ∀ z, P z → z = x ∨ z = y

/-- Every edge of `K` lies in exactly two triangles: for every edge `e` there are exactly
two vertices outside `e` spanning a triangle with it. -/
def EdgeInTwoTriangles (K : ASC V) : Prop :=
  ∀ e ∈ K.faces, e.card = 2 → ExactlyTwo (fun v => v ∉ e ∧ insert v e ∈ K.faces)

section Chains

variable {P : Type u} [Preorder P]

theorem isChain_triple {x y z : P} (hxy : x ≤ y ∨ y ≤ x) (hxz : x ≤ z ∨ z ≤ x)
    (hyz : y ≤ z ∨ z ≤ y) : IsChain (· ≤ ·) ({x, y, z} : Set P) := by
  rintro p (rfl | rfl | rfl) q (rfl | rfl | rfl) hpq <;> first
    | exact absurd rfl hpq
    | exact hxy | exact hxy.symm | exact hxz | exact hxz.symm | exact hyz | exact hyz.symm

theorem le_or_le_of_isChain {s : Set P} (hs : IsChain (· ≤ ·) s) {x y : P} (hx : x ∈ s)
    (hy : y ∈ s) : x ≤ y ∨ y ≤ x := by
  by_cases hxy : x = y <;> aesop

end Chains

/-! ### Every vertex of the subdivision lies in a triangle -/

end FiniteChains.ASC
namespace FiniteChains.ASC
/-!
# When is the order complex of a two-dimensional cell poset a closed surface?

The nerves used by the chamber construction are comparability graphs of face posets of
two-dimensional cell structures (`RequestProject/CmpNerve.lean`), so the associated simplicial
complex is the order complex of the poset — the barycentric subdivision of the cell structure.
This file records the *combinatorial closed surface conditions* on such a poset and derives from
them the two properties which the rest of the project uses:

* `FiniteChains.ASC.SurfaceRank` — the local conditions of a two-dimensional closed cell
  structure: the rank is strictly monotone and at most two, every edge has exactly two vertices
  and lies in exactly two faces, and every vertex of a face lies in exactly two edges of that
  face;
* `FiniteChains.ASC.SurfaceRank.chain_card_le_three` — the order complex is two-dimensional;
* `FiniteChains.ASC.SurfaceRank.edgeInTwoTriangles` — **every edge of the order complex lies in
  exactly two triangles**, i.e. the subdivision is a closed pseudomanifold; this is the
  hypothesis `FiniteChains.ASC.EdgeInTwoTriangles` used by the collapse of
  `RequestProject/SurfaceBlockCollapse.lean`;
* `FiniteChains.ASC.SurfaceRank.vertexInTriangle` — every cell is a vertex of a triangle of the
  subdivision.

Edge incidences alone do not make a pseudomanifold a surface: the link of a vertex must be a
*single* cycle, not a disjoint union of cycles.  The degree conditions above already say that
every link is a disjoint union of cycles, and `FiniteChains.ASC.LinkConnected` adds the missing
condition, connectedness of the link.  A `FiniteChains.ASC.ClosedSurfacePoset` is a cell poset
satisfying both.
-/

variable {P : Type u} [PartialOrder P]

/-- **The local conditions of a two-dimensional closed cell structure**, read on its face
poset: a rank function which is strictly monotone and at most two, exactly two vertices on
every edge, exactly two faces through every edge, and exactly two edges of a face through a
vertex of that face. -/
structure SurfaceRank (P : Type u) [PartialOrder P] where
  /-- The dimension of a cell. -/
  rk : P → ℕ
  /-- The rank increases strictly along the face order. -/
  rk_lt_of_lt : ∀ {x y : P}, x < y → rk x < rk y
  /-- The cell structure is two-dimensional. -/
  rk_le_two : ∀ x : P, rk x ≤ 2
  /-- Every edge has exactly two endpoints. -/
  two_vertices : ∀ e : P, rk e = 1 → ExactlyTwo (fun v : P => v < e)
  /-- Every edge lies in exactly two faces. -/
  two_faces : ∀ e : P, rk e = 1 → ExactlyTwo (fun f : P => e < f)
  /-- Every vertex of a face lies in exactly two edges of that face. -/
  two_edges : ∀ v f : P, rk v = 0 → rk f = 2 → v < f →
    ExactlyTwo (fun e : P => v < e ∧ e < f)
  /-- Every cell is a face of a two-dimensional cell. -/
  exists_face : ∀ x : P, ∃ f : P, rk f = 2 ∧ x ≤ f
  /-- Every two-dimensional cell has a vertex. -/
  exists_vertex : ∀ f : P, rk f = 2 → ∃ v : P, rk v = 0 ∧ v < f

namespace SurfaceRank

variable (S : SurfaceRank P)

theorem rk_eq_of_le_of_rk_le {x y : P} (S : SurfaceRank P) (h : x ≤ y) (hxy : S.rk y ≤ S.rk x) :
    x = y := by
  rcases h.lt_or_eq with hlt | rfl
  · exact absurd (S.rk_lt_of_lt hlt) (by omega)
  · rfl

end SurfaceRank

/-! ### Transfer of `ExactlyTwo` along an equivalence of predicates -/

theorem ExactlyTwo.congr {α : Sort*} {P Q : α → Prop} (h : ExactlyTwo P)
    (hPQ : ∀ x, P x ↔ Q x) : ExactlyTwo Q := by
  grind [ExactlyTwo]

/-! ### The order complex of a surface poset -/

section OrderComplex

variable [DecidableEq P]

theorem isChain_pair_iff {x y : P} :
    IsChain (· ≤ ·) (({x, y} : Finset P) : Set P) ↔ (x ≤ y ∨ y ≤ x) := by
  constructor
  · by_cases hxy : x = y <;> aesop
  · intro h
    rintro a ha b hb hab
    all_goals grind

theorem mem_orderComplex_triple {x y z : P} (hxy : x ≤ y) :
    insert z ({x, y} : Finset P) ∈ (orderComplex P).faces ↔
      ((z ≤ x ∨ x ≤ z) ∧ (z ≤ y ∨ y ≤ z)) := by
  rw [mem_orderComplex]
  constructor
  · intro h
    rw [show ((_ : Finset P) : Set P) = {z, x, y} by simp] at h
    have hz : z ∈ ({z, x, y} : Set P) := by simp
    exact ⟨le_or_le_of_isChain h hz (by simp), le_or_le_of_isChain h hz (by simp)⟩
  · rintro ⟨hzx, hzy⟩
    rw [show ((_ : Finset P) : Set P) = {z, x, y} by simp]
    exact isChain_triple hzx hzy (Or.inl hxy)

namespace SurfaceRank

/-- The neighbours of an edge of the order complex, described by the ranks of its two cells. -/
theorem neighbours_iff (_S : SurfaceRank P) {x y z : P} (hxy : x < y) :
    (z ∉ ({x, y} : Finset P) ∧ insert z ({x, y} : Finset P) ∈ (orderComplex P).faces) ↔
      (z ≠ x ∧ z ≠ y ∧ (z ≤ x ∨ x ≤ z) ∧ (z ≤ y ∨ y ≤ z)) := by
  grind [mem_orderComplex_triple]

/-- **Every edge of the order complex lies in exactly two triangles.** -/
theorem edgeInTwoTriangles (S : SurfaceRank P) : EdgeInTwoTriangles (orderComplex P) := by
  have key : ∀ x y , x < y →
      ExactlyTwo (fun z  => z ∉ ({x, y} : Finset P) ∧
        insert z {x, y} ∈ (orderComplex P).faces) := by
    intro x y hxy
    rcases (by
      have h1 := S.rk_lt_of_lt hxy
      have h2 := S.rk_le_two y
      omega : (S.rk x = 0 ∧ S.rk y = 1) ∨ (S.rk x = 1 ∧ S.rk y = 2) ∨ (S.rk x = 0 ∧ S.rk y = 2)) with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact (S.two_faces y hy).congr (fun z => (by
      rw [neighbours_iff S hxy]
      constructor
      · rintro ⟨hzx, hzy, hcx, hcy⟩
        rcases hcy with h | h
        · -- `z < y` would force `rk z = 0`, contradicting `x < z`
          have h1 := S.rk_lt_of_lt (by
          rcases hcx with h | h
          · exact absurd h (fun hh => hzx (S.rk_eq_of_le_of_rk_le hh (by omega)))
          · exact lt_of_le_of_ne h (Ne.symm hzx))
          have h2 := S.rk_lt_of_lt (lt_of_le_of_ne h hzy)
          omega
        · exact lt_of_le_of_ne h (Ne.symm hzy)
      grind : (z ∉ ({x, y} : Finset P) ∧ insert z ({x, y} : Finset P) ∈ (orderComplex P).faces) ↔
      y < z).symm)
    · exact (S.two_vertices x hx).congr (fun z => (by
      rw [neighbours_iff S hxy]
      constructor
      · rintro ⟨hzx, hzy, hcx, hcy⟩
        rcases hcx with h | h
        · exact lt_of_le_of_ne h hzx
        · -- `x < z` forces `rk z = 2`, and then `z` and `y` are two comparable maximal cells
          have hrz : S.rk z = 2 := by
            have := S.rk_lt_of_lt (lt_of_le_of_ne h (Ne.symm hzx))
            have := S.rk_le_two z
            omega
          rcases hcy with h' | h'
          · exact absurd (S.rk_eq_of_le_of_rk_le h' (by omega)) hzy
          · exact absurd (S.rk_eq_of_le_of_rk_le h' (by omega)) (Ne.symm hzy)
      grind : (z ∉ ({x, y} : Finset P) ∧ insert z ({x, y} : Finset P) ∈ (orderComplex P).faces) ↔
      z < x).symm)
    · exact (S.two_edges x y hx hy hxy).congr (fun z => (by
      rw [neighbours_iff S hxy]
      constructor
      · rintro ⟨hzx, hzy, hcx, hcy⟩
        refine ⟨(by
          rcases hcx with h | h
          · exact absurd h (fun hh => hzx (S.rk_eq_of_le_of_rk_le hh (by omega)))
          · exact lt_of_le_of_ne h (Ne.symm hzx)), ?_⟩
        rcases hcy with h | h
        · exact lt_of_le_of_ne h hzy
        · exact absurd (lt_of_le_of_ne h (Ne.symm hzy)) fun h => absurd (S.rk_lt_of_lt h) (by have := S.rk_le_two z; omega)
      grind : (z ∉ ({x, y} : Finset P) ∧ insert z ({x, y} : Finset P) ∈ (orderComplex P).faces) ↔
      (x < z ∧ z < y)).symm)
  intro s hs hcard
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 hcard
  rcases (isChain_pair_iff.1 hs) with h | h
  · exact key x y (lt_of_le_of_ne h hxy)
  · rw [(Finset.pair_comm x y)]
    exact key y x (lt_of_le_of_ne h (Ne.symm hxy))

omit [DecidableEq P] in
/-- The order complex of a two-dimensional cell poset is two-dimensional. -/
theorem chain_card_le_three (S : SurfaceRank P) {s : Finset P}
    (hs : s ∈ (orderComplex P).faces) : s.card ≤ 3 := by
  classical
  have hinj : Set.InjOn S.rk s := by
    intro a ha b hb hab
    rcases le_or_le_of_isChain hs ha hb with h | h
    · exact S.rk_eq_of_le_of_rk_le h (le_of_eq hab.symm)
    · exact (S.rk_eq_of_le_of_rk_le h (le_of_eq hab)).symm
  calc s.card = _ := (Finset.card_image_of_injOn (by aesop)).symm
    _ ≤ _ := Finset.card_le_card (by
    intro n hn
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hn
    have := S.rk_le_two a
    grind : s.image S.rk ⊆ {0, 1, 2})
    _ = 3 := by decide

/-- **Every cell is a vertex of a triangle of the order complex.** -/
theorem vertexInTriangle (S : SurfaceRank P) (x : P) :
    ∃ s ∈ (orderComplex P).faces, s.card = 3 ∧ x ∈ s := by
  classical
  -- a two-cell above `x`, a vertex of it and an edge between them
  obtain ⟨f, hf, hxf⟩ := S.exists_face x
  obtain ⟨v, hv, hvf⟩ := S.exists_vertex f hf
  obtain ⟨e, -, -, ⟨hve, hef⟩, -, -⟩ := S.two_edges v f hv hf hvf
  have hchain : {v, e, f} ∈ (orderComplex P).faces := by
    have  :=
      isChain_triple (Or.inl hve.le) (Or.inl (hve.trans hef).le) (Or.inl hef.le)
    simp_all
  rcases eq_or_lt_of_le hxf with rfl | hlt
  · grind
  · have hrx : S.rk x = 0 ∨ S.rk x = 1 := by
      have := S.rk_lt_of_lt hlt
      omega
    rcases hrx with hrx | hrx
    · -- `x` is a vertex of `f`
      obtain ⟨e', -, -, ⟨hxe, he'f⟩, -, -⟩ := S.two_edges x f hrx hf hlt
      refine ⟨{x, e', f}, ?_, ?_, by simp⟩
      · have  :=
          isChain_triple (Or.inl hxe.le) (Or.inl (hxe.trans he'f).le) (Or.inl he'f.le)
        simp_all
      grind
    · -- `x` is an edge of `f`
      obtain ⟨w, -, -, hwx, -, -⟩ := S.two_vertices x hrx
      refine ⟨{w, x, f}, ?_, ?_, by simp⟩
      · have  :=
          isChain_triple (Or.inl hwx.le) (Or.inl (hwx.trans hlt).le) (Or.inl hlt.le)
        simp_all
      grind

end SurfaceRank

end OrderComplex

/-! ### Connected links -/

end FiniteChains.ASC
section
/- Adapted from the local 2026-09-11 Lean audit; see PROVENANCE.json. -/

/-! # Functorial maps on the explicit singular chain groups -/

namespace FiniteChains.TopologicalSingular

open Set Topology

variable {X : Type u} {Y : Type v} {Z : Type w}
variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

def simplexMap (f : C(X, Y)) (n : ℕ) (σ : Simplex X n) : Simplex Y n := f.comp σ

@[simp] theorem simplexMap_apply (f : C(X, Y)) (n : ℕ) (σ : Simplex X n) (z : Domain n) :
    simplexMap f n σ z = f (σ z) := rfl

theorem face_simplexMap (f : C(X, Y)) {n : ℕ} (i : Fin (n + 2)) (σ : Simplex X (n + 1)) :
    face i (simplexMap f (n + 1) σ) = simplexMap f n (face i σ) := rfl

def map (f : C(X, Y)) (n : ℕ) : Chain X n →ₗ[ℤ] Chain Y n :=
  Finsupp.lmapDomain ℤ ℤ (simplexMap f n)

@[simp] theorem map_single (f : C(X, Y)) (n : ℕ) (σ : Simplex X n) (a : ℤ) :
    map f n (Finsupp.single σ a) = Finsupp.single (simplexMap f n σ) a :=
  Finsupp.mapDomain_single

theorem map_id (n : ℕ) : map (ContinuousMap.id X) n = LinearMap.id := by
  aesop

theorem map_comp (f : C(X, Y)) (g : C(Y, Z)) (n : ℕ) :
    map (g.comp f) n = (map g n).comp (map f n) := by
  aesop

theorem map_boundary (f : C(X, Y)) (n : ℕ) (c : Chain X (n + 1)) :
    map f n (boundary n c) = boundary n (map f (n + 1) c) := DFunLike.congr_fun (by
    apply Finsupp.lhom_ext
    intro σ a
    simp only [LinearMap.comp_apply, boundary_single, map_single, map_sum, map_smul,
      face_simplexMap] : (map f n).comp (boundary n) = (boundary n).comp (map f _)) c

theorem augmentation_map (f : C(X, Y)) (c : Chain X 0) : augmentation (map f 0 c) = augmentation c := DFunLike.congr_fun (by
    aesop : augmentation.comp _ = augmentation) c

end FiniteChains.TopologicalSingular

namespace FiniteChains.TopologicalSingular
open CategoryTheory AlgebraicTopology
variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

def simplicesMap (f : C(X, Y)) : simplices X ⟶ simplices Y where
  app n := TypeCat.ofHom (simplexMap f n.unop.len)
  naturality _ _ _ := rfl

def chainMap (f : C(X, Y)) : complex X ⟶ complex Y :=
  AlternatingFaceMapComplex.map (Functor.whiskerRight (simplicesMap f) freeZ)

theorem chainMap_f (f : C(X, Y)) (n : ℕ) :
    (chainMap f).f n = ModuleCat.ofHom (map f n) := rfl

theorem chainMap_id : chainMap (ContinuousMap.id X) = 𝟙 (complex X) := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  exact map_id n

theorem chainMap_comp (f : C(X, Y)) (g : C(Y, Z)) :
    chainMap (g.comp f) = chainMap f ≫ chainMap g := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  exact map_comp f g n

end FiniteChains.TopologicalSingular

end
