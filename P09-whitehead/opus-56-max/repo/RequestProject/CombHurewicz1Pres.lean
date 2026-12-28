module

public import RequestProject.PresentationDictionary
public import RequestProject.OrderUniversalCocycleReading

@[expose] public noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
namespace FiniteChains.Comb
/-!
# Hurewicz in degree one for a presentation complex

For a two-complex `K` the first homology is `H₁(K) = ker ∂₁ / im ∂₂` and the Hurewicz theorem
in degree one says that it is the abelianization of `π₁(K)`.  For the presentation complex
`K = presComplex ρ` of `⟨x_i | r_j⟩` everything is explicit: `K` has a single vertex, so
`∂₁ = 0` and `C₁ = (α →₀ ℤ)`, the class of an edge loop is the exponent-sum vector of the word
it spells, and `im ∂₂` is spanned by the exponent-sum vectors of the relators.

This file proves the corresponding statement:

* `FiniteChains.Comb.expVec` — the exponent-sum homomorphism `F → (α →₀ ℤ)`, with
  `FiniteChains.Comb.ker_expVec` : its kernel is exactly the commutator subgroup of `F`
  (so `(α →₀ ℤ)` is the abelianization of the free group) and
  `FiniteChains.Comb.expVec_surjective`;
* `FiniteChains.Comb.expVec_pathChain` — the exponent-sum vector of a word is the one-chain
  carried by the corresponding edge loop of `presComplex ρ`;
* `FiniteChains.Comb.bdry1_presComplex` — `∂₁ = 0` and `FiniteChains.Comb.cycles1_pres` —
  every one-chain of `presComplex ρ` is a cycle;
* `FiniteChains.Comb.expVec_mem_range_iff` — **the Hurewicz statement**: a word spells a
  one-boundary exactly when it lies in `R·[F, F]`, that is, exactly when its class in
  `π₁(K) = F/R` lies in the commutator subgroup.
-/

variable {α : Type u} [DecidableEq α] {J : Type u}

/-! ### The exponent-sum homomorphism -/

/-- The exponent-sum vector of a word in the free group. -/
def expVec : FreeGroup α →* Multiplicative (α →₀ ℤ) :=
  FreeGroup.lift fun a => Multiplicative.ofAdd (Finsupp.single a 1)

omit [DecidableEq α] in
@[simp] theorem expVec_of (a : α) :
    expVec (FreeGroup.of a) = Multiplicative.ofAdd (Finsupp.single a 1) := by
  simp [expVec]

omit [DecidableEq α] in
theorem pathChain_append (l l' : List (α × Bool)) :
    pathChain (l ++ l') = pathChain l + pathChain l' := by
  simp [pathChain]

omit [DecidableEq α] in
theorem expVec_single_germ (x : α × Bool) :
    expVec (FreeGroup.mk [x]) = Multiplicative.ofAdd (pathChain [x]) := by
  obtain ⟨a, b⟩ := x
  cases b <;> rfl

omit [DecidableEq α] in
/-- The exponent-sum vector of a word is the one-chain carried by the edge path spelling
it. -/
theorem expVec_pathChain (L : List (α × Bool)) :
    expVec (FreeGroup.mk L) = Multiplicative.ofAdd (pathChain L) := by
  induction L with
  | nil => rfl
  | cons x L ih =>
      rw [show x :: L = [x] ++ L from rfl, ← FreeGroup.mul_mk, map_mul, ih,
        pathChain_append, expVec_single_germ]
      rfl

/-! ### The presentation complex -/

variable (ρ : J → FreeGroup α)

@[simp] theorem bdry1_presComplex (c : α →₀ ℤ) : bdry1 (presComplex ρ) c = 0 := by
  classical
  induction c using Finsupp.induction_linear <;> simp_all [bdry1]

theorem bdry2_pres_single (j : J) :
    bdry2 (presComplex ρ) (Finsupp.single j 1)
      = Multiplicative.toAdd (expVec (ρ j)) := by
  rw [bdry2_single, one_smul]
  conv_rhs => rw [← FreeGroup.mk_toWord (x := ρ j)]
  rw [expVec_pathChain]
  rfl

/-! ### The Hurewicz isomorphism -/

end FiniteChains.Comb
namespace FiniteChains
open MonoidAlgebra
/-!
# The Cockcroft property of a presentation complex

For the two-complex `K` of a finite presentation `⟨x_i (i ∈ α) | r_j (j ∈ J)⟩` the module
`π₂(K)` is the module of Fox cycles

  `{v ∈ ℤ[G]^J : ∑_j v_j · ∂r_j/∂x_i = 0 for every i}`,   `G = π₁(K)`,

(see `RequestProject/UniversalCoverPi2.lean`), and the Hurewicz map `π₂(K) → H₂(K)` is
induced by the augmentation `ℤ[G] → ℤ`, since `H₂(K)` is the kernel of the exponent-sum
matrix `M` acting on `ℤ^J`.  Hence *Cockcroft* — "the Hurewicz map of `K` is zero" — reads,
in the combinatorial model:

  every Fox cycle has zero augmentation   (`FiniteChains.IsCockcroft`).

This file sets up that definition and proves the first instance of it used in Section 3:
an **acyclic** presentation complex is Cockcroft (`FiniteChains.isCockcroft_of_expInjective`),
because the augmentation of a Fox cycle is a vector killed by the exponent-sum matrix.
-/

variable {α : Type*} [Fintype α] [DecidableEq α] {J : Type*} [Fintype J] (ρ : J → FreeGroup α)

/-- The augmentation `ℤ[G] → ℤ` of the group ring of the presented group. -/
abbrev augPres : MonoidAlgebra ℤ (PresGroup ρ) →+* ℤ := augQ _

/-- The entries `M_{ij}` of the exponent-sum matrix of the presentation: the exponent sum of
`x_i` in the relator `r_j`. -/
def expEntry (i : α) (j : J) : ℤ := Multiplicative.toAdd (expSum i (ρ j))

omit [Fintype α] [Fintype J] in
/-- Augmenting the Fox matrix gives the exponent-sum matrix. -/
theorem augPres_foxMatrixPres i j :
    augPres ρ (foxMatrixPres ρ i j) = expEntry ρ i j := by
  have h : foxMatrixPres ρ i j = proj _ _ := rfl
  rw [h, augQ_proj, aug_fox, expEntry]

/-- A **Fox cycle**: an element of `π₂` of the presentation complex, in the coordinates of
`RequestProject/UniversalCoverPi2.lean`. -/
def IsFoxCycle (v : J → MonoidAlgebra ℤ (PresGroup ρ)) : Prop :=
  ∀ i : α, ∑ j, v j * foxMatrixPres ρ i j = 0

/-- **The Cockcroft property.**  The Hurewicz map of the presentation complex is zero: every
Fox cycle (i.e. every element of `π₂`) has zero augmentation in every coordinate. -/
def IsCockcroft : Prop :=
  ∀ v : J → MonoidAlgebra ℤ _, IsFoxCycle ρ v → ∀ j, augPres ρ (v j) = 0

end FiniteChains
namespace FiniteChains
open MonoidAlgebra
/-!
# Adding one generator and one relator: no new elements of `π₂`

Rule 1 of the structural operation `T` of Section 3.3 replaces an extra generator `z` by a
commutator `[a_z,b_z]`.  The paper performs this in three steps: freely adjoin `b_z`, adjoin
`a_z` together with the relator `a_z b_z a_z^{-1} = z b_z` (an HNN extension along infinite
cyclic subgroups), and finally eliminate `z` by the defining relation.  What the paper needs
of these steps is the generation statement (3.3): the second homotopy group of the enlarged
complex is generated, over the group ring of the enlarged group, by the image of the old one.

This file proves the combinatorial heart of that statement for a one-generator,
one-relator extension of a presentation.  In the model of
`RequestProject/UniversalCoverPi2.lean`, `π₂` of a presentation complex is the module of Fox
cycles, and the result is:

* `FiniteChains.extCycle_new_eq_zero` — a Fox cycle of the extended presentation has
  coefficient `0` on the new two-cell, as soon as the Fox derivative of the new relator with
  respect to the new generator is right-regular in the group ring;
* `FiniteChains.extCycle_old` — consequently its remaining coefficients form a Fox cycle of
  the *old* Fox matrix, read in the group ring of the enlarged group.

The two cases used in the paper are covered by the two regularity criteria proved here:

* `FiniteChains.foxNew_tietze` — for a defining relator `z = s` the derivative is `1`
  (elimination of the pairs `z = [a_z,b_z]`, a Tietze transformation);
* `FiniteChains.foxNew_hnn` and `FiniteChains.mul_one_sub_single_eq_zero` — for a stable
  letter relator `z u z^{-1} = v` the derivative is `1 - v`, which is right-regular exactly
  by the argument that `v` has infinite order (the hypothesis of the HNN step).

Thus, in the combinatorial model, the two extension steps of rule 1 create no new elements
of `π₂` at all: every Fox cycle of the enlarged presentation is a Fox cycle of the old
presentation with coefficients in the bigger group ring.
-/

section Regular

variable {k G : Type*} [Ring k] [Group G]

/-- **`1 - t` is right-regular when `t` has infinite order.**  If `x (1 - t) = 0` then `x` is
invariant under right translation by `t`, so its support is a union of infinite `t`-orbits,
hence empty.  This is the algebraic form of the paper's remark that the associated elements
of the HNN extension have infinite order. -/
theorem mul_one_sub_single_eq_zero  (ht : ¬ IsOfFinOrder t)
    (x : MonoidAlgebra k G) (hx : x * (1 - single t 1) = 0) : x = 0 := by
  have hstep : ∀ h , x.coeff h = x.coeff (h * t⁻¹) := by
    intro h
    have hxt  := (sub_eq_zero.mp (by simpa [mul_sub] using hx)).symm
    simpa using (DFunLike.congr_fun (congrArg (fun f  => f.coeff) hxt) h).symm
  by_contra hne
  obtain ⟨g, hg⟩ : ∃ g, x.coeff g ≠ 0 := by
    by_contra hall
    push_neg at hall
    exact hne (MonoidAlgebra.coeff_injective (Finsupp.ext hall))
  have key : ∀ n , x.coeff (g * (t ^ n)⁻¹) ≠ 0 := by
    intro n
    induction n with
    | zero => simpa using hg
    | succ m ih =>
        have hrw : g * (t ^ (m + 1))⁻¹ = g * (t ^ m)⁻¹ * t⁻¹ := by group
        grind
  exact (Set.infinite_range_of_injective (by
    intro a b hab
    simp   at hab
    exact injective_pow_iff_not_isOfFinOrder.mpr ht hab)) (Set.Finite.subset x.coeff.support.finite_toSet (by
    grind : Set.range (fun n  => g * _⁻¹) ⊆ x.coeff.support))

end Regular

variable {α : Type u} [Fintype α] [DecidableEq α] {J : Type u} [Fintype J] [DecidableEq J]
variable (ρ : J → FreeGroup α) (w₀ : FreeGroup (Option α))

/-! ### The two relators used in rule 1 -/

/-!
# Generation of `π₂` over the enlarged group ring (equation (3.3) for one extension step)

Lemma 3.9 of the paper rests on the generation statement

  `π₂(T(P)) = ℤ[G(T(P))] · η_{P*} π₂(P)`,                                        (3.3)

and Proposition 3.11 repeats the same argument downstairs.  In the combinatorial model `π₂`
is the module of Fox cycles, and this file proves (3.3) for one step of the construction —
adjoining a single generator together with a single relator — from the two ingredients
established separately:

* `RequestProject/Pi2Extension.lean`: a Fox cycle of the enlarged presentation is zero on the
  new two-cell and is a Fox cycle of the *old* Fox matrix, read in the enlarged group ring;
* `RequestProject/BaseChangeCycles.lean`: cycles of a matrix with entries in the group ring of
  a subgroup are generated, over the big group ring, by cycles over the subgroup ring.

The subgroup in question is the image of the old fundamental group, so the second ingredient
applies as soon as that image is a faithful copy of the old group — exactly the HNN normal
form statement quoted in the paper (`RequestProject/HNNEmbedding.lean`) in the case of the
stable-letter extension, and a triviality for the Tietze step.

The main results are `FiniteChains.extCycle_mem_span` (the general step) and its two
instances `FiniteChains.extCycle_tietze_span`, `FiniteChains.extCycle_hnn_span`.
-/

/-!
# Structural maps with the generation property, and their composites

Lemma 3.9 of the paper states the generation equation

  `π₂(T(P)) = ℤ[G(T(P))] · η_{P*} π₂(P)`                                          (3.3)

for the operation `T`, and then *composes*: `T` is a finite sequence of elementary moves
(rules 1–3), each of which has the generation property, and the paper concludes with
"Composing proves (3.3)".  The two consequences drawn from (3.3) are also formal:
Cockcroftness is inherited by the target, and a map which is zero on `π₂` upstairs stays
zero on `π₂` after applying `T`.

This file isolates that formal layer.  A **structural map** `PresMor ρ ρ'` between two
presentations is a homomorphism of the presented groups together with the induced map of
two-chains, semilinear over it and carrying Fox cycles to Fox cycles and zero augmentations
to zero augmentations.  `FiniteChains.Generates` is equation (3.3) for such a map.  The
results are:

* `FiniteChains.Generates.comp` — the generation property is stable under composition,
  which is exactly the step "composing proves (3.3)";
* `FiniteChains.isCockcroft_of_generates` — a structural map with the generation property
  transports the Cockcroft property (`P` Cockcroft ⟹ `T(P)` Cockcroft);
* `FiniteChains.cells_eq_zero_of_generates` — the last paragraph of Lemma 3.9: for a
  commuting square `T(j) ∘ η_P = η_{P'} ∘ j`, if `j` is zero on `π₂` and (3.3) holds for
  `η_P`, then `T(j)` is zero on all of `π₂(T(P))`.

The elementary move of rule 1 is packaged as a `PresMor` in
`RequestProject/GenerationIterate.lean`, where the composite of finitely many moves is
treated.
-/

section

variable {α J α' J' α'' J'' : Type u}
  [Fintype α] [DecidableEq α] [Fintype J]
  [Fintype α'] [DecidableEq α'] [Fintype J']
  [Fintype α''] [DecidableEq α''] [Fintype J'']

/-- A **structural map** between presentation complexes: the induced homomorphism of
fundamental groups together with the induced map on two-chains of the universal covers.
The map on chains is additive, semilinear over the group homomorphism, carries Fox cycles
(elements of `π₂`) to Fox cycles, and carries chains with zero augmentation to chains with
zero augmentation (naturality of the Hurewicz map). -/
structure PresMor (ρ : J → FreeGroup α) (ρ' : J' → FreeGroup α') where
  /-- The induced map of fundamental groups. -/
  hom : PresGroup ρ →* PresGroup ρ'
  /-- The induced map of two-chains. -/
  cells : (J → MonoidAlgebra ℤ (PresGroup ρ)) → J' → MonoidAlgebra ℤ (PresGroup ρ')
  cells_add : ∀ y z, cells (y + z) = cells y + cells z
  cells_smul : ∀ c y,
    cells (c • y) = MonoidAlgebra.mapDomainRingHom ℤ hom c • cells y
  /-- The map carries `π₂` into `π₂`. -/
  cells_cycle : ∀ y, IsFoxCycle ρ y → IsFoxCycle ρ' (cells y)
  /-- Naturality of the Hurewicz map: zero augmentations go to zero augmentations. -/
  cells_aug : ∀ y, (∀ j, augPres ρ (y j) = 0) → ∀ j', augPres ρ' (cells y j') = 0

namespace PresMor

variable {ρ : J → FreeGroup α} {ρ' : J' → FreeGroup α'} {ρ'' : J'' → FreeGroup α''}

omit [Fintype α] [Fintype α'] in
@[simp] theorem cells_zero (f : PresMor ρ ρ') : f.cells 0 = 0 := by
  have h := f.cells_smul 0 0
  simp_all

omit [Fintype α] [DecidableEq α] [Fintype J] [Fintype α'] [DecidableEq α'] [Fintype J']
  [Fintype α''] [DecidableEq α''] [Fintype J''] in
/-- Pushing coefficients along a composite of group homomorphisms. -/
theorem mapDomainRingHom_comp (g : PresGroup ρ' →* PresGroup ρ'') f
    (c : MonoidAlgebra ℤ (PresGroup ρ)) :
    MonoidAlgebra.mapDomainRingHom ℤ (g.comp f) c
      = MonoidAlgebra.mapDomainRingHom ℤ g (MonoidAlgebra.mapDomainRingHom ℤ f c) := by
  simp

end PresMor

variable {ρ : J → FreeGroup α} {ρ' : J' → FreeGroup α'} {ρ'' : J'' → FreeGroup α''}

end

/-!
# From the homology of the double mapping cylinder to equation (3.3)

`RequestProject/BlockGeneration.lean` proves, for the equivariant chain model of the double
mapping cylinder, that the two-cycles of the cancelled two-complex are spanned over
`ℤ[π₁(W)]` by the cancelled images of the two-cycles of the chosen copy of `X`.  Property
(B2) is stated in the language of presentations: for the structural map `f : E → E'` of the
substitution (3.4),

  `π₂(E') = ℤ[G(E')] · f_* π₂(E)`,

i.e. every **Fox cycle** of `E'` is a `ℤ[G(E')]`-combination of images of Fox cycles of `E`
(`FiniteChains.Generates`).  This file proves that the two statements agree: the surjectivity
obtained from the relative homology *is* the generation of all Fox cycles by the images of
the old ones.

* `FiniteChains.foxBdry` — the Fox boundary of a presentation as a map of `ℤ[G]`-modules, and
  `FiniteChains.isFoxCycle_iff_foxBdry_eq_zero`: Fox cycles are exactly its kernel, so the
  two-chains of the universal cover of a presentation complex form a chain complex in the
  sense used by the homological lemmas;
* `FiniteChains.generates_of_block_chain_model` — **the passage to presentations**: given the
  chain model of the double mapping cylinder for the substitution, the vanishing of
  `H₂(W̃, U)`, the transitive deck action on the components of `U` and the identification of
  the cancelled images with the images of the structural map, equation (3.3) holds for that
  structural map.

As everywhere in this part of the development, the single geometric input that is not proved
is the vanishing `H₂(W̃, U) = 0`, which the paper obtains from the cubical curvature criterion
for the collapsed space `V`.
-/

section FoxBoundary

variable {α J : Type u} [DecidableEq α] [Fintype J] (ρ : J → FreeGroup α)

end FoxBoundary

section Bridge

variable {α J α' J' : Type u}
  [DecidableEq α] [Fintype J] [Fintype α'] [DecidableEq α'] [Fintype J']
  {ρ : J → FreeGroup α} {ρ' : J' → FreeGroup α'}

variable {ι : Type*} {A₂ A₁ Q Q₃ Q₂ Q₁ B₃ : Type*}
  [AddCommGroup A₂] [Module (MonoidAlgebra ℤ (PresGroup ρ')) A₂]
  [AddCommGroup A₁] [Module (MonoidAlgebra ℤ (PresGroup ρ')) A₁]
  [AddCommGroup Q] [Module (MonoidAlgebra ℤ (PresGroup ρ')) Q]
  [AddCommGroup B₃] [Module (MonoidAlgebra ℤ (PresGroup ρ')) B₃]
  [AddCommGroup Q₃] [Module (MonoidAlgebra ℤ (PresGroup ρ')) Q₃]
  [AddCommGroup Q₂] [Module (MonoidAlgebra ℤ (PresGroup ρ')) Q₂]
  [AddCommGroup Q₁] [Module (MonoidAlgebra ℤ (PresGroup ρ')) Q₁]

end Bridge

end FiniteChains
namespace FiniteChains
open MonoidAlgebra
/-!
# The two extension steps of rule 1 really do contain the old group

`RequestProject/Pi2Generation.lean` proves the generation statement (3.3) for a
one-generator, one-relator extension from two hypotheses: right-regularity of the Fox
derivative of the new relator, and injectivity of the induced map of fundamental groups.
This file discharges the second hypothesis for the two extensions used in rule 1 of
Section 3.4.

* `FiniteChains.extHom_tietze_injective` — for the defining relator `z = s` the map of
  fundamental groups is injective (it is in fact an isomorphism, with the explicit retraction
  `FiniteChains.tietzeRetract`);
* `FiniteChains.extHom_hnn_injective` — for the stable-letter relator `z u z^{-1} = v` the map
  is injective whenever the images of `u` and `v` have infinite order, because the enlarged
  presentation maps onto the HNN extension identifying the two infinite cyclic subgroups,
  and the base group of an HNN extension embeds into it (Serre's normal form theorem, see
  `RequestProject/HNNEmbedding.lean`).

Consequently the two generation statements
`FiniteChains.extCycle_tietze_span_of` and `FiniteChains.extCycle_hnn_span_of` hold with no
hypothesis on the fundamental groups at all.
-/

variable {α : Type u} [Fintype α] [DecidableEq α] {J : Type u} [Fintype J] [DecidableEq J]
variable (ρ : J → FreeGroup α)

/-! ### The Tietze step -/

section Tietze

variable (s : FreeGroup α)

end Tietze

/-! ### The stable-letter step -/

section HNN

variable (u v : FreeGroup α)
  (hu : ¬ IsOfFinOrder (QuotientGroup.mk u : PresGroup ρ))
  (hv : ¬ IsOfFinOrder (QuotientGroup.mk v : PresGroup ρ))

end HNN

/-! ### The generation statements without hypotheses on the fundamental groups -/

end FiniteChains
namespace FiniteChains
open MonoidAlgebra
/-!
# The extension steps of rule 1 preserve the Cockcroft property

Lemma 3.9 concludes, from the generation statement (3.3), that the operation `T` preserves
Cockcroftness: "If `P` is Cockcroft, Hurewicz kills each structural image, by naturality, and
each translate, since the fundamental-group action becomes trivial in ordinary homology."

In the combinatorial model the Hurewicz map is the augmentation `ℤ[G] → ℤ` applied to each
coordinate of a Fox cycle (`RequestProject/Cockcroft.lean`), so the argument becomes: the
augmentation of a `ℤ[G']`-combination of images of Fox cycles of `P` is the corresponding
integer combination of the augmentations of those cycles, hence zero.  Together with
`RequestProject/Pi2Generation.lean` this proves, for the two extensions used in rule 1:

* `FiniteChains.isCockcroft_extRel` — the enlarged presentation is Cockcroft whenever the old
  one is;
* `FiniteChains.isCockcroft_tietze`, `FiniteChains.isCockcroft_hnn` — the two instances, with
  no hypothesis on the fundamental groups beyond the infinite-order condition of the paper.
-/

variable {α : Type u} [Fintype α] [DecidableEq α] {J : Type u} [Fintype J] [DecidableEq J]
variable (ρ : J → FreeGroup α) (w₀ : FreeGroup (Option α))

omit [Fintype α] [DecidableEq α] [Fintype J] [DecidableEq J] in
/-- The augmentation is unchanged by pushing coefficients along a homomorphism of groups. -/
theorem augQ_mapDomain {G G' : Type*} [Group G] [Group G'] (f : G →* G')
    x :
    (MonoidAlgebra.lift ℤ ℤ G' 1).toRingHom (MonoidAlgebra.mapDomainRingHom ℤ f x)
      = (MonoidAlgebra.lift ℤ ℤ G 1).toRingHom x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single g m =>
      simp

/-!
# The composite operation: finitely many moves of rule 1

The operation `T` of Section 3.4 is a *finite sequence* of elementary moves, and the paper
finishes the proof of the generation equation (3.3) with the words "Composing proves (3.3)".
This file carries that out for the moves of rule 1 (one new generator together with one new
relator at a time), on top of the formal layer of `RequestProject/GenerationStep.lean`.

* `FiniteChains.extMor` — one elementary move, packaged as a structural map `PresMor`: the
  induced map of fundamental groups is `η_P`, and the induced map on two-chains pads a chain
  of the old presentation with `0` on the new two-cell.
* `FiniteChains.generates_extMor` — equation (3.3) for one move, under the two hypotheses of
  the paper (right regularity of the Fox derivative of the new relator with respect to the
  new generator, and injectivity of `η_{P*}` on fundamental groups).
* `FiniteChains.iterPres` — the presentation obtained after `n` moves, and
  `FiniteChains.iterMor` the composite structural map `P → T^n(P)`.
* `FiniteChains.generates_iterMor` — **equation (3.3) for the composite operation**.
* `FiniteChains.isCockcroft_iterPres` — the composite operation preserves Cockcroftness.
* `FiniteChains.cells_iterMor_eq_zero` — and it preserves zero maps on `π₂`: for a commuting
  square over the composite, a map which is zero on `π₂` upstairs induces zero on the whole
  of `π₂` of the transformed complex.
-/

section OneStep

variable {α : Type u} [Fintype α] [DecidableEq α] {J : Type u} [Fintype J] [DecidableEq J]
variable (ρ : J → FreeGroup α) (w₀ : FreeGroup (Option α))

end OneStep

/-! ### Iterating the elementary move -/

/-- The generators (resp. two-cells) after `n` moves: `n` new names are adjoined one at a
time. -/
abbrev optIter (α : Type u) : ℕ → Type u
  | 0 => α
  | n + 1 => Option (optIter α n)

instance optIterFintype α [Fintype α] : ∀ n, Fintype (optIter α n)
  | 0 => ‹Fintype α›
  | n + 1 => @instFintypeOption _ (optIterFintype α n)

instance optIterDecidableEq α [DecidableEq α] : ∀ n, DecidableEq (optIter α n)
  | 0 => ‹DecidableEq α›
  | n + 1 => fun a b => @Option.instDecidableEq _ (optIterDecidableEq α n) a b

section Iterate

variable {α : Type u} [Fintype α] [DecidableEq α] {J : Type u} [Fintype J] [DecidableEq J]
variable (ρ : J → FreeGroup α) (w : ∀ n : ℕ, FreeGroup (Option (optIter α n)))

end Iterate

end FiniteChains
namespace FiniteChains
open MonoidAlgebra
/-!
# Cockcroft complexes and two-dimensional extensions killing `π₂`

The introduction of the paper records the following characterization: a connected
two-complex `K` admits at least one two-dimensional extension inducing zero on `π₂` if and
only if `K` is Cockcroft.  The argument given there is:

* for an inclusion `i : K ⊂ L` of two-complexes the map `H₂(i)` is injective, since there
  are no three-cells; hence `π₂(i) = 0` forces the Hurewicz map of `K` to vanish;
* conversely, attaching disks along a generating set of `π₁(K)` produces a simply connected
  `L`, and the inclusion is then zero on `π₂`.

This file proves both halves in the combinatorial model of the project, for a complex of a
finite presentation: `π₂` is the module of Fox cycles, the Hurewicz map is the augmentation
(see `RequestProject/Cockcroft.lean`), and an extension is a presentation containing the
generators and the two-cells of `K`, with the old cells attached along the old words.

The result is `FiniteChains.isCockcroft_iff_nonempty_zeroPi2Ext`: the presentation complex
of `ρ` is Cockcroft if and only if it admits a two-dimensional extension which is zero on
`π₂`.  The extension produced in the proof is the one from the paper: adjoin one disk along
each generator.
-/

variable {α J : Type u} [Fintype α] [DecidableEq α] [Fintype J]

/-! ### The condition "zero on `π₂`" in cellular form -/

/-! ### The capped extension: adjoin a disk along every generator -/

end FiniteChains
namespace FiniteChains.BlockMor
open MonoidAlgebra
/-!
# Rule 3 as a structural map

`RequestProject/BlockSubstitutionPi1.lean` computes the fundamental group of the substituted
presentation (3.4) of rule 3.  This file produces the *structural map* of rule 3 in the sense
of `RequestProject/GenerationStep.lean`, i.e. it equips the substitution with its induced map
on the two-chains of the universal covers and proves that this map is semilinear, carries Fox
cycles to Fox cycles and preserves zero augmentations.  After that, rule 3 enters the
composite operation `T` on exactly the same footing as rules 1 and 2: `Generates.comp`,
`isCockcroft_of_generates` and `cells_eq_zero_of_generates` apply to it verbatim, and the
*only* thing that the block still has to supply is the generation property (B2) itself.

The set-up is the indexed form of (3.4).  The source presentation is
`ρ : Option J → FreeGroup α`, where `ρ none = r` is the replaced entry and the `ρ (some j)`
are the retained ones; the target is

  `substPres ρ bsub : J ⊕ M → FreeGroup (α ⊕ Z)`,
  `inl j ↦ r_j` (read in the larger free group),  `inr m ↦ β_m(u, v, Z)`.

Two things are assumed, and both are the algebraic shadow of the chosen filling of (B1):

* `hfill` — the replaced relator `r` dies in the group of (3.4).  This is proved from the
  filling in `FiniteChains.BlockSubst.mk_map_inl_relator_eq_one`;
* the two-chain `c : M → ℤ[G']` carried by the filling, whose cellular boundary is the
  boundary of the replaced two-cell (`hbdry_base`) and which involves no internal generator
  in a spurious way (`hbdry_int`).  In the pushout of the paper this chain is the image of
  the fundamental class of `Σ_q` under `b_q`.

Nothing here assumes anything about the block beyond these identities; in particular the
generation property (B2) is *not* proved, and by
`FiniteChains.BlockSubst.baseHom_not_injective` it cannot be, from presentations alone.
-/

variable {α Z J M : Type u}

/-- The substituted presentation (3.4) in indexed form: the retained relators, read in the
free group on the old and the internal generators, together with the substituted block
relators. -/
def substPres (ρ : Option J → FreeGroup α) (bsub : M → FreeGroup (α ⊕ Z)) :
    J ⊕ M → FreeGroup (α ⊕ Z) :=
  Sum.elim (fun j => FreeGroup.map Sum.inl (ρ (some j))) bsub

@[simp] theorem substPres_inl ρ (bsub : M → FreeGroup (α ⊕ Z))
    (j : J) : substPres ρ bsub (Sum.inl j) = FreeGroup.map Sum.inl (ρ (some j)) := rfl

@[simp] theorem substPres_inr (ρ : Option J → FreeGroup α) (bsub : M → FreeGroup (α ⊕ Z))
    m : substPres ρ bsub (Sum.inr m) = bsub m := rfl

variable (ρ : Option J → FreeGroup α) (bsub : M → FreeGroup (α ⊕ Z))

/-- The hypothesis supplied by the filling of (B1): the replaced relator is a consequence of
the relators of (3.4). -/
abbrev Filled : Prop :=
  FreeGroup.map (Sum.inl ) (ρ none) ∈ Subgroup.normalClosure (Set.range (substPres ρ bsub))

variable (hfill : Filled ρ bsub)

section Fox

variable [Fintype α] [DecidableEq α] [Fintype Z] [DecidableEq Z]
  [Fintype J] [DecidableEq J] [Fintype M] [DecidableEq M]

/-! ### Naturality of the Fox matrix -/

/-! ### The structural map on two-chains -/

variable (c : M → MonoidAlgebra ℤ (PresGroup (substPres ρ bsub)))

variable {ρ bsub hfill c}

variable (ρ bsub hfill c)

/-! ### The hypotheses are satisfiable

The data assumed above do occur: the *trivial block*, whose single relator is the replaced
one and whose filling chain is the corresponding single two-cell, satisfies them.  (It is of
course not a surface block: it has no internal generators and does not change the
presentation.  The point of the example is only that `IsFilling` is not vacuous.) -/

section Trivial

end Trivial

end Fox

end FiniteChains.BlockMor
namespace FiniteChains.BlockFamily
open MonoidAlgebra
/-!
# Rule 3 for a family of simultaneously replaced entries

`RequestProject/BlockSubstitutionMor.lean` formalises the substitution of one block for one
labelled relator entry (`FiniteChains.BlockMor.substMor`).  The article's property (B2) is
stated for an **arbitrary family** of labelled entries replaced at the same time, each by its
own block with its own copy of the internal generators; the family form is what rule 3 uses,
because rule 3 replaces all extra entries of a presentation simultaneously.

This file carries out that generalisation.  The source presentation is written as

  `ρ : Jr ⊕ Sx → FreeGroup α`,

the entries indexed by `Sx` being the ones that are replaced and the entries indexed by `Jr`
the retained ones (every family of labelled entries of a presentation is of this shape after
reindexing).  For each `s : Sx` a block is given by its own set `Zt s` of internal generators
and its own set `Mt s` of relator entries,

  `bsub s : Mt s → FreeGroup (α ⊕ Zt s)`,

and the substituted presentation of the article, equation (3.4) in its simultaneous form, is

  `substPresF ρ bsub : Jr ⊕ (Σ s, Mt s) → FreeGroup (α ⊕ (Σ s, Zt s))`.

What is proved here is that this simultaneous substitution is a *structural map* in the sense
of `RequestProject/GenerationStep.lean`:

* `FiniteChains.BlockFamily.substHomF` — the induced homomorphism of fundamental groups,
  available as soon as every replaced relator dies in the substituted presentation
  (`FiniteChains.BlockFamily.FilledF`, the algebraic shadow of the chosen surface fillings
  of (B1));
* `FiniteChains.BlockFamily.cellsF` — the induced map on the two-chains of the universal
  covers: a retained two-cell keeps its coefficient, and the coefficient of a replaced
  two-cell is spread over its own block along that block's filling chain `c s`;
* `FiniteChains.BlockFamily.substMorF` — the two together form a `FiniteChains.PresMor`:
  the map is additive and semilinear, carries Fox cycles to Fox cycles and preserves zero
  augmentations.

As in the one-entry case, nothing here proves property (B2) itself: that is the subject of
`RequestProject/BlockFamilyChainModel.lean`, where the chain model of the double mapping
cylinder of the whole family is built over this structural map.

Since the ambient framework of the project is that of finite presentations (the Fox boundary
is a finite sum over the relator entries), `Sx` is a finite index type here; within a finite
presentation an arbitrary set of labelled entries is of this form.
-/

variable {α Jr Sx : Type u} {Zt Mt : Sx → Type u}

/-- The generators used by the block substituted at the entry `s`: the old generators
together with the copy `Zt s` of the internal generators belonging to `s`. -/
def genEmb s : α ⊕ Zt s → α ⊕ Σ s : Sx, Zt s :=
  Sum.map id fun z => ⟨s, z⟩

@[simp] theorem genEmb_inl s (i : α) :
    genEmb (Zt := Zt) s (Sum.inl i) = Sum.inl i := rfl

@[simp] theorem genEmb_inr s (z : Zt s) :
    genEmb (α := α) s (Sum.inr z) = Sum.inr ⟨s, z⟩ := rfl

theorem genEmb_injective s : Function.Injective (genEmb (α := α) (Zt := Zt) s) := by
  rintro (i | z) (i' | z') h
  all_goals simp_all

variable (ρ : Jr ⊕ Sx → FreeGroup α) (bsub : ∀ s : Sx, Mt s → FreeGroup (α ⊕ Zt s))

/-- **The simultaneous substitution (3.4).**  The retained relators, read in the free group
on the old generators and all the new internal generators, together with the relators of the
blocks substituted at the entries of `Sx`. -/
def substPresF : Jr ⊕ (Σ s : Sx, Mt s) → FreeGroup (α ⊕ Σ s : Sx, Zt s) :=
  Sum.elim (fun j => FreeGroup.map Sum.inl (ρ (Sum.inl j)))
    fun p => FreeGroup.map (genEmb p.1) (bsub p.1 p.2)

@[simp] theorem substPresF_inl j :
    substPresF ρ bsub (Sum.inl j) = FreeGroup.map Sum.inl (ρ (Sum.inl j)) := rfl

@[simp] theorem substPresF_inr p :
    substPresF ρ bsub (Sum.inr p) = FreeGroup.map (genEmb p.1) (bsub p.1 p.2) := rfl

/-- The hypothesis supplied by the chosen fillings of (B1): every replaced relator is a
consequence of the relators of the substituted presentation. -/
abbrev FilledF : Prop := ∀ s : Sx,
  FreeGroup.map (Sum.inl ) (ρ (Sum.inr s))
    ∈ Subgroup.normalClosure (Set.range (substPresF ρ bsub))

/-- **The structural map on fundamental groups** of the simultaneous substitution. -/
def substHomF (hfill : FilledF ρ bsub) : PresGroup ρ →* PresGroup (substPresF ρ bsub) :=
  QuotientGroup.lift _
    ((QuotientGroup.mk' _).comp
      (FreeGroup.map (Sum.inl )))
    (by
      refine Subgroup.normalClosure_le_normal ?_
      rintro _ ⟨k, rfl⟩
      cases k with
      | inl j =>
          exact (QuotientGroup.eq_one_iff _).2
            (Subgroup.subset_normalClosure ⟨Sum.inl j, rfl⟩)
      | inr s => aesop)

variable (hfill : FilledF ρ bsub)

@[simp] theorem substHomF_mk w :
    substHomF ρ bsub hfill (QuotientGroup.mk w) =
      QuotientGroup.mk (FreeGroup.map (Sum.inl ) w) := rfl

/-- The coefficient homomorphism of the structural map. -/
def coeffF : MonoidAlgebra ℤ (PresGroup ρ) →+*
    MonoidAlgebra ℤ (PresGroup (substPresF ρ bsub)) :=
  MonoidAlgebra.mapDomainRingHom ℤ (substHomF ρ bsub hfill)

section Fox

variable [Fintype α] [DecidableEq α] [Fintype Jr] [DecidableEq Jr]
  [Fintype Sx] [DecidableEq Sx]
  [∀ s, Fintype (Zt s)] [∀ s, DecidableEq (Zt s)] [∀ s, Fintype (Mt s)]

omit [Fintype α] [DecidableEq α] [Fintype Jr] [DecidableEq Jr] [Fintype Sx] [DecidableEq Sx]
  [∀ s, Fintype (Zt s)] [∀ s, DecidableEq _] [∀ s, Fintype _] in
theorem coeffF_quotRingHom (x : FreeGroupRing α) :
    coeffF ρ bsub hfill (quotRingHom ℤ _ x)
      = quotRingHom ℤ _
          (freeRingMap (Sum.inl ) x) := by
  show MonoidAlgebra.mapDomainRingHom ℤ _
      (MonoidAlgebra.mapDomainRingHom ℤ _ x)
    = MonoidAlgebra.mapDomainRingHom ℤ _
        (MonoidAlgebra.mapDomainRingHom ℤ
          _ x)
  rw [mapDomainRingHom_comp_apply, mapDomainRingHom_comp_apply]
  congr 1

omit [Fintype α] [Fintype Jr] [DecidableEq Jr] [Fintype Sx] [∀ s, Fintype (Zt s)]
  [∀ s, Fintype _] in
/-- **A retained relator contributes the old Fox matrix.** -/
theorem foxMatrix_inl_inl i j :
    foxMatrixPres _ (Sum.inl i) (Sum.inl j)
      = coeffF ρ bsub hfill (foxMatrixPres ρ i (Sum.inl j)) := by
  show quotRingHom ℤ _
      _
    = coeffF ρ bsub hfill (quotRingHom ℤ _ _)
  rw [coeffF_quotRingHom, substPresF_inl, fox_map Sum.inl Sum.inl_injective]

omit [Fintype α] [Fintype Jr] [DecidableEq Jr] [Fintype Sx] [∀ s, Fintype (Zt s)]
  [∀ s, Fintype _] in
/-- **A retained relator has no derivative in an internal generator.** -/
theorem foxMatrix_inr_inl w j :
    foxMatrixPres (substPresF ρ bsub) (Sum.inr w) (Sum.inl j) = 0 := by
  show quotRingHom ℤ _
      _ = 0
  rw [substPresF_inl, fox_map_of_not_mem_range Sum.inl fun i => Sum.inr_ne_inl, map_zero]

omit [Fintype α] [Fintype Jr] [DecidableEq Jr] [Fintype Sx] [∀ s, Fintype (Zt s)]
  [∀ s, Fintype (Mt s)] in
/-- **A block relator has no derivative in the internal generators of another block.**  This
is what makes the simultaneous replacement of a whole family behave like a single one: the
blocks do not interfere. -/
theorem foxMatrix_inr_inr_of_ne {s s' : Sx} (hs : s ≠ s') (z : Zt s') (m : Mt s) :
    foxMatrixPres (substPresF ρ bsub) (Sum.inr ⟨s', z⟩) (Sum.inr ⟨s, m⟩) = 0 := by
  show quotRingHom ℤ _
      _ = 0
  rw [substPresF_inr,
    fox_map_of_not_mem_range _ fun x => by
      aesop, map_zero]

/-! ### The structural map on two-chains -/

variable (c : ∀ s : Sx, Mt s → MonoidAlgebra ℤ (PresGroup (substPresF ρ bsub)))

/-- The map on two-chains induced by the simultaneous substitution: a retained two-cell keeps
its coefficient, the coefficient of the two-cell replaced at `s` is spread over the block at
`s` along the filling chain `c s`. -/
def cellsF (y : Jr ⊕ Sx → MonoidAlgebra ℤ (PresGroup ρ)) :
    Jr ⊕ (Σ s : Sx, Mt s) → MonoidAlgebra ℤ (PresGroup (substPresF ρ bsub)) :=
  Sum.elim (fun j => coeffF ρ bsub hfill (y (Sum.inl j)))
    fun p => coeffF ρ bsub hfill (y (Sum.inr p.1)) * c p.1 p.2

omit [Fintype α] [DecidableEq α] [Fintype Jr] [DecidableEq Jr] [Fintype Sx] [DecidableEq Sx]
  [∀ s, Fintype (Zt s)] [∀ s, DecidableEq _] [∀ s, Fintype _] in
@[simp] theorem cellsF_inl y j :
    cellsF ρ bsub hfill c y (Sum.inl j) = coeffF ρ bsub hfill (y (Sum.inl j)) := rfl

omit [Fintype α] [DecidableEq α] [Fintype Jr] [DecidableEq Jr] [Fintype Sx] [DecidableEq Sx]
  [∀ s, Fintype (Zt s)] [∀ s, DecidableEq _] [∀ s, Fintype _] in
@[simp] theorem cellsF_inr y
    p :
    cellsF ρ bsub hfill c y (Sum.inr p)
      = coeffF ρ bsub hfill (y (Sum.inr p.1)) * c p.1 p.2 := rfl

omit [Fintype α] [DecidableEq α] [Fintype Jr] [DecidableEq Jr] [Fintype Sx] [DecidableEq Sx]
  [∀ s, Fintype (Zt s)] [∀ s, DecidableEq _] [∀ s, Fintype _] in
theorem cellsF_add y y' :
    cellsF ρ bsub hfill c (y + y') = cellsF ρ bsub hfill c y + cellsF ρ bsub hfill c y' := by
  funext k
  aesop

omit [Fintype α] [DecidableEq α] [Fintype Jr] [DecidableEq Jr] [Fintype Sx] [DecidableEq Sx]
  [∀ s, Fintype (Zt s)] [∀ s, DecidableEq _] [∀ s, Fintype _] in
theorem cellsF_smul x
    y :
    cellsF ρ bsub hfill c (x • y)
      = coeffF ρ bsub hfill x • cellsF ρ bsub hfill c y := by
  funext k
  cases k with
  | inl j =>
      simp
  | inr p =>
      show coeffF ρ bsub hfill (x * _) * c p.1 p.2
        = _ * (_ * c p.1 p.2)
      rw [map_mul, mul_assoc]

/-- The boundary conditions on the family of filling chains: for every replaced entry the
cellular boundary of its filling chain is the boundary of the replaced two-cell. -/
structure IsFillingF : Prop where
  /-- On an old generator the boundary of the filling chain at `s` is the Fox derivative of
  the relator replaced at `s`. -/
  base : ∀ s i,
    ∑ m : Mt s, c s m * foxMatrixPres _ (Sum.inl i) (Sum.inr ⟨s, m⟩)
      = coeffF ρ bsub hfill (foxMatrixPres ρ i (Sum.inr s))
  /-- On an internal generator of its own block the boundary of the filling chain
  vanishes. -/
  internal : ∀ s z,
    ∑ m : Mt s, c s m * foxMatrixPres _ (Sum.inr ⟨s, z⟩) (Sum.inr ⟨s, m⟩)
      = 0

variable {ρ bsub hfill c}

omit [Fintype α] [DecidableEq α] [Fintype Jr] [DecidableEq Jr] [Fintype Sx] [DecidableEq Sx]
  [∀ s, Fintype (Zt s)] [∀ s, DecidableEq _] [∀ s, Fintype _] in
/-- **The simultaneous substitution preserves zero augmentations** (naturality of the
Hurewicz map). -/
theorem augPres_cellsF_eq_zero 
    (hy : ∀ k, augPres ρ (y k) = 0) k :
    augPres _ (cellsF ρ bsub hfill c y k) = 0 := by
  have haug : ∀ x ,
      augPres _ (coeffF ρ bsub hfill x) = augPres ρ x :=
    augQ_mapDomain _
  cases k <;> simp_all

variable (ρ bsub hfill c)

end Fox

end FiniteChains.BlockFamily
namespace FiniteChains.BlockFamily
section
/-!
# The one-way comparison which makes the structural map of a substitution injective

`RequestProject/SubstHomFNotInjective.lean` shows that the injectivity of
`FiniteChains.BlockFamily.substHomF` — the hypothesis `hinj` of the relative route — does not
follow from the substitution data.  It has to come from a comparison with a space in which the
blocks are realised.  The comparison needed is, however, much weaker than a Tietze equivalence
of the substituted presentation with a model: **one homomorphism in one direction suffices**.

The data is:

* a group `H` (in the application `H = π₁` of the quotient of the model of modified chambers);
* an **injective** homomorphism `j : PresGroup ρ →* H` out of the source presentation group
  (in the application the composite of the marked comparison of the base with the map induced
  by the inclusion of the base copy, whose injectivity is
  `FiniteChains.Davis.pi1Map_qNew_injective`);
* for every replaced entry `s` a homomorphism `b s` out of the free group on the generators of
  the substituted block, sending every old generator to its image under `j` (`mark`) and
  killing every block relator (`rel`).

Out of this the universal property of the substituted presentation produces
`FiniteChains.BlockFamily.BlockMaps.psi : PresGroup (substPresF ρ bsub) →* H` with

    psi ∘ substHomF = j,

whence `substHomF` is injective (`FiniteChains.BlockFamily.BlockMaps.injective_substHomF`).
Neither injectivity nor surjectivity of `psi` is used, and no isomorphism is assumed anywhere.

The marked form of the article's block is the corollary `injective_substHomF_of_markedBlock`
at the end of the file: there the block is given by its own presentation
`B_q = ⟨s_h, t_h, Z | β_m⟩` and the substitution `s_h ↦ u_h`, `t_h ↦ v_h`, and the input is a
marked homomorphism `bq s : FreeGroup (Su s ⊕ Zt s) →* H` of the block itself satisfying the
two marking equalities `bq s (of (inl h)) = j [u_h]` of the surface generators.
-/

variable {α Jr Sx : Type u} {Zt Mt : Sx → Type u}

/-- **The data of the one-way comparison.**  A homomorphism `j` out of the source presentation
group and, for every replaced entry, a homomorphism of the free group on the generators of the
substituted block which is marked by `j` on the old generators and kills the block relators. -/
structure BlockMaps (ρ : Jr ⊕ Sx → FreeGroup α) (bsub : ∀ s : Sx, Mt s → FreeGroup _)
    {H} [Group H] (j : PresGroup ρ →* H) where
  /-- The homomorphism carried by the block substituted at the entry `s`. -/
  b : ∀ s : Sx, FreeGroup (α ⊕ Zt s) →* H
  /-- On an old generator the block map is the marking given by `j`. -/
  mark : ∀ s a,
    b s (FreeGroup.of (Sum.inl a)) = j (QuotientGroup.mk (FreeGroup.of a))
  /-- Every relator of the substituted block dies. -/
  rel : ∀ s m, b s (bsub s m) = 1

namespace BlockMaps

variable {ρ : Jr ⊕ Sx → FreeGroup α} {bsub : ∀ s : Sx, Mt s → FreeGroup (α ⊕ Zt s)}
  {H : Type v} [Group H] {j : PresGroup ρ →* H} (B : BlockMaps ρ bsub j)

/-- The assignment of the generators of the substituted presentation: an old generator goes to
its image under `j`, an internal generator of the block at `s` to its image under `b s`. -/
def gen : α ⊕ (Σ s : Sx, Zt s) → H :=
  Sum.elim (fun a => j (QuotientGroup.mk (FreeGroup.of a)))
    fun p => B.b p.1 (FreeGroup.of (Sum.inr p.2))

@[simp] theorem gen_inl a : B.gen (Sum.inl a) = j (QuotientGroup.mk (FreeGroup.of a)) := rfl

@[simp] theorem gen_inr s z :
    B.gen (Sum.inr ⟨s, z⟩) = B.b s (FreeGroup.of (Sum.inr z)) := rfl

/-- On the old generators the lift of `gen` is `j`. -/
theorem lift_gen_map_inl w :
    FreeGroup.lift B.gen (FreeGroup.map (Sum.inl ) w)
      = j (QuotientGroup.mk w) := DFunLike.congr_fun (by
    aesop : (FreeGroup.lift B.gen).comp _
      = j.comp (QuotientGroup.mk' _)) w

/-- On the generators of the block at `s` the lift of `gen` is `b s`. -/
theorem lift_gen_map_genEmb s w :
    FreeGroup.lift B.gen (FreeGroup.map (genEmb  s) w) = B.b s w := DFunLike.congr_fun (by
    refine FreeGroup.ext_hom _ _ ?_
    rintro (a | z)
    · simpa using (B.mark s a).symm
    simp : (FreeGroup.lift B.gen).comp _ = B.b s) w

/-- **The homomorphism `ψ` out of the substituted presentation group** produced by the
universal property.  No injectivity or surjectivity of `ψ` is claimed. -/
def psi : PresGroup (substPresF ρ bsub) →* H :=
  QuotientGroup.lift _ (FreeGroup.lift B.gen) (by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨k, rfl⟩
    exact (by
      cases k with
      | inl i =>
          rw [substPresF_inl, lift_gen_map_inl]
          have h1 : (_ : PresGroup ρ) = 1 :=
            (QuotientGroup.eq_one_iff _).2
              (Subgroup.subset_normalClosure (Set.mem_range.2 ⟨Sum.inl i, rfl⟩))
          grind
      | inr p =>
          rw [substPresF_inr, lift_gen_map_genEmb]
          exact B.rel p.1 p.2 : FreeGroup.lift B.gen (substPresF ρ bsub k) = 1))

@[simp] theorem psi_mk w :
    B.psi (QuotientGroup.mk w) = FreeGroup.lift B.gen w := rfl

/-- **The comparison triangle.**  The composite of the structural map of the substitution with
`ψ` is the given homomorphism `j`. -/
theorem psi_comp_substHomF hfill :
    B.psi.comp (substHomF ρ bsub hfill) = j := by
  refine MonoidHom.ext ?_
  intro x
  induction x using QuotientGroup.induction_on <;> simp [lift_gen_map_inl]

include B in
/-- **The one-way comparison proves `hinj`.**  If the marked block maps exist over an injective
`j`, the structural homomorphism of the simultaneous substitution is injective. -/
theorem injective_substHomF hfill (hj : Function.Injective j) :
    Function.Injective (substHomF ρ bsub hfill) := by
  intro x y hxy
  refine hj ?_
  have hx : B.psi _ = j x :=
    DFunLike.congr_fun (B.psi_comp_substHomF hfill) x
  have hy : B.psi _ = j y :=
    DFunLike.congr_fun (B.psi_comp_substHomF hfill) y
  grind

end BlockMaps

/-! ### The marked form: the block with its own distinguished generators -/

section Marked

variable {Su : Sx → Type u}

/-- The substitution which reads the distinguished generators of the block at `s` as the
prescribed words in the old generators, and is the identity on the internal generators. -/
def blockSubst (u : ∀ s : Sx, Su s → FreeGroup α) s :
    FreeGroup (Su s ⊕ Zt s) →* FreeGroup (α ⊕ Zt s) :=
  FreeGroup.lift (Sum.elim (fun x => FreeGroup.map Sum.inl (u s x))
    fun z => FreeGroup.of (Sum.inr z))

@[simp] theorem blockSubst_of_inl (u : ∀ s : Sx, Su s → FreeGroup α) s x :
    blockSubst (Zt := Zt) u s (FreeGroup.of (Sum.inl x)) = FreeGroup.map Sum.inl (u s x) := by
  simp [blockSubst]

@[simp] theorem blockSubst_of_inr (u : ∀ s : Sx, Su s → FreeGroup α) s z :
    blockSubst (Zt := Zt) u s (FreeGroup.of (Sum.inr z)) = FreeGroup.of (Sum.inr z) := by
  rfl

end Marked

end
end FiniteChains.BlockFamily
namespace FiniteChains
/-! Fox coordinates retained by a word substitution. -/
variable {α β : Type*}

theorem groupRingMap_grp (φ : FreeGroup α →* FreeGroup β) w :
    MonoidAlgebra.mapDomainRingHom ℤ φ (grp w) = grp (φ w) := MonoidAlgebra.mapDomain_single

/-- A coordinate of a Fox derivative is preserved when the substituted
generators have the corresponding Kronecker derivatives. -/
theorem fox_subst_coordinate [DecidableEq α] [DecidableEq β]
    (φ : FreeGroup α →* FreeGroup β) a b
    (h : ∀ i, fox b (φ (FreeGroup.of i)) = if a = i then 1 else 0)
    w :
    fox b (φ w) = MonoidAlgebra.mapDomainRingHom ℤ φ (fox a w) := by
  induction w using FreeGroup.induction_on with
  | one => simp
  | of i => simp_all
  | inv_of i ih =>
      rw [map_inv, fox_inv, fox_inv, map_neg, map_mul, ih, groupRingMap_grp, map_inv]
  | mul u v hu hv =>
      rw [map_mul, fox_mul, fox_mul, map_add, hu, hv, map_mul, groupRingMap_grp]

namespace BlockFamily
variable {A S : Type u} {I Z : S → Type u}
  [DecidableEq A] [∀ s, DecidableEq (I s)] [∀ s, DecidableEq (Z s)]

/-- Substituting arbitrary old words for the markings retains every internal
Fox coordinate, before taking a quotient or an augmentation. -/
theorem fox_blockSubst_internal (u : ∀ s, I s → FreeGroup A) s
    z (w : FreeGroup (I s ⊕ Z s)) :
    fox (Sum.inr z) (blockSubst u s w) =
      MonoidAlgebra.mapDomainRingHom ℤ (blockSubst u s) (fox (Sum.inr z) w) := by
  apply fox_subst_coordinate
  rintro (i | z')
  · rw [blockSubst_of_inl,
      fox_map_of_not_mem_range Sum.inl fun _ => Sum.inr_ne_inl]
    simp
  simp

end BlockFamily
end FiniteChains
section
end
