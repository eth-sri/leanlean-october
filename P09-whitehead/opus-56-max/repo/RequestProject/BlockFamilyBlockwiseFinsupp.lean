module

public import RequestProject.CombPi2
public import RequestProject.CombHurewicz1Pres

@[expose] public noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
namespace FiniteChains.BlockFamily
section
/-!
Arbitrary-family assembly of the block-local surface-generation statement.

The block family, retained relators, and the relators of an individual block
may all be infinite. Every chain below is finitely supported in its cell
indices as well as in its group coefficients. In particular, the polygon
coefficients are chosen to be zero outside the blocks occupied by the input
chain. This is the support argument missing from the finite-family assembly.

The geometric block-local B2 statement remains an explicit hypothesis. The
results here construct its global chain preimage and the cancelling-cylinder
relative filling; they do not assume global generation or relative exactness.

This new source has not been compiled under the current no-checkpoint workflow.
-/

section Chains

variable {Jr Sx R : Type u} {Mt : Sx → Type u} [Ring R]

/-- The part of a two-chain supported on the substituted blocks. -/
def fsBlockPart (x : (Jr ⊕ (Σ s, Mt s)) →₀ R) : (Σ s, Mt s) →₀ R :=
  x.comapDomain Sum.inr Sum.inr_injective.injOn

/-- The actual finitely supported chain in one block. -/
def fsBlockSlice (x : (Jr ⊕ (Σ s, Mt s)) →₀ R) (s : Sx) : Mt s →₀ R :=
  (fsBlockPart x).split s

@[simp] theorem fsBlockSlice_apply (x : (Jr ⊕ (Σ s, Mt s)) →₀ R)
    (s : Sx) (m : Mt s) : fsBlockSlice x s m = x (Sum.inr ⟨s, m⟩) := rfl

/-- Only the finitely many occupied block labels are needed for coefficients. -/
def fsBlockSupport (x : (Jr ⊕ (Σ s, Mt s)) →₀ R) : Finset Sx :=
  (fsBlockPart x).splitSupport

/-- A finitely supported family of polygon coefficients expands along the
actual finitely supported surface chains. -/
def fsFillBlocks (c : ∀ s, Mt s →₀ R) (w : Sx →₀ R) : (Σ s, Mt s) →₀ R := by
  classical
  refine Finsupp.onFinset (w.support.sigma fun s => (c s).support)
    (fun p => w p.1 * c p.1 p.2) ?_
  intro p hp
  apply Finset.mem_sigma.mpr
  constructor
  · grind
  · grind

@[simp] theorem fsFillBlocks_apply (c : ∀ s, Mt s →₀ R) (w : Sx →₀ R)
    (p : Σ s, Mt s) : fsFillBlocks c w p = w p.1 * c p.1 p.2 := rfl

/-- The substituted two-chain map after extending coefficients to the target
ring: retain old cells and replace each polygon by its chosen surface chain. -/
def fsCellsBase (c : ∀ s, Mt s →₀ R) :
    ((Jr ⊕ Sx) →₀ R) →ₗ[R] ((Jr ⊕ (Σ s, Mt s)) →₀ R) where
  toFun y := Finsupp.sumElim
    (y.comapDomain Sum.inl Sum.inl_injective.injOn)
    (fsFillBlocks c (y.comapDomain Sum.inr Sum.inr_injective.injOn))
  map_add' y z := by
    aesop
  map_smul' a y := by
    ext k
    cases k with
    | inl j => rfl
    | inr p =>
        change (a * _) * c p.1 p.2 =
          a * (y _ * c p.1 p.2)
        grind

@[simp] theorem fsCellsBase_inl (c : ∀ s, Mt s →₀ R)
    (y : (Jr ⊕ Sx) →₀ R) (j : Jr) :
    fsCellsBase c y (Sum.inl j) = y (Sum.inl j) := rfl

@[simp] theorem fsCellsBase_inr (c : ∀ s, Mt s →₀ R)
    (y : (Jr ⊕ Sx) →₀ R) (s : Sx) (m : Mt s) :
    fsCellsBase c y (Sum.inr ⟨s, m⟩) = y (Sum.inr s) * c s m := rfl

/-- Assemble the local surface coefficients and the retained coefficients into
an actual preimage of the full substituted two-chain. -/
theorem exists_fsCellsBase_preimage (c : ∀ s, Mt s →₀ R)
    (x : (Jr ⊕ (Σ s, Mt s)) →₀ R)
    (h : ∀ s, ∃ a : R, ∀ m, x (Sum.inr ⟨s, m⟩) = a * c s m) :
    ∃ y : (Jr ⊕ Sx) →₀ R, fsCellsBase c y = x ∧
      (∀ j, y (Sum.inl j) = x (Sum.inl j)) ∧
      (y.comapDomain Sum.inr Sum.inr_injective.injOn).support ⊆ fsBlockSupport x := by
  obtain ⟨w, hw, he⟩ := (by
    classical
    choose a ha using h
    let w : Sx →₀ R := Finsupp.onFinset (fsBlockSupport x)
      (fun s => if s ∈ fsBlockSupport x then a s else 0)
      (by intro s hs; by_contra hn; exact hs (if_neg hn))
    refine ⟨w, Finsupp.support_onFinset_subset, ?_⟩
    intro s m
    by_cases hs : s ∈ fsBlockSupport x
    · grind
    · have hz := congrArg (fun b  => b m)
        (by
          by_contra h
          exact hs ((Finsupp.mem_splitSupport_iff_nonzero _ s).mpr h) : fsBlockSlice x s = 0)
      aesop : ∃ w : Sx →₀ R, w.support ⊆ fsBlockSupport x ∧
      ∀ s m, x (Sum.inr ⟨s, m⟩) = w s * c s m)
  let y  :=
    Finsupp.sumElim (x.comapDomain Sum.inl Sum.inl_injective.injOn) w
  refine ⟨y, ?_, fun _ => rfl, ?_⟩
  · ext k
    cases k with
    | inl j => rfl
    | inr p => exact (he p.1 p.2).symm
  aesop

end Chains

section Fox

variable {α Jr Sx : Type u} {Zt Mt : Sx → Type u}
  [DecidableEq α] [DecidableEq Sx] [∀ s, DecidableEq (Zt s)]
  (ρ : Jr ⊕ Sx → FreeGroup α)
  (bsub : ∀ s, Mt s → FreeGroup (α ⊕ Zt s))

local notation "R'" => MonoidAlgebra ℤ (PresGroup (substPresF ρ bsub))

/-- The existing genuine finitely supported Fox boundary, in matrix coordinates. -/
theorem fsCoverSecondBoundary_apply {A J : Type u} [DecidableEq A]
    (σ : J → FreeGroup A) (x : J →₀ MonoidAlgebra ℤ (PresGroup σ)) (i : A) :
    coverSecondBoundary (relSub σ) σ x i =
      x.sum (fun j a => a * foxMatrixPres σ i j) := by
  classical
  simp  [coverSecondBoundary, Finsupp.linearCombination_apply]
  rfl

/-- Internal coordinates of the actual substituted Fox boundary see exactly
one block, with a finite sum even for an infinite block-relator set. -/
theorem fsCoverSecondBoundary_inr
    (x : (Jr ⊕ (Σ s, Mt s)) →₀ R') (s : Sx) (z : Zt s) :
    coverSecondBoundary (relSub (substPresF ρ bsub)) (substPresF ρ bsub) x
        (Sum.inr ⟨s, z⟩) =
      (fsBlockSlice x s).sum (fun m a => a *
        foxMatrixPres (substPresF ρ bsub) (Sum.inr ⟨s, z⟩) (Sum.inr ⟨s, m⟩)) := by
  classical
  rw [fsCoverSecondBoundary_apply]
  let old := x.comapDomain Sum.inl Sum.inl_injective.injOn
  let blocks := fsBlockPart x
  have ho : old.sum (fun j a => a *
      foxMatrixPres _ (Sum.inr ⟨s, z⟩) (Sum.inl j)) = 0 := by
    simp [foxMatrix_inr_inl ρ bsub]
  calc
    _ =
        old.sum (fun j a => _) +
        blocks.sum (fun p a => a *
          _) := by
      rw [(by
    aesop : x = Finsupp.sumElim old blocks), Finsupp.sum_sumElim]
      rfl
    _ = blocks.sum (fun p a => a *
        foxMatrixPres (substPresF ρ bsub) (Sum.inr ⟨s, z⟩) (Sum.inr p)) := by
      grind
    _ = (fsBlockSlice x s).sum (fun m a => a *
        foxMatrixPres (substPresF ρ bsub) (Sum.inr ⟨s, z⟩) (Sum.inr ⟨s, m⟩)) := by
      rw [Finsupp.sigma_sum]
      apply Finset.sum_eq_single s
      · intro t _ hts
        simp [foxMatrix_inr_inr_of_ne ρ bsub hts z]
      · intro hs
        have hz : blocks.split s = 0 := by
          by_contra h
          exact hs ((Finsupp.mem_splitSupport_iff_nonzero blocks s).mpr h)
        simp_all

/-- The geometric block-local B2 input, with genuine finite support in the
block relators and coefficients in the whole substituted presentation group. -/
def BlockSurfaceGeneratesFS (c : ∀ s, Mt s →₀ R') : Prop :=
  ∀ (s : Sx) (β : Mt s →₀ R'),
    (∀ z : Zt s, β.sum (fun m a => a *
      foxMatrixPres (substPresF ρ bsub) (Sum.inr ⟨s, z⟩) (Sum.inr ⟨s, m⟩)) = 0) →
    ∃ w : R', ∀ m, β m = w * c s m

/-- A finite-block geometric B2 calculation feeds the arbitrary-family
assembly directly. Only each individual block's relator set is finite;
the ambient family and the retained presentation have no finiteness bound. -/
theorem blockSurfaceGeneratesFS_of_finite_blocks [∀ s, Fintype (Mt s)]
    (c : ∀ s, Mt s →₀ R')
    (hblock : ∀ (s : Sx) (β : Mt s → R'),
      (∀ z : Zt s, ∑ m : Mt s, β m *
        foxMatrixPres (substPresF ρ bsub) (Sum.inr ⟨s, z⟩) (Sum.inr ⟨s, m⟩) = 0) →
      ∃ w : R', ∀ m, β m = w * c s m) :
    BlockSurfaceGeneratesFS ρ bsub c := by
  intro s β hβ
  apply hblock s β
  intro z
  rw [← Finsupp.sum_fintype β
    (fun m a => a * _) (fun _ => zero_mul _)]
  exact hβ z

/-- Block-local B2 supplies a finite global preimage for every chain whose
actual Fox boundary lies entirely on the old generators. No finite-family
assumption and no global generation hypothesis is used. -/
theorem fsCellsBase_preimage_of_internal_zero (c : ∀ s, Mt s →₀ R')
    (hblock : BlockSurfaceGeneratesFS ρ bsub c)
    (x : (Jr ⊕ (Σ s, Mt s)) →₀ R')
    (hx : ∀ (s : Sx) (z : Zt s),
      coverSecondBoundary (relSub (substPresF ρ bsub)) (substPresF ρ bsub) x
        (Sum.inr ⟨s, z⟩) = 0) :
    ∃ y : (Jr ⊕ Sx) →₀ R', fsCellsBase c y = x ∧
      (∀ j, y (Sum.inl j) = x (Sum.inl j)) ∧
      (y.comapDomain Sum.inr Sum.inr_injective.injOn).support ⊆ fsBlockSupport x := by
  apply exists_fsCellsBase_preimage c x
  intro s
  apply hblock s (fsBlockSlice x s)
  intro z
  rw [← fsCoverSecondBoundary_inr ρ bsub]
  grind

/-- The actual coefficient-changing structural map has finite support at both
levels; its coefficient map is the already constructed `coeffF`. -/
def fsCellsF (hfill : FilledF ρ bsub) (c : ∀ s, Mt s →₀ R')
    (y : (Jr ⊕ Sx) →₀ MonoidAlgebra ℤ (PresGroup ρ)) :
    (Jr ⊕ (Σ s, Mt s)) →₀ R' :=
  fsCellsBase c (y.mapRange (coeffF ρ bsub hfill) (map_zero _))

omit [DecidableEq α] [DecidableEq Sx] [∀ s, DecidableEq (Zt s)] in
@[simp] theorem fsCellsF_inl (hfill : FilledF ρ bsub) (c : ∀ s, Mt s →₀ R')
    (y : (Jr ⊕ Sx) →₀ MonoidAlgebra ℤ (PresGroup ρ)) (j : Jr) :
    fsCellsF ρ bsub hfill c y (Sum.inl j) = coeffF ρ bsub hfill (y (Sum.inl j)) := rfl

omit [DecidableEq α] [DecidableEq Sx] [∀ s, DecidableEq (Zt s)] in
@[simp] theorem fsCellsF_inr (hfill : FilledF ρ bsub) (c : ∀ s, Mt s →₀ R')
    (y : (Jr ⊕ Sx) →₀ MonoidAlgebra ℤ (PresGroup ρ)) (s : Sx) (m : Mt s) :
    fsCellsF ρ bsub hfill c y (Sum.inr ⟨s, m⟩) =
      coeffF ρ bsub hfill (y (Sum.inr s)) * c s m := rfl

end Fox

end
/-! Internal Fox coordinates of the actual simultaneous word substitution. -/
variable {A Jr S : Type u} {I Z M : S → Type u}
  (ρ : Jr ⊕ S → FreeGroup A) (u : ∀ s, I s → FreeGroup A)
  (β : ∀ s, M s → FreeGroup (I s ⊕ Z s))

/-- The actual homomorphism from a marked block presentation to the substituted
group, obtained by substituting its markings and including its own generators. -/
def markedBlockHom (s : S) : PresGroup (β s) →*
    PresGroup (substPresF ρ (fun s m => blockSubst u s (β s m))) :=
  QuotientGroup.lift _
    ((QuotientGroup.mk' (relSub (substPresF ρ (fun s m => blockSubst u s (β s m))))).comp
      ((FreeGroup.map (genEmb s)).comp (blockSubst u s))) (by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨m, rfl⟩
    exact (QuotientGroup.eq_one_iff _).mpr
      (Subgroup.subset_normalClosure ⟨Sum.inr ⟨s, m⟩, rfl⟩))

@[simp] theorem markedBlockHom_mk (s : S) (w : FreeGroup (I s ⊕ Z s)) :
    markedBlockHom ρ u β s (QuotientGroup.mk w) =
      QuotientGroup.mk (FreeGroup.map (genEmb s) (blockSubst u s w)) := rfl

theorem markedBlockHom_coeff (s : S) (x : FreeGroupRing (I s ⊕ Z s)) :
    MonoidAlgebra.mapDomainRingHom ℤ (markedBlockHom ρ u β s)
      (quotRingHom ℤ (relSub (β s)) x) =
    quotRingHom ℤ (relSub (substPresF ρ (fun s m => blockSubst u s (β s m))))
      (freeRingMap (genEmb s) (MonoidAlgebra.mapDomainRingHom ℤ (blockSubst u s) x)) := by
  change MonoidAlgebra.mapDomainRingHom ℤ _
      (MonoidAlgebra.mapDomainRingHom ℤ _ x) =
    MonoidAlgebra.mapDomainRingHom ℤ
      _
      (MonoidAlgebra.mapDomainRingHom ℤ _
        _)
  simp only [mapDomainRingHom_comp_apply]
  congr 1

variable [DecidableEq A] [DecidableEq S]
  [∀ s, DecidableEq (I s)] [∀ s, DecidableEq (Z s)]

/-- The internal column of the substituted presentation is precisely the block
column with its coefficients sent through the constructed block homomorphism. -/
theorem foxMatrix_markedBlock_internal (s : S) (z : Z s) (m : M s) :
    foxMatrixPres (substPresF ρ (fun s m => blockSubst u s (β s m)))
      (Sum.inr ⟨s, z⟩) (Sum.inr ⟨s, m⟩) =
    MonoidAlgebra.mapDomainRingHom ℤ (markedBlockHom ρ u β s)
      (foxMatrixPres (β s) (Sum.inr z) m) := by
  rw [foxMatrixPres, foxMatrixPres, markedBlockHom_coeff, substPresF_inr]
  change quotRingHom ℤ _
      (fox (genEmb s (Sum.inr z)) _) = _
  rw [fox_map _ (genEmb_injective s), fox_blockSubst_internal]

end FiniteChains.BlockFamily
section
/-!
# The chain model of the block substitution, built over the Fox complex

This is the (B2) half of the last link of the block argument.  `RequestProject/BlockGenerates.lean`
derives equation (3.3) — property (B2) — from the equivariant chain model of the double
mapping cylinder `W`, but through two hypotheses of dictionary type: that the boundary of the
cancelled two-complex *is* the Fox boundary of the substituted presentation (`hbdry`), and
that the cycles of the chosen copy of `X` *are* the images of the Fox cycles of `ρ`
(`himage`).

Here those two are built in instead of assumed.

* the two-chains of `W̃` are `(J' → ℤ[G']) × Q`, the first factor being the two-chains of the
  universal cover of the presentation complex of `ρ'` in the Fox coordinates, and the
  boundary is by construction the Fox boundary of `ρ'` on that factor
  (`FiniteChains.BlockFox.bdry₂`);
* the chains of the full preimage `U` of `X` are the free `ℤ[G']`-module on the two-cells of
  `X`, that is the base change `ℤ[G'] ⊗_{ℤ[G]} C₂(X̃)`, and its boundary is the base-changed
  Fox boundary of `ρ` (`FiniteChains.BlockFox.foxBdryPush`); the inclusion of the chosen copy
  of `X̃` is the base change `FiniteChains.PresMor.cellsBase` of the chain map of the
  structural map, which restricts to that map on the image of `C₂(X̃)`
  (`FiniteChains.PresMor.cellsBase_pushChain`);
* the chosen component is the `ℤ[G']`-span of the images of the Fox cycles of `ρ`, and the
  hypothesis "every cycle of `U` decomposes over the components" is a theorem
  (`FiniteChains.BlockFox.cycle_mem_span_pushCycles`): when the structural map is injective on
  fundamental groups — which is the `π₁`-injectivity of the substitution — the base-changed
  Fox matrix has its entries in the subring `ℤ[f(G)]`, so
  `FiniteChains.cycle_mem_span_subgroup_cycles` applies.

The result is `FiniteChains.BlockFox.generates_of_fox_chain_model`: **property (B2) with the
dictionary discharged**, its remaining hypotheses being the geometric ones — the exactness of
the pair `(W̃, U)` in the degrees used, and the vanishing `H₂(W̃, U) = 0` which the paper gets
from the curvature criterion.
-/

namespace FiniteChains

open MonoidAlgebra

namespace PresMor

variable {α J α' J' : Type u}
  [DecidableEq α] [Fintype J] [DecidableEq J] [DecidableEq α'] [Fintype J']
  {ρ : J → FreeGroup α} {ρ' : J' → FreeGroup α'}

end PresMor

namespace BlockFox

variable {α J α' J' : Type u}
  [DecidableEq α] [Fintype J] [DecidableEq J] [DecidableEq α'] [Fintype J']
  {ρ : J → FreeGroup α} {ρ' : J' → FreeGroup α'}

/-! ### Every cycle of the preimage comes from the chosen copy -/

section BaseChange

variable (f : PresMor ρ ρ') (hinj : Function.Injective f.hom)

end BaseChange

/-! ### Property (B2) from the constructed chain model -/

section Model

variable (f : PresMor ρ ρ') (hinj : Function.Injective f.hom)

variable {Q B₃ Q₃ Q₂ Q₁ : Type*}
  [AddCommGroup Q] [Module (MonoidAlgebra ℤ (PresGroup ρ')) Q]
  [AddCommGroup B₃] [Module (MonoidAlgebra ℤ (PresGroup ρ')) B₃]
  [AddCommGroup Q₃] [Module (MonoidAlgebra ℤ (PresGroup ρ')) Q₃]
  [AddCommGroup Q₂] [Module (MonoidAlgebra ℤ (PresGroup ρ')) Q₂]
  [AddCommGroup Q₁] [Module (MonoidAlgebra ℤ (PresGroup ρ')) Q₁]

end Model

end BlockFox

end FiniteChains

end
namespace FiniteChains
open MonoidAlgebra
/-!
# Exactness of the Fox complex in degree one, and its base change

The (B2) half of the block argument needs, besides the CAT(0) input `H₂(W̃) = 0`, the injectivity
of `H₁(U) → H₁(W̃)`, where `U` is the full preimage of `X` in the universal cover of the double
mapping cylinder (`hU` in `RequestProject/BlockRelativeVanishing.lean`).  Geometrically `U` is a
disjoint union of copies of the universal cover `X̃`, so its first homology vanishes outright.

This file proves that, algebraically and with no hypotheses beyond the `π₁`-injectivity of the
substitution:

* `FiniteChains.univCover_exact_one` — **`H₁(X̃) = 0`**: a one-chain of the universal cover of a
  presentation complex killed by `∂₁` is the Fox boundary of a two-chain.  (From the Crowell
  sequence of `RequestProject/CoverHomologyOne.lean`: the cycles are the Fox vectors of the
  relator subgroup, and those are exactly the boundaries.)
* `FiniteChains.exists_preimage_base_change` — **base change along a subgroup preserves this
  kind of exactness**: if a matrix and a "boundary" matrix have their entries in `ℤ[H]`, and
  over `ℤ[H]` every cycle is a boundary, then the same holds over `ℤ[G]`.  The proof is the
  coset decomposition of `RequestProject/BaseChangeCycles.lean`: `ℤ[G]` is free over `ℤ[H]` on
  the cosets, and a cycle splits into its coset pieces, each of which is a cycle over `ℤ[H]`.
* `FiniteChains.BlockFox.foxBdryPush_exact_one` — **`H₁(U) = 0`**: every one-chain of the
  preimage killed by the boundary is the base-changed Fox boundary of a two-chain of the
  preimage.
* `FiniteChains.BlockFox.hU_of_chainMap` — the hypothesis `hU` of
  `FiniteChains.BlockFox.generates_of_absolute_model` follows, given that the inclusion of the
  preimage is a chain map in degree one which is injective on zero-chains and that the boundary
  of a boundary vanishes.
## Scope of this route (applicability warning)

The implication proved here is correct, but its hypothesis `habs` is **stronger than what the
article's Lemma "Generation in the pushout" supplies**.  That lemma allows an arbitrary
connected two-complex `X`, and its own Step 1 (the radial retraction) shows that `π₂(X)` injects
into `π₂(W)`; for a nonaspherical `X` this makes `H₂(W̃) = π₂(W) ≠ 0`, so `habs` is false.  A
concrete instance is `RequestProject/BlockSphereRegression.lean`.  The article's geometric input
is the *relative* vanishing `H₂(W̃, U) ≅ H₂(V, V₀) = H₂(V) = 0`, obtained from the space `V` in
which each component of `U` is collapsed to a vertex; property (B2) in that form is
`FiniteChains.BlockFox.generates_of_quotient_relative`
(`RequestProject/BlockRelativeQuotient.lean`), and the input is discharged from a cube-complex
model of `V` in `RequestProject/BlockCubeV.lean`.  The statements of this file should therefore
be read as an auxiliary implication, not as the article's argument.
-/

/-! ### Exactness of the Fox complex of the universal cover in degree one -/

section UnivCover

variable {α : Type u} [Fintype α] [DecidableEq α] {J : Type u} [Fintype J] (ρ : J → FreeGroup α)

end UnivCover

/-! ### Base change of exactness along a subgroup -/

section BaseChange

variable {G : Type*} [Group G] (H : Subgroup G)
variable {α J ι : Type*} [Fintype α] [Fintype J]

end BaseChange

/-! ### `H₁` of the preimage of `X` in the cover of the double mapping cylinder -/

namespace BlockFox

variable {α J α' J' : Type u}
  [Fintype α] [DecidableEq α] [Fintype J] [DecidableEq J]
  [Fintype α'] [DecidableEq α'] [Fintype J']
  {ρ : J → FreeGroup α} {ρ' : J' → FreeGroup α'}

variable {Q : Type*} [AddCommGroup Q] [Module (MonoidAlgebra ℤ (PresGroup ρ')) Q]

end BlockFox

end FiniteChains
namespace FiniteChains.BlockFamily
open MonoidAlgebra
section
/-!
# The chain model of the double mapping cylinder of a whole family of blocks

`RequestProject/BlockFamilySubst.lean` builds the structural map of the article's
simultaneous substitution (3.4): a family `(s : Sx)` of labelled relator entries of

  `ρ : Jr ⊕ Sx → FreeGroup α`

is replaced at the same time, the entry `s` by its own block with its own internal generators
`Zt s` and its own relator entries `Mt s`.

This file instantiates the (B2) route of `RequestProject/BlockRelativeQuotient.lean` — the one
that goes through the *relative* complex of the pair `(W̃, U)` and the article's homological
input `H₂(W̃, U) = 0` — **at that concrete substitution**.  All the data that the general
statement `FiniteChains.BlockFox.generates_of_quotient_relative` takes as parameters are
*constructed* here from the substitution itself, and all its structural hypotheses are
*proved* here:

* `FiniteChains.BlockFamily.oneChainIncl` (`f₁`) — the one-chains of the preimage of `X` are
  the one-chains on the old generators, included into the one-chains on all generators by
  extension by zero.  Its injectivity is `oneChainIncl_injective`;
* `FiniteChains.BlockFamily.polyBdry` (`bq`) — the module `Sx → ℤ[G']` of the two-chains
  carried by the replaced polygons, with the boundary of the polygon at `s` equal to the
  base-changed Fox row of the replaced relator `ρ (Sum.inr s)`;
* `FiniteChains.BlockFamily.cylChain` (`a₃`) and the negation isomorphism (`b₃`) — the
  three-cells of the double mapping cylinder, one per replaced entry: the boundary of the
  three-cell at `s` is the filling chain `c s` of the block at `s` minus the replaced polygon.
  This is the cancelling pair of cells of the article ("in the double mapping cylinder of
  `a_s` the polygon-cylinder three-cell cancels that old two-cell; for distinct `s` these
  cancelling pairs are disjoint");
* `FiniteChains.BlockFamily.chainMap_incl` (`hchainF₂`) — the inclusion of the preimage of
  `X` is a chain map, i.e. the boundary of the cover restricts to the base-changed Fox
  boundary of `ρ`;
* `FiniteChains.BlockFamily.bdry_bdry_eq_zero` (`hdd`) — the boundary of the boundary of a
  three-cell vanishes.

The outcome is

  `FiniteChains.BlockFamily.generates_familySubst_of_relative_vanishing`,

property (B2) — equation (3.3) — for the article's simultaneous substitution, with exactly
two remaining inputs, both of them the geometric ones of the article's proof:

* `hinj`: the substitution is injective on fundamental groups (Step 1 of the article's
  "Generation in the pushout of a family", the radial retraction in the CAT(0) universal
  cover).  By `FiniteChains.BlockSubst.baseHom_not_injective` this cannot be replaced by any
  argument using presentations alone;
* `hrel`: `H₂(W̃, U) = 0` for this concrete relative complex (Steps 2 and 3, the collapsed
  space `V` and its cube structure).

No further dictionary, no cell-by-cell identification with a cube complex and no hypothesis
about `H₂(W̃)` (which is false for a nonaspherical `X`, see
`RequestProject/BlockSphereRegression.lean`) is used.

As everywhere in the project's Fox calculus, the presentations are finite, so the family `Sx`
of simultaneously replaced entries is a finite (but otherwise arbitrary) set of labelled
entries.
-/

variable {α Jr Sx : Type u} {Zt Mt : Sx → Type u}
  [Fintype α] [DecidableEq α] [Fintype Jr] [DecidableEq Jr]
  [Fintype Sx] [DecidableEq Sx]
  [∀ s, Fintype (Zt s)] [∀ s, DecidableEq (Zt s)] [∀ s, Fintype (Mt s)]
  {ρ : Jr ⊕ Sx → FreeGroup α} {bsub : ∀ s : Sx, Mt s → FreeGroup (α ⊕ Zt s)}
  {hfill : FilledF ρ bsub}
  {c : ∀ s : Sx, Mt s → MonoidAlgebra ℤ (PresGroup (substPresF ρ bsub))}

/-! ### The one-chains of the preimage of `X` -/

/-! ### The replaced polygons and the cancelling three-cells -/

/-! ### The two sums over the cells of the blocks -/

variable (hc : IsFillingF ρ bsub hfill c)

include hc

/-! ### The inclusion of the preimage of `X`, in the coordinates of the model -/

/-! ### Property (B2) for the article's simultaneous substitution -/

end
end FiniteChains.BlockFamily
namespace FiniteChains.Comb.ReceivedTree
open SpanningTree
/-! Actual lifted paths with coefficients in an arbitrary receiving group. -/
variable {K : Complex2.{u}} (T : SpanningTree K) {G : Type u} [Group G]
  (φ : PresGroup (treeRel T) →* G)

def germValue (e : K.E × Bool) : G :=
  φ (QuotientGroup.mk (germWord T e))

def wordValue (p : List (K.E × Bool)) : G :=
  φ (QuotientGroup.mk (pathWord T p))

@[simp] theorem wordValue_nil : wordValue T φ [] = 1 := by
  simp [wordValue]

theorem wordValue_cons (e : K.E × Bool) (p : List (K.E × Bool)) :
    wordValue T φ (e :: p) = germValue T φ e * wordValue T φ p := by
  rw [wordValue, pathWord_cons, QuotientGroup.mk_mul, map_mul]
  rfl

theorem germValue_false_eq_inv (e : K.E) :
    germValue T φ (e, false) = (germValue T φ (e, true))⁻¹ := (by
      rw [germValue, germWord_revGerm, QuotientGroup.mk_inv, map_inv]
      rfl : germValue T φ (revGerm (e, true)) = (germValue T φ (e, true))⁻¹)

theorem germValue_false_mul_true (e : K.E) :
    germValue T φ (e, false) * germValue T φ (e, true) = 1 := by
  rw [germValue_false_eq_inv, inv_mul_cancel]

@[simp] theorem wordValue_treePath (a : K.V) : wordValue T φ (T.treePath a) = 1 := by
  simp [wordValue]

theorem wordValue_att (f : K.F) : wordValue T φ (K.att f) = 1 := by
  have h : (_ : PresGroup (treeRel T)) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Set.mem_range_self f))
  grind [treeRel, wordValue]

def src (x : G × K.E) : G × K.V := (x.1, K.src x.2)

def tgt (x : G × K.E) : G × K.V :=
  (x.1 * germValue T φ (x.2, true), K.tgt x.2)

def liftGerm (g : G) (e : K.E × Bool) : (G × K.E) × Bool :=
  if e.2 then ((g, e.1), true) else ((g * germValue T φ e, e.1), false)

def liftPath : List (K.E × Bool) → G → List ((G × K.E) × Bool)
  | [], _ => []
  | e :: p, g => liftGerm T φ g e :: liftPath p (g * germValue T φ e)

@[simp] theorem liftPath_nil (g : G) : liftPath T φ [] g = [] := rfl

@[simp] theorem liftPath_cons (e : K.E × Bool) (p : List (K.E × Bool)) (g : G) :
    liftPath T φ (e :: p) g = liftGerm T φ g e :: liftPath T φ p (g * germValue T φ e) := rfl

@[simp] theorem liftGerm_projection (g : G) (e : K.E × Bool) :
    ((liftGerm T φ g e).1.2, (liftGerm T φ g e).2) = e := by
  grind [liftGerm]

theorem germSrc_liftGerm (g : G) (e : K.E × Bool) :
    germSrc (src (K := K)) (tgt T φ) (liftGerm T φ g e) = (g, germSrc K.src K.tgt e) := by
  obtain ⟨e, b⟩ := e
  cases b
  · change (g * _ * germValue T φ (e, true), K.tgt e) = _
    rw [mul_assoc, germValue_false_mul_true, mul_one]
    rfl
  · rfl

theorem germTgt_liftGerm (g : G) (e : K.E × Bool) :
    germTgt (src (K := K)) (tgt T φ) (liftGerm T φ g e) =
      (g * germValue T φ e, germTgt K.src K.tgt e) := by
  obtain ⟨e, b⟩ := e
  cases b <;> rfl

theorem liftPath_projection (p : List (K.E × Bool)) (g : G) :
    (liftPath T φ p g).map (fun eb => (eb.1.2, eb.2)) = p := by
  induction p generalizing g with
  | nil => rfl
  | cons e p ih => simp_all

theorem liftPath_translate (p : List (K.E × Bool)) (h g : G) :
    liftPath T φ p (h * g) =
      (liftPath T φ p g).map (fun eb => ((h * eb.1.1, eb.1.2), eb.2)) := by
  induction p generalizing g with
  | nil => rfl
  | cons e p ih =>
    grind [liftGerm, liftPath]

theorem liftPath_isPath {p : List (K.E × Bool)} {a b : K.V}
    (hp : IsPath K.src K.tgt p a b) (g : G) :
    IsPath (src (K := K)) (tgt T φ) (liftPath T φ p g)
      (g, a) (g * wordValue T φ p, b) := by
  induction p generalizing a g with
  | nil =>
    simp_all
  | cons e p ih =>
    obtain ⟨ha, hp⟩ := hp
    refine ⟨?_, ?_⟩
    all_goals grind [germSrc_liftGerm, germTgt_liftGerm, wordValue_cons]

/-! A genuine regular cover on all sheets of the receiving group. -/
/-- This cover has precisely the coefficient group's sheets. It can be
disconnected when the receiver is not surjective; no connectedness is asserted. -/
def cover : Complex2.{u} where
  V := G × K.V
  E := G × K.E
  F := G × K.F
  src := src
  tgt := tgt T φ
  base f := (f.1, K.base f.2)
  att f := liftPath T φ (K.att f.2) f.1
  att_isLoop f := by
    have h := liftPath_isPath T φ (K.att_isLoop f.2) f.1
    rwa [wordValue_att, mul_one] at h

def projection : Hom (cover T φ) K where
  onV := Prod.snd
  onE := Prod.snd
  onF := Prod.snd
  src_onE _ := rfl
  tgt_onE _ := rfl
  base_onF _ := rfl
  att_onF f := (liftPath_projection T φ (K.att f.2) f.1).symm

def deck : DeckAction (cover T φ) G where
  smulV h x := (h * x.1, x.2)
  smulE h x := (h * x.1, x.2)
  smulF h x := (h * x.1, x.2)
  one_smulV _ := by simp
  mul_smulV _ _ _ := by grind
  one_smulE _ := by simp
  mul_smulE _ _ _ := by grind
  one_smulF _ := by simp
  mul_smulF _ _ _ := by grind
  src_smul _ _ := rfl
  tgt_smul h x := by
    change (_, K.tgt x.2) =
      (h * (x.1 * _), K.tgt x.2)
    grind
  base_smul _ _ := rfl
  att_smul h f := liftPath_translate T φ (K.att f.2) h f.1

end FiniteChains.Comb.ReceivedTree
namespace FiniteChains.Comb.ReceivedTree
open SpanningTree
open scoped Classical
/-! Fox coordinates of the actual cover over the receiving group. -/
variable {G : Type u} [Group G]

/-- Read one cell coordinate while retaining its full group-ring coefficient. -/
def cellCoefficient {E : Type u} (e : E) :
    ((G × E) →₀ ℤ) →ₗ[ℤ] MonoidAlgebra ℤ G := by
  classical
  exact Finsupp.linearCombination ℤ (fun x =>
    if x.2 = e then MonoidAlgebra.single x.1 1 else 0)

theorem cellCoefficient_single {E : Type u} (e : E) (g : G) (j : E) (n : ℤ) :
    cellCoefficient e (Finsupp.single (g, j) n) =
      if j = e then MonoidAlgebra.single g n else 0 := by
  simp [cellCoefficient]

theorem cellCoefficient_apply {E : Type u} (e : E) (c : (G × E) →₀ ℤ) (g : G) :
    (cellCoefficient e c).coeff g = c (g, e) := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd =>
    simp_all
  | single x n =>
    obtain ⟨h, j⟩ := x
    rw [cellCoefficient_single]
    by_cases hj : j = e <;> by_cases hg : h = g <;> simp [hj, hg]

/-- Assemble arbitrary group-ring coefficients into the actual finite cell chain. -/
def cellCoordinates (E : Type u) [Fintype E] :
    ((G × E) →₀ ℤ) ≃ₗ[ℤ] (E → MonoidAlgebra ℤ G) :=
  (Finsupp.domLCongr (Equiv.prodComm G E)).trans
    ((Finsupp.curryLinearEquiv (R := ℤ)).trans
      ((Finsupp.linearEquivFunOnFinite ℤ (G →₀ ℤ) E).trans
        (LinearEquiv.piCongrRight (fun _ => (MonoidAlgebra.coeffLinearEquiv ℤ).symm))))

omit [Group G] in
theorem cellCoordinates_apply (E : Type u) [Fintype E]
    (c : (G × E) →₀ ℤ) (e : E) (g : G) :
    (cellCoordinates E c e).coeff g = c (g, e) := by
  rfl

theorem cellCoefficient_eq_coordinates (E : Type u) [Fintype E]
    (c : (G × E) →₀ ℤ) (e : E) :
    cellCoefficient e c = cellCoordinates E c e := by
  ext g
  rw [cellCoefficient_apply, cellCoordinates_apply]

theorem cellCoefficient_coordinates_symm (E : Type u) [Fintype E]
    (v : E → MonoidAlgebra ℤ G) (e : E) :
    cellCoefficient e ((cellCoordinates E).symm v) = v e := by
  rw [cellCoefficient_eq_coordinates, LinearEquiv.apply_symm_apply]

variable {K : Complex2.{u}} (T : SpanningTree K)
  (φ : PresGroup (treeRel T) →* G)

def coefficientMap : FreeGroupRing (NonTree T) →+* MonoidAlgebra ℤ G :=
  (MonoidAlgebra.mapDomainRingHom ℤ φ).comp (quotRingHom ℤ (relSub (treeRel T)))

theorem coefficientMap_grp (w : FreeGroup (NonTree T)) :
    coefficientMap T φ (grp w) = MonoidAlgebra.single (φ (QuotientGroup.mk w)) 1 := by
  change MonoidAlgebra.mapDomain φ
    (quotRingHom ℤ _ (MonoidAlgebra.single w 1)) = _
  simp

variable [DecidableEq (NonTree T)]

/-- The signed contribution of one genuinely lifted oriented edge. -/
theorem cellCoefficient_liftGerm (i : NonTree T) (g : G) (e : K.E × Bool) :
    cellCoefficient (G := G) i.1 (pathChain [liftGerm T φ g e]) =
      MonoidAlgebra.single g 1 * coefficientMap T φ (fox i (germWord T e)) := by
  classical
  obtain ⟨e, b⟩ := e
  by_cases ht : T.isTree e
  · have hne : e ≠ i.1 := fun h => i.2 (h ▸ ht)
    cases b <;> simp_all [liftGerm, germWord, pathChain, cellCoefficient]
  · by_cases hi : e = i.1
    · subst e
      cases b <;>
        simp [liftGerm, germValue, germWord, ht, pathChain, cellCoefficient_single,
          fox_inv, coefficientMap_grp]
    · have hni : i ≠ ⟨e, ht⟩ := fun h => hi (congrArg Subtype.val h).symm
      cases b <;>
        simp [liftGerm, germWord, ht, pathChain, cellCoefficient_single,
          fox_inv, hni, hi]

/-- The whole lifted marked path has the translated Fox coefficient of its
actual tree word. No quotient of G or augmentation is taken. -/
theorem cellCoefficient_liftPath (i : NonTree T) (g : G) (p : List (K.E × Bool)) :
    cellCoefficient (G := G) i.1 (pathChain (liftPath T φ p g)) =
      MonoidAlgebra.single g 1 * coefficientMap T φ (fox i (pathWord T p)) := by
  induction p generalizing g with
  | nil => simp
  | cons e p ih =>
    rw [liftPath_cons, (by simp [pathChain] : pathChain _ =
        pathChain [liftGerm T φ g e] + pathChain (liftPath T φ p (g * germValue T φ e))), map_add, cellCoefficient_liftGerm, ih, pathWord_cons, fox_mul,
      map_add, map_mul, coefficientMap_grp, mul_add, ← mul_assoc,
      MonoidAlgebra.single_mul_single]
    rfl

variable [Fintype K.F]

/-- The actual cellular two-boundary has exactly the received Fox coordinates. -/
theorem cellCoefficient_bdry2 (i : NonTree T) (c : (G × K.F) →₀ ℤ) :
    cellCoefficient (G := G) i.1 (bdry2 (cover T φ) c) =
      ∑ t : K.F, cellCoefficient t c * coefficientMap T φ (fox i (treeRel T t)) := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd =>
    simp  [hc, hd, add_mul, Finset.sum_add_distrib]
  | single x n =>
    obtain ⟨g, t⟩ := x
    rw [bdry2_single, map_smul]
    change n • cellCoefficient  i.1 (pathChain (liftPath T φ _ g)) = _
    rw [cellCoefficient_liftPath, ← smul_mul_assoc]
    simp [cellCoefficient_single, treeRel]

end FiniteChains.Comb.ReceivedTree
namespace FiniteChains.Comb.ReceivedTree
open SpanningTree
/-! Edge chains are determined by their non-tree coordinates and off-root boundary. -/
variable {K : Complex2.{u}} (T : SpanningTree K) {G : Type u} [Group G]
  (φ : PresGroup (treeRel T) →* G)

theorem edgeChain_eq_zero_of_nonTree_coordinates (c : (G × K.E) →₀ ℤ)
    (hc : ∀ i : NonTree T, cellCoefficient i.1 c = 0)
    (hb : ∀ g v, v ≠ T.root → bdry1 (cover T φ) c (g, v) = 0) : c = 0 := by
  refine treeChain_eq_zero_off_root (T := T) (fun _ => rfl)
    (fun x h => by simp [cover, tgt, germValue, germWord, h]) (fun x hx => ?_)
    fun w hw => (bdry1_apply (cover T φ) c w).symm.trans (hb w.1 w.2 hw)
  by_contra ht
  have h := congrArg (fun a : MonoidAlgebra ℤ G => a.coeff x.1) (hc ⟨x.2, ht⟩)
  change (cellCoefficient (⟨x.2, ht⟩ : NonTree T).1 c).coeff x.1 = 0 at h
  rw [cellCoefficient_apply] at h
  exact (Finsupp.mem_support_iff.mp hx) h

/-- In particular, one-chains with boundary supported over the root are
determined by their non-tree Fox coordinates, even if they are not cycles. -/
theorem edgeChains_eq_of_nonTree_coordinates (c d : (G × K.E) →₀ ℤ)
    (hc : ∀ i : NonTree T, cellCoefficient i.1 c = cellCoefficient i.1 d)
    (hb : ∀ g v, v ≠ T.root →
      bdry1 (cover T φ) c (g, v) = bdry1 (cover T φ) d (g, v)) : c = d := by
  apply sub_eq_zero.mp
  apply edgeChain_eq_zero_of_nonTree_coordinates T φ
  · intro i
    rw [map_sub, hc, sub_self]
  · intro g v hv
    rw [map_sub, Finsupp.sub_apply, hb g v hv, sub_self]

end FiniteChains.Comb.ReceivedTree
namespace FiniteChains.Comb
/-! Deck transformations act on genuine cellular chains and preserve their boundary. -/
variable {X : Complex2.{u}} {G : Type v} [Group G]

/-- The cellular self-map supplied by a deck transformation. -/
def DeckAction.cellHom (D : DeckAction X G) (g : G) : Hom X X where
  onV := D.smulV g
  onE := D.smulE g
  onF := D.smulF g
  src_onE := D.src_smul g
  tgt_onE := D.tgt_smul g
  base_onF := D.base_smul g
  att_onF := D.att_smul g

def DeckAction.faceChains (D : DeckAction X G) (g : G) :
    (X.F →₀ ℤ) →ₗ[ℤ] (X.F →₀ ℤ) := chain2 (D.cellHom g)

theorem DeckAction.faceChains_boundary (D : DeckAction X G) (g : G) (c : X.F →₀ ℤ) :
    bdry2 X (D.faceChains g c) = chain1 (D.cellHom g) (bdry2 X c) :=
  bdry2_chain2 _ _

theorem DeckAction.faceChains_mul (D : DeckAction X G) (g h : G) (c : X.F →₀ ℤ) :
    D.faceChains (g * h) c = D.faceChains g (D.faceChains h c) := by
  change _ =
    Finsupp.mapDomain _ (Finsupp.mapDomain _ c)
  rw [← Finsupp.mapDomain_comp]
  exact congrArg (fun f => Finsupp.mapDomain f c) (funext (D.mul_smulF g h))

/-- Transport a concrete filling along a deck transformation. -/
theorem DeckAction.transport_filling (D : DeckAction X G) (g : G)
    (c : X.F →₀ ℤ) (p : List (X.E × Bool)) (hc : bdry2 X c = pathChain p) :
    bdry2 X (D.faceChains g c) = pathChain (mapPath (D.cellHom g) p) := by
  rw [D.faceChains_boundary, hc]
  exact (pathChain_map _ _).symm

/-- Forgetting the deck coordinate is invariant under the actual universal-cover action. -/
theorem hurewicz_deck_faceChains (a : X.V) (g : Pi1 X a)
    (c : (uCover X a).F →₀ ℤ) :
    hurewicz X a ((univDeck X a).faceChains g c) = hurewicz X a c := by
  change Finsupp.mapDomain _
    (Finsupp.mapDomain _ c) = _
  rw [← Finsupp.mapDomain_comp]
  rfl

end FiniteChains.Comb
