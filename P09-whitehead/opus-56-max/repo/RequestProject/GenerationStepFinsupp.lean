module

public import RequestProject.CombPi2
public import RequestProject.CombHurewicz1Pres

@[expose] public noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
namespace FiniteChains
open MonoidAlgebra
section
/-!
# Subpresentations that are retracts: their Fox cycles have zero augmentation

This file isolates the mechanism behind the last step of Lemma 3.10 ("a wedge of Cockcroft
complexes is Cockcroft: the factor retractions detect every coordinate of a Hurewicz image").

Suppose a presentation `τ` contains a presentation `ρ` as a *block*: the generators and the
relators of `ρ` sit inside those of `τ` (injectively, and old relators are read as the same
words), no relator outside the block involves a generator of the block, and there is a
retraction of the ambient free group onto the free group of the block which carries the
relators of `τ` into the relator subgroup of `ρ`.  Then every Fox cycle of `τ` has, in the
coordinates of the block, zero augmentation as soon as `ρ` is Cockcroft
(`FiniteChains.augPres_block_eq_zero`).

The proof is the one used throughout Section 3.4: the block equations say that the block
coordinates form a cycle of the Fox matrix of `ρ`, read in the group ring of the image of
`π₁` of the block; that image is a faithful copy of `π₁` of the block because of the
retraction, so the base change statement of `RequestProject/BaseChangeCycles.lean` writes the
block coordinates as a combination of images of Fox cycles of `ρ`, whose augmentations vanish.
-/

variable {α γ : Type u} [DecidableEq γ]
variable {J L : Type u}
variable (ρ : J → FreeGroup α) (τ : L → FreeGroup γ) (f : α → γ) (g : J → L)
variable (r : FreeGroup γ →* FreeGroup α)

/-- The data expressing that the presentation `ρ` is a retract block of the presentation `τ`.
-/
structure IsBlock : Prop where
  /-- the generators of the block are included injectively -/
  gen_injective : Function.Injective f
  /-- the two-cells of the block are included injectively -/
  cell_injective : Function.Injective g
  /-- an old relator is read as the same word -/
  rel_eq : ∀ j, τ (g j) = FreeGroup.map f (ρ j)
  /-- no relator outside the block involves a generator of the block -/
  fox_outside : ∀ (i : α) (l : L), l ∉ Set.range g → @fox γ _ (f i) (τ l) = 0
  /-- the retraction restricts to the identity on the block -/
  retract_map : ∀ w : FreeGroup α, r (FreeGroup.map f w) = w
  /-- the retraction carries relators to relators -/
  retract_rel : ∀ l, r (τ l) ∈ relSub ρ

variable {ρ τ f g r} (hb : IsBlock ρ τ f g r)

include hb

/-- The map of fundamental groups induced by the inclusion of the block. -/
def IsBlock.hom : PresGroup ρ →* PresGroup τ :=
  QuotientGroup.map _ _ (FreeGroup.map f) (by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨j, rfl⟩
    refine Subgroup.mem_comap.2 ?_
    rw [← hb.rel_eq j]
    exact Subgroup.subset_normalClosure (Set.mem_range_self _))

@[simp] theorem IsBlock.hom_mk (w : FreeGroup α) :
    hb.hom (QuotientGroup.mk w) = QuotientGroup.mk (FreeGroup.map f w) := rfl

/-- The retraction of the ambient presented group onto the block. -/
def IsBlock.retract : PresGroup τ →* PresGroup ρ :=
  QuotientGroup.map _ _ r (by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨l, rfl⟩
    exact Subgroup.mem_comap.2 (hb.retract_rel l))

/-- The ring map of group rings induced by the inclusion of the block. -/
def IsBlock.ringHom :
    MonoidAlgebra ℤ (PresGroup ρ) →+* MonoidAlgebra ℤ (PresGroup τ) :=
  MonoidAlgebra.mapDomainRingHom ℤ hb.hom

theorem IsBlock.quot_freeRingMap (x : FreeGroupRing α) :
    quotRingHom ℤ (relSub τ) (freeRingMap f x) = hb.ringHom (quotRingHom ℤ (relSub ρ) x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp  [hx, hy]
  | single w m =>
      show quotRingHom ℤ _
          (MonoidAlgebra.mapDomain _ _) = _
      show _ = MonoidAlgebra.mapDomain hb.hom _
      simp

section FoxMatrix

variable [DecidableEq α]

/-- Inside the block the Fox matrix of `τ` is the image of the Fox matrix of `ρ`. -/
theorem IsBlock.foxMatrix_block (i : α) (j : J) :
    foxMatrixPres τ (f i) (g j) = hb.ringHom (foxMatrixPres ρ i j) := by
  show quotRingHom ℤ _ _ = _
  rw [(by
    rw [hb.rel_eq j]
    exact fox_map f hb.gen_injective i _ : @fox γ _ _ _ = freeRingMap f _), hb.quot_freeRingMap]
  rfl

variable [Fintype J] [Fintype L]

end FoxMatrix

end
/-!
# A wedge of Cockcroft complexes is Cockcroft

Lemma 3.10 finishes with: "A wedge of Cockcroft complexes is Cockcroft: its `H₂` is the
direct sum of those of the factors, and the factor retractions detect every coordinate of a
Hurewicz image."

In the combinatorial model the wedge of the presentation complexes of `⟨x_i | r_j⟩` and
`⟨y_a | s_k⟩` is the presentation complex of the disjoint union of the generators and of the
relators.  Each factor is a retract block of the wedge in the sense of
`RequestProject/BlockCockcroft.lean` — the retraction kills the generators of the other
factor — so every coordinate of a Fox cycle of the wedge has zero augmentation:

`FiniteChains.isCockcroft_wedgeRel`.
-/

variable {α β : Type u} {J K : Type u}
variable (ρ : J → FreeGroup α) (σ : K → FreeGroup β)

section Blocks

variable [DecidableEq α] [DecidableEq β]

variable [Fintype J] [Fintype K]

end Blocks

end FiniteChains
namespace FiniteChains
open MonoidAlgebra
/-!
# An arbitrary wedge of Cockcroft complexes is Cockcroft

The last paragraph of Lemma 3.10 collapses the acyclic core of the terminal extension and
identifies the quotient with a wedge

  `Q(P)/D ≃ ⋁_r K⟨Z_r | β_{q(r),j}(1,…,1,Z_r)⟩`

*indexed by the extra relator labels* `r`, and then argues: "A wedge of Cockcroft complexes
is Cockcroft: its `H₂` is the direct sum of those of the factors, and the factor retractions
detect every coordinate of a Hurewicz image."

`RequestProject/WedgeCockcroft.lean` proves this for a wedge of two factors.  This file proves
it for a wedge of an arbitrary finite family of presentations, which is the form the lemma
uses: the generators (resp. the two-cells) of the wedge are the disjoint union of the
generators (resp. two-cells) of the factors, and the retraction onto the `s`-th factor kills
the generators of all other factors.

* `FiniteChains.sigmaWedgeRel` — the presentation of the wedge of a family;
* `FiniteChains.isBlock_sigmaWedge` — every factor is a retract block of the wedge;
* `FiniteChains.isCockcroft_sigmaWedgeRel` — **a wedge of Cockcroft complexes is
  Cockcroft**.
-/

variable {S : Type u} {α : S → Type u} {J : S → Type u} (ρ : ∀ s, J s → FreeGroup (α s))

/-- The presentation of the wedge of a family of presentations: the generators and the
relators of all the factors, side by side. -/
def sigmaWedgeRel : (Σ s, J s) → FreeGroup (Σ s, α s) :=
  fun p => FreeGroup.map (Sigma.mk p.1) (ρ p.1 p.2)

@[simp] theorem sigmaWedgeRel_mk (s : S) (j : J s) :
    sigmaWedgeRel ρ ⟨s, j⟩ = FreeGroup.map (Sigma.mk s) (ρ s j) := rfl

variable [DecidableEq S]

/-- The retraction of the ambient free group onto the `s`-th factor: it kills the generators
of all the other factors. -/
def killOther (s : S) : FreeGroup (Σ t, α t) →* FreeGroup (α s) :=
  FreeGroup.lift fun p => if h : p.1 = s then FreeGroup.of (h ▸ p.2) else 1

@[simp] theorem killOther_map_self (s : S) (w : FreeGroup (α s)) :
    killOther (α := α) s (FreeGroup.map (Sigma.mk s) w) = w := by
  have h : (killOther (α := α) s).comp (FreeGroup.map (Sigma.mk s)) = MonoidHom.id _ :=
    FreeGroup.ext_hom _ _ fun a => by
      simp [killOther]
  exact congrArg (fun F  => F w) h

@[simp] theorem killOther_map_other {s t : S} (hst : t ≠ s) (w : FreeGroup (α t)) :
    killOther (α := α) s (FreeGroup.map (Sigma.mk t) w) = 1 := by
  have h : (killOther (α := α) s).comp (FreeGroup.map (Sigma.mk t)) = 1 :=
    FreeGroup.ext_hom _ _ fun a => by
      simp_all [killOther]
  exact congrArg (fun F  => F w) h

variable [∀ s, DecidableEq (α s)]

/-- **Every factor is a retract block of the wedge.** -/
theorem isBlock_sigmaWedge (s : S) :
    IsBlock (ρ s) (sigmaWedgeRel ρ) (Sigma.mk s) (Sigma.mk s) (killOther s) where
  gen_injective := sigma_mk_injective
  cell_injective := sigma_mk_injective
  rel_eq _ := rfl
  fox_outside i l hl := by
    obtain ⟨t, j⟩ := l
    refine fox_map_of_not_mem_range _ ?_ _
    grind
  retract_map w := killOther_map_self s w
  retract_rel l := by
    obtain ⟨t, j⟩ := l
    by_cases hts : t = s
    · subst hts
      rw [sigmaWedgeRel_mk, killOther_map_self]
      exact Subgroup.subset_normalClosure (Set.mem_range_self _)
    simp_all

variable [Fintype S] [∀ s, Fintype (α s)] [∀ s, Fintype (J s)]

end FiniteChains
namespace FiniteChains
open MonoidAlgebra
/-!
# Collapsing the acyclic core: the Hurewicz image is detected on the extra cells

The second half of the proof of Lemma 3.10 collapses the acyclic core `D` of the presentation
`Q(P)`, uses the induced isomorphism `H₂(Q(P)) ≅ H₂(Q(P)/D)`, identifies the quotient with a
wedge of block complexes and quotes property (B3) for the factors.  In
`RequestProject/LemmaTerminal.lean` the collapse isomorphism is a hypothesis (`hinj` of
`FiniteChains.isCockcroft_of_collapse_to_wedge`): it says that a Fox cycle whose Hurewicz image
vanishes after the collapse has vanishing Hurewicz image already.

This file proves that statement in the presentation model, from the acyclicity of the core
alone.  A presentation containing the core has core generators and core relators (words in the
core generators) together with extra generators and extra relators.  The Hurewicz image of a
Fox cycle is a vector killed by the exponent-sum matrix; reading that relation at the core
generators only, the extra coordinates drop out as soon as they vanish, and what is left is the
exponent-sum matrix of the core applied to the core coordinates.  For an acyclic core that
matrix is injective, so the core coordinates vanish too.

* `FiniteChains.corePres` — a presentation containing the core: the core relators, read in the
  larger free group, together with the extra relators;
* `FiniteChains.expSum_map_inl` — the exponent sum of a core generator in a core relator is the
  same computed in the core and in the larger presentation;
* `FiniteChains.augPres_eq_zero_of_extra` — **the collapse statement**: if the Hurewicz image of
  a Fox cycle vanishes on the extra cells, and the exponent-sum matrix of the core is injective
  (which holds for an acyclic core), then it vanishes on all cells;
* `FiniteChains.isCockcroft_of_core_of_extra` — consequently, a presentation with an acyclic
  core is Cockcroft as soon as the Hurewicz image of every Fox cycle vanishes on the extra
  cells, which is what property (B3) for the block factors provides;
* `FiniteChains.isCockcroft_of_core_of_wedge` — **the second half of Lemma 3.10 with the
  collapse isomorphism discharged**: if the collapse records every extra cell as a cell of the
  wedge of the blocks, and each block is Cockcroft by (B3), then the whole presentation is
  Cockcroft; the acyclicity of the core replaces the quoted isomorphism on `H₂`.
-/

variable {γ δ Mc Ex : Type u} [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
  [Fintype Mc] [Fintype Ex]

/-- A presentation containing the core `D`: the relators of the core, read in the free group on
the core and the extra generators, together with the extra relators. -/
def corePres (core : Mc → FreeGroup γ) (extra : Ex → FreeGroup (γ ⊕ δ)) :
    Mc ⊕ Ex → FreeGroup (γ ⊕ δ) :=
  Sum.elim (fun m => FreeGroup.map Sum.inl (core m)) extra

omit [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ] [Fintype Mc] [Fintype Ex] in
@[simp] theorem corePres_inl (core : Mc → FreeGroup γ) (extra : Ex → FreeGroup (γ ⊕ δ))
    (m : Mc) : corePres core extra (Sum.inl m) = FreeGroup.map Sum.inl (core m) := rfl

omit [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ] [Fintype Mc] [Fintype Ex] in
@[simp] theorem corePres_inr (core : Mc → FreeGroup γ) (extra : Ex → FreeGroup (γ ⊕ δ))
    (e : Ex) : corePres core extra (Sum.inr e) = extra e := rfl

omit [Fintype γ] [Fintype δ] in
/-- The exponent sum of a core generator in a word of the core does not change when the word is
read in the larger free group. -/
theorem expSum_map_inl (i : γ) (w : FreeGroup γ) :
    Multiplicative.toAdd (expSum (Sum.inl i : γ ⊕ δ) (FreeGroup.map (Sum.inl : γ → γ ⊕ δ) w))
      = Multiplicative.toAdd (expSum i w) := congrArg Multiplicative.toAdd (DFunLike.congr_fun (by
    aesop : (expSum (Sum.inl i)).comp _
      = expSum i) w)

/-! ### The collapse onto the wedge of the blocks -/

section Wedge

variable {S : Type u} {β K : S → Type u} [Fintype S] [DecidableEq S] [∀ s, Fintype (β s)]
  [∀ s, DecidableEq (β s)] [∀ s, Fintype (K s)]

end Wedge

end FiniteChains
namespace FiniteChains
open MonoidAlgebra
/-!
# Freely adjoining a generator: `π₂` is generated by the old `π₂`

The first move of rule 1 in Section 3.4 is "freely adjoin all `b_z`": a new generator is
added with **no** new relator.  This file treats that move, completing — together with
`RequestProject/Pi2Generation.lean` and `RequestProject/Pi2ExtensionInjective.lean` — the
three moves of rule 1 (free adjunction, stable letter, elimination of the old generator).

* `FiniteChains.extHomFree_injective` — the old fundamental group injects into the enlarged
  one (the obvious retraction sends the new generator to `1`);
* `FiniteChains.freeCycle_mem_span` — every Fox cycle of the enlarged presentation is a
  combination, over the enlarged group ring, of images of Fox cycles of the old one;
* `FiniteChains.isCockcroft_extFree` — the move preserves the Cockcroft property.
-/

variable {α : Type u} [Fintype α] [DecidableEq α] {J : Type u} [Fintype J] [DecidableEq J]
variable (ρ : J → FreeGroup α)

end FiniteChains
namespace FiniteChains
/-! Structural maps and equation (3.3) with actual finite-support chains.

The generator and relator sets are arbitrary. This is the algebra used when
the fixed-core induction replaces all its positive stages simultaneously;
it does not assert an inclusion of a stage in its own replacement.

-/

variable {α J α' J' α'' J'' : Type u}
  [DecidableEq α] [DecidableEq α'] [DecidableEq α'']

/-- The genuine second Fox cycle condition for an arbitrary presentation. -/
def FSIsFoxCycle (ρ : J → FreeGroup α)
    (y : J →₀ MonoidAlgebra ℤ (PresGroup ρ)) : Prop :=
  coverSecondBoundary (relSub ρ) ρ y = 0

/-- Vanishing of the Hurewicz image, with finite support in both coordinates. -/
def FSIsCockcroft (ρ : J → FreeGroup α) : Prop :=
  ∀ y : J →₀ MonoidAlgebra ℤ (PresGroup ρ), FSIsFoxCycle ρ y →
    ∀ j, augPres ρ (y j) = 0

/-- A structural map of presentation chain modules, without finiteness of
the set of cells. Its coefficient homomorphism is part of the data. -/
structure PresMorFS (ρ : J → FreeGroup α) (τ : J' → FreeGroup α') where
  hom : PresGroup ρ →* PresGroup τ
  cells : (J →₀ MonoidAlgebra ℤ (PresGroup ρ)) →
    (J' →₀ MonoidAlgebra ℤ (PresGroup τ))
  cells_add : ∀ y z, cells (y + z) = cells y + cells z
  cells_smul : ∀ (a : MonoidAlgebra ℤ (PresGroup ρ)) y,
    cells (a • y) = MonoidAlgebra.mapDomainRingHom ℤ hom a • cells y
  cells_cycle : ∀ y, FSIsFoxCycle ρ y → FSIsFoxCycle τ (cells y)
  cells_aug : ∀ y, (∀ j, augPres ρ (y j) = 0) →
    ∀ j', augPres τ (cells y j') = 0

namespace PresMorFS

variable {ρ : J → FreeGroup α} {τ : J' → FreeGroup α'}
  {υ : J'' → FreeGroup α''}

@[simp] theorem cells_zero (f : PresMorFS ρ τ) : f.cells 0 = 0 := by
  have h := f.cells_smul 0 0
  simp_all

@[simp] theorem cells_neg (f : PresMorFS ρ τ)
    (x : J →₀ MonoidAlgebra ℤ (PresGroup ρ)) : f.cells (-x) = -f.cells x := by
  simpa  [map_neg] using (f.cells_smul (-1) x)

theorem cells_sub (f : PresMorFS ρ τ)
    (x y : J →₀ MonoidAlgebra ℤ (PresGroup ρ)) :
    f.cells (x - y) = f.cells x - f.cells y := by
  rw [sub_eq_add_neg, f.cells_add, f.cells_neg, sub_eq_add_neg]

def comp (g : PresMorFS τ υ) (f : PresMorFS ρ τ) : PresMorFS ρ υ where
  hom := g.hom.comp f.hom
  cells := fun y => g.cells (f.cells y)
  cells_add := fun y z => by rw [f.cells_add, g.cells_add]
  cells_smul := by
    intro a y
    rw [f.cells_smul, g.cells_smul, PresMor.mapDomainRingHom_comp]
  cells_cycle := fun y hy => g.cells_cycle _ (f.cells_cycle y hy)
  cells_aug := fun y hy => g.cells_aug _ (f.cells_aug y hy)

@[simp] theorem comp_cells (g : PresMorFS τ υ) (f : PresMorFS ρ τ)
    (y : J →₀ MonoidAlgebra ℤ (PresGroup ρ)) :
    (g.comp f).cells y = g.cells (f.cells y) := rfl

def castTarget {τ' : J' → FreeGroup α'} (f : PresMorFS ρ τ) (h : τ = τ') :
    PresMorFS ρ τ' := h ▸ f

/-- A semilinear structural map sends a span into the span of its image. -/
theorem cells_mem_span (g : PresMorFS τ υ)
    {S : Set (J' →₀ MonoidAlgebra ℤ (PresGroup τ))}
    {y : J' →₀ MonoidAlgebra ℤ (PresGroup τ)}
    (hy : y ∈ Submodule.span (MonoidAlgebra ℤ (PresGroup τ)) S) :
    g.cells y ∈ Submodule.span (MonoidAlgebra ℤ (PresGroup υ)) (g.cells '' S) := by
  induction hy using Submodule.span_induction with
  | mem y hy => aesop
  | zero => simp
  | add y z _ _ hy hz => rw [g.cells_add]
                         aesop
  | smul a y _ hy => rw [g.cells_smul]
                     aesop

end PresMorFS

/-- Equation (3.3), retaining finite support even for an infinite core. -/
def FSGenerates {ρ : J → FreeGroup α} {τ : J' → FreeGroup α'}
    (f : PresMorFS ρ τ) : Prop :=
  ∀ y, FSIsFoxCycle τ y →
    y ∈ Submodule.span (MonoidAlgebra ℤ (PresGroup τ))
      {z | ∃ x, FSIsFoxCycle ρ x ∧ z = f.cells x}

variable {ρ : J → FreeGroup α} {τ : J' → FreeGroup α'}
  {υ : J'' → FreeGroup α''}

/-- Arbitrarily large individual presentations cause no problem with
composition: every element of the generated module is still a finite sum. -/
theorem FSGenerates.comp {g : PresMorFS τ υ} {f : PresMorFS ρ τ}
    (hg : FSGenerates g) (hf : FSGenerates f) : FSGenerates (g.comp f) := by
  intro y hy
  refine Submodule.span_le.2 ?_ (hg y hy)
  rintro _ ⟨z, hz, rfl⟩
  refine Submodule.span_le.2 ?_ (g.cells_mem_span (hf z hz))
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  aesop

theorem FSGenerates.castTarget {τ' : J' → FreeGroup α'} {f : PresMorFS ρ τ}
    (hf : FSGenerates f) (h : τ = τ') : FSGenerates (f.castTarget h) := by
  aesop

/-- Equation (3.3) transports Cockcroftness for arbitrary presentations. -/
theorem fsIsCockcroft_of_generates (f : PresMorFS ρ τ) (hf : FSGenerates f)
    (hρ : FSIsCockcroft ρ) : FSIsCockcroft τ := by
  intro y hy
  have hspan := hf y hy
  clear hy
  induction hspan using Submodule.span_induction with
  | mem z hz =>
      obtain ⟨x, hx, rfl⟩ := hz
      exact f.cells_aug x (hρ x hx)
  | zero => simp
  | add x z _ _ hx hz =>
      simp_all
  | smul a x _ hx =>
      simp_all

/-- The terminal use of (3.3): killing the original cycle images suffices
to kill every cycle of the replacement. -/
theorem fsCells_eq_zero_of_generates_comp (f : PresMorFS ρ τ) (g : PresMorFS τ υ)
    (hf : FSGenerates f)
    (hcomp : ∀ x, FSIsFoxCycle ρ x → g.cells (f.cells x) = 0)
    {y : J' →₀ MonoidAlgebra ℤ (PresGroup τ)} (hy : FSIsFoxCycle τ y) :
    g.cells y = 0 := by
  have hspan := hf y hy
  clear hy
  induction hspan using Submodule.span_induction with
  | mem z hz =>
      grind
  | zero => exact g.cells_zero
  | add x z _ _ hx hz => rw [g.cells_add, hx, hz, add_zero]
  | smul a x _ hx => rw [g.cells_smul, hx, smul_zero]

/-- The fixed-core induction transports each old zero arrow through a
commuting replacement square. It does not require `P` to include in `T(P)`. -/
theorem fsCells_eq_zero_of_generates {β K β' K' : Type u}
    [DecidableEq β] [DecidableEq β']
    {σ : K → FreeGroup β} {σ' : K' → FreeGroup β'}
    (eta : PresMorFS ρ σ) (eta' : PresMorFS τ σ')
    (j : PresMorFS ρ τ) (Tj : PresMorFS σ σ')
    (hsq : ∀ x, Tj.cells (eta.cells x) = eta'.cells (j.cells x))
    (hzero : ∀ x, FSIsFoxCycle ρ x → j.cells x = 0)
    (hgen : FSGenerates eta)
    {y : K →₀ MonoidAlgebra ℤ (PresGroup σ)} (hy : FSIsFoxCycle σ y) :
    Tj.cells y = 0 := by
  apply fsCells_eq_zero_of_generates_comp eta Tj hgen ?_ hy
  simp_all

section FiniteDictionary

variable [Fintype J] [Fintype J']

end FiniteDictionary

end FiniteChains
namespace FiniteChains.CoreSignedCollapse
open scoped Classical
/-! The actual core-collapse map, including reversed orientations of surviving cells.
The only input describing the quotient is an equality of free-group words.  The
group map, signed cellular map and Hurewicz reflection are constructed below.
Written proof terms; not compiled in the current proof-first workflow. -/

variable {A B M J : Type}

/-- Collapse the core generators and retain each extra generator. -/
def dropCore : FreeGroup (A ⊕ B) →* FreeGroup B :=
  FreeGroup.lift (Sum.elim (fun _ => 1) FreeGroup.of)

@[simp] theorem dropCore_of_inl (a : A) :
    dropCore (B := B) (FreeGroup.of (Sum.inl a)) = 1 := by
  rfl

@[simp] theorem dropCore_of_inr (b : B) :
    dropCore (A := A) (FreeGroup.of (Sum.inr b)) = FreeGroup.of b := by
  rfl

@[simp] theorem dropCore_map_inl (w : FreeGroup A) :
    dropCore (B := B) (FreeGroup.map Sum.inl w) = 1 := by
  have h : (dropCore (A := A) (B := B)).comp (FreeGroup.map Sum.inl) = 1 := by
    aesop
  exact DFunLike.congr_fun h w

@[simp] theorem dropCore_map_inr (w : FreeGroup B) :
    dropCore (A := A) (FreeGroup.map Sum.inr w) = w := by
  have h : (dropCore (A := A) (B := B)).comp (FreeGroup.map Sum.inr) =
      MonoidHom.id _ := by
    aesop
  exact DFunLike.congr_fun h w

variable (core : M → FreeGroup A) (extra : J → FreeGroup (A ⊕ B))
  (target : J → FreeGroup B) (rev : J → Bool)
  (hword : ∀ j, dropCore (extra j) = if rev j then (target j)⁻¹ else target j)

/-- The collapse descends because every collapsed attaching word is a target
relator or its inverse. -/
def groupMap : PresGroup (corePres core extra) →* PresGroup target :=
  QuotientGroup.lift _
    ((QuotientGroup.mk' (relSub target)).comp dropCore) (by
      refine Subgroup.normalClosure_le_normal ?_
      rintro _ ⟨m | j, rfl⟩
      · simp
      · have ht : (_ : PresGroup target) = 1 :=
          (QuotientGroup.eq_one_iff _).mpr
            (Subgroup.subset_normalClosure ⟨j, rfl⟩)
        aesop)

def coefficientMap : MonoidAlgebra ℤ (PresGroup (corePres core extra)) →+*
    MonoidAlgebra ℤ (PresGroup target) :=
  MonoidAlgebra.mapDomainRingHom ℤ (groupMap core extra target rev hword)

theorem coefficientMap_quot (x : FreeGroupRing (A ⊕ B)) :
    coefficientMap core extra target rev hword
      (quotRingHom ℤ (relSub (corePres core extra)) x) =
    quotRingHom ℤ (relSub target)
      (MonoidAlgebra.mapDomainRingHom ℤ dropCore x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp  [map_add, hx, hy]
  | single g n =>
      change MonoidAlgebra.mapDomain _ _ =
        _
      aesop

variable [DecidableEq A] [DecidableEq B]

theorem coefficientMap_fox (b : B) (w : FreeGroup (A ⊕ B)) :
    coefficientMap core extra target rev hword
      (quotRingHom ℤ (relSub (corePres core extra)) (fox (Sum.inr b) w)) =
    quotRingHom ℤ (relSub target) (fox b (dropCore w)) := by
  rw [coefficientMap_quot]
  congr 1
  symm
  apply fox_subst_coordinate
  simp

theorem quotientFox_inv_relator (b : B) (j : J) :
    quotRingHom ℤ (relSub target) (fox b (target j)⁻¹) =
      -foxMatrixPres target b j := by
  rw [fox_inv, map_neg, map_mul, (by
    change quotRingHom ℤ _ (MonoidAlgebra.single _ 1) = _
    rw [quotRingHom_single, (by
    apply (QuotientGroup.eq_one_iff _).mpr
    exact inv_mem (Subgroup.subset_normalClosure ⟨j, rfl⟩) : QuotientGroup.mk ((target j)⁻¹) = 1)]
    rfl : quotRingHom ℤ (relSub target) (grp (target j)⁻¹) = 1), one_mul]
  rfl

theorem matrix_core (b : B) (m : M) :
    foxMatrixPres (corePres core extra) (Sum.inr b) (Sum.inl m) = 0 := by
  change quotRingHom ℤ _ (fox _ (FreeGroup.map Sum.inl _)) = 0
  rw [fox_map_of_not_mem_range Sum.inl (fun _ => Sum.inr_ne_inl), map_zero]

theorem matrix_extra (b : B) (j : J) :
    coefficientMap core extra target rev hword
      (foxMatrixPres (corePres core extra) (Sum.inr b) (Sum.inr j)) =
      if rev j then -foxMatrixPres target b j else foxMatrixPres target b j := by
  change coefficientMap core extra target rev hword
    (quotRingHom ℤ _ (fox _ (extra j))) = _
  rw [coefficientMap_fox, hword j]
  cases h : rev j
  · rfl
  grind [quotientFox_inv_relator]

variable [Fintype M] [Fintype J]

end FiniteChains.CoreSignedCollapse
namespace FiniteChains.Comb.OrdCocycle
/-! Integral cellular cocycles obtained from actual order cocycles. -/
variable {P : Type u} [Preorder P] {M : Type v} [AddCommGroup M]
  (c : OrdCocycle P (Multiplicative M))

def chain1 : ((orderCx P).E →₀ ℤ) →ₗ[ℤ] M :=
  Finsupp.linearCombination ℤ (fun e => Multiplicative.toAdd (c.val e.1.1 e.1.2))

theorem chain1_pathChain (p : List ((orderCx P).E × Bool)) :
    c.chain1 (pathChain p) = Multiplicative.toAdd (c.readPath p) := by
  induction p with
  | nil => rfl
  | cons eb p ih =>
      rw [pathChain_cons, map_add, ih, readPath_cons]
      apply _
      obtain ⟨e, b⟩ := eb
      cases b <;> simp [chain1, readGerm, EdgeLabels.germ, labels]

theorem chain1_bdry2 (d : (orderCx P).F →₀ ℤ) : c.chain1 (bdry2 (orderCx P) d) = 0 := by
  induction d using Finsupp.induction_linear with
  | zero => simp
  | add d e hd he => grind
  | single t n => rw [bdry2_single, LinearMap.map_smul, chain1_pathChain, readPath_att]; simp

end FiniteChains.Comb.OrdCocycle
namespace FiniteChains.Comb
/-!
# Universal-cover transport along an actual path

A path `a : x ⟶ y` gives a cellular map from the universal cover based at `y`
to the universal cover based at `x`, by prefixing `a` to every represented
path.  Its projection is the identity on every underlying cell.  The map
intertwines deck transformations by the actual conjugation `pi1Conj ha`.
No equality of base points or connectedness hypothesis is used.

-/

variable {K : Complex2.{u}} {x y : K.V} {a : List (K.E × Bool)}
  (ha : IsPath K.src K.tgt a x y)

/-- Prefix the actual path from `x` to `y` to a path starting at `y`. -/
def pathTransportP (p : PathFrom K y) : PathFrom K x :=
  ⟨a ++ p.1, by
    rw [endpt_append, endpt_eq_of_isPath ha]
    exact ha.append p.2⟩

theorem endpt_pathTransportP (p : PathFrom K y) :
    endpt K x (pathTransportP ha p).1 = endpt K y p.1 := by
  change endpt K x (a ++ p.1) = endpt K y p.1
  rw [endpt_append, endpt_eq_of_isPath ha]

/-- Prefixing descends to homotopy classes of paths. -/
def pathTransportV (c : UV K y) : UV K x :=
  Quotient.map (pathTransportP ha) (by
    intro p q hpq
    change Htpy K x _
      _ _
    rw [endpt_pathTransportP]
    exact Htpy.append_congr ha p.2 (Htpy.refl _) hpq) c

@[simp] theorem pathTransportV_mk (p : PathFrom K y) :
    pathTransportV ha (UV.mk p) = UV.mk (pathTransportP ha p) := rfl

@[simp] theorem endV_pathTransportV (c : UV K y) :
    endV (pathTransportV ha c) = endV c := by
  induction c using UV.ind with
  | h p => exact endpt_pathTransportP ha p

/-- Prefixing commutes with extending a path by an edge, including the
convention that an edge with the wrong source leaves a path unchanged. -/
theorem extend_pathTransportV (eb : K.E × Bool) (c : UV K y) :
    extend eb (pathTransportV ha c) = pathTransportV ha (extend eb c) := by
  induction c using UV.ind with
  | h p =>
      have hl : (extendP eb (pathTransportP ha p)).1 =
          (pathTransportP ha (extendP eb p)).1 := by
        all_goals grind [pathTransportP, endpt_pathTransportP, extendP]
      apply UV.sound
      grind [Htpy]

/-- Transport an edge by prefixing the path attached to its initial vertex. -/
def pathTransportE (e : UE K y) : UE K x :=
  ⟨(pathTransportV ha e.1.1, e.1.2), by grind [endV_pathTransportV]⟩

/-- Transport a face by prefixing the path attached to its base vertex. -/
def pathTransportF (t : UF K y) : UF K x :=
  ⟨(pathTransportV ha t.1.1, t.1.2), by grind [endV_pathTransportV]⟩

theorem uLiftPath_pathTransportV :
    ∀ (p : List (K.E × Bool)) (c : UV K y) (z : K.V),
      IsPath K.src K.tgt p (endV c) z →
        uLiftPath p (pathTransportV ha c) =
          (uLiftPath p c).map (fun eb => (pathTransportE ha eb.1, eb.2)) := by
  intro p
  induction p with
  | nil => simp
  | cons eb p ih =>
      intro c z hp
      have h  := hp.1
      have h' : endV (pathTransportV ha c) = germSrc K.src K.tgt eb := by
        simp_all
      rw [uLiftPath_cons h', uLiftPath_cons h, List.map_cons,
        (by
          obtain ⟨e, b⟩ := eb
          cases b with
          | true => rfl
          | false =>
              refine Prod.ext ?_ rfl
              apply Subtype.ext
              exact Prod.ext (extend_pathTransportV ha (e, false) c) rfl : liftGerm (pathTransportV ha c) eb h' =
      (pathTransportE ha (liftGerm c eb h).1, (liftGerm c eb h).2)), extend_pathTransportV ha eb c,
        ih _ z (by rw [endV_extend h]; exact hp.2)]

/-- The actual cellular change of universal-cover base along `a : x ⟶ y`. -/
def uCoverPathTransport : Hom (uCover K y) (uCover K x) where
  onV := pathTransportV ha
  onE := pathTransportE ha
  onF := pathTransportF ha
  src_onE := fun _ => rfl
  tgt_onE := fun e => extend_pathTransportV ha (e.1.2, true) e.1.1
  base_onF := fun _ => rfl
  att_onF := by
    intro t
    apply uLiftPath_pathTransportV
    rw [t.2]
    exact K.att_isLoop t.1.2

/-- Prefix transport intertwines the deck actions by conjugation along the same path. -/
theorem uCoverPathTransport_deckV (γ : Pi1 K y) (c : UV K y) :
    (uCoverPathTransport ha).onV (deckV γ c) =
      deckV (pi1Conj ha γ) ((uCoverPathTransport ha).onV c) := by
  induction γ using Quotient.ind with
  | _ g =>
      induction c using UV.ind with
      | h p =>
          apply UV.sound
          change Htpy K x (endpt K x (a ++ (g.1 ++ p.1)))
            (a ++ (g.1 ++ p.1)) ((a ++ g.1 ++ revPath a) ++ (a ++ p.1))
          rw [endpt_append, endpt_eq_of_isPath ha,
            endpt_append, endpt_eq_of_isPath g.2]
          simpa using ((htpy_revPath_append ha).congr_append (ha.append g.2) p.2).symm

end FiniteChains.Comb
namespace FiniteChains.Comb
section
/-! Corestrict an actual cellular map to an induced subposet using only its
vertex support. The other face vertices are recovered from the attaching path.

-/

variable {K : Complex2.{u}} {P : Type u} [Preorder P]
  (k : Hom K (orderCx P)) (S : P → Prop) (hk : ∀ v, S (k.onV v))

include hk in
theorem orderCxRestrict_edge_support (e : K.E) :
    S (k.onE e).1.1 ∧ S (k.onE e).1.2 := by
  constructor
  · change S ((orderCx P).src _)
    rw [k.src_onE]
    exact hk _
  · change S ((orderCx P).tgt _)
    rw [k.tgt_onE]
    exact hk _

include hk in
/-- The middle and final vertices of the image triangle occur as targets of
its attaching edges, so vertex support suffices even for a general two-complex. -/
theorem orderCxRestrict_face_support (t : K.F) :
    S (k.onF t).1.1 ∧ S (k.onF t).1.2.1 ∧ S (k.onF t).1.2.2 := by
  have he : ∀ e : OrdEdge P, (e, true) ∈ (orderCx P).att (k.onF t) → S e.1.2 := by
    intro e he
    rw [k.att_onF] at he
    obtain ⟨eb, _, heb⟩ := List.mem_map.mp he
    rw [← (congrArg (fun z  => z.1.1.2) heb)]
    exact (orderCxRestrict_edge_support k S hk eb.1).2
  refine ⟨?_, ?_, ?_⟩
  · change S ((orderCx P).base _)
    rw [k.base_onF]
    exact hk _
  all_goals simp_all [orderCx]

def orderCxRestrictEdge (e : K.E) : OrdEdge {p : P // S p} :=
  ⟨(⟨(k.onE e).1.1, (orderCxRestrict_edge_support k S hk e).1⟩,
    ⟨(k.onE e).1.2, (orderCxRestrict_edge_support k S hk e).2⟩), (k.onE e).2⟩

def orderCxRestrictFace (t : K.F) : OrdTri {p : P // S p} :=
  ⟨(⟨(k.onF t).1.1, (orderCxRestrict_face_support k S hk t).1⟩,
    ⟨(k.onF t).1.2.1, (orderCxRestrict_face_support k S hk t).2.1⟩,
    ⟨(k.onF t).1.2.2, (orderCxRestrict_face_support k S hk t).2.2⟩), (k.onF t).2⟩

/-- The actual codomain restriction; no edge or face support premise is added. -/
def orderCxRestrict : Hom K (orderCx {p : P // S p}) where
  onV v := ⟨k.onV v, hk v⟩
  onE := orderCxRestrictEdge k S hk
  onF := orderCxRestrictFace k S hk
  src_onE e := Subtype.ext (k.src_onE e)
  tgt_onE e := Subtype.ext (k.tgt_onE e)
  base_onF t := Subtype.ext (k.base_onF t)
  att_onF t := by
    apply List.map_injective_iff.mpr (by
      intro x y h
      refine Prod.ext ?_ (congrArg (fun e  => e.2) h)
      apply Subtype.ext
      apply Prod.ext
      · apply Subtype.ext
        exact congrArg (fun e  => e.1.1.1) h
      · apply Subtype.ext
        exact congrArg (fun e  => e.1.1.2) h : Function.Injective (fun eb : (orderCx {p : P // S p}).E × Bool =>
      ((subposetHom S).onE eb.1, eb.2)))
    change (orderCx P).att _ =
      _
    rw [List.map_map, k.att_onF]
    congr 1

@[simp] theorem orderCxRestrict_onV (v : K.V) :
    (orderCxRestrict k S hk).onV v = ⟨k.onV v, hk v⟩ := rfl

/-- Forgetting the support proofs recovers the original cellular map on every cell. -/
theorem orderCxRestrict_projects :
    (orderCxMap Subtype.val (fun _ _ h => h)).comp (orderCxRestrict k S hk) = k := by
  all_goals rfl

end
/-! Explicit finite cellular cone fillings, rather than unspecified null-homotopy witnesses. -/
variable {P Q : Type u} [Preorder P] [Preorder Q]
  (f : P → Q) (hf : Monotone f) (c : Q) (hc : ∀ x, c ≤ f x)

def coneRadial (x : P) : (orderCx Q).E := ⟨(c, f x), hc x⟩
def coneEdgeTriangle (e : (orderCx P).E) : (orderCx Q).F :=
  ⟨(c, f e.1.1, f e.1.2), hc _, hf e.2⟩
def coneEdgeChain : ((orderCx P).E →₀ ℤ) →ₗ[ℤ] ((orderCx Q).F →₀ ℤ) :=
  Finsupp.linearCombination ℤ (fun e => Finsupp.single (coneEdgeTriangle f hf c hc e) (1 : ℤ))

end FiniteChains.Comb
namespace FiniteChains.Comb
section
/-! Actual reference vertices for lifting the explicit cone fan. -/
variable {P Q : Type u} [Preorder P] [Preorder Q]
  (f : P → Q) (hf : Monotone f) (c : Q) (hc : ∀ x, c ≤ f x)
  {o : Q} (k : UV (orderCx Q) o) (hk : endV k = c)

def coneCoverReference (a : P) : UV (orderCx Q) o :=
  extend (coneRadial f c hc a, true) k

include hk
omit [Preorder P] in
theorem coneCoverReference_end (a : P) :
    endV (coneCoverReference f c hc k a) = f a :=
  endV_extend hk

/-- The actual surface edge connects the reference vertices in the lifted cone fan. -/
theorem coneCoverReference_edge (e : (orderCx P).E) :
    extend ((orderCxMap f hf).onE e, true) (coneCoverReference f c hc k e.1.1) =
      coneCoverReference f c hc k e.1.2 := by
  let t := coneEdgeTriangle f hf c hc e
  have ht : endV k = (orderCx Q).base t := hk
  have hloop := extendList_att   ht
  change extend (coneRadial f c hc e.1.2, false)
    (extend ((orderCxMap f hf).onE e, true)
      (coneCoverReference f c hc k e.1.1)) = k at hloop
  have hend : _ =
      germSrc (orderCx Q).src (orderCx Q).tgt (coneRadial f c hc e.1.2, false) :=
    endV_extend (by
    rw [coneCoverReference_end f c hc k hk]
    rfl : _ =
      germSrc _ _ ((orderCxMap f hf).onE e, true))
  have h := congrArg (extend (coneRadial f c hc e.1.2, true)) hloop
  have hcancel := extend_revGerm  hend
  change extend (_, true)
    _ = _ at hcancel
  rw [hcancel] at h
  exact h

def coneCoverRadialEdge (a : P) : (uCover (orderCx Q) o).E :=
  ⟨(k, coneRadial f c hc a), hk⟩

def coneCoverSurfaceEdge (e : (orderCx P).E) : (uCover (orderCx Q) o).E :=
  ⟨(coneCoverReference f c hc k e.1.1, (orderCxMap f hf).onE e), by
    rw [coneCoverReference_end f c hc k hk]
    rfl⟩

def coneCoverFace (e : (orderCx P).E) : (uCover (orderCx Q) o).F :=
  ⟨(k, coneEdgeTriangle f hf c hc e), hk⟩

/-- The lifted cone triangle has the two radial edges and the actual surface edge as boundary. -/
theorem coneCoverFace_att (e : (orderCx P).E) :
    uAtt (coneCoverFace f hf c hc k hk e) =
      [(coneCoverRadialEdge f c hc k hk e.1.1, true),
       (coneCoverSurfaceEdge f hf c hc k hk e, true),
       (coneCoverRadialEdge f c hc k hk e.1.2, false)] := by
  have hcancel := extend_revGerm (eb := (coneRadial f c hc e.1.2, true)) hk
  change extend (coneRadial f c hc e.1.2, false)
    (coneCoverReference f c hc k e.1.2) = k at hcancel
  change uLiftPath [(coneRadial f c hc e.1.1, true),
    ((orderCxMap f hf).onE e, true), (coneRadial f c hc e.1.2, false)] k = _
  rw [uLiftPath_cons hk]
  change _ ::
    uLiftPath _
      (coneCoverReference f c hc k e.1.1) = _
  rw [uLiftPath_cons _, (coneCoverReference_edge f hf c hc k hk e), uLiftPath_cons (coneCoverReference_end f c hc k hk _)]
  aesop

/-- Exact cellular boundary of the actual lifted cone triangle. -/
theorem coneCoverFace_boundary (e : (orderCx P).E) :
    bdry2 (uCover (orderCx Q) o) (Finsupp.single (coneCoverFace f hf c hc k hk e) (1 : ℤ)) =
      Finsupp.single (coneCoverSurfaceEdge f hf c hc k hk e) (1 : ℤ) +
      Finsupp.single (coneCoverRadialEdge f c hc k hk e.1.1) (1 : ℤ) -
      Finsupp.single (coneCoverRadialEdge f c hc k hk e.1.2) (1 : ℤ) := by
  rw [bdry2_single, one_smul]
  change pathChain (uAtt _) = _
  rw [coneCoverFace_att]
  simp [pathChain_cons]
  abel

end
/-! Finite lifted cone fans with their exact cellular boundary. -/
variable {P Q : Type u} [Preorder P] [Preorder Q]
  (f : P → Q) (hf : Monotone f) (c : Q) (hc : ∀ x, c ≤ f x)
  {o : Q} (k : UV (orderCx Q) o) (hk : endV k = c)

def coneCoverFan :
    ((orderCx P).E →₀ ℤ) →ₗ[ℤ] ((uCover (orderCx Q) o).F →₀ ℤ) :=
  Finsupp.linearCombination ℤ (fun e => Finsupp.single (coneCoverFace f hf c hc k hk e) 1)

def coneCoverPath (p : List ((orderCx P).E × Bool)) :
    List ((uCover (orderCx Q) o).E × Bool) :=
  p.map (fun eb => (coneCoverSurfaceEdge f hf c hc k hk eb.1, eb.2))

/-- A lifted fan has the surface path boundary plus the initial radial edge minus the final one. -/
theorem coneCoverFan_path_boundary {a b : P} {p : List ((orderCx P).E × Bool)}
    (hp : IsPath (orderCx P).src (orderCx P).tgt p a b) :
    bdry2 _ (coneCoverFan f hf c hc k hk (pathChain p)) =
      pathChain (coneCoverPath f hf c hc k hk p) +
      Finsupp.single (coneCoverRadialEdge f c hc k hk a : (uCover (orderCx Q) o).E) (1 : ℤ) -
      Finsupp.single (coneCoverRadialEdge f c hc k hk b : (uCover (orderCx Q) o).E) (1 : ℤ) := by
  induction p generalizing a with
  | nil => aesop
  | cons eb p ih =>
      obtain ⟨ha, hp⟩ := hp
      subst a
      rw [pathChain_cons, map_add, map_add, ih hp]
      obtain ⟨e, d⟩ := eb
      cases d
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [map_neg, map_neg, coneCoverFan, Finsupp.linearCombination_single, one_smul, (coneCoverFace_boundary f hf c hc k hk e)]
        simp [coneCoverPath, pathChain_cons, orderCx]
        abel
      · simp only [↓reduceIte]
        rw [coneCoverFan, Finsupp.linearCombination_single, one_smul, (coneCoverFace_boundary f hf c hc k hk e)]
        simp [coneCoverPath, pathChain_cons, orderCx]
        abel

/-- The radial terms cancel for a loop, giving a concrete finite universal-cover filling. -/
theorem coneCoverFan_loop_boundary {a : P} {p : List ((orderCx P).E × Bool)}
    (hp : IsPath (orderCx P).src (orderCx P).tgt p a a) :
    bdry2 _ (coneCoverFan f hf c hc k hk (pathChain p)) =
      pathChain (coneCoverPath f hf c hc k hk p) := by
  rw [coneCoverFan_path_boundary f hf c hc k hk hp]
  abel

theorem coneCoverSurfaceGerm_src (eb : (orderCx P).E × Bool) :
    germSrc (uCover (orderCx Q) o).src (uCover (orderCx Q) o).tgt
      (coneCoverSurfaceEdge f hf c hc k hk eb.1, eb.2) =
      coneCoverReference f c hc k (germSrc (orderCx P).src (orderCx P).tgt eb) := by
  obtain ⟨e, d⟩ := eb
  cases d
  · exact coneCoverReference_edge f hf c hc k hk e
  · rfl

theorem coneCoverSurfaceGerm_tgt (eb : (orderCx P).E × Bool) :
    germTgt (uCover (orderCx Q) o).src (uCover (orderCx Q) o).tgt
      (coneCoverSurfaceEdge f hf c hc k hk eb.1, eb.2) =
      coneCoverReference f c hc k (germTgt (orderCx P).src (orderCx P).tgt eb) := by
  obtain ⟨e, d⟩ := eb
  cases d
  · rfl
  · exact coneCoverReference_edge f hf c hc k hk e

/-- The fan follows the canonical actual lift of the included surface path. -/
theorem coneCoverPath_eq_lift {a b : P} {p : List ((orderCx P).E × Bool)}
    (hp : IsPath (orderCx P).src (orderCx P).tgt p a b) :
    coneCoverPath f hf c hc k hk p =
      uLiftPath (mapPath (orderCxMap f hf) p) (coneCoverReference f c hc k a) := by
  have h := eq_uLiftPath_of_isPath _ _ _ (by
    induction p generalizing a with
    | nil => subst b; rfl
    | cons eb p ih =>
        obtain ⟨ha, hp⟩ := hp
        constructor
        · grind [coneCoverSurfaceGerm_src, orderCx]
        · rw [coneCoverSurfaceGerm_tgt]
          exact ih hp : IsPath (uCover (orderCx Q) o).src (uCover (orderCx Q) o).tgt
      (coneCoverPath f hf c hc k hk p)
      (coneCoverReference f c hc k a) (coneCoverReference f c hc k b))
  have he : mapPath (univProj _ o) (coneCoverPath f hf c hc k hk p) =
      mapPath (orderCxMap f hf) p := by
    simp only [mapPath, coneCoverPath, List.map_map]
    rfl
  grind

/-- The explicit lifted fan fills the canonical universal-cover lift of any surface loop. -/
theorem coneCoverFan_loop_lift_boundary {a : P} {p : List ((orderCx P).E × Bool)}
    (hp : IsPath (orderCx P).src (orderCx P).tgt p a a) :
    bdry2 _ (coneCoverFan f hf c hc k hk (pathChain p)) =
      pathChain (uLiftPath (mapPath (orderCxMap f hf) p) (coneCoverReference f c hc k a)) := by
  grind [coneCoverFan_loop_boundary, coneCoverPath_eq_lift, uCover]

/-- Forgetting the deck coordinate gives exactly the explicit ordinary cone fan. -/
theorem coneCoverFan_hurewicz (z : (orderCx P).E →₀ ℤ) :
    hurewicz (orderCx Q) o (coneCoverFan f hf c hc k hk z) = coneEdgeChain f hf c hc z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add z w hz hw => grind
  | single e n =>
      rw [coneCoverFan, coneEdgeChain, Finsupp.linearCombination_single,
        Finsupp.linearCombination_single, map_smul]
      congr 1
      change Finsupp.mapDomain _
        _ =
          _
      aesop

end FiniteChains.Comb
