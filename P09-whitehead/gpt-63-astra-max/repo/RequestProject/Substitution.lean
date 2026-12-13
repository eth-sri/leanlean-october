module

public import RequestProject.Presentations

@[expose] public section

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open scoped Classical

namespace FiniteChains

section

open MonoidAlgebra
variable {α J α' J' α'' J'' : Type u}

namespace PresMor

/-! ### Structural maps with the generation property, and their composites -/

variable {ρ : J → FreeGroup α} {ρ' : J' → FreeGroup α'} {ρ'' : J'' → FreeGroup α''} in
/-- Pushing coefficients along a composite of group homomorphisms. -/
theorem mapDomainRingHom_comp (g : PresGroup ρ' →* PresGroup ρ'') f
    (c : MonoidAlgebra ℤ (PresGroup ρ)) :
    MonoidAlgebra.mapDomainRingHom ℤ (g.comp f) c
      = MonoidAlgebra.mapDomainRingHom ℤ g (MonoidAlgebra.mapDomainRingHom ℤ f c) := by
  simp

end PresMor

end

variable {α J α' J' α'' J'' : Type u} [DecidableEq α] [DecidableEq α'] [DecidableEq α'']

/-! Structural maps and equation (3.3) with actual finite-support chains.

The generator and relator sets are arbitrary. This is the algebra used when
the fixed-core induction replaces all its positive stages simultaneously;
it does not assert an inclusion of a stage in its own replacement. -/

/-- The genuine second Fox cycle condition for an arbitrary presentation. -/
def FSIsFoxCycle (ρ : J → FreeGroup α)
    (y : J →₀ MonoidAlgebra ℤ (PresGroup ρ)) :=
  coverSecondBoundary (relSub ρ) ρ y = 0

/-- Vanishing of the Hurewicz image, with finite support in both coordinates. -/
def FSIsCockcroft (ρ : J → FreeGroup α) :=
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

variable {ρ : J → FreeGroup α} {τ : J' → FreeGroup α'} {υ : J'' → FreeGroup α''}

@[simp] theorem cells_zero (f : PresMorFS ρ τ) : f.cells 0 = 0 := by
  simpa using f.cells_smul 0 0

@[simp] theorem cells_neg (f : PresMorFS ρ τ)
    x : f.cells (-x) = -f.cells x := by
  have h := f.cells_smul (-1) x
  simpa only [neg_one_smul, map_neg, map_one] using h

theorem cells_sub (f : PresMorFS ρ τ)
    x y :
    f.cells (x - y) = f.cells x - f.cells y := by
  simp [sub_eq_add_neg, f.cells_add, f.cells_neg]

def comp (g : PresMorFS τ υ) (f : PresMorFS ρ τ) : PresMorFS ρ υ where
  hom := g.hom.comp f.hom
  cells := fun y => g.cells (f.cells y)
  cells_add := fun y z => by rw [f.cells_add, g.cells_add]
  cells_smul := by
    simp [f.cells_smul, g.cells_smul, PresMor.mapDomainRingHom_comp]
  cells_cycle := fun y hy => g.cells_cycle _ (f.cells_cycle y hy)
  cells_aug := fun y hy => g.cells_aug _ (f.cells_aug y hy)

def castTarget {τ' : J' → FreeGroup α'} (f : PresMorFS ρ τ) (h : τ = τ') := h ▸ f

/-- A semilinear structural map sends a span into the span of its image. -/
theorem cells_mem_span (g : PresMorFS τ υ)
    {S : Set (J' →₀ MonoidAlgebra ℤ (PresGroup τ))}
    {y : J' →₀ MonoidAlgebra ℤ (PresGroup τ)}
    (hy : y ∈ Submodule.span (MonoidAlgebra ℤ (PresGroup τ)) S) :
    g.cells y ∈ Submodule.span (MonoidAlgebra ℤ (PresGroup υ)) (g.cells '' S) := by
  induction hy using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span ⟨y, hy, rfl⟩
  | zero => simp
  | add y z _ _ hy hz => rw [g.cells_add]; exact Submodule.add_mem _ hy hz
  | smul a y _ hy => rw [g.cells_smul]; exact Submodule.smul_mem _ _ hy

end PresMorFS

/-- Equation (3.3), retaining finite support even for an infinite core. -/
def FSGenerates {ρ : J → FreeGroup α} {τ : J' → FreeGroup α'}
    (f : PresMorFS ρ τ) :=
  ∀ y, FSIsFoxCycle τ y →
    y ∈ Submodule.span (MonoidAlgebra ℤ (PresGroup τ))
      {z | ∃ x, FSIsFoxCycle ρ x ∧ z = f.cells x}

variable {ρ : J → FreeGroup α} {τ : J' → FreeGroup α'} {υ : J'' → FreeGroup α''}

/-- Arbitrarily large individual presentations cause no problem with
composition: every element of the generated module is still a finite sum. -/
theorem FSGenerates.comp {g : PresMorFS τ υ} {f : PresMorFS ρ τ}
    (hg : FSGenerates g) (hf : FSGenerates f) : FSGenerates (g.comp f) := by
  intro y hy
  refine Submodule.span_le.2 ?_ (hg y hy)
  rintro _ ⟨z, hz, rfl⟩
  refine Submodule.span_le.2 ?_ (g.cells_mem_span (hf z hz))
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  exact Submodule.subset_span ⟨x, hx, rfl⟩

theorem FSGenerates.castTarget {τ' : J' → FreeGroup α'} {f : PresMorFS ρ τ}
    (hf : FSGenerates f) (h : τ = τ') : FSGenerates (f.castTarget h) := by
  cases h
  exact hf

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
  | zero => intro j; simp
  | add x z _ _ hx hz =>
      intro j
      rw [Finsupp.add_apply, map_add, hx, hz, add_zero]
  | smul a x _ hx =>
      intro j
      rw [Finsupp.smul_apply, smul_eq_mul, map_mul, hx, mul_zero]

/-- The terminal use of (3.3): killing the original cycle images suffices
to kill every cycle of the replacement. -/
theorem fsCells_eq_zero_of_generates_comp f (g : PresMorFS τ υ)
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
  | add x z _ _ hx hz => simp_all [g.cells_add]
  | smul a x _ hx => simp_all [g.cells_smul]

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

end FiniteChains

namespace FiniteChains.BlockMor

/-! ### Rule 3 as a structural map -/
/-! ### Naturality of the Fox matrix -/

open MonoidAlgebra in
variable {α Z J M : Type u} (ρ : Option J → FreeGroup α) (bsub : M → FreeGroup (α ⊕ Z)) [Fintype α]
  [DecidableEq α] [Fintype Z] [DecidableEq Z] [Fintype J] [DecidableEq J] [Fintype M]
  [DecidableEq M] in
theorem mapDomainRingHom_comp' {G H K : Type*} [Group G] [Group H] [Group K]
    (g : H →* K) f (x : MonoidAlgebra ℤ G) :
    MonoidAlgebra.mapDomainRingHom ℤ g (MonoidAlgebra.mapDomainRingHom ℤ f x)
      = MonoidAlgebra.mapDomainRingHom ℤ (g.comp f) x := by
  simp

end FiniteChains.BlockMor

namespace FiniteChains.BlockFamily

section

open MonoidAlgebra
variable {α Jr Sx : Type u} {Zt Mt : Sx → Type u}

/-! ### Rule 3 for a family of simultaneously replaced entries -/

/-- The generators used by the block substituted at the entry `s`: the old generators
together with the copy `Zt s` of the internal generators belonging to `s`. -/
def genEmb s : α ⊕ Zt s → α ⊕ (Σ s : Sx, Zt s) :=
  Sum.map id fun z => ⟨s, z⟩

@[simp] theorem genEmb_inr s (z : Zt s) :
    genEmb (α := α) s (Sum.inr z) = Sum.inr ⟨s, z⟩ := rfl

theorem genEmb_injective s : Function.Injective (genEmb (α := α) (Zt := Zt) s) := by
  rintro (i | z) (i' | z') h
  · exact congrArg Sum.inl (Sum.inl_injective h)
  · simp_all [genEmb]
  · simp_all [genEmb]
  · simp_all

/-- A generator belonging to another block, or an internal generator of a different entry,
is outside the range of `genEmb s`. -/
theorem inr_ne_genEmb {s s' : Sx} (hs : s ≠ s') z x :
    (Sum.inr ⟨s', z⟩ : α ⊕ (Σ s : Sx, Zt s)) ≠ genEmb s x := by
  cases x with
  | inl i => simp [genEmb]
  | inr w =>
      aesop

variable (ρ : Jr ⊕ Sx → FreeGroup α) (bsub : ∀ s : Sx, Mt s → FreeGroup (α ⊕ Zt s))

/-- **The simultaneous substitution (3.4).**  The retained relators, read in the free group
on the old generators and all the new internal generators, together with the relators of the
blocks substituted at the entries of `Sx`. -/
def substPresF : Jr ⊕ (Σ s : Sx, Mt s) → FreeGroup (α ⊕ (Σ s : Sx, Zt s)) :=
  Sum.elim (fun j => FreeGroup.map Sum.inl (ρ (Sum.inl j)))
    fun p => FreeGroup.map (genEmb p.1) (bsub p.1 p.2)

@[simp] theorem substPresF_inl j :
    substPresF ρ bsub (Sum.inl j) = FreeGroup.map Sum.inl (ρ (Sum.inl j)) := rfl

@[simp] theorem substPresF_inr p :
    substPresF ρ bsub (Sum.inr p) = FreeGroup.map (genEmb p.1) (bsub p.1 p.2) := rfl

/-- The hypothesis supplied by the chosen fillings of (B1): every replaced relator is a
consequence of the relators of the substituted presentation. -/
abbrev FilledF := ∀ s : Sx,
  FreeGroup.map Sum.inl (ρ (Sum.inr s))
    ∈ Subgroup.normalClosure (Set.range (substPresF ρ bsub))

/-- **The structural map on fundamental groups** of the simultaneous substitution. -/
def substHomF (hfill : FilledF ρ bsub) : PresGroup ρ →* PresGroup (substPresF ρ bsub) :=
  QuotientGroup.lift _
    ((QuotientGroup.mk' (relSub (substPresF ρ bsub))).comp
      (FreeGroup.map Sum.inl))
    (by
      refine Subgroup.normalClosure_le_normal ?_
      rintro _ ⟨k, rfl⟩
      show ((QuotientGroup.mk' (relSub (substPresF ρ bsub))).comp
        (FreeGroup.map (Sum.inl))) (ρ k) = 1
      cases k with
      | inl j =>
          exact (QuotientGroup.eq_one_iff _).2
            (Subgroup.subset_normalClosure ⟨Sum.inl j, rfl⟩)
      | inr s => aesop)

variable (hfill : FilledF ρ bsub)

@[simp] theorem substHomF_mk w :
    substHomF ρ bsub hfill (QuotientGroup.mk w) =
      QuotientGroup.mk (FreeGroup.map Sum.inl w) := rfl

/-- The coefficient homomorphism of the structural map. -/
def coeffF :=
  MonoidAlgebra.mapDomainRingHom ℤ (substHomF ρ bsub hfill)

variable [Fintype α] [DecidableEq α] [Fintype Jr] [DecidableEq Jr] [Fintype Sx] [DecidableEq Sx]
  [∀ s, Fintype (Zt s)] [∀ s, DecidableEq (Zt s)] [∀ s, Fintype (Mt s)]

omit [Fintype α] [DecidableEq α] [Fintype Jr] [DecidableEq Jr] [Fintype Sx] [DecidableEq Sx]
  [∀ s, Fintype (Zt s)] [∀ s, DecidableEq (Zt s)] [∀ s, Fintype (Mt s)] in
theorem coeffF_quotRingHom x :
    coeffF ρ bsub hfill (quotRingHom ℤ (relSub ρ) x)
      = quotRingHom ℤ (relSub (substPresF ρ bsub))
          (freeRingMap Sum.inl x) := by
  erw [BlockMor.mapDomainRingHom_comp', BlockMor.mapDomainRingHom_comp']
  congr 1

section

omit [Fintype α] [Fintype Jr] [DecidableEq Jr] [Fintype Sx] [∀ s, Fintype (Zt s)]
  [∀ s, Fintype (Mt s)]

/-- **A retained relator contributes the old Fox matrix.** -/
theorem foxMatrix_inl_inl i j :
    foxMatrixPres (substPresF ρ bsub) (Sum.inl i) (Sum.inl j)
      = coeffF ρ bsub hfill (foxMatrixPres ρ i (Sum.inl j)) := by
  show quotRingHom ℤ (relSub (substPresF ρ bsub))
      (fox (Sum.inl i) (substPresF ρ bsub (Sum.inl j)))
    = coeffF ρ bsub hfill (quotRingHom ℤ (relSub ρ) (fox i (ρ (Sum.inl j))))
  rw [coeffF_quotRingHom, substPresF_inl, fox_map Sum.inl Sum.inl_injective]

/-- **A retained relator has no derivative in an internal generator.** -/
theorem foxMatrix_inr_inl w j :
    foxMatrixPres (substPresF ρ bsub) (Sum.inr w) (Sum.inl j) = 0 := by
  show quotRingHom ℤ (relSub (substPresF ρ bsub))
      (fox (Sum.inr w) (substPresF ρ bsub (Sum.inl j))) = 0
  simp [fox_map_of_not_mem_range]

/-- **A block relator has no derivative in the internal generators of another block.**  This
is what makes the simultaneous replacement of a whole family behave like a single one: the
blocks do not interfere. -/
theorem foxMatrix_inr_inr_of_ne {s s' : Sx} (hs : s ≠ s') z m :
    foxMatrixPres (substPresF ρ bsub) (Sum.inr ⟨s', z⟩) (Sum.inr ⟨s, m⟩) = 0 := by
  show quotRingHom ℤ (relSub (substPresF ρ bsub))
      (fox (Sum.inr ⟨s', z⟩) (substPresF ρ bsub (Sum.inr ⟨s, m⟩))) = 0
  rw [substPresF_inr,
    fox_map_of_not_mem_range (genEmb s) (inr_ne_genEmb hs z), map_zero]

end

variable (c : ∀ s : Sx, Mt s → MonoidAlgebra ℤ (PresGroup (substPresF ρ bsub)))

/-! ### The structural map on two-chains -/

/-- The map on two-chains induced by the simultaneous substitution: a retained two-cell keeps
its coefficient, the coefficient of the two-cell replaced at `s` is spread over the block at
`s` along the filling chain `c s`. -/
def cellsF (y : Jr ⊕ Sx → MonoidAlgebra ℤ (PresGroup ρ)) :
    Jr ⊕ (Σ s : Sx, Mt s) → MonoidAlgebra ℤ (PresGroup (substPresF ρ bsub)) :=
  Sum.elim (fun j => coeffF ρ bsub hfill (y (Sum.inl j)))
    fun p => coeffF ρ bsub hfill (y (Sum.inr p.1)) * c p.1 p.2

section

omit [Fintype α] [DecidableEq α] [Fintype Jr] [DecidableEq Jr] [Fintype Sx] [DecidableEq Sx]
  [∀ s, Fintype (Zt s)] [∀ s, DecidableEq (Zt s)] [∀ s, Fintype (Mt s)]

@[simp] theorem cellsF_inl y j :
    cellsF ρ bsub hfill c y (Sum.inl j) = coeffF ρ bsub hfill (y (Sum.inl j)) := rfl

@[simp] theorem cellsF_inr y
    p :
    cellsF ρ bsub hfill c y (Sum.inr p)
      = coeffF ρ bsub hfill (y (Sum.inr p.1)) * c p.1 p.2 := rfl

theorem cellsF_add y y' :
    cellsF ρ bsub hfill c (y + y') = cellsF ρ bsub hfill c y + cellsF ρ bsub hfill c y' := by
  funext k
  cases k <;> simp_all [map_add, add_mul]

theorem cellsF_smul x
    y :
    cellsF ρ bsub hfill c (x • y)
      = coeffF ρ bsub hfill x • cellsF ρ bsub hfill c y := by
  funext k
  cases k <;> simp_all [map_mul, mul_assoc]

end

variable {ρ bsub hfill c} in
omit [Fintype α] [DecidableEq α] [Fintype Jr] [DecidableEq Jr] [Fintype Sx] [DecidableEq Sx]
  [∀ s, Fintype (Zt s)] [∀ s, DecidableEq (Zt s)] [∀ s, Fintype (Mt s)] in
/-- **The simultaneous substitution preserves zero augmentations** (naturality of the
Hurewicz map). -/
theorem augPres_cellsF_eq_zero {y : Jr ⊕ Sx → MonoidAlgebra ℤ (PresGroup ρ)}
    (hy : ∀ k, augPres ρ (y k) = 0) k :
    augPres (substPresF ρ bsub) (cellsF ρ bsub hfill c y k) = 0 := by
  have haug : ∀ x : MonoidAlgebra ℤ (PresGroup ρ),
      augPres (substPresF ρ bsub) (coeffF ρ bsub hfill x) = augPres ρ x :=
    fun x => augQ_mapDomain (substHomF ρ bsub hfill) x
  cases k <;> simp_all

end

section
variable {Jr Sx R : Type u} {Mt : Sx → Type u} [Ring R]

/-! Arbitrary-family assembly of the block-local surface-generation statement. -/

/-- The part of a two-chain supported on the substituted blocks. -/
def fsBlockPart (x : (Jr ⊕ (Σ s, Mt s)) →₀ R) :=
  x.comapDomain Sum.inr Sum.inr_injective.injOn

/-- The actual finitely supported chain in one block. -/
def fsBlockSlice (x : (Jr ⊕ (Σ s, Mt s)) →₀ R) s :=
  (fsBlockPart x).split s

@[simp] theorem fsBlockSlice_apply (x : (Jr ⊕ (Σ s, Mt s)) →₀ R)
    s m : fsBlockSlice x s m = x (Sum.inr ⟨s, m⟩) := rfl

/-- Only the finitely many occupied block labels are needed for coefficients. -/
def fsBlockSupport (x : (Jr ⊕ (Σ s, Mt s)) →₀ R) :=
  (fsBlockPart x).splitSupport

theorem fsBlockSlice_eq_zero_of_not_mem (x : (Jr ⊕ (Σ s, Mt s)) →₀ R)
    {s : Sx} (hs : s ∉ fsBlockSupport x) : fsBlockSlice x s = 0 := by
  by_contra h
  exact hs ((Finsupp.mem_splitSupport_iff_nonzero (fsBlockPart x) s).mpr h)

/-- A finitely supported family of polygon coefficients expands along the
actual finitely supported surface chains. -/
def fsFillBlocks (c : ∀ s, Mt s →₀ R) (w : Sx →₀ R) : (Σ s, Mt s) →₀ R := by
  refine Finsupp.onFinset (w.support.sigma fun s => (c s).support)
    (fun p => w p.1 * c p.1 p.2) ?_
  grind

/-- The substituted two-chain map after extending coefficients to the target
ring: retain old cells and replace each polygon by its chosen surface chain. -/
def fsCellsBase (c : ∀ s, Mt s →₀ R) :
    ((Jr ⊕ Sx) →₀ R) →ₗ[R] ((Jr ⊕ (Σ s, Mt s)) →₀ R) where
  toFun y := Finsupp.sumElim
    (y.comapDomain Sum.inl Sum.inl_injective.injOn)
    (fsFillBlocks c (y.comapDomain Sum.inr Sum.inr_injective.injOn))
  map_add' y z := by
    ext k
    cases k with
    | inl j => rfl
    | inr p =>
        exact add_mul ..
  map_smul' a y := by
    ext k
    cases k with
    | inl j => rfl
    | inr p =>
        exact mul_assoc ..

@[simp] theorem fsCellsBase_inl (c : ∀ s, Mt s →₀ R)
    y (j : Jr) :
    fsCellsBase c y (Sum.inl j) = y (Sum.inl j) := rfl

/-- Local witnesses can be selected with finite support, even if zero blocks
admit nonzero scalar witnesses. Thus no injectivity of a surface chain is
needed to obtain finitely supported polygon coefficients. -/
theorem exists_fsBlockCoefficients (c : ∀ s, Mt s →₀ R)
    (x : (Jr ⊕ (Σ s, Mt s)) →₀ R)
    (h : ∀ s, ∃ a : R, ∀ m, x (Sum.inr ⟨s, m⟩) = a * c s m) :
    ∃ w : Sx →₀ R, w.support ⊆ fsBlockSupport x ∧
      ∀ s m, x (Sum.inr ⟨s, m⟩) = w s * c s m := by
  choose a ha using h
  let w := Finsupp.onFinset (fsBlockSupport x)
    (fun s => if s ∈ fsBlockSupport x then a s else 0)
    (by intro s hs; by_contra hn; exact hs (if_neg hn))
  refine ⟨w, Finsupp.support_onFinset_subset, ?_⟩
  intro s m
  by_cases hs : s ∈ fsBlockSupport x
  · simpa only [w, Finsupp.onFinset_apply, if_pos hs] using ha s m
  · have hz := congrArg (fun b : Mt s →₀ R => b m)
      (fsBlockSlice_eq_zero_of_not_mem x hs)
    simpa only [fsBlockSlice_apply, Finsupp.zero_apply, w,
      Finsupp.onFinset_apply, if_neg hs, zero_mul] using hz

/-- Assemble the local surface coefficients and the retained coefficients into
an actual preimage of the full substituted two-chain. -/
theorem exists_fsCellsBase_preimage (c : ∀ s, Mt s →₀ R)
    x
    (h : ∀ s, ∃ a : R, ∀ m, x (Sum.inr ⟨s, m⟩) = a * c s m) :
    ∃ y : (Jr ⊕ Sx) →₀ R, fsCellsBase c y = x ∧
      (∀ j, y (Sum.inl j) = x (Sum.inl j)) ∧
      (y.comapDomain Sum.inr Sum.inr_injective.injOn).support ⊆ fsBlockSupport x := by
  obtain ⟨w, hw, he⟩ := exists_fsBlockCoefficients c x h
  let y :=
    Finsupp.sumElim (x.comapDomain Sum.inl Sum.inl_injective.injOn) w
  refine ⟨y, ?_, fun _ => rfl, ?_⟩
  · ext k
    cases k with
    | inl j => rfl
    | inr p => exact (he p.1 p.2).symm
  · aesop

end

variable {α Jr Sx : Type u} {Zt Mt : Sx → Type u}

section
variable [DecidableEq α] [DecidableEq Sx] [∀ s, DecidableEq (Zt s)] (ρ : Jr ⊕ Sx → FreeGroup α)
  (bsub : ∀ s, Mt s → FreeGroup (α ⊕ Zt s))
local notation "R'" => MonoidAlgebra ℤ (PresGroup (substPresF ρ bsub))

/-- The existing genuine finitely supported Fox boundary, in matrix coordinates. -/
theorem fsCoverSecondBoundary_apply {A J : Type u} [DecidableEq A]
    (σ : J → FreeGroup A) x i :
    coverSecondBoundary (relSub σ) σ x i =
      x.sum fun j a => a * foxMatrixPres σ i j := by
  simp only [coverSecondBoundary, Finsupp.linearCombination_apply, Finsupp.sum,
    Finsupp.finset_sum_apply, Finsupp.smul_apply, smul_eq_mul]
  rfl

/-- Internal coordinates of the actual substituted Fox boundary see exactly
one block, with a finite sum even for an infinite block-relator set. -/
theorem fsCoverSecondBoundary_inr
    x s z :
    coverSecondBoundary (relSub (substPresF ρ bsub)) (substPresF ρ bsub) x
        (Sum.inr ⟨s, z⟩) =
      (fsBlockSlice x s).sum fun m a => a *
        foxMatrixPres (substPresF ρ bsub) (Sum.inr ⟨s, z⟩) (Sum.inr ⟨s, m⟩) := by
  rw [fsCoverSecondBoundary_apply]
  let old := x.comapDomain Sum.inl Sum.inl_injective.injOn
  let blocks := fsBlockPart x
  have hx : x = Finsupp.sumElim old blocks := by
    ext k
    cases k <;> rfl
  have ho : old.sum (fun j a => a *
      foxMatrixPres (substPresF ρ bsub) (Sum.inr ⟨s, z⟩) (Sum.inl j)) = 0 := by
    simp [foxMatrix_inr_inl]
  calc
    x.sum (fun k a => a * foxMatrixPres (substPresF ρ bsub) (Sum.inr ⟨s, z⟩) k) =
        old.sum (fun j a => a *
          foxMatrixPres (substPresF ρ bsub) (Sum.inr ⟨s, z⟩) (Sum.inl j)) +
        blocks.sum fun p a => a *
          foxMatrixPres (substPresF ρ bsub) (Sum.inr ⟨s, z⟩) (Sum.inr p) := by
      rw [hx, Finsupp.sum_sumElim]
      rfl
    _ = blocks.sum fun p a => a *
        foxMatrixPres (substPresF ρ bsub) (Sum.inr ⟨s, z⟩) (Sum.inr p) := by
      rw [ho, zero_add]
    _ = (fsBlockSlice x s).sum fun m a => a *
        foxMatrixPres (substPresF ρ bsub) (Sum.inr ⟨s, z⟩) (Sum.inr ⟨s, m⟩) := by
      rw [Finsupp.sigma_sum]
      change (∑ t ∈ blocks.splitSupport, (blocks.split t).sum fun m a => a *
          foxMatrixPres (substPresF ρ bsub) (Sum.inr ⟨s, z⟩) (Sum.inr ⟨t, m⟩)) =
        (blocks.split s).sum fun m a => a *
          foxMatrixPres (substPresF ρ bsub) (Sum.inr ⟨s, z⟩) (Sum.inr ⟨s, m⟩)
      apply Finset.sum_eq_single s
      · intro t _ hts
        simp [foxMatrix_inr_inr_of_ne ρ bsub hts z]
      · intro hs
        have hz : blocks.split s = 0 := by
          by_contra h
          exact hs ((Finsupp.mem_splitSupport_iff_nonzero blocks s).mpr h)
        simp [hz]

/-- The geometric block-local B2 input, with genuine finite support in the
block relators and coefficients in the whole substituted presentation group. -/
def BlockSurfaceGeneratesFS (c : ∀ s, Mt s →₀ R') :=
  ∀ s (β : Mt s →₀ R'),
    (∀ z : Zt s, β.sum (fun m a => a *
      foxMatrixPres (substPresF ρ bsub) (Sum.inr ⟨s, z⟩) (Sum.inr ⟨s, m⟩)) = 0) →
    ∃ w : R', ∀ m, β m = w * c s m

/-- A finite-block geometric B2 calculation feeds the arbitrary-family
assembly directly. Only each individual block's relator set is finite;
the ambient family and the retained presentation have no finiteness bound. -/
theorem blockSurfaceGeneratesFS_of_finite_blocks [∀ s, Fintype (Mt s)]
    c
    (hblock : ∀ s (β : Mt s → R'),
      (∀ z : Zt s, ∑ m : Mt s, β m *
        foxMatrixPres (substPresF ρ bsub) (Sum.inr ⟨s, z⟩) (Sum.inr ⟨s, m⟩) = 0) →
      ∃ w : R', ∀ m, β m = w * c s m) :
    BlockSurfaceGeneratesFS ρ bsub c := by
  intro s β hβ
  apply hblock s β
  intro z
  rw [← Finsupp.sum_fintype β
    (fun m a => a * foxMatrixPres (substPresF ρ bsub)
      (Sum.inr ⟨s, z⟩) (Sum.inr ⟨s, m⟩)) fun _ => zero_mul _]
  exact hβ z

/-- Block-local B2 supplies a finite global preimage for every chain whose
actual Fox boundary lies entirely on the old generators. No finite-family
assumption and no global generation hypothesis is used. -/
theorem fsCellsBase_preimage_of_internal_zero c
    (hblock : BlockSurfaceGeneratesFS ρ bsub c)
    x
    (hx : ∀ s z,
      coverSecondBoundary (relSub (substPresF ρ bsub)) (substPresF ρ bsub) x
        (Sum.inr ⟨s, z⟩) = 0) :
    ∃ y : (Jr ⊕ Sx) →₀ R', fsCellsBase c y = x ∧
      (∀ j, y (Sum.inl j) = x (Sum.inl j)) ∧
      (y.comapDomain Sum.inr Sum.inr_injective.injOn).support ⊆ fsBlockSupport x := by
  apply exists_fsCellsBase_preimage c x
  intro s
  apply hblock s (fsBlockSlice x s)
  intro z
  rw [← fsCoverSecondBoundary_inr]
  exact hx s z

/-- The actual coefficient-changing structural map has finite support at both
levels; its coefficient map is the already constructed `coeffF`. -/
def fsCellsF hfill (c : ∀ s, Mt s →₀ R')
    (y : (Jr ⊕ Sx) →₀ MonoidAlgebra ℤ (PresGroup ρ)) :=
  fsCellsBase c (y.mapRange (coeffF ρ bsub hfill) (map_zero _))

end

/-! ### The one-way comparison which makes the structural map of a substitution injective -/

/-- **The data of the one-way comparison.**  A homomorphism `j` out of the source presentation
group and, for every replaced entry, a homomorphism of the free group on the generators of the
substituted block which is marked by `j` on the old generators and kills the block relators. -/
structure BlockMaps (ρ : Jr ⊕ Sx → FreeGroup α) (bsub : ∀ s : Sx, Mt s → FreeGroup (α ⊕ Zt s))
    {H : Type v} [Group H] (j : PresGroup ρ →* H) where
  /-- The homomorphism carried by the block substituted at the entry `s`. -/
  b : ∀ s : Sx, FreeGroup (α ⊕ Zt s) →* H
  /-- On an old generator the block map is the marking given by `j`. -/
  mark : ∀ (s : Sx) (a : α),
    b s (FreeGroup.of (Sum.inl a)) = j (QuotientGroup.mk (FreeGroup.of a))
  /-- Every relator of the substituted block dies. -/
  rel : ∀ (s : Sx) (m : Mt s), b s (bsub s m) = 1

namespace BlockMaps

variable {ρ : Jr ⊕ Sx → FreeGroup α} {bsub : ∀ s : Sx, Mt s → FreeGroup (α ⊕ Zt s)} {H : Type v}
  [Group H] {j : PresGroup ρ →* H} (B : BlockMaps ρ bsub j)

/-- The assignment of the generators of the substituted presentation: an old generator goes to
its image under `j`, an internal generator of the block at `s` to its image under `b s`. -/
def gen : α ⊕ (Σ s : Sx, Zt s) → H :=
  Sum.elim (fun a => j (QuotientGroup.mk (FreeGroup.of a)))
    fun p => B.b p.1 (FreeGroup.of (Sum.inr p.2))

@[simp] theorem gen_inr s z :
    B.gen (Sum.inr ⟨s, z⟩) = B.b s (FreeGroup.of (Sum.inr z)) := rfl

/-- On the old generators the lift of `gen` is `j`. -/
theorem lift_gen_map_inl w :
    FreeGroup.lift B.gen (FreeGroup.map Sum.inl w)
      = j (QuotientGroup.mk w) := by
  have key : (FreeGroup.lift B.gen).comp (FreeGroup.map Sum.inl)
      = j.comp (QuotientGroup.mk' (relSub ρ)) := by
    aesop
  exact DFunLike.congr_fun key w

/-- On the generators of the block at `s` the lift of `gen` is `b s`. -/
theorem lift_gen_map_genEmb s w :
    FreeGroup.lift B.gen (FreeGroup.map (genEmb s) w) = B.b s w := by
  have key : (FreeGroup.lift B.gen).comp (FreeGroup.map (genEmb s)) = B.b s := by
    refine FreeGroup.ext_hom _ _ ?_
    rintro (a | z)
    · simpa [gen, genEmb] using (B.mark s a).symm
    · simp [gen]
  exact DFunLike.congr_fun key w

/-- Every relator of the substituted presentation dies under the lift of `gen`. -/
theorem lift_gen_relator k :
    FreeGroup.lift B.gen (substPresF ρ bsub k) = 1 := by
  cases k with
  | inl i =>
      rw [substPresF_inl, lift_gen_map_inl]
      have h1 : (QuotientGroup.mk (ρ (Sum.inl i)) : PresGroup ρ) = 1 :=
        (QuotientGroup.eq_one_iff _).2
          (Subgroup.subset_normalClosure (Set.mem_range.2 ⟨Sum.inl i, rfl⟩))
      rw [h1, map_one]
  | inr p =>
      rw [substPresF_inr, lift_gen_map_genEmb]
      exact B.rel p.1 p.2

/-- **The homomorphism `ψ` out of the substituted presentation group** produced by the
universal property.  No injectivity or surjectivity of `ψ` is claimed. -/
def psi : PresGroup (substPresF ρ bsub) →* H :=
  QuotientGroup.lift _ (FreeGroup.lift B.gen) (by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨k, rfl⟩
    exact B.lift_gen_relator k)

@[simp] theorem psi_mk w :
    B.psi (QuotientGroup.mk w) = FreeGroup.lift B.gen w := rfl

/-- **The comparison triangle.**  The composite of the structural map of the substitution with
`ψ` is the given homomorphism `j`. -/
theorem psi_comp_substHomF hfill :
    B.psi.comp (substHomF ρ bsub hfill) = j := by
  aesop

include B in
/-- **The one-way comparison proves `hinj`.**  If the marked block maps exist over an injective
`j`, the structural homomorphism of the simultaneous substitution is injective. -/
theorem injective_substHomF hfill (hj : Function.Injective j) :
    Function.Injective (substHomF ρ bsub hfill) := by
  intro x y hxy
  refine hj ?_
  have hx :=
    DFunLike.congr_fun (B.psi_comp_substHomF hfill) x
  have hy :=
    DFunLike.congr_fun (B.psi_comp_substHomF hfill) y
  simp_all

end BlockMaps

variable {Su : Sx → Type u}

/-! ### The marked form: the block with its own distinguished generators -/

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
  simp [blockSubst]

/-- **The one-way comparison in the marked form of the article.**  The block at `s` is given by
its own presentation with distinguished generators `Su s` and internal generators `Zt s`, and
the substituted relators are `β_m(u, Z)`.  The input is a homomorphism `bq s` out of the free
group on the generators of the block which kills the block relators and whose value on a
distinguished generator is the image under `j` of the prescribed old word (the two marking
equalities `b [s_h] = j [u_h]`, `b [t_h] = j [v_h]` of the article).  The conclusion is the
injectivity of the actual structural homomorphism of the substitution. -/
theorem injective_substHomF_of_markedBlock {H : Type v} [Group H]
    {ρ : Jr ⊕ Sx → FreeGroup α} u
    (beta : ∀ s : Sx, Mt s → FreeGroup (Su s ⊕ Zt s))
    hfill
    (j : PresGroup ρ →* H) (hj : Function.Injective j)
    (bq : ∀ s : Sx, FreeGroup (Su s ⊕ Zt s) →* H)
    (hmark : ∀ s x,
      bq s (FreeGroup.of (Sum.inl x)) = j (QuotientGroup.mk (u s x)))
    (hrel : ∀ s m, bq s (beta s m) = 1) :
    Function.Injective (substHomF ρ (fun s m => blockSubst u s (beta s m)) hfill) := by
  -- the block map on the substituted generators: old generators go to their `j`-images,
  -- internal generators to their images under the marked block map
  set bb : ∀ s : Sx, FreeGroup (α ⊕ Zt s) →* H := fun s => FreeGroup.lift (Sum.elim
      (fun a : α => j (QuotientGroup.mk (FreeGroup.of a)))
      fun z : Zt s => bq s (FreeGroup.of (Sum.inr z))) with hbb
  -- the block map factors the substitution: both sides agree on the generators of the block
  have key : ∀ s : Sx, (bb s).comp (blockSubst u s) = bq s := by
    intro s
    refine FreeGroup.ext_hom _ _ ?_
    rintro (x | z)
    · rw [MonoidHom.comp_apply, blockSubst_of_inl, hmark]
      have hcomp : (bb s).comp (FreeGroup.map Sum.inl)
          = j.comp (QuotientGroup.mk' (relSub ρ)) := by
        refine FreeGroup.ext_hom _ _ fun a => ?_
        simp [hbb]
      exact DFunLike.congr_fun hcomp (u s x)
    · simp [hbb]
  have hmark' : ∀ s a,
      bb s (FreeGroup.of (Sum.inl a)) = j (QuotientGroup.mk (FreeGroup.of a)) := by
    intro s a
    simp [hbb]
  have hrel' : ∀ s m, bb s (blockSubst u s (beta s m)) = 1 := by
    intro s m
    rw [← MonoidHom.comp_apply, key]
    exact hrel s m
  have hmaps : BlockMaps ρ (fun s m => blockSubst u s (beta s m)) j :=
    { b := bb, mark := hmark', rel := hrel' }
  exact BlockMaps.injective_substHomF hmaps hfill hj

end FiniteChains.BlockFamily

namespace FiniteChains

variable {α β : Type*}

/-! Fox coordinates retained by a word substitution. -/

theorem groupRingMap_grp (φ : FreeGroup α →* FreeGroup β) w :
    MonoidAlgebra.mapDomainRingHom ℤ φ (grp w) = grp (φ w) := MonoidAlgebra.mapDomain_single

/-- A coordinate of a Fox derivative is preserved when the substituted
generators have the corresponding Kronecker derivatives. -/
theorem fox_subst_coordinate [DecidableEq α] [DecidableEq β]
    φ (a : α) (b : β)
    (h : ∀ i, fox b (φ (FreeGroup.of i)) = if a = i then 1 else 0)
    w :
    fox b (φ w) = MonoidAlgebra.mapDomainRingHom ℤ φ (fox a w) := by
  induction w using FreeGroup.induction_on with
  | one => simp
  | of i => rw [h, fox_of]; split_ifs <;> simp
  | inv_of i ih =>
      rw [map_inv, fox_inv, fox_inv, map_neg, map_mul, ih, groupRingMap_grp, map_inv]
  | mul u v hu hv =>
      rw [map_mul, fox_mul, fox_mul, map_add, hu, hv, map_mul, groupRingMap_grp]

namespace BlockFamily

variable {A S : Type u} {I Z : S → Type u} [DecidableEq A] [∀ s, DecidableEq (I s)]
  [∀ s, DecidableEq (Z s)] in
/-- Substituting arbitrary old words for the markings retains every internal
Fox coordinate, before taking a quotient or an augmentation. -/
theorem fox_blockSubst_internal (u : ∀ s, I s → FreeGroup A) s
    (z : Z s) w :
    fox (Sum.inr z) (blockSubst u s w) =
      MonoidAlgebra.mapDomainRingHom ℤ (blockSubst u s) (fox (Sum.inr z) w) := by
  apply fox_subst_coordinate <;> simp_all [blockSubst_of_inl, fox_map_of_not_mem_range, blockSubst_of_inr, fox_of, Sum.inr.injEq]

end BlockFamily

end FiniteChains

namespace FiniteChains.BlockFamily

variable {A Jr S : Type u} {I Z M : S → Type u} (ρ : Jr ⊕ S → FreeGroup A)
  (u : ∀ s, I s → FreeGroup A) (β : ∀ s, M s → FreeGroup (I s ⊕ Z s))

/-! Internal Fox coordinates of the actual simultaneous word substitution. -/

/-- The actual homomorphism from a marked block presentation to the substituted
group, obtained by substituting its markings and including its own generators. -/
def markedBlockHom s : PresGroup (β s) →*
    PresGroup (substPresF ρ fun s m => blockSubst u s (β s m)) :=
  QuotientGroup.lift _
    ((QuotientGroup.mk' (relSub (substPresF ρ fun s m => blockSubst u s (β s m)))).comp
      ((FreeGroup.map (genEmb s)).comp (blockSubst u s))) (by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨m, rfl⟩
    exact (QuotientGroup.eq_one_iff _).mpr
      (Subgroup.subset_normalClosure ⟨Sum.inr ⟨s, m⟩, rfl⟩))

theorem markedBlockHom_coeff s x :
    MonoidAlgebra.mapDomainRingHom ℤ (markedBlockHom ρ u β s)
      (quotRingHom ℤ (relSub (β s)) x) =
    quotRingHom ℤ (relSub (substPresF ρ fun s m => blockSubst u s (β s m)))
      (freeRingMap (genEmb s) (MonoidAlgebra.mapDomainRingHom ℤ (blockSubst u s) x)) := by
  change MonoidAlgebra.mapDomainRingHom ℤ (markedBlockHom ρ u β s)
      (MonoidAlgebra.mapDomainRingHom ℤ (QuotientGroup.mk' (relSub (β s))) x) =
    MonoidAlgebra.mapDomainRingHom ℤ
      (QuotientGroup.mk' (relSub (substPresF ρ fun s m => blockSubst u s (β s m))))
      (MonoidAlgebra.mapDomainRingHom ℤ (FreeGroup.map (genEmb s))
        (MonoidAlgebra.mapDomainRingHom ℤ (blockSubst u s) x))
  simp only [BlockMor.mapDomainRingHom_comp']
  congr 1

variable [DecidableEq A] [DecidableEq S] [∀ s, DecidableEq (I s)] [∀ s, DecidableEq (Z s)] in
/-- The internal column of the substituted presentation is precisely the block
column with its coefficients sent through the constructed block homomorphism. -/
theorem foxMatrix_markedBlock_internal s z m :
    foxMatrixPres (substPresF ρ fun s m => blockSubst u s (β s m))
      (Sum.inr ⟨s, z⟩) (Sum.inr ⟨s, m⟩) =
    MonoidAlgebra.mapDomainRingHom ℤ (markedBlockHom ρ u β s)
      (foxMatrixPres (β s) (Sum.inr z) m) := by
  rw [foxMatrixPres, foxMatrixPres, markedBlockHom_coeff, substPresF_inr]
  change quotRingHom ℤ _
      (fox (genEmb s (Sum.inr z)) (FreeGroup.map (genEmb s) (blockSubst u s (β s m)))) = _
  rw [fox_map (genEmb s) (genEmb_injective s), fox_blockSubst_internal]

end FiniteChains.BlockFamily

namespace FiniteChains

section

open MonoidAlgebra

section
variable {α J α' J' : Type u} {ρ : J → FreeGroup α} {ρ' : J' → FreeGroup α'}

/-! ### Lemma 3.10: the terminal extension `Q` -/
/-! ### A map which kills the fundamental group is zero on Hurewicz-trivial chains -/

/-- If a homomorphism of fundamental groups is trivial, then pushing coefficients along it is
the augmentation: the group ring acts on the target through `ℤ`. -/
theorem mapDomainRingHom_eq_single_augPres (h : PresGroup ρ →* PresGroup ρ')
    (htriv : ∀ g, h g = 1) c :
    MonoidAlgebra.mapDomainRingHom ℤ h c = MonoidAlgebra.single 1 (augPres ρ c) := by
  induction c using MonoidAlgebra.induction_linear <;> simp_all [map_add, MonoidAlgebra.single_add, MonoidAlgebra.mapDomain_single, htriv]

/-- A homomorphism out of a presented group is trivial as soon as it kills the generators. -/
theorem hom_eq_one_of_gens {H : Type u} [Group H] (h : PresGroup ρ →* H)
    (hgen : ∀ a : α, h (QuotientGroup.mk (FreeGroup.of a)) = 1) x : h x = 1 := by
  have hcomp : (h.comp (QuotientGroup.mk' (relSub ρ)) : FreeGroup α →* H) = 1 :=
    FreeGroup.ext_hom _ _ fun a => hgen a
  induction x using QuotientGroup.induction_on with
  | H w => exact congrArg (fun F : FreeGroup α →* H => F w) hcomp

end

variable {α J L : Type u} [Fintype α] [DecidableEq α] [Fintype J] [DecidableEq J] [Fintype L]
  [DecidableEq L] (ρ : J → FreeGroup α) (ν : L → FreeGroup α)

/-! ### The terminal extension: adjoining individual relators -/

/-- **The terminal extension on presentations**: the relators `ν` (in the paper the letters
`a_z` and `b_z`) are adjoined as further individual relators, the generators being
unchanged. -/
def addRels := Sum.elim ρ ν

omit [Fintype α] [DecidableEq α] [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L] in
theorem relSub_le_relSub_addRels : relSub ρ ≤ relSub (addRels ρ ν) := by
  refine Subgroup.normalClosure_le_normal ?_
  rintro _ ⟨j, rfl⟩
  exact Subgroup.subset_normalClosure ⟨Sum.inl j, rfl⟩

/-- The homomorphism of fundamental groups induced by the terminal extension. -/
def addRelsHom : PresGroup ρ →* PresGroup (addRels ρ ν) :=
  QuotientGroup.map _ _ (MonoidHom.id _) (by
    intro w hw
    exact Subgroup.mem_comap.2 (relSub_le_relSub_addRels ρ ν hw))

omit [Fintype α] [DecidableEq α] [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L] in
@[simp] theorem addRelsHom_mk w :
    addRelsHom ρ ν (QuotientGroup.mk w) = QuotientGroup.mk w := rfl

/-- The induced map of group rings. -/
def addRelsRingHom :=
  MonoidAlgebra.mapDomainRingHom ℤ (addRelsHom ρ ν)

omit [Fintype α] [DecidableEq α] [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L] in
/-- Reading an element of `ℤ[F]` in the group ring of the enlarged presentation agrees with
pushing it forward from the group ring of the old one. -/
theorem quot_addRelsRingHom x :
    quotRingHom ℤ (relSub (addRels ρ ν)) x = addRelsRingHom ρ ν (quotRingHom ℤ (relSub ρ) x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single w m =>
      rw [quotRingHom_single]
      show _ = MonoidAlgebra.mapDomain (addRelsHom ρ ν) (quotRingHom ℤ (relSub ρ) (single w m))
      rw [quotRingHom_single, MonoidAlgebra.mapDomain_single, addRelsHom_mk]

omit [Fintype α] [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L] in
/-- On the old two-cells the Fox matrix of the enlarged presentation is the image of the old
Fox matrix. -/
theorem foxMatrix_addRels_inl i j :
    foxMatrixPres (addRels ρ ν) i (Sum.inl j) = addRelsRingHom ρ ν (foxMatrixPres ρ i j) :=
  quot_addRelsRingHom ρ ν (fox i (ρ j))

omit [Fintype α] [DecidableEq α] [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L] in
/-- The augmentation is unchanged by the terminal extension. -/
theorem augPres_addRelsRingHom z :
    augPres (addRels ρ ν) (addRelsRingHom ρ ν z) = augPres ρ z :=
  augQ_mapDomain (addRelsHom ρ ν) z

end

section

open BlockFamily
variable {A B J L I : Type} [DecidableEq A] [DecidableEq B]

/-! The terminal inclusion and the Cockcroft/trivial-group vanishing argument
for arbitrary presentations. -/

theorem PresMorFS.cells_finset_sum {ρ : J → FreeGroup A} {τ : L → FreeGroup B}
    (f : PresMorFS ρ τ) s
    (v : I → J →₀ MonoidAlgebra ℤ (PresGroup ρ)) :
    f.cells (∑ i ∈ s, v i) = ∑ i ∈ s, f.cells (v i) := by
  induction s using Finset.induction_on <;> simp_all [f.cells_add]

theorem fsCells_eq_zero_of_hom_trivial {ρ : J → FreeGroup A} {τ : L → FreeGroup B}
    (f : PresMorFS ρ τ) (htriv : ∀ g, f.hom g = 1)
    v
    (hv : ∀ j, augPres ρ (v j) = 0) : f.cells v = 0 := by
  have hdec : v = ∑ j ∈ v.support, Finsupp.single j (v j) := (Finsupp.sum_single v).symm
  have hsingle j :
      Finsupp.single j (v j) = v j • Finsupp.single j 1 := by
    simp
  rw [hdec, f.cells_finset_sum]
  apply Finset.sum_eq_zero
  intro j hj
  rw [hsingle, f.cells_smul, mapDomainRingHom_eq_single_augPres f.hom htriv, hv]
  simp

theorem fsCells_eq_zero_of_isCockcroft_of_hom_trivial
    {ρ : J → FreeGroup A} {τ : L → FreeGroup B}
    (f : PresMorFS ρ τ) (hρ : FSIsCockcroft ρ) (htriv : ∀ g, f.hom g = 1)
    v (hv : FSIsFoxCycle ρ v) : f.cells v = 0 :=
  fsCells_eq_zero_of_hom_trivial f htriv v (hρ v hv)

variable (ρ : J → FreeGroup A) (ν : L → FreeGroup A)

def addRelsCellsFS (v : J →₀ MonoidAlgebra ℤ (PresGroup ρ)) :
    (J ⊕ L) →₀ MonoidAlgebra ℤ (PresGroup (addRels ρ ν)) :=
  Finsupp.mapDomain Sum.inl (v.mapRange (addRelsRingHom ρ ν) (map_zero _))

section

omit [DecidableEq A]

@[simp] theorem addRelsCellsFS_inl v j :
    addRelsCellsFS ρ ν v (Sum.inl j) = addRelsRingHom ρ ν (v j) := by
  simp only [addRelsCellsFS, Finsupp.mapDomain_apply_of_injective Sum.inl_injective, Finsupp.mapRange_apply]

@[simp] theorem addRelsCellsFS_inr v l :
    addRelsCellsFS ρ ν v (Sum.inr l) = 0 := by
  apply Finsupp.mapDomain_notin_range
  simp

@[simp] theorem addRelsCellsFS_single j a :
    addRelsCellsFS ρ ν (Finsupp.single j a) =
      Finsupp.single (Sum.inl j) (addRelsRingHom ρ ν a) := by
  simp [addRelsCellsFS]

theorem addRelsCellsFS_add v w :
    addRelsCellsFS ρ ν (v + w) = addRelsCellsFS ρ ν v + addRelsCellsFS ρ ν w := by
  ext j : 1
  cases j <;> simp [map_add]

end

theorem addRelsCellsFS_boundary v a :
    coverSecondBoundary (relSub (addRels ρ ν)) (addRels ρ ν) (addRelsCellsFS ρ ν v) a =
      addRelsRingHom ρ ν (coverSecondBoundary (relSub ρ) ρ v a) := by
  induction v using Finsupp.induction_linear with
  | zero => simp [addRelsCellsFS]
  | add v w hv hw => simp only [addRelsCellsFS_add, map_add, Finsupp.add_apply, hv, hw]
  | single j c =>
      simp [addRelsCellsFS_single, fsCoverSecondBoundary_apply, foxMatrix_addRels_inl]

def addRelsMorFS : PresMorFS ρ (addRels ρ ν) where
  hom := addRelsHom ρ ν
  cells := addRelsCellsFS ρ ν
  cells_add := addRelsCellsFS_add ρ ν
  cells_smul := by
    aesop
  cells_cycle := by
    intro v hv
    change coverSecondBoundary _ _ v = 0 at hv
    ext a : 1
    simp_all [addRelsCellsFS_boundary]
  cells_aug := by
    simp [augPres_addRelsRingHom]

end

open MonoidAlgebra
variable {γ δ Mc Ex : Type u} [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ] [Fintype Mc]
  [Fintype Ex]

/-! ### Collapsing the acyclic core: the Hurewicz image is detected on the extra cells -/

/-- A presentation containing the core `D`: the relators of the core, read in the free group on
the core and the extra generators, together with the extra relators. -/
def corePres (core : Mc → FreeGroup γ) (extra : Ex → FreeGroup (γ ⊕ δ)) :=
  Sum.elim (fun m => FreeGroup.map Sum.inl (core m)) extra

omit [Fintype γ] [Fintype δ] in
/-- The exponent sum of a core generator in a word of the core does not change when the word is
read in the larger free group. -/
theorem expSum_map_inl i w :
    Multiplicative.toAdd (expSum (Sum.inl i : γ ⊕ δ) (FreeGroup.map Sum.inl w))
      = Multiplicative.toAdd (expSum i w) := by
  have h : (expSum (Sum.inl i : γ ⊕ δ)).comp (FreeGroup.map Sum.inl)
      = expSum i := by
    aesop
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun h w)

end FiniteChains

namespace FiniteChains.CoreSignedCollapse

variable {A B M J : Type}

/-! The actual core-collapse map, including reversed orientations of surviving cells. -/

/-- Collapse the core generators and retain each extra generator. -/
def dropCore : FreeGroup (A ⊕ B) →* FreeGroup B :=
  FreeGroup.lift (Sum.elim (fun _ => 1) FreeGroup.of)

@[simp] theorem dropCore_of_inl (a : A) :
    dropCore (B := B) (FreeGroup.of (Sum.inl a)) = 1 := by
  simp [dropCore]

@[simp] theorem dropCore_of_inr (b : B) :
    dropCore (A := A) (FreeGroup.of (Sum.inr b)) = FreeGroup.of b := by
  simp [dropCore]

@[simp] theorem dropCore_map_inl (w : FreeGroup A) :
    dropCore (B := B) (FreeGroup.map Sum.inl w) = 1 := by
  have h : (dropCore (A := A) (B := B)).comp (FreeGroup.map Sum.inl) = 1 := by
    apply FreeGroup.ext_hom
    intro a
    simp
  exact DFunLike.congr_fun h w

variable (core : M → FreeGroup A) (extra : J → FreeGroup (A ⊕ B)) (target : J → FreeGroup B)
  (rev : J → Bool) (hword : ∀ j, dropCore (extra j) = if rev j then (target j)⁻¹ else target j)

/-- The collapse descends because every collapsed attaching word is a target
relator or its inverse. -/
def groupMap : PresGroup (corePres core extra) →* PresGroup target :=
  QuotientGroup.lift _
    ((QuotientGroup.mk' (relSub target)).comp dropCore) (by
      refine Subgroup.normalClosure_le_normal ?_
      rintro _ ⟨m | j, rfl⟩
      · change (QuotientGroup.mk' (relSub target))
          (dropCore (FreeGroup.map Sum.inl (core m))) = 1
        simp
      · change (QuotientGroup.mk' (relSub target)) (dropCore (extra j)) = 1
        have ht : (QuotientGroup.mk (target j) : PresGroup target) = 1 :=
          (QuotientGroup.eq_one_iff _).mpr
            (Subgroup.subset_normalClosure ⟨j, rfl⟩)
        rw [hword]
        cases rev j <;> simp_all)

def coefficientMap :=
  MonoidAlgebra.mapDomainRingHom ℤ (groupMap core extra target rev hword)

theorem coefficientMap_quot x :
    coefficientMap core extra target rev hword
      (quotRingHom ℤ (relSub (corePres core extra)) x) =
    quotRingHom ℤ (relSub target)
      (MonoidAlgebra.mapDomainRingHom ℤ dropCore x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single g n =>
      change MonoidAlgebra.mapDomain _ (MonoidAlgebra.mapDomain _ (MonoidAlgebra.single g n)) =
        MonoidAlgebra.mapDomain _ (MonoidAlgebra.mapDomain _ (MonoidAlgebra.single g n))
      simp only [MonoidAlgebra.mapDomain_single]
      rfl

variable [DecidableEq A] [DecidableEq B]

theorem coefficientMap_fox b w :
    coefficientMap core extra target rev hword
      (quotRingHom ℤ (relSub (corePres core extra)) (fox (Sum.inr b) w)) =
    quotRingHom ℤ (relSub target) (fox b (dropCore w)) := by
  rw [coefficientMap_quot]
  congr 1
  symm
  apply fox_subst_coordinate <;> simp_all

theorem quotientFox_inv_relator b j :
    quotRingHom ℤ (relSub target) (fox b (target j)⁻¹) =
      -foxMatrixPres target b j := by
  have ht : (QuotientGroup.mk ((target j)⁻¹) : PresGroup target) = 1 := by
    apply (QuotientGroup.eq_one_iff _).mpr
    exact inv_mem (Subgroup.subset_normalClosure ⟨j, rfl⟩)
  have hg : quotRingHom ℤ (relSub target) (grp (target j)⁻¹) = 1 := by
    erw [quotRingHom_single, ht]
    rfl
  rw [fox_inv, map_neg, map_mul, hg, one_mul]
  rfl

theorem matrix_core b m :
    foxMatrixPres (corePres core extra) (Sum.inr b) (Sum.inl m) = 0 := by
  change quotRingHom ℤ _ (fox (Sum.inr b) (FreeGroup.map Sum.inl (core m))) = 0
  simp [fox_map_of_not_mem_range]

theorem matrix_extra b j :
    coefficientMap core extra target rev hword
      (foxMatrixPres (corePres core extra) (Sum.inr b) (Sum.inr j)) =
      if rev j then -foxMatrixPres target b j else foxMatrixPres target b j := by
  erw [coefficientMap_fox, hword]
  cases h : rev j
  · rfl
  · exact quotientFox_inv_relator target b j

end FiniteChains.CoreSignedCollapse

namespace FiniteChains

open BlockFamily
variable {A B M J : Type} [DecidableEq A] [DecidableEq B]

/-! Core collapse and Hurewicz reflection for arbitrary cell sets. -/

theorem expMatrix_augmentation (ρ : J → FreeGroup A)
    v :
    expMatrix ρ (v.mapRange (augPres ρ) (map_zero _)) =
      (coverSecondBoundary (relSub ρ) ρ v).mapRange (augPres ρ) (map_zero _) := by
  have hadd {I : Type} (x y : I →₀ MonoidAlgebra ℤ (PresGroup ρ)) :
      (x + y).mapRange (augPres ρ) (map_zero _) =
        x.mapRange (augPres ρ) (map_zero _) + y.mapRange (augPres ρ) (map_zero _) := by
    ext i : 1
    exact map_add (augPres ρ) ..
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => rw [hadd, map_add, hv, hw, map_add, hadd]
  | single j a =>
      simp only [Finsupp.mapRange_single, expMatrix, coverSecondBoundary,
        Finsupp.linearCombination_single]
      ext i : 1
      change augPres ρ a * expVec (ρ j) i =
        augPres ρ (a * foxMatrixPres ρ i j)
      rw [map_mul, augPres_foxMatrixPres, expVec_apply]
      rfl

/-- Core rows of a supported chain on retained core cells are unchanged. -/
theorem corePres_expMatrix_retained core
    (extra : J → FreeGroup (A ⊕ B)) (c : M →₀ ℤ) a :
    expMatrix (corePres core extra) (Finsupp.mapDomain Sum.inl c) (Sum.inl a) =
      expMatrix core c a := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp_all [Finsupp.mapDomain_add, map_add, Finsupp.add_apply]
  | single m n =>
      simp only [Finsupp.mapDomain_single, expMatrix, Finsupp.linearCombination_single,
        Finsupp.smul_apply, smul_eq_mul, expVec_apply]
      erw [expSum_map_inl]

/-- Injectivity on supported core chains reflects vanishing when the extra
coordinates vanish.  This is the actual H2 injection used by terminal B3. -/
theorem corePres_expMatrix_kernel_reflect (core : M → FreeGroup A)
    (extra : J → FreeGroup (A ⊕ B)) (hcore : Function.Injective (expMatrix core))
    c (hc : expMatrix (corePres core extra) c = 0)
    (hextra : ∀ j, c (Sum.inr j) = 0) : c = 0 := by
  let d := c.comapDomain Sum.inl Sum.inl_injective.injOn
  have he : Finsupp.mapDomain Sum.inl d = c := by
    apply Finsupp.mapDomain_comapDomain Sum.inl Sum.inl_injective c <;> grind
  have hd : expMatrix core d = 0 := by
    ext a
    rw [← corePres_expMatrix_retained core extra d a, he, hc]
    rfl
  simp_all

theorem corePres_fsAugmentation_reflect (core : M → FreeGroup A)
    (extra : J → FreeGroup (A ⊕ B)) (hcore : Function.Injective (expMatrix core))
    v
    (hv : FSIsFoxCycle (corePres core extra) v)
    (hextra : ∀ j, augPres (corePres core extra) (v (Sum.inr j)) = 0) :
    ∀ j, augPres (corePres core extra) (v j) = 0 := by
  let c := v.mapRange (augPres (corePres core extra)) (map_zero _)
  have hc : expMatrix (corePres core extra) c = 0 := by
    rw [expMatrix_augmentation]
    erw [hv, Finsupp.mapRange_zero]
  have hz := corePres_expMatrix_kernel_reflect core extra hcore c hc hextra
  intro j
  exact congrArg (fun c : (M ⊕ J) →₀ ℤ => c j) hz

namespace CoreSignedCollapse

variable (core : M → FreeGroup A) (extra : J → FreeGroup (A ⊕ B)) (target : J → FreeGroup B)
  (rev : J → Bool) (hword : ∀ j, dropCore (extra j) = if rev j then (target j)⁻¹ else target j)

/-- The supported signed collapse has support contained in the extra part
of the original chain's support. -/
def cellsFS (v : (M ⊕ J) →₀ MonoidAlgebra ℤ (PresGroup (corePres core extra))) :=
  Finsupp.onFinset (v.comapDomain Sum.inr Sum.inr_injective.injOn).support
    (fun j => if rev j then -coefficientMap core extra target rev hword (v (Sum.inr j))
      else coefficientMap core extra target rev hword (v (Sum.inr j))) (by
    aesop)

section

omit [DecidableEq A] [DecidableEq B]

@[simp] theorem cellsFS_apply
    v j :
    cellsFS core extra target rev hword v j =
      if rev j then -coefficientMap core extra target rev hword (v (Sum.inr j))
        else coefficientMap core extra target rev hword (v (Sum.inr j)) := rfl

@[simp] theorem cellsFS_zero : cellsFS core extra target rev hword 0 = 0 := by
  ext j : 1 <;> simp_all

theorem cellsFS_add v w :
    cellsFS core extra target rev hword (v + w) =
      cellsFS core extra target rev hword v + cellsFS core extra target rev hword w := by
  ext j : 1
  cases h : rev j <;> simp [cellsFS_apply, h, map_add, add_comm]

@[simp] theorem cellsFS_single_core m
    a :
    cellsFS core extra target rev hword (Finsupp.single (Sum.inl m) a) = 0 := by
  ext j : 1 <;> simp_all

@[simp] theorem cellsFS_single_extra j
    a :
    cellsFS core extra target rev hword (Finsupp.single (Sum.inr j) a) =
      Finsupp.single j (if rev j then -coefficientMap core extra target rev hword a
        else coefficientMap core extra target rev hword a) := by
  ext k : 1
  by_cases h : j = k <;> simp_all

end

theorem cellsFS_boundary_apply
    v b :
    coverSecondBoundary (relSub target) target (cellsFS core extra target rev hword v) b =
      coefficientMap core extra target rev hword
        (coverSecondBoundary (relSub (corePres core extra)) (corePres core extra) v
          (Sum.inr b)) := by
  induction v using Finsupp.induction_linear with
  | zero => simp only [cellsFS_zero, map_zero, Finsupp.zero_apply]
  | add v w hv hw => simp only [cellsFS_add, map_add, Finsupp.add_apply, hv, hw]
  | single j a =>
      cases j <;> simp_all [cellsFS_single_core, fsCoverSecondBoundary_apply, matrix_core, cellsFS_single_extra, matrix_extra]

theorem cellsFS_cycle
    v
    (hv : FSIsFoxCycle (corePres core extra) v) :
    FSIsFoxCycle target (cellsFS core extra target rev hword v) := by
  change coverSecondBoundary _ _ v = 0 at hv
  change coverSecondBoundary (relSub target) target (cellsFS core extra target rev hword v) = 0
  ext b : 1
  simp_all [cellsFS_boundary_apply]

theorem hurewiczFS_reflect (hcore : Function.Injective (expMatrix core))
    v
    (hv : FSIsFoxCycle (corePres core extra) v)
    (hz : ∀ j, augPres target (cellsFS core extra target rev hword v j) = 0) :
    ∀ j, augPres (corePres core extra) (v j) = 0 := by
  apply corePres_fsAugmentation_reflect core extra hcore v hv
  intro j
  have ha : augPres target
      (coefficientMap core extra target rev hword (v (Sum.inr j))) =
      augPres (corePres core extra) (v (Sum.inr j)) :=
    augQ_mapDomain (groupMap core extra target rev hword) _
  have h := hz j
  cases he : rev j <;> simpa [cellsFS_apply, he, map_neg, ha] using h

include hword in
theorem fsIsCockcroft (hcore : Function.Injective (expMatrix core))
    (htarget : FSIsCockcroft target) : FSIsCockcroft (corePres core extra) := fun v hv => hurewiczFS_reflect core extra target rev hword hcore v hv
    (htarget _ (cellsFS_cycle core extra target rev hword v hv))

end CoreSignedCollapse

end FiniteChains
