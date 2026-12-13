module

public import RequestProject.RelativeOperation
public import RequestProject.SpineVanishing

@[expose] public section

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
open scoped Classical

namespace FiniteChains

section

open MonoidAlgebra

section
variable {α γ : Type u} [DecidableEq γ] {J L : Type u} (ρ : J → FreeGroup α) (τ : L → FreeGroup γ)
  (f : α → γ) (g : J → L) (r : FreeGroup γ →* FreeGroup α)

/-! ### Subpresentations that are retracts: their Fox cycles have zero augmentation -/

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

theorem IsBlock.relSub_le_comap : relSub ρ ≤ (relSub τ).comap (FreeGroup.map f) := by
  refine Subgroup.normalClosure_le_normal ?_
  rintro _ ⟨j, rfl⟩
  refine Subgroup.mem_comap.2 ?_
  rw [← hb.rel_eq]
  exact Subgroup.subset_normalClosure (Set.mem_range_self _)

/-- The map of fundamental groups induced by the inclusion of the block. -/
def IsBlock.hom :=
  QuotientGroup.map _ _ (FreeGroup.map f) hb.relSub_le_comap

@[simp] theorem IsBlock.hom_mk w :
    hb.hom (QuotientGroup.mk w) = QuotientGroup.mk (FreeGroup.map f w) := rfl

theorem IsBlock.relSub_le_comap_retract : relSub τ ≤ (relSub ρ).comap r := by
  refine Subgroup.normalClosure_le_normal ?_
  rintro _ ⟨l, rfl⟩
  exact Subgroup.mem_comap.2 (hb.retract_rel l)

/-- The retraction of the ambient presented group onto the block. -/
def IsBlock.retract :=
  QuotientGroup.map _ _ r hb.relSub_le_comap_retract

/-- The ring map of group rings induced by the inclusion of the block. -/
def IsBlock.ringHom :=
  MonoidAlgebra.mapDomainRingHom ℤ hb.hom

theorem IsBlock.quot_freeRingMap x :
    quotRingHom ℤ (relSub τ) (freeRingMap f x) = hb.ringHom (quotRingHom ℤ (relSub ρ) x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single w m =>
      show quotRingHom ℤ (relSub τ)
          (MonoidAlgebra.mapDomain (FreeGroup.map f) (MonoidAlgebra.single w m)) = _
      rw [MonoidAlgebra.mapDomain_single, quotRingHom_single]
      show _ = MonoidAlgebra.mapDomain hb.hom (quotRingHom ℤ (relSub ρ) (MonoidAlgebra.single w m))
      rw [quotRingHom_single, MonoidAlgebra.mapDomain_single, IsBlock.hom_mk]

variable [DecidableEq α] in
/-- Inside the block the Fox matrix of `τ` is the image of the Fox matrix of `ρ`. -/
theorem IsBlock.foxMatrix_block i j :
    foxMatrixPres τ (f i) (g j) = hb.ringHom (foxMatrixPres ρ i j) := by
  have hfox : @fox γ _ (f i) (τ (g j)) = freeRingMap f (fox i (ρ j)) := by
    rw [hb.rel_eq]
    exact fox_map f hb.gen_injective i (ρ j)
  show quotRingHom ℤ (relSub τ) (fox (f i) (τ (g j))) = _
  rw [hfox, hb.quot_freeRingMap]
  rfl

end

variable {S : Type u} {α : S → Type u} {J : S → Type u} (ρ : ∀ s, J s → FreeGroup (α s))

/-! ### An arbitrary wedge of Cockcroft complexes is Cockcroft -/

/-- The presentation of the wedge of a family of presentations: the generators and the
relators of all the factors, side by side. -/
def sigmaWedgeRel : (Σ s, J s) → FreeGroup (Σ s, α s) :=
  fun p => FreeGroup.map (Sigma.mk p.1) (ρ p.1 p.2)

@[simp] theorem sigmaWedgeRel_mk s j :
    sigmaWedgeRel ρ ⟨s, j⟩ = FreeGroup.map (Sigma.mk s) (ρ s j) := rfl

variable [DecidableEq S]

/-- The retraction of the ambient free group onto the `s`-th factor: it kills the generators
of all the other factors. -/
def killOther s : FreeGroup (Σ t, α t) →* FreeGroup (α s) :=
  FreeGroup.lift fun p => if h : p.1 = s then FreeGroup.of (h ▸ p.2) else 1

@[simp] theorem killOther_map_self s w :
    killOther (α := α) s (FreeGroup.map (Sigma.mk s) w) = w := by
  have h : ((killOther (α := α) s).comp (FreeGroup.map (Sigma.mk s))
      : FreeGroup (α s) →* FreeGroup (α s)) = MonoidHom.id _ :=
    FreeGroup.ext_hom _ _ fun a => by
      simp [killOther]
  exact congrArg (fun F : FreeGroup (α s) →* FreeGroup (α s) => F w) h

@[simp] theorem killOther_map_other {s t : S} (hst : t ≠ s) w :
    killOther (α := α) s (FreeGroup.map (Sigma.mk t) w) = 1 := by
  have h : ((killOther (α := α) s).comp (FreeGroup.map (Sigma.mk t))
      : FreeGroup (α t) →* FreeGroup (α s)) = 1 :=
    FreeGroup.ext_hom _ _ fun a => by
      simp_all [killOther]
  exact congrArg (fun F : FreeGroup (α t) →* FreeGroup (α s) => F w) h

variable [∀ s, DecidableEq (α s)] in
/-- **Every factor is a retract block of the wedge.** -/
theorem isBlock_sigmaWedge s :
    IsBlock (ρ s) (sigmaWedgeRel ρ) (Sigma.mk s) (Sigma.mk s) (killOther s) where
  gen_injective := sigma_mk_injective
  cell_injective := sigma_mk_injective
  rel_eq _ := rfl
  fox_outside i l hl := by
    obtain ⟨t, j⟩ := l
    have hts : t ≠ s := by
      simp_all
    rw [sigmaWedgeRel_mk]
    refine fox_map_of_not_mem_range (Sigma.mk t) ?_ (ρ t j)
    grind
  retract_map w := killOther_map_self s w
  retract_rel l := by
    obtain ⟨t, j⟩ := l
    by_cases hts : t = s
    · subst hts
      rw [sigmaWedgeRel_mk, killOther_map_self]
      exact Subgroup.subset_normalClosure (Set.mem_range_self _)
    · simp_all

end

open BlockFamily
variable {A B J L : Type} [DecidableEq A] [DecidableEq B] [Fintype J] {ρ : J → FreeGroup A}
  {τ : L → FreeGroup B} {f : A → B} {g : J → L} {r : FreeGroup B →* FreeGroup A}
  (hb : IsBlock ρ τ f g r)

/-! An arbitrary wedge of finite Cockcroft presentations is Cockcroft for
actual supported chains. -/

omit [DecidableEq A] [Fintype J] in
theorem IsBlock.retract_hom_apply x : hb.retract (hb.hom x) = x := by
  induction x using QuotientGroup.induction_on with
  | H w =>
      change (QuotientGroup.mk (r (FreeGroup.map f w))) = QuotientGroup.mk w
      rw [hb.retract_map]

def IsBlock.retractCoefficient :=
  MonoidAlgebra.mapDomainRingHom ℤ hb.retract

omit [DecidableEq A] [Fintype J] in
theorem IsBlock.retractCoefficient_ringHom x :
    hb.retractCoefficient (hb.ringHom x) = x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single a n =>
      change MonoidAlgebra.mapDomain hb.retract (MonoidAlgebra.mapDomain hb.hom (MonoidAlgebra.single a n)) = _
      rw [MonoidAlgebra.mapDomain_single, MonoidAlgebra.mapDomain_single, hb.retract_hom_apply]

/-- Reading a factor's coefficients through its actual retraction commutes
with the boundary at every generator in that factor. -/
theorem IsBlock.fsRetract_boundary v a :
    (∑ j : J, hb.retractCoefficient (v (g j)) * foxMatrixPres ρ a j) =
      hb.retractCoefficient (coverSecondBoundary (relSub τ) τ v (f a)) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw =>
      simp only [Finsupp.add_apply, map_add, add_mul, Finset.sum_add_distrib, hv, hw]
  | single l c =>
      by_cases hl : l ∈ Set.range g
      · obtain ⟨j, rfl⟩ := hl
        simp only [Finsupp.single_apply, hb.cell_injective.eq_iff,
          apply_ite, map_zero, ite_mul, zero_mul]
        rw [Fintype.sum_ite_eq]
        simp only [fsCoverSecondBoundary_apply, Finsupp.sum_single_index, zero_mul,
          map_mul, hb.foxMatrix_block, hb.retractCoefficient_ringHom]
      · have hn j : l ≠ g j := fun he => hl ⟨j, he.symm⟩
        have hz : foxMatrixPres τ (f a) l = 0 := by
          change quotRingHom ℤ _ (fox (f a) (τ l)) = 0
          rw [hb.fox_outside a l hl, map_zero]
        rw [fsCoverSecondBoundary_apply, Finsupp.sum_single_index (zero_mul _), hz,
          mul_zero, map_zero]
        simp [hn]

/-- The actual finitely supported ambient cycle gives a cycle of the finite
factor after applying the actual group retraction. -/
theorem IsBlock.fsRetract_cycle v
    (hv : FSIsFoxCycle τ v) :
    IsFoxCycle ρ fun j => hb.retractCoefficient (v (g j)) := by
  change coverSecondBoundary _ _ v = 0 at hv
  intro a
  simp_all [hb.fsRetract_boundary]

include hb in
theorem IsBlock.fsAugmentation_zero (hρ : IsCockcroft ρ)
    v (hv : FSIsFoxCycle τ v) j :
    augPres τ (v (g j)) = 0 := by
  have h := hρ _ (hb.fsRetract_cycle v hv) j
  exact (augQ_mapDomain hb.retract (v (g j))).symm.trans h

variable {S : Type} {X C : S → Type} [DecidableEq S] [∀ s, DecidableEq (X s)] [∀ s, Fintype (C s)] in
/-- The indexing family is arbitrary.  Only each individual block has a
finite cell set, as do the genuine genus spines. -/
theorem fsIsCockcroft_sigmaWedgeRel (rels : ∀ s, C s → FreeGroup (X s))
    (h : ∀ s, IsCockcroft (rels s)) : FSIsCockcroft (sigmaWedgeRel rels) := by
  intro v hv p
  obtain ⟨s, j⟩ := p
  exact (isBlock_sigmaWedge rels s).fsAugmentation_zero (h s) v hv j

end FiniteChains

namespace FiniteChains.RelatorReindex

section
variable {A J K : Type u} [Fintype A] [DecidableEq A] [Fintype J] [Fintype K] (ρ : J → FreeGroup A)
  (τ : K → FreeGroup A) (e : J ≃ K) (hrel : ∀ j, τ (e j) = ρ j)

/-! Relabelling the actual relators preserves Cockcroftness. -/

/-- The generators are fixed; only the names of relators change. -/
def groupMap : PresGroup ρ →* PresGroup τ :=
  QuotientGroup.lift _ (QuotientGroup.mk' (relSub τ)) (by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨j, rfl⟩
    apply (QuotientGroup.eq_one_iff _).mpr
    exact Subgroup.subset_normalClosure ⟨e j, hrel j⟩)

def coefficientMap :=
  MonoidAlgebra.mapDomainRingHom ℤ (groupMap ρ τ e hrel)

omit [Fintype A] [DecidableEq A] [Fintype J] [Fintype K] in
theorem coefficientMap_quot x :
    coefficientMap ρ τ e hrel (quotRingHom ℤ (relSub ρ) x) =
      quotRingHom ℤ (relSub τ) x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single g n =>
      change MonoidAlgebra.mapDomain _ (MonoidAlgebra.mapDomain _ (MonoidAlgebra.single g n)) =
        MonoidAlgebra.mapDomain _ (MonoidAlgebra.single g n)
      simp only [MonoidAlgebra.mapDomain_single]
      rfl

omit [Fintype A] [Fintype J] [Fintype K] in
theorem coefficientMap_matrix a j :
    coefficientMap ρ τ e hrel (foxMatrixPres ρ a j) = foxMatrixPres τ a (e j) := by
  change coefficientMap ρ τ e hrel (quotRingHom ℤ (relSub ρ) (fox a (ρ j))) =
    quotRingHom ℤ (relSub τ) (fox a (τ (e j)))
  rw [coefficientMap_quot, hrel]

end

open BlockFamily
variable {A J K : Type u} [DecidableEq A] (ρ : J → FreeGroup A) (τ : K → FreeGroup A) (e : J ≃ K)
  (hrel : ∀ j, τ (e j) = ρ j)

/-! Relator reindexing for arbitrary presentations and finitely supported
chains. -/

def cellsFS (v : J →₀ MonoidAlgebra ℤ (PresGroup ρ)) :=
  Finsupp.mapDomain e (v.mapRange (coefficientMap ρ τ e hrel) (map_zero _))

section

omit [DecidableEq A]

@[simp] theorem cellsFS_apply_image
    v j :
    cellsFS ρ τ e hrel v (e j) = coefficientMap ρ τ e hrel (v j) := by
  simp [cellsFS]

theorem cellsFS_apply v k :
    cellsFS ρ τ e hrel v k = coefficientMap ρ τ e hrel (v (e.symm k)) := by
  simpa using cellsFS_apply_image ρ τ e hrel v (e.symm k)

@[simp] theorem cellsFS_single j a :
    cellsFS ρ τ e hrel (Finsupp.single j a) =
      Finsupp.single (e j) (coefficientMap ρ τ e hrel a) := by
  simp [cellsFS]

theorem cellsFS_add v w :
    cellsFS ρ τ e hrel (v + w) = cellsFS ρ τ e hrel v + cellsFS ρ τ e hrel w := by
  ext k : 1
  simp only [cellsFS_apply, Finsupp.add_apply, map_add]

end

theorem cellsFS_boundary_apply v a :
    coverSecondBoundary (relSub τ) τ (cellsFS ρ τ e hrel v) a =
      coefficientMap ρ τ e hrel (coverSecondBoundary (relSub ρ) ρ v a) := by
  induction v using Finsupp.induction_linear with
  | zero => simp [cellsFS]
  | add v w hv hw =>
      simp only [cellsFS_add, map_add, Finsupp.add_apply, hv, hw]
  | single j c =>
      simp only [cellsFS_single, fsCoverSecondBoundary_apply, Finsupp.sum_single_index,
        zero_mul, map_mul, coefficientMap_matrix]

theorem cellsFS_cycle v
    (hv : FSIsFoxCycle ρ v) : FSIsFoxCycle τ (cellsFS ρ τ e hrel v) := by
  change coverSecondBoundary (relSub ρ) ρ v = 0 at hv
  apply Finsupp.ext <;> simp_all [cellsFS_boundary_apply]

omit [DecidableEq A] in
theorem cellsFS_aug v k :
    augPres τ (cellsFS ρ τ e hrel v k) = augPres ρ (v (e.symm k)) := by
  rw [cellsFS_apply]
  exact augQ_mapDomain (groupMap ρ τ e hrel) (v (e.symm k))

include hrel in
theorem fsIsCockcroft_of (hτ : FSIsCockcroft τ) : FSIsCockcroft ρ := by
  intro v hv j
  have h := hτ (cellsFS ρ τ e hrel v) (cellsFS_cycle ρ τ e hrel v hv) (e j)
  simpa only [cellsFS_aug, Equiv.symm_apply_apply] using h

end FiniteChains.RelatorReindex

namespace FiniteChains.Davis.Genus

open BlockFamily
variable {A K M S : Type}

section
variable [Fintype A] [Fintype K] [Fintype M] [Fintype S] [DecidableEq A] [DecidableEq K]
  [DecidableEq S] (core : M → FreeGroup A) (q : S → ℕ) [∀ s, NeZero (q s)]
  (u : ∀ s, Fin (q s) × Bool → FreeGroup (A ⊕ K))

/-! B3 for the actual terminal presentation. -/

/-- The original core together with one disk on each stable generator. -/
def terminalSpineCore : M ⊕ K → FreeGroup (A ⊕ K) :=
  corePres core fun k => FreeGroup.of (Sum.inr k)

/-- Each new internal generator belongs to exactly one spine. -/
def terminalSpineGen s (z : SpinePresentationGen (q s)) :
    (A ⊕ K) ⊕ (Σ s, SpinePresentationGen (q s)) := Sum.inr ⟨s, z⟩

/-- Actual substituted relators, written out to retain their orientation. -/
def terminalSpineExtra : (Σ s, NamedSpineRel (q s)) →
    FreeGroup ((A ⊕ K) ⊕ (Σ s, SpinePresentationGen (q s)))
  | ⟨s, .inl f⟩ => FreeGroup.map (terminalSpineGen q s)
      (spinePresentation (q s) f)
  | ⟨s, .inr x⟩ => FreeGroup.map Sum.inl (u s x) *
      (FreeGroup.map (terminalSpineGen q s)
        (spinePresentationMarkedWord (q s) x))⁻¹

/-- Q after capping the stable generators, with caps placed next to the core. -/
def terminalSpinePres :=
  corePres (terminalSpineCore core) (terminalSpineExtra q u)

def terminalNamedWordMap s :=
  (FreeGroup.map (genEmb (Zt := fun s => SpinePresentationGen (q s)) s)).comp
    ((blockSubst (Zt := fun _ : PUnit.{1} => SpinePresentationGen (q s))
      (fun _ => u s) PUnit.unit).comp (FreeGroup.map Sum.swap))

section

omit [Fintype A] [Fintype K] [Fintype S] [DecidableEq A] [DecidableEq K] [DecidableEq S]

theorem terminalNamedWordMap_old s
    w :
    terminalNamedWordMap q u s (FreeGroup.map Sum.inl w) =
      FreeGroup.map (terminalSpineGen q s) w := by
  have h : (terminalNamedWordMap q u s).comp (FreeGroup.map Sum.inl) =
      FreeGroup.map (terminalSpineGen q s) := by
    apply FreeGroup.ext_hom
    simp [terminalNamedWordMap, terminalSpineGen]
  exact DFunLike.congr_fun h w

theorem terminalNamedWordMap_mark s x :
    terminalNamedWordMap q u s (FreeGroup.of (Sum.inr x)) =
      FreeGroup.map Sum.inl (u s x) := by
  change FreeGroup.map (genEmb (Zt := fun s => SpinePresentationGen (q s)) s)
    (blockSubst (Zt := fun _ : PUnit.{1} => SpinePresentationGen (q s))
      (fun _ => u s) PUnit.unit (FreeGroup.map Sum.swap (FreeGroup.of (Sum.inr x)))) = _
  simp only [FreeGroup.map.of, Sum.swap_inr, blockSubst_of_inl]
  have h : (FreeGroup.map (genEmb (Zt := fun s => SpinePresentationGen (q s)) s)).comp
      (FreeGroup.map (Sum.inl : A ⊕ K → (A ⊕ K) ⊕ SpinePresentationGen (q s))) =
      FreeGroup.map Sum.inl := by
    apply FreeGroup.ext_hom
    simp [genEmb]
  exact DFunLike.congr_fun h (u s x)

end

omit [Fintype A] [Fintype K] [Fintype M] [Fintype S]
  [DecidableEq A] [DecidableEq K] [DecidableEq S] in
/-- The explicit terminal words are exactly the words used in actual B1/B2,
not a different block presentation. -/
theorem terminalSpineExtra_eq_family s m :
    terminalSpineExtra q u ⟨s, m⟩ =
      FreeGroup.map (genEmb s)
        (familyFiniteSpineWordBlock q u s m) := by
  change terminalSpineExtra q u ⟨s, m⟩ =
    terminalNamedWordMap q u s (namedSpinePresentation (q s) m)
  cases m with
  | inl f =>
      exact (terminalNamedWordMap_old q u s (spinePresentation (q s) f)).symm
  | inr x =>
      change FreeGroup.map Sum.inl (u s x) *
        (FreeGroup.map (terminalSpineGen q s)
          (spinePresentationMarkedWord (q s) x))⁻¹ =
        terminalNamedWordMap q u s (FreeGroup.of (Sum.inr x) *
          (FreeGroup.map Sum.inl (spinePresentationMarkedWord (q s) x))⁻¹)
      simp [terminalNamedWordMap_mark, terminalNamedWordMap_old]

/-- The target is the actual wedge of genuine capped-spine presentations. -/
def terminalSpineWedge :=
  sigmaWedgeRel fun s => cappedSpinePresentation (q s)

def terminalSpineReverse : (Σ s, NamedSpineRel (q s)) → Bool
  | ⟨_, .inl _⟩ => false
  | ⟨_, .inr _⟩ => true

omit [Fintype A] [Fintype K] [Fintype S] [DecidableEq A] [DecidableEq K] [DecidableEq S] in
theorem terminalSpineGen_drop s
    w :
    CoreSignedCollapse.dropCore
      (FreeGroup.map (terminalSpineGen (A := A) (K := K) q s) w) =
      FreeGroup.map (Sigma.mk s) w := by
  have h : CoreSignedCollapse.dropCore.comp
      (FreeGroup.map (terminalSpineGen (A := A) (K := K) q s)) =
      FreeGroup.map (Sigma.mk (β := fun s => SpinePresentationGen (q s)) s) := by
    apply FreeGroup.ext_hom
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
        (FreeGroup.map (terminalSpineGen q s)
          (spinePresentationMarkedWord (q s) x))⁻¹) =
      (FreeGroup.map (Sigma.mk s) (spinePresentationMarkedWord (q s) x))⁻¹
    simp [CoreSignedCollapse.dropCore_map_inl, terminalSpineGen_drop]

/-- The presentation just before rule 3: retain the core and replace the
specified products of commutators. -/
def terminalSpineSource :=
  Sum.elim (fun m => FreeGroup.map Sum.inl (core m))
    fun s => commWord (u s) (finitePairs (q s))

/-- The actual simultaneous rule-3 target, before the stable generators are capped. -/
def terminalSpineStructural :=
  substPresF (terminalSpineSource core q u) (familyFiniteSpineWordBlock q u)

/-- The stable loops capped at the terminal step. -/
def terminalSpineCaps (k : K) :
    FreeGroup ((A ⊕ K) ⊕ (Σ s, SpinePresentationGen (q s))) :=
  FreeGroup.of (Sum.inl (Sum.inr k))

/-- The terminal step in the literal `addRels` indexing. -/
def terminalSpineQ :=
  addRels (terminalSpineStructural core q u) (terminalSpineCaps q)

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
  [DecidableEq A] [DecidableEq K] [DecidableEq S]

theorem terminalSpineQ_reindex
    j :
    terminalSpinePres core q u (terminalCapReindex j) = terminalSpineQ core q u j := by
  rcases j with (m | ⟨s, f⟩) | k
  · rfl
  · exact terminalSpineExtra_eq_family q u s f
  · rfl

/-- The terminal presentation depends only on retained core relators: the
replaced source entries no longer occur in the result of rule 3. -/
theorem terminalSpineQ_eq_actual
    ρ
    (hcore : ∀ m, ρ (Sum.inl m) = FreeGroup.map Sum.inl (core m)) :
    terminalSpineQ core q u =
      addRels (substPresF ρ (familyFiniteSpineWordBlock q u))
        (terminalSpineCaps q) := by
  funext j
  rcases j with (m | p) | k
  · change FreeGroup.map Sum.inl (FreeGroup.map Sum.inl (core m)) =
      FreeGroup.map Sum.inl (ρ (Sum.inl m))
    rw [hcore]
  · rfl
  · rfl

end

variable [DecidableEq A] [DecidableEq K] [DecidableEq S] (core : M → FreeGroup A) (q : S → ℕ)
  [∀ s, NeZero (q s)] (u : ∀ s, Fin (q s) × Bool → FreeGroup (A ⊕ K))

/-! The terminal fixed-core conclusions for arbitrary presentations and block
families. -/

/-- Every stable cap is a distinct unit row in the exponent-sum matrix. -/
theorem terminalSpineCore_expMatrix_cap c k :
    expMatrix (terminalSpineCore (K := K) core) c (Sum.inr k) = c (Sum.inr k) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp_all
  | single j n =>
      cases j with
      | inl m =>
          have hz : expEntry (terminalSpineCore core)
              (Sum.inr k) (Sum.inl m) = 0 := by
            rw [← augPres_foxMatrixPres]
            change augPres (corePres core fun k : K => FreeGroup.of (Sum.inr k))
              (foxMatrixPres (corePres core fun k : K => FreeGroup.of (Sum.inr k))
                (Sum.inr k) (Sum.inl m)) = 0
            simp [CoreSignedCollapse.matrix_core]
          simp only [expMatrix, Finsupp.linearCombination_single,
            Finsupp.smul_apply, smul_eq_mul, expVec_apply]
          change n * expEntry (terminalSpineCore core) (Sum.inr k) (Sum.inl m) = _
          simp [hz]
      | inr l =>
          simp [expMatrix, terminalSpineCore, corePres, expVec_apply, expSum_of,
            Finsupp.single_apply, eq_comm, mul_ite]

/-- Adding arbitrarily many stable generator-cap pairs preserves the genuine
supported exponent-sum injection of the original core. -/
theorem terminalSpineCore_expMatrix_injective
    (hcore : Function.Injective (expMatrix core)) :
    Function.Injective (expMatrix (terminalSpineCore (K := K) core)) := by
  intro c d h
  have hz : expMatrix (terminalSpineCore core) (c - d) = 0 := by
    simp_all
  have hcap k : (c - d) (Sum.inr k) = 0 := by
    rw [← terminalSpineCore_expMatrix_cap core (c - d) k, hz]
    rfl
  exact sub_eq_zero.mp (corePres_expMatrix_kernel_reflect core
    (fun k : K => FreeGroup.of (Sum.inr k)) hcore (c - d) hz hcap)

theorem terminalSpineWedge_fsIsCockcroft : FSIsCockcroft (terminalSpineWedge q) :=
  fsIsCockcroft_sigmaWedgeRel (fun s => cappedSpinePresentation (q s))
    fun s => cappedSpinePresentation_isCockcroft (q s)

theorem terminalSpine_fsIsCockcroft (hcore : Function.Injective (expMatrix core)) :
    FSIsCockcroft (terminalSpinePres core q u) :=
  CoreSignedCollapse.fsIsCockcroft (terminalSpineCore core) (terminalSpineExtra q u)
    (terminalSpineWedge q) (terminalSpineReverse q) (terminalSpine_collapse_word q u)
    (terminalSpineCore_expMatrix_injective core hcore) (terminalSpineWedge_fsIsCockcroft q)

/-- Actual addRels ordering, with no finiteness assumptions. -/
theorem terminalSpineQ_fsIsCockcroft (hcore : Function.Injective (expMatrix core)) :
    FSIsCockcroft (terminalSpineQ core q u) :=
  RelatorReindex.fsIsCockcroft_of (terminalSpineQ core q u) (terminalSpinePres core q u)
    terminalCapReindex (terminalSpineQ_reindex core q u)
    (terminalSpine_fsIsCockcroft core q u hcore)

theorem actualTerminalSpineFS_isCockcroft
    ρ
    (hretained : ∀ m, ρ (Sum.inl m) = FreeGroup.map Sum.inl (core m))
    (hcore : Function.Injective (expMatrix core)) :
    FSIsCockcroft (addRels (substPresF ρ (familyFiniteSpineWordBlock q u))
      (terminalSpineCaps q)) := by
  rw [← terminalSpineQ_eq_actual core q u ρ hretained]
  exact terminalSpineQ_fsIsCockcroft core q u hcore

variable (ρ : M ⊕ S → FreeGroup (A ⊕ K))
  (hrho : ∀ s, ρ (Sum.inr s) = commWord (u s) (finitePairs (q s)))

/-- The actual structural map with the equality instances of the terminal presentation. -/
def terminalStructuralMapFS :
    PresMorFS ρ (substPresF ρ (familyFiniteSpineWordBlock q u)) := by
  let dSrc : DecidableEq (A ⊕ K) := inferInstance
  let dTgt : DecidableEq ((A ⊕ K) ⊕ (Σ s, SpinePresentationGen (q s))) := inferInstance
  letI : DecidableEq (A ⊕ K) := Classical.decEq _
  letI : DecidableEq S := Classical.decEq _
  let dFamilyTgt : DecidableEq ((A ⊕ K) ⊕ (Σ s, SpinePresentationGen (q s))) :=
    @instDecidableEqSum _ _ (Classical.decEq _) inferInstance
  exact @PresMorFS.redecide _ _ _ _ (Classical.decEq _) dFamilyTgt _ _
    (finiteSpineFamilyStructuralMap ρ q u hrho) dSrc dTgt

theorem terminalStructuralMapFS_generates : FSGenerates (terminalStructuralMapFS q u ρ hrho) := by
  let dSrc : DecidableEq (A ⊕ K) := inferInstance
  let dTgt : DecidableEq ((A ⊕ K) ⊕ (Σ s, SpinePresentationGen (q s))) := inferInstance
  letI : DecidableEq (A ⊕ K) := Classical.decEq _
  letI : DecidableEq S := Classical.decEq _
  let dFamilyTgt : DecidableEq ((A ⊕ K) ⊕ (Σ s, SpinePresentationGen (q s))) :=
    @instDecidableEqSum _ _ (Classical.decEq _) inferInstance
  exact @FSGenerates.redecide _ _ _ _ (Classical.decEq _) dFamilyTgt _ _ _
    (finiteSpineFamilyStructuralMap_generates ρ q u hrho) dSrc dTgt

/-- The actual terminal inclusion, with supported chain modules. -/
def actualTerminalSpineMorFS :=
  addRelsMorFS (substPresF ρ (familyFiniteSpineWordBlock q u))
    (terminalSpineCaps q)

theorem actualTerminalSpineFS_composite_trivial
    (hcoreTriv : ∀ a : A,
      (QuotientGroup.mk (FreeGroup.of (Sum.inl a)) : PresGroup ρ) = 1) :
    ∀ g, ((actualTerminalSpineMorFS q u ρ).comp
      (terminalStructuralMapFS q u ρ hrho)).hom g = 1 := by
  apply hom_eq_one_of_gens
  rintro (a | k)
  · rw [hcoreTriv, map_one]
  · change (QuotientGroup.mk (FreeGroup.map Sum.inl (FreeGroup.of (Sum.inr k)))) = 1
    rw [FreeGroup.map.of]
    apply (QuotientGroup.eq_one_iff _).mpr
    exact Subgroup.subset_normalClosure ⟨Sum.inr k, rfl⟩

include hrho

theorem actualTerminalSpineFS_cells_zero (hP : FSIsCockcroft ρ)
    (hcoreTriv : ∀ a : A,
      (QuotientGroup.mk (FreeGroup.of (Sum.inl a)) : PresGroup ρ) = 1)
    v
    (hv : FSIsFoxCycle (substPresF ρ (familyFiniteSpineWordBlock q u)) v) :
    (actualTerminalSpineMorFS q u ρ).cells v = 0 := by
  apply fsCells_eq_zero_of_generates_comp (terminalStructuralMapFS q u ρ hrho)
    (actualTerminalSpineMorFS q u ρ)
    (terminalStructuralMapFS_generates q u ρ hrho) ?_ hv
  intro y hy
  exact fsCells_eq_zero_of_isCockcroft_of_hom_trivial
    ((actualTerminalSpineMorFS q u ρ).comp (terminalStructuralMapFS q u ρ hrho))
    hP (actualTerminalSpineFS_composite_trivial q u ρ hrho hcoreTriv) y hy

/-- The arbitrary-core terminal step of Lemma 3.10.  The only core H2
assumption is injectivity of expMatrix on actual finitely supported chains.
Both the terminal Cockcroft and zero-pi2 conclusions are proved. -/
theorem actualTerminalSpineFS_conclusions
    (hretained : ∀ m, ρ (Sum.inl m) = FreeGroup.map Sum.inl (core m))
    (hcore : Function.Injective (expMatrix core)) (hP : FSIsCockcroft ρ)
    (hcoreTriv : ∀ a : A,
      (QuotientGroup.mk (FreeGroup.of (Sum.inl a)) : PresGroup ρ) = 1) :
    FSIsCockcroft (addRels (substPresF ρ (familyFiniteSpineWordBlock q u))
        (terminalSpineCaps q)) ∧
    (∀ v, FSIsFoxCycle (substPresF ρ (familyFiniteSpineWordBlock q u)) v →
      (actualTerminalSpineMorFS q u ρ).cells v = 0) :=
  ⟨actualTerminalSpineFS_isCockcroft core q u ρ hretained hcore,
    fun v hv => actualTerminalSpineFS_cells_zero q u ρ hrho hP hcoreTriv v hv⟩

end FiniteChains.Davis.Genus

namespace FiniteChains.RelativeNormalForm

open Davis Davis.Genus BlockFamily

section
variable {A C Z S : Type} (core : C → FreeGroup A) (hcore : Function.Surjective (expMatrix core))
  (extra : S → FreeGroup (A ⊕ Z))

/-! The actual fixed-core T/Q terminal step. -/

/-- The original relative group maps to its actual normalized group by
the prescribed pair substitution. -/
def rawToNormalizedGroup : PresGroup (rawPresentation core extra) →*
    PresGroup (normalizedPresentation core hcore extra) :=
  QuotientGroup.lift _ ((QuotientGroup.mk' _).comp pairSubstitution) (by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨j, rfl⟩
    apply (QuotientGroup.eq_one_iff _).mpr
    rw [relSub_normalizedPresentation]
    cases j with
    | inl c =>
        erw [pairSubstitution_map_core]
        exact Subgroup.subset_normalClosure ⟨Sum.inl c, rfl⟩
    | inr s => exact Subgroup.subset_normalClosure ⟨Sum.inr s, rfl⟩)

theorem normalized_core_trivial
    (htriv : ∀ a : A,
      (QuotientGroup.mk (FreeGroup.of (Sum.inl a)) : PresGroup (rawPresentation core extra)) = 1)
    a :
    (QuotientGroup.mk (FreeGroup.of (Sum.inl a)) :
      PresGroup (normalizedPresentation core hcore extra)) = 1 := by
  have h := congrArg (rawToNormalizedGroup core hcore extra) (htriv a)
  assumption

def terminalPresentation :=
  addRels (blockPresentation core hcore extra)
    (terminalSpineCaps (normalizedGenus core hcore extra))

def relativeTerminalMap :=
  actualTerminalSpineMorFS (normalizedGenus core hcore extra)
    (normalizedLoops core hcore extra) (normalizedPresentation core hcore extra)

/-- A genuine fixed-core terminal step for an arbitrary relative source.
The source need only be Cockcroft with trivial core image. -/
theorem relativeTerminal_conclusions
    (hcoreInjective : Function.Injective (expMatrix core))
    (hP : FSIsCockcroft (rawPresentation core extra))
    (htriv : ∀ a : A,
      (QuotientGroup.mk (FreeGroup.of (Sum.inl a)) : PresGroup (rawPresentation core extra)) = 1) :
    FSIsCockcroft (terminalPresentation core hcore extra) ∧
      (∀ v, FSIsFoxCycle (blockPresentation core hcore extra) v →
        (relativeTerminalMap core hcore extra).cells v = 0) :=
  actualTerminalSpineFS_conclusions core (normalizedGenus core hcore extra)
    (normalizedLoops core hcore extra) (normalizedPresentation core hcore extra)
    (normalizedPresentation_surface core hcore extra) (fun _ => rfl)
    hcoreInjective (normalizedPresentation_cockcroft core hcore extra hP)
    (normalized_core_trivial core hcore extra htriv)

/-! The appended terminal stage in the ambient indexing used for the
next iteration. -/

def fullNextCell :
    (C ⊕ (Σ s, NamedSpineRel (normalizedGenus core hcore extra s))) ≃
      (C ⊕ {s // nextPredicate core hcore extra (fun _ => True) s}) where
  toFun
    | Sum.inl c => Sum.inl c
    | Sum.inr m => Sum.inr ⟨Sum.inl m, trivial⟩
  invFun
    | Sum.inl c => Sum.inl c
    | Sum.inr ⟨Sum.inl m, _⟩ => Sum.inr m
    | Sum.inr ⟨Sum.inr _, h⟩ => h.elim
  left_inv := by rintro (c | m) <;> rfl
  right_inv := by rintro (c | ⟨m | k, h⟩); rfl; rfl; exact h.elim

theorem fullNext_rel j :
    nextStage core hcore extra (fun _ => True) (fullNextCell core hcore extra j) =
      FreeGroup.map (flattenBlockGen core hcore extra) (blockPresentation core hcore extra j) := by
  cases j with
  | inr m => rfl
  | inl c =>
      change FreeGroup.map Sum.inl (core c) = FreeGroup.map (flattenBlockGen core hcore extra)
        (FreeGroup.map Sum.inl (FreeGroup.map Sum.inl (core c)))
      have h : ((FreeGroup.map (flattenBlockGen core hcore extra)).comp
          (FreeGroup.map Sum.inl)).comp (FreeGroup.map Sum.inl) = FreeGroup.map Sum.inl := by
        apply FreeGroup.ext_hom
        intro a
        rfl
      exact (DFunLike.congr_fun h (core c)).symm

def fullNextMap :=
  PresInclusionFS.mor _ _ (flattenBlockGen core hcore extra) (fullNextCell core hcore extra)
    (flattenBlockGen core hcore extra).injective (fullNextCell core hcore extra).injective
    (fullNext_rel core hcore extra)

theorem fullNextMap_generates : FSGenerates (fullNextMap core hcore extra) :=
  PresInclusionFS.relabel_generates _ _ (flattenBlockGen core hcore extra)
    (fullNextCell core hcore extra) (fullNext_rel core hcore extra)

def terminalNextCell :
    ((C ⊕ (Σ s, NamedSpineRel (normalizedGenus core hcore extra s))) ⊕ (Z × Bool)) ≃
      (C ⊕ NextExtraCell core hcore extra) := Equiv.sumAssoc ..

theorem terminalNext_rel
    j :
    rawPresentation core (nextExtra core hcore extra) (terminalNextCell core hcore extra j) =
      FreeGroup.map (flattenBlockGen core hcore extra) (terminalPresentation core hcore extra j) := by
  rcases j with (c | m) | k
  · exact fullNext_rel core hcore extra (Sum.inl c)
  · rfl
  · rfl

def terminalNextMap :=
  PresInclusionFS.mor _ _ (flattenBlockGen core hcore extra) (terminalNextCell core hcore extra)
    (flattenBlockGen core hcore extra).injective (terminalNextCell core hcore extra).injective
    (terminalNext_rel core hcore extra)

theorem terminalNextMap_generates : FSGenerates (terminalNextMap core hcore extra) :=
  PresInclusionFS.relabel_generates _ _ (flattenBlockGen core hcore extra)
    (terminalNextCell core hcore extra) (terminalNext_rel core hcore extra)

/-- A selected stage includes into the full presentation by forgetting
only the proof attached to its extra-cell labels. -/
def stageIntoFull {B T : Type} (r : T → FreeGroup (A ⊕ B)) p :
    PresMorFS (rawPresentation core (restrictedExtra r p)) (rawPresentation core r) :=
  PresInclusionFS.mor _ _ id (Sum.map id Subtype.val) Function.injective_id
    (Function.Injective.sumMap Function.injective_id Subtype.val_injective) (by
      aesop)

theorem nextTerminal_square
    x :
    (stageIntoFull core (nextExtra core hcore extra)
      (nextPredicate core hcore extra fun _ => True)).cells ((fullNextMap core hcore extra).cells x) =
    (terminalNextMap core hcore extra).cells ((relativeTerminalMap core hcore extra).cells x) := by
  have hgroup : (stageIntoFull core (nextExtra core hcore extra)
      (nextPredicate core hcore extra fun _ => True)).hom.comp (fullNextMap core hcore extra).hom =
    (terminalNextMap core hcore extra).hom.comp (relativeTerminalMap core hcore extra).hom := by
    apply MonoidHom.ext
    intro g
    induction g using QuotientGroup.induction_on with
    | H w =>
        change QuotientGroup.mk (FreeGroup.map id (FreeGroup.map
          (flattenBlockGen core hcore extra) w)) =
          QuotientGroup.mk (FreeGroup.map (flattenBlockGen core hcore extra) w)
        simp
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
      rw [PresMorFS.cells_add, PresMorFS.cells_add, PresMorFS.cells_add,
        PresMorFS.cells_add, hx, hy]
  | single j a =>
      change PresInclusionFS.cells _ _ _ _ _
        (PresInclusionFS.cells _ _ _ _ _ (Finsupp.single j a)) =
        PresInclusionFS.cells _ _ _ _ _ (addRelsCellsFS _ _ (Finsupp.single j a))
      rw [PresInclusionFS.cells_single, PresInclusionFS.cells_single,
        addRelsCellsFS_single, PresInclusionFS.cells_single]
      have hj : Sum.map id Subtype.val (fullNextCell core hcore extra j) =
          terminalNextCell core hcore extra (Sum.inl j) := by cases j <;> rfl
      rw [hj]
      congr 1
      change MonoidAlgebra.mapDomainRingHom ℤ
        (stageIntoFull core (nextExtra core hcore extra)
          (nextPredicate core hcore extra fun _ => True)).hom
        (MonoidAlgebra.mapDomainRingHom ℤ (fullNextMap core hcore extra).hom a) =
        MonoidAlgebra.mapDomainRingHom ℤ (terminalNextMap core hcore extra).hom
          (MonoidAlgebra.mapDomainRingHom ℤ (relativeTerminalMap core hcore extra).hom a)
      erw [BlockMor.mapDomainRingHom_comp', BlockMor.mapDomainRingHom_comp', hgroup]
      rfl

/-- The next ambient presentation is Cockcroft and the last replaced
stage maps to it by zero on every actual supported two-cycle. -/
theorem nextTerminal_conclusions
    (hinj : Function.Injective (expMatrix core))
    (hP : FSIsCockcroft (rawPresentation core extra))
    (htriv : ∀ a : A,
      (QuotientGroup.mk (FreeGroup.of (Sum.inl a)) : PresGroup (rawPresentation core extra)) = 1) :
    FSIsCockcroft (rawPresentation core (nextExtra core hcore extra)) ∧
      (∀ x, FSIsFoxCycle (nextStage core hcore extra fun _ => True) x →
        (stageIntoFull core (nextExtra core hcore extra)
          (nextPredicate core hcore extra fun _ => True)).cells x = 0) := by
  obtain ⟨hc, hz⟩ := relativeTerminal_conclusions core hcore extra hinj hP htriv
  refine ⟨fsIsCockcroft_of_generates (terminalNextMap core hcore extra)
    (terminalNextMap_generates core hcore extra) hc, ?_⟩
  intro x hx
  apply fsCells_eq_zero_of_generates (fullNextMap core hcore extra)
    (terminalNextMap core hcore extra) (relativeTerminalMap core hcore extra)
    (stageIntoFull core (nextExtra core hcore extra)
      (nextPredicate core hcore extra fun _ => True))
    (nextTerminal_square core hcore extra) hz (fullNextMap_generates core hcore extra) hx

theorem block_core_trivial
    (htriv : ∀ a : A,
      (QuotientGroup.mk (FreeGroup.of (Sum.inl a)) : PresGroup (rawPresentation core extra)) = 1)
    a :
    (QuotientGroup.mk (FreeGroup.of (Sum.inl (Sum.inl a))) :
      PresGroup (blockPresentation core hcore extra)) = 1 := by
  have hn := normalized_core_trivial core hcore extra htriv a
  have h := congrArg (blockStructuralMap core hcore extra).hom hn
  assumption

theorem nextStage_core_trivial p
    (htriv : ∀ a : A,
      (QuotientGroup.mk (FreeGroup.of (Sum.inl a)) :
        PresGroup (rawPresentation core (restrictedExtra extra p))) = 1) a :
    (QuotientGroup.mk (FreeGroup.of (Sum.inl a)) : PresGroup (nextStage core hcore extra p)) = 1 := by
  have h := congrArg (stageNextMap core hcore extra p).hom
    (block_core_trivial core hcore (restrictedExtra extra p) htriv a)
  assumption

theorem nextFull_core_trivial
    (htriv : ∀ a : A,
      (QuotientGroup.mk (FreeGroup.of (Sum.inl a)) : PresGroup (rawPresentation core extra)) = 1)
    a :
    (QuotientGroup.mk (FreeGroup.of (Sum.inl a)) :
      PresGroup (rawPresentation core (nextExtra core hcore extra))) = 1 := by
  have h := congrArg ((terminalNextMap core hcore extra).hom.comp
    (relativeTerminalMap core hcore extra).hom) (block_core_trivial core hcore extra htriv a)
  assumption

/-- Acyclicity of the core is used through its actual supported exponent
matrix. It does not assert that the core has trivial second homotopy group. -/
theorem core_fsIsCockcroft (hinj : Function.Injective (expMatrix core)) : FSIsCockcroft core := by
  intro x hx
  have h : x.mapRange (augPres core) (map_zero _) = 0 := by
    apply hinj
    rw [expMatrix_augmentation, hx, map_zero]
    exact Finsupp.mapRange_zero
  intro c
  exact DFunLike.congr_fun h c

def coreIntoRaw : PresMorFS core (rawPresentation core extra) :=
  PresInclusionFS.mor _ _ Sum.inl Sum.inl Sum.inl_injective Sum.inl_injective fun _ => rfl

theorem coreIntoRaw_zero (hinj : Function.Injective (expMatrix core))
    (htriv : ∀ a : A,
      (QuotientGroup.mk (FreeGroup.of (Sum.inl a)) : PresGroup (rawPresentation core extra)) = 1)
    x (hx : FSIsFoxCycle core x) :
    (coreIntoRaw core extra).cells x = 0 := by
  apply fsCells_eq_zero_of_isCockcroft_of_hom_trivial (coreIntoRaw core extra)
    (core_fsIsCockcroft core hinj) ?_ x hx
  apply hom_eq_one_of_gens
  intro a
  exact htriv a

end

variable {A C : Type} (core : C → FreeGroup A)

/-! Concrete fixed-core chains in one ambient alphabet. Their fields
describe actual relators and actual coefficient maps; the replacement
and terminal conclusions used below are already proved constructions. -/

def stageCellEquivFull {S : Type} (p : S → Prop) (hall : ∀ s, p s) :
    (C ⊕ {s // p s}) ≃ (C ⊕ S) where
  toFun := Sum.map id Subtype.val
  invFun := Sum.map id fun s => ⟨s, hall s⟩
  left_inv := by grind
  right_inv := by grind

theorem stageIntoFull_generates {Z S : Type} (extra : S → FreeGroup (A ⊕ Z))
    p (hall : ∀ s, p s) : FSGenerates (stageIntoFull core extra p) := PresInclusionFS.relabel_generates _ _ (Equiv.refl _)
    (stageCellEquivFull p hall) (by
      aesop)

def fullIntoStage {Z S : Type} (extra : S → FreeGroup (A ⊕ Z))
    p (hall : ∀ s, p s) :
    PresMorFS (rawPresentation core extra) (rawPresentation core (restrictedExtra extra p)) :=
  PresInclusionFS.mor _ _ id (stageCellEquivFull p hall).symm
    Function.injective_id (stageCellEquivFull p hall).symm.injective (by
      aesop)

theorem fullIntoStage_generates {Z S : Type} (extra : S → FreeGroup (A ⊕ Z))
    p hall : FSGenerates (fullIntoStage core extra p hall) := PresInclusionFS.relabel_generates _ _ (Equiv.refl _)
    (stageCellEquivFull p hall).symm (by
      aesop)

theorem rawInclusion_factor_full {Z S : Type} (extra : S → FreeGroup (A ⊕ Z))
    {p t : S → Prop} hpt hall
    x :
    (rawInclusion core extra hpt).cells x =
      (fullIntoStage core extra t hall).cells ((stageIntoFull core extra p).cells x) := by
  have hg : (rawInclusion core extra hpt).hom =
      (fullIntoStage core extra t hall).hom.comp (stageIntoFull core extra p).hom := by
    apply MonoidHom.ext
    intro z
    induction z using QuotientGroup.induction_on with
    | H w => change QuotientGroup.mk (FreeGroup.map id w) =
        QuotientGroup.mk (FreeGroup.map id (FreeGroup.map id w)); simp
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
      rw [PresMorFS.cells_add, PresMorFS.cells_add, PresMorFS.cells_add, hx, hy]
  | single j a =>
      change PresInclusionFS.cells _ _ _ _ _ (Finsupp.single j a) =
        PresInclusionFS.cells _ _ _ _ _ (PresInclusionFS.cells _ _ _ _ _ (Finsupp.single j a))
      rw [PresInclusionFS.cells_single, PresInclusionFS.cells_single, PresInclusionFS.cells_single]
      have hj : oldCellIncl hpt j = (stageCellEquivFull t hall).symm
          (Sum.map id Subtype.val j) := by cases j <;> rfl
      rw [hj]
      congr 1
      change MonoidAlgebra.mapDomainRingHom ℤ (rawInclusion core extra hpt).hom a =
        MonoidAlgebra.mapDomainRingHom ℤ (fullIntoStage core extra t hall).hom
          (MonoidAlgebra.mapDomainRingHom ℤ (stageIntoFull core extra p).hom a)
      rw [BlockMor.mapDomainRingHom_comp', ← hg]

/-- There are `n+1` positive stages after the unchanged core. The last
stage contains every ambient extra relator. All alphabets may be infinite. -/
structure AmbientChain (n : ℕ) where
  extraGen : Type
  extraCell : Type
  fresh : extraGen
  rel : extraCell → FreeGroup (A ⊕ extraGen)
  stage : ℕ → extraCell → Prop
  saturated : ∀ i, n ≤ i → ∀ s, stage i s
  mono : ∀ i s, stage i s → stage (i + 1) s
  strict : ∀ i, i < n → ∃ s, stage (i + 1) s ∧ ¬ stage i s
  cockcroft : ∀ i, FSIsCockcroft (rawPresentation core (restrictedExtra rel (stage i)))
  core_trivial : ∀ i a,
    (QuotientGroup.mk (FreeGroup.of (Sum.inl a)) :
      PresGroup (rawPresentation core (restrictedExtra rel (stage i)))) = 1
  zero : ∀ i, i < n → ∀ x,
    FSIsFoxCycle (rawPresentation core (restrictedExtra rel (stage i))) x →
      (rawInclusion core rel (mono i)).cells x = 0

namespace AmbientChain

variable {core} {n : ℕ} (c : AmbientChain core n)

theorem full_cockcroft : FSIsCockcroft (rawPresentation core c.rel) :=
  fsIsCockcroft_of_generates (stageIntoFull core c.rel (c.stage n))
    (stageIntoFull_generates core c.rel (c.stage n) (c.saturated n le_rfl)) (c.cockcroft n)

theorem full_core_trivial a :
    (QuotientGroup.mk (FreeGroup.of (Sum.inl a)) : PresGroup (rawPresentation core c.rel)) = 1 := by
  have h := congrArg (stageIntoFull core c.rel (c.stage n)).hom (c.core_trivial n a)
  assumption

/-- A literal initial pair, such as the actual FS `relY`, seeds the
induction. No replacement or terminal hypotheses are part of this input. -/
def initial {Z S : Type} (z : Z) (extra : S → FreeGroup (A ⊕ Z))
    (hc : FSIsCockcroft (rawPresentation core extra))
    (ht : ∀ a : A,
      (QuotientGroup.mk (FreeGroup.of (Sum.inl a)) : PresGroup (rawPresentation core extra)) = 1) :
    AmbientChain core 0 where
  extraGen := Z
  extraCell := S
  fresh := z
  rel := extra
  stage := fun _ _ => True
  saturated := by intros; trivial
  mono := by intros; trivial
  strict := by omega
  cockcroft := fun _ => fsIsCockcroft_of_generates (fullIntoStage core extra _ fun _ => trivial)
    (fullIntoStage_generates core extra _ fun _ => trivial) hc
  core_trivial := by
    intro i a
    have h := congrArg (fullIntoStage core extra (fun _ => True) fun _ => trivial).hom (ht a)
    assumption
  zero := by omega

variable (hcore : Function.Surjective (expMatrix core))

def stepStage i :=
  if i ≤ n then nextPredicate core hcore c.rel (c.stage i) else fun _ => True

theorem stepStage_eq_of_le i (hi : i ≤ n) :
    c.stepStage hcore i = nextPredicate core hcore c.rel (c.stage i) := if_pos hi

theorem stepStage_eq_of_not_le i (hi : ¬ i ≤ n) :
    c.stepStage hcore i = fun _ => True := if_neg hi

theorem stepStage_mono i : ∀ s,
    c.stepStage hcore i s → c.stepStage hcore (i + 1) s := by
  intro s hs
  by_cases hi : i + 1 ≤ n
  · simp only [stepStage, if_pos hi, if_pos (by omega : i ≤ n)] at *
    exact nextPredicate_mono core hcore c.rel (c.mono i) s hs
  · simp only [stepStage, if_neg hi]

theorem stepStage_strict i (hi : i < n + 1) :
    ∃ s, c.stepStage hcore (i + 1) s ∧ ¬ c.stepStage hcore i s := by
  by_cases hin : i < n
  · obtain ⟨s, hs, hsp⟩ := c.strict i hin
    simpa only [stepStage, if_pos (by omega : i ≤ n), if_pos (by omega : i + 1 ≤ n)] using
      nextStage_strict core hcore c.rel s hs hsp
  · have he : i = n := by omega
    subst i
    refine ⟨Sum.inr (c.fresh, false), ?_, ?_⟩
    · simp [stepStage]
    · simp [stepStage, nextPredicate]

theorem lastStage_eq : c.stage n = fun _ => True := by
  funext s
  exact propext ⟨fun _ => trivial, fun _ => c.saturated n le_rfl s⟩

theorem stepStage_zero (hinj : Function.Injective (expMatrix core))
    i (hi : i < n + 1) x
    (hx : FSIsFoxCycle (rawPresentation core (restrictedExtra
      (nextExtra core hcore c.rel) (c.stepStage hcore i))) x) :
    (rawInclusion core (nextExtra core hcore c.rel) (c.stepStage_mono hcore i)).cells x = 0 := by
  let P (p t : NextExtraCell core hcore c.rel → Prop) :=
    ∀ (hpt : ∀ s, p s → t s)
      y,
      FSIsFoxCycle (rawPresentation core (restrictedExtra (nextExtra core hcore c.rel) p)) y →
        (rawInclusion core (nextExtra core hcore c.rel) hpt).cells y = 0
  have hz : P (c.stepStage hcore i) (c.stepStage hcore (i + 1)) := by
    by_cases hin : i < n
    · rw [c.stepStage_eq_of_le hcore i (by omega),
        c.stepStage_eq_of_le hcore (i + 1) (by omega)]
      intro hpt y hy
      exact nextStage_preserves_zero core hcore c.rel (c.mono i) (c.zero i hin) hy
    · have he : i = n := by omega
      subst i
      rw [c.stepStage_eq_of_le hcore n le_rfl,
        c.stepStage_eq_of_not_le hcore (n + 1) (by omega), c.lastStage_eq]
      intro hpt y hy
      rw [rawInclusion_factor_full core (nextExtra core hcore c.rel) hpt fun _ => trivial]
      have ht := (nextTerminal_conclusions core hcore c.rel hinj c.full_cockcroft
        c.full_core_trivial).2 y hy
      rw [ht, PresMorFS.cells_zero]
  exact hz (c.stepStage_mono hcore i) x hx

/-- The simultaneous fixed-core step `(D,L₁,…,Lₘ)` to
`(D,T L₁,…,T Lₘ,Q Lₘ)`, in actual repeated-use ambient coordinates. -/
def step (hinj : Function.Injective (expMatrix core)) : AmbientChain core (n + 1) where
  extraGen := NextExtraGen core hcore c.rel
  extraCell := NextExtraCell core hcore c.rel
  fresh := Sum.inl (c.fresh, false)
  rel := nextExtra core hcore c.rel
  stage := c.stepStage hcore
  saturated := by
    grind [stepStage]
  mono := c.stepStage_mono hcore
  strict := c.stepStage_strict hcore
  cockcroft := by
    intro i
    let P p :=
      FSIsCockcroft (rawPresentation core (restrictedExtra (nextExtra core hcore c.rel) p))
    change P (c.stepStage hcore i)
    by_cases hi : i ≤ n
    · rw [c.stepStage_eq_of_le hcore i hi]
      exact nextStage_cockcroft core hcore c.rel (c.stage i) (c.cockcroft i)
    · rw [c.stepStage_eq_of_not_le hcore i hi]
      exact fsIsCockcroft_of_generates
        (fullIntoStage core (nextExtra core hcore c.rel) (fun _ => True) fun _ => trivial)
        (fullIntoStage_generates core (nextExtra core hcore c.rel) (fun _ => True) fun _ => trivial)
        (nextTerminal_conclusions core hcore c.rel hinj c.full_cockcroft c.full_core_trivial).1
  core_trivial := by
    intro i a
    let P p :=
      (QuotientGroup.mk (FreeGroup.of (Sum.inl a)) : PresGroup
        (rawPresentation core (restrictedExtra (nextExtra core hcore c.rel) p))) = 1
    change P (c.stepStage hcore i)
    by_cases hi : i ≤ n
    · rw [c.stepStage_eq_of_le hcore i hi]
      exact nextStage_core_trivial core hcore c.rel (c.stage i) (c.core_trivial i) a
    · rw [c.stepStage_eq_of_not_le hcore i hi]
      have h := congrArg (fullIntoStage core (nextExtra core hcore c.rel)
        (fun _ => True) fun _ => trivial).hom
        (nextFull_core_trivial core hcore c.rel c.full_core_trivial a)
      assumption
  zero := c.stepStage_zero hcore hinj

end AmbientChain

/-- Iterating the actual construction produces all finite chain lengths
over the same core. Only the initial concrete relative presentation is
an argument; all replacement and terminal obligations are discharged. -/
def ambientChains (hcore : Function.Bijective (expMatrix core))
    (initial : AmbientChain core 0) : (n : ℕ) → AmbientChain core n
  | 0 => initial
  | n + 1 => (ambientChains hcore initial n).step hcore.2 hcore.1

end FiniteChains.RelativeNormalForm

namespace FiniteChains.PresInclusionFS

/-! The concrete relative induction as `PresChainFS` and hence as actual
topological presentation chains. -/

variable {A B J K : Type} [DecidableEq A] [DecidableEq B] (ρ : J → FreeGroup A)
  (τ : K → FreeGroup B) (g : A → B) (f : J → K) (hg : Function.Injective g)
  (hf : Function.Injective f) (hrel : ∀ j, τ (f j) = FreeGroup.map g (ρ j)) in
theorem zero_universal_chains
    (hz : ∀ x, FSIsFoxCycle ρ x → (mor ρ τ g f hg hf hrel).cells x = 0)
    u (hu : Comb.bdry2 (Comb.univCover ρ) u = 0) :
    Finsupp.mapDomain (Prod.map (groupHom ρ τ g f hrel) f) u = 0 := by
  apply (Comb.fs_univCover_zero_pi2_iff ρ (groupHom ρ τ g f hrel) f hf).2 ?_ u hu
  intro v hv
  apply hz v
  change coverSecondBoundary (relSub ρ) ρ v = 0
  ext i : 1
  simpa only [fs_coverSecondBoundary_apply, Finsupp.zero_apply] using hv i

end FiniteChains.PresInclusionFS

namespace FiniteChains.RelativeNormalForm.AmbientChain

variable {A C : Type} {core : C → FreeGroup A} {n : ℕ} (c : AmbientChain core n)

def chainGen : ℕ → Type
  | 0 => A
  | _ + 1 => A ⊕ c.extraGen

instance chainGenDecidableEq : (i : ℕ) → DecidableEq (c.chainGen i)
  | 0 => Classical.decEq _
  | _ + 1 => @instDecidableEqSum A c.extraGen (Classical.decEq _) (Classical.decEq _)

def chainCell : ℕ → Type
  | 0 => C
  | i + 1 => C ⊕ {s // c.stage i s}

def chainRel : ∀ i, c.chainCell i → FreeGroup (c.chainGen i)
  | 0 => core
  | i + 1 => rawPresentation core (restrictedExtra c.rel (c.stage i))

def chainGenIncl : ∀ i, c.chainGen i → c.chainGen (i + 1)
  | 0 => Sum.inl
  | _ + 1 => id

def chainCellIncl : ∀ i, c.chainCell i → c.chainCell (i + 1)
  | 0 => Sum.inl
  | i + 1 => oldCellIncl (c.mono i)

theorem chainGenIncl_injective i : Function.Injective (c.chainGenIncl i) := by
  cases i
  · exact Sum.inl_injective
  · exact Function.injective_id

theorem chainCellIncl_injective i : Function.Injective (c.chainCellIncl i) := by
  cases i with
  | zero => exact Sum.inl_injective
  | succ i => exact oldCellIncl_injective (c.mono i)

theorem chainRel_incl i j :
    c.chainRel (i + 1) (c.chainCellIncl i j) = FreeGroup.map (c.chainGenIncl i) (c.chainRel i j) := by
  cases i with
  | zero => rfl
  | succ i =>
      cases j with
      | inl j => exact (FreeGroup.map.id (FreeGroup.map Sum.inl (core j))).symm
      | inr j => exact (FreeGroup.map.id (c.rel j.val)).symm

theorem chainMor_zero (hinj : Function.Injective (expMatrix core)) i (hi : i < n + 1)
    x
    (hx : FSIsFoxCycle (c.chainRel i) x) :
    (PresInclusionFS.mor (c.chainRel i) (c.chainRel (i + 1))
      (c.chainGenIncl i) (c.chainCellIncl i) (c.chainGenIncl_injective i)
      (c.chainCellIncl_injective i) (c.chainRel_incl i)).cells x = 0 := by
  cases i with
  | zero =>
      exact coreIntoRaw_zero core (restrictedExtra c.rel (c.stage 0)) hinj
        (c.core_trivial 0) x hx
  | succ i => exact c.zero i (by omega) x hx

/-- Every hypothesis in the presentation-chain zero field is supplied by
the actual finite-support construction. -/
def toPresChainFS (hinj : Function.Injective (expMatrix core)) : PresChainFS core (n + 1) where
  gen := c.chainGen
  cell := c.chainCell
  decGen := c.chainGenDecidableEq
  rel := c.chainRel
  genIncl := c.chainGenIncl
  genIncl_injective := c.chainGenIncl_injective
  cellIncl := c.chainCellIncl
  cellIncl_injective := c.chainCellIncl_injective
  rel_incl := c.chainRel_incl
  baseGen := id
  baseGen_injective := Function.injective_id
  baseCell := id
  baseCell_injective := Function.injective_id
  rel_base := fun j => (FreeGroup.map.id (core j)).symm
  zero_pi2 := fun i hi u hu => PresInclusionFS.zero_universal_chains (c.chainRel i) (c.chainRel (i + 1))
      (c.chainGenIncl i) (c.chainCellIncl i) (c.chainGenIncl_injective i)
      (c.chainCellIncl_injective i) (c.chainRel_incl i) (c.chainMor_zero hinj i hi) u hu

theorem chain_proper i (hi : i < n + 1) :
    (∃ a : c.chainGen (i + 1), a ∉ Set.range (c.chainGenIncl i)) ∨
      ∃ j : c.chainCell (i + 1), j ∉ Set.range (c.chainCellIncl i) := by
  cases i with
  | zero =>
      left
      exact ⟨Sum.inr c.fresh, by rintro ⟨a, h⟩; exact Sum.inl_ne_inr h⟩
  | succ i =>
      obtain ⟨s, hs, hsp⟩ := c.strict i (by omega)
      right
      refine ⟨Sum.inr ⟨s, hs⟩, ?_⟩
      rintro ⟨j, hj⟩
      cases j with
      | inl j => exact Sum.inl_ne_inr hj
      | inr j =>
          have he : j.val = s := congrArg Subtype.val (Sum.inr.inj hj)
          exact hsp (he ▸ j.property)

end FiniteChains.RelativeNormalForm.AmbientChain

namespace FiniteChains

/-! The acyclic-core sufficiency construction with its explicit initial
pair, actual genus replacement, actual terminal extension, and actual
topological presentation realization all supplied. -/

theorem FSIsCockcroft.redecide {A J : Type} [dA : DecidableEq A]
    {ρ : J → FreeGroup A} (h : FSIsCockcroft ρ) dA' :
    @FSIsCockcroft A J dA' ρ := by
  have hd : dA' = dA := Subsingleton.elim ..
  subst dA'
  exact h

end FiniteChains

namespace FiniteChains.RelativeNormalForm

variable {A C : Type} (core : C → FreeGroup A) (hcore : Function.Bijective (expMatrix core))

def actualInitial : AmbientChain core 0 := by
  refine AmbientChain.initial (InitialFS.fresh A) (InitialFS.extra core)
    ?_ (InitialFS.core_trivial core hcore.2)
  exact @FSIsCockcroft.redecide _ _ _ _ (InitialFS.isCockcroft core hcore) _

def actualAmbientChain n :=
  ambientChains core hcore (actualInitial core hcore) n

theorem actualAmbientChain_finite [Finite A] n :
    Finite (actualAmbientChain core hcore n).extraGen ∧
      Finite (actualAmbientChain core hcore n).extraCell := by
  induction n with
  | zero =>
      change Finite (InitialFS.ExtraGen A) ∧ Finite (InitialFS.ExtraCell A)
      constructor
      · infer_instance
      · unfold InitialFS.ExtraCell
        infer_instance
  | succ n ih =>
      letI := ih.1
      letI := ih.2
      change Finite (NextExtraGen core hcore.2 (actualAmbientChain core hcore n).rel) ∧
        Finite (NextExtraCell core hcore.2 (actualAmbientChain core hcore n).rel)
      constructor <;> infer_instance

end FiniteChains.RelativeNormalForm
