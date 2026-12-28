module

public import RequestProject.PresPosetReading
public import RequestProject.PresPosetDimension

@[expose] public noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
namespace FiniteChains.SurfaceWordExpansion
section
/-!
Naming arbitrary words in a surface relation. The named presentation retains the old
relators, adds one defining relation for each marked word, and replaces the surface word
by the same product of commutators in the new generators. Its group is isomorphic to the
original presentation group. No finiteness of the index sets is needed.
-/

variable {α Jr I : Type u}
  (ρ : Jr ⊕ PUnit.{u + 1} → FreeGroup α) (w : I → FreeGroup α) (ps : List (I × I))

/-- The formal surface word in the newly named generators. -/
def formalSurface : FreeGroup (α ⊕ I) :=
  Davis.commWord (fun i => FreeGroup.of (Sum.inr i)) ps

/-- Retained relators, word definitions, and the formal surface relator. -/
def expandedRel : (Jr ⊕ I) ⊕ PUnit.{u + 1} → FreeGroup (α ⊕ I)
  | Sum.inl (Sum.inl j) => FreeGroup.map Sum.inl (ρ (Sum.inl j))
  | Sum.inl (Sum.inr i) => FreeGroup.of (Sum.inr i) * (FreeGroup.map Sum.inl (w i))⁻¹
  | Sum.inr _ => formalSurface  ps

/-- Eliminate each new name by substituting the word it names. -/
def foldNames : FreeGroup (α ⊕ I) →* FreeGroup α :=
  FreeGroup.lift (Sum.elim FreeGroup.of w)

theorem foldNames_map_inl v :
    foldNames w (FreeGroup.map (Sum.inl ) v) = v := DFunLike.congr_fun (by
    aesop : (foldNames w).comp _ = MonoidHom.id _) v

theorem foldNames_formalSurface :
    foldNames w (formalSurface  ps) = Davis.commWord w ps := by
  rw [formalSurface, Davis.map_commWord]
  simp [foldNames]

/-- The defining relators identify each new name with the prescribed old word. -/
theorem name_eq_word i :
    (QuotientGroup.mk (FreeGroup.of (Sum.inr i)) : PresGroup (expandedRel ρ w ps)) =
      QuotientGroup.mk (FreeGroup.map Sum.inl (w i)) := mul_inv_eq_one.mp ((QuotientGroup.eq_one_iff _).2
      (Subgroup.subset_normalClosure ⟨Sum.inl (Sum.inr i), rfl⟩))

variable (hrho : ρ (Sum.inr PUnit.unit) = Davis.commWord w ps)

include hrho

/-- The old generators map into the named presentation group. -/
def inclusion : PresGroup ρ →* PresGroup (expandedRel ρ w ps) :=
  QuotientGroup.lift _
    ((QuotientGroup.mk' (relSub (expandedRel ρ w ps))).comp (FreeGroup.map Sum.inl))
    (by
      refine Subgroup.normalClosure_le_normal ?_
      rintro _ ⟨j, rfl⟩
      rcases j with j | s
      · exact (QuotientGroup.eq_one_iff _).2
          (Subgroup.subset_normalClosure ⟨Sum.inl (Sum.inl j), rfl⟩)
      · cases s
        rw [hrho]
        let q := QuotientGroup.mk' (relSub (expandedRel ρ w ps))
        change q _ = 1
        rw [Davis.map_commWord, Davis.map_commWord, (by
          rw [formalSurface, Davis.map_commWord]
          exact Davis.commWord_congr (fun i => (name_eq_word ρ w ps i).symm) ps : Davis.commWord (fun i => q (FreeGroup.map Sum.inl (w i))) ps =
            q (formalSurface  ps))]
        exact (QuotientGroup.eq_one_iff _).2
          (Subgroup.subset_normalClosure ⟨Sum.inr PUnit.unit, rfl⟩))

theorem folded_relator_eq_one j :
    (QuotientGroup.mk (foldNames w (expandedRel ρ w ps j)) : PresGroup ρ) = 1 := by
  rcases j with j | s
  · rcases j with j | i
    · change QuotientGroup.mk (foldNames w (FreeGroup.map Sum.inl _)) = 1
      rw [foldNames_map_inl]
      exact (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure ⟨Sum.inl j, rfl⟩)
    · change (QuotientGroup.mk' _)
        (foldNames w (_ * _)) = 1
      rw [map_mul, map_inv, foldNames_map_inl]
      simp [foldNames]
  · cases s
    rw [show expandedRel ρ w ps _ = formalSurface  ps from rfl,
      foldNames_formalSurface, ← hrho]
    exact (QuotientGroup.eq_one_iff _).2
      (Subgroup.subset_normalClosure ⟨Sum.inr PUnit.unit, rfl⟩)

/-- Word substitution induces the inverse map on presented groups. -/
def elimination : PresGroup (expandedRel ρ w ps) →* PresGroup ρ :=
  QuotientGroup.lift _ ((QuotientGroup.mk' _).comp (foldNames w)) (by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨j, rfl⟩
    apply folded_relator_eq_one <;> assumption)

theorem elimination_inclusion g :
    elimination ρ w ps hrho (inclusion ρ w ps hrho g) = g := by
  induction g using QuotientGroup.induction_on with
  | H v =>
    change QuotientGroup.mk _ = _
    rw [foldNames_map_inl]

theorem inclusion_elimination g :
    inclusion ρ w ps hrho (elimination ρ w ps hrho g) = g := by
  obtain ⟨v⟩ := g
  exact DFunLike.congr_fun (by
    apply FreeGroup.ext_hom
    rintro (a | i)
    · rfl
    · simpa [foldNames] using (name_eq_word ρ w ps i).symm : ((QuotientGroup.mk' _).comp
      _).comp _ =
        QuotientGroup.mk' _) v

/-- Naming all the marked words preserves the original presentation group. -/
def groupEquiv : PresGroup ρ ≃* PresGroup (expandedRel ρ w ps) where
  toFun := inclusion ρ w ps hrho
  invFun := elimination ρ w ps hrho
  left_inv := elimination_inclusion ρ w ps hrho
  right_inv := inclusion_elimination ρ w ps hrho
  map_mul' := map_mul _

end
end FiniteChains.SurfaceWordExpansion
namespace FiniteChains.NamedPresentation
/-! Adjoining names for concrete words preserves a presented group. -/
variable {α J I : Type} (ρ : J → FreeGroup α) (w : I → FreeGroup α)

def rel : J ⊕ I → FreeGroup (α ⊕ I)
  | .inl j => FreeGroup.map Sum.inl (ρ j)
  | .inr i => FreeGroup.of (Sum.inr i) * (FreeGroup.map Sum.inl (w i))⁻¹

theorem name_eq_word i :
    (QuotientGroup.mk (FreeGroup.of (Sum.inr i)) : PresGroup (rel ρ w)) =
      QuotientGroup.mk (FreeGroup.map Sum.inl (w i)) := mul_inv_eq_one.mp ((QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨Sum.inr i, rfl⟩))

def inclusion : PresGroup ρ →* PresGroup (rel ρ w) :=
  QuotientGroup.lift _ ((QuotientGroup.mk' _).comp (FreeGroup.map Sum.inl)) (by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨j, rfl⟩
    exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨Sum.inl j, rfl⟩))

theorem folded_relator_eq_one j :
    (QuotientGroup.mk (SurfaceWordExpansion.foldNames w (rel ρ w j)) : PresGroup ρ) = 1 := by
  cases j with
  | inl j =>
    change QuotientGroup.mk (SurfaceWordExpansion.foldNames w (FreeGroup.map Sum.inl _)) = 1
    rw [SurfaceWordExpansion.foldNames_map_inl]
    exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨j, rfl⟩)
  | inr i =>
    change (QuotientGroup.mk' _)
      (SurfaceWordExpansion.foldNames w
        (_ * _)) = 1
    rw [map_mul, map_inv, SurfaceWordExpansion.foldNames_map_inl]
    simp [SurfaceWordExpansion.foldNames]

def elimination : PresGroup (rel ρ w) →* PresGroup ρ :=
  QuotientGroup.lift _ ((QuotientGroup.mk' _).comp (SurfaceWordExpansion.foldNames w)) (by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨j, rfl⟩
    exact folded_relator_eq_one ρ w j)

theorem elimination_inclusion g :
    elimination ρ w (inclusion ρ w g) = g := by
  induction g using QuotientGroup.induction_on with
  | H v =>
    change QuotientGroup.mk _ = _
    rw [SurfaceWordExpansion.foldNames_map_inl]

theorem inclusion_elimination g :
    inclusion ρ w (elimination ρ w g) = g := by
  obtain ⟨v⟩ := g
  exact DFunLike.congr_fun (by
    apply FreeGroup.ext_hom
    rintro (a | i)
    · rfl
    · simpa [SurfaceWordExpansion.foldNames] using (name_eq_word ρ w i).symm : ((QuotientGroup.mk' _).comp
      _).comp _ =
        QuotientGroup.mk' _) v

def groupEquiv : PresGroup ρ ≃* PresGroup (rel ρ w) where
  toFun := inclusion ρ w
  invFun := elimination ρ w
  left_inv := elimination_inclusion ρ w
  right_inv := inclusion_elimination ρ w
  map_mul' := map_mul _

end FiniteChains.NamedPresentation
namespace FiniteChains.NamedPresentation
/-! The actual Fox matrix after adjoining names for the marked words. -/
variable {α J I : Type} [DecidableEq α] [DecidableEq I]
  (ρ : J → FreeGroup α) (w : I → FreeGroup α)

def wordCoefficientMap :
    FreeGroupRing α →+* MonoidAlgebra ℤ (PresGroup (rel ρ w)) :=
  (quotRingHom ℤ _).comp (freeRingMap Sum.inl)

theorem matrix_internal_relator a j :
    foxMatrixPres _ (Sum.inl a) (Sum.inl j) =
      wordCoefficientMap ρ w (fox a (ρ j)) := by
  change quotRingHom ℤ _ (fox _ (FreeGroup.map Sum.inl _)) = _
  rw [fox_map Sum.inl Sum.inl_injective]
  rfl

theorem matrix_marked_relator i j :
    foxMatrixPres (rel ρ w) (Sum.inr i) (Sum.inl j) = 0 := by
  change quotRingHom ℤ _ (fox _ (FreeGroup.map Sum.inl _)) = 0
  rw [fox_map_of_not_mem_range Sum.inl fun _ => Sum.inr_ne_inl, map_zero]

theorem matrix_internal_name a i :
    foxMatrixPres _ (Sum.inl a) (Sum.inr i) =
      -wordCoefficientMap ρ w (fox a (w i)) := by
  rw [foxMatrixPres, (by
    change fox _ (_ * _) = _
    rw [fox_mul, fox_of, if_neg Sum.inl_ne_inr, zero_add, fox_inv,
      fox_map Sum.inl Sum.inl_injective, mul_neg, ← mul_assoc, ← grp_mul]
    rfl : fox _ _ =
      -(grp (rel ρ w (Sum.inr i)) * _)), map_neg, map_mul, (by
    change quotRingHom ℤ _ (MonoidAlgebra.single _ 1) = _
    rw [quotRingHom_single, ((QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨Sum.inr i, rfl⟩) : (QuotientGroup.mk _ : PresGroup _) = 1)]
    rfl : quotRingHom ℤ (relSub (rel ρ w)) (grp (rel ρ w (Sum.inr i))) = 1), one_mul]
  rfl

theorem matrix_marked_name i k :
    foxMatrixPres (rel ρ w) (Sum.inr i) (Sum.inr k) = if i = k then 1 else 0 := by
  by_cases h : i = k
  · simp [foxMatrixPres, rel, fox_mul, fox_inv, fox_map_of_not_mem_range Sum.inl _ _]
  · simp [foxMatrixPres, rel, fox_mul, fox_inv, fox_map_of_not_mem_range Sum.inl _ _]

end FiniteChains.NamedPresentation
namespace FiniteChains.NamedPresentation
/-! Exact relative Fox coordinates over an arbitrary receiving group ring. -/
variable {α J I G : Type} [DecidableEq α] [DecidableEq I] [Fintype J] [Fintype I]
  [Group G] (ρ : J → FreeGroup α) (w : I → FreeGroup α)
  (φ : PresGroup (rel ρ w) →* G)

def receivedWordCoefficientMap : FreeGroupRing α →+* MonoidAlgebra ℤ G :=
  (MonoidAlgebra.mapDomainRingHom ℤ φ).comp (wordCoefficientMap ρ w)

def receivedFoxBoundary (β : J ⊕ I → MonoidAlgebra ℤ G)
    (g : α ⊕ I) : MonoidAlgebra ℤ G :=
  ∑ m, β m * MonoidAlgebra.mapDomainRingHom ℤ φ (foxMatrixPres _ g m)

/-- Vanishing at the internal generators is an equality between the old
two-boundary and the chain of the marked word paths, not an absolute cycle. -/
theorem receivedFoxBoundary_internal β a :
    receivedFoxBoundary ρ w φ β (Sum.inl a) =
      ∑ j, β (Sum.inl j) * receivedWordCoefficientMap ρ w φ (fox a (ρ j)) -
      ∑ i, β (Sum.inr i) * receivedWordCoefficientMap ρ w φ (fox a (w i)) := by
  classical
  rw [receivedFoxBoundary, Fintype.sum_sum_type]
  simp  [matrix_internal_relator, matrix_internal_name, map_neg, sub_eq_add_neg]
  rfl

theorem receivedFoxBoundary_internal_zero_iff β :
    (∀ a, receivedFoxBoundary ρ w φ β (Sum.inl a) = 0) ↔
      ∀ a, ∑ j, β (Sum.inl j) * receivedWordCoefficientMap ρ w φ (fox a (ρ j)) =
        ∑ i, β (Sum.inr i) * receivedWordCoefficientMap ρ w φ (fox a (w i)) := by
  simp  [receivedFoxBoundary_internal, sub_eq_zero]

end FiniteChains.NamedPresentation
section
/-! Independent block receivers can be combined by a wide amalgamated product. -/

namespace FiniteChains.BlockFamily

variable {α Jr Sx : Type u} {Zt Mt : Sx → Type u}
  {ρ : Jr ⊕ Sx → FreeGroup α}
  {bsub : ∀ s : Sx, Mt s → FreeGroup (α ⊕ Zt s)}

/-- Simultaneous substitution is injective when each block has its own marked receiver.
No common geometric attaching map, or finiteness of the family, is required. -/
theorem injective_substHomF_of_separate_receivers
    hfill {G : Sx → Type v} [∀ s, Group (G s)]
    (j : ∀ s, PresGroup ρ →* G s) (hj : ∀ s, Function.Injective (j s))
    (b : ∀ s, FreeGroup (α ⊕ Zt s) →* G s)
    (hmark : ∀ s a, b s (FreeGroup.of (Sum.inl a)) =
      j s (QuotientGroup.mk (FreeGroup.of a)))
    (hrel : ∀ s m, b s (bsub s m) = 1) :
    Function.Injective (substHomF ρ bsub hfill) := by
  let B : BlockMaps ρ bsub (Monoid.PushoutI.base j) :=
    { b := fun s => (Monoid.PushoutI.of s).comp _
      mark := fun s a => by
        rw [MonoidHom.comp_apply, hmark s a, Monoid.PushoutI.of_apply_eq_base]
      rel := fun s m => by simp_all }
  exact B.injective_substHomF hfill (Monoid.PushoutI.base_injective hj)

end FiniteChains.BlockFamily

namespace FiniteChains.BlockFamily

variable {α Jr Sx : Type} {Zt Mt : Sx → Type}
  (ρ : Jr ⊕ Sx → FreeGroup α)
  (bsub : ∀ s : Sx, Mt s → FreeGroup (α ⊕ Zt s))

/-- Fillings using only the relators of their own block give simultaneous fillings. -/
theorem filledF_of_block_consequences
    (h : ∀ s, FreeGroup.map (Sum.inl ) (ρ (Sum.inr s)) ∈
      Subgroup.normalClosure (Set.range (bsub s))) : FilledF ρ bsub := by
  intro s
  have hm : (FreeGroup.map (genEmb  s)).comp
      (FreeGroup.map Sum.inl) =
      FreeGroup.map (Sum.inl (α := α) (β := Σ s, Zt s)) := by
    aesop
  rw [← DFunLike.congr_fun hm _]
  apply Davis.map_mem_normalClosure (FreeGroup.map _) ?_ (h s)
  rintro w ⟨m, rfl⟩
  exact Subgroup.subset_normalClosure ⟨Sum.inr ⟨s, m⟩, rfl⟩

/-- Reindex the source so that just the selected entry is replaced. -/
def oneRel s : (Jr ⊕ {t : Sx // t ≠ s}) ⊕ PUnit.{1} → FreeGroup α :=
  Sum.elim (Sum.elim (fun r => ρ (Sum.inl r)) fun t => ρ (Sum.inr t.val))
    fun _ => ρ (Sum.inr s)

theorem range_oneRel s : Set.range (oneRel ρ s) = Set.range ρ := by
  classical
  ext w
  constructor
  · rintro ⟨((r | t) | p), rfl⟩
    all_goals simp [oneRel]
  · rintro ⟨(r | t), rfl⟩
    · aesop
    · by_cases h : t = s
      · aesop
      aesop

/-- The reindexing preserves the group and every old word. -/
def oneEquiv s : PresGroup ρ ≃* PresGroup (oneRel ρ s) :=
  QuotientGroup.congr _ _ (MulEquiv.refl _) (by
    rw [MulEquiv.coe_monoidHom_refl, Subgroup.map_id]
    grind [relSub, range_oneRel])

@[simp] theorem oneEquiv_mk s w :
    oneEquiv ρ s (QuotientGroup.mk w) = QuotientGroup.mk w := rfl

/-- Injectivity of every individual substitution implies injectivity of their simultaneous
substitution, even for an infinite or empty family of entries. -/
theorem injective_substHomF_of_individual
    hfill
    (hone : ∀ s, FilledF _ fun _ : PUnit.{1} => bsub s)
    (hinj : ∀ s, Function.Injective
      (substHomF (oneRel ρ s) _ (hone s))) :
    Function.Injective (substHomF ρ bsub hfill) := by
  let G s := PresGroup (substPresF (oneRel ρ s) fun _  => bsub s)
  let j : ∀ s, PresGroup ρ →* G s := fun s =>
    (substHomF _ _ (hone s)).comp
      (oneEquiv ρ s).toMonoidHom
  let b : ∀ s, _ →* G s := fun s =>
    (QuotientGroup.mk' _).comp
      (FreeGroup.map (genEmb  PUnit.unit))
  apply injective_substHomF_of_separate_receivers hfill j
    (fun s => (hinj s).comp (oneEquiv ρ s).injective) b
  · aesop
  · intro s m
    apply (QuotientGroup.eq_one_iff _).2
    exact Subgroup.subset_normalClosure ⟨Sum.inr ⟨PUnit.unit, m⟩, rfl⟩

end FiniteChains.BlockFamily

end
namespace FiniteChains.BlockFamily
/-!
# Individual factors of a simultaneous substitution

The simultaneous substituted group is the actual wide amalgamated product of the
individual substituted groups over the original group.  Both comparison maps are
constructed here from the presentation and pushout universal properties.  In
particular, injectivity of every individual base map implies injectivity of every
individual factor in the simultaneous group, and hence of its group-ring map.

There is no finiteness or nonemptiness assumption on the family.  These are group
and group-ring comparison results; they do not assert the polygon coefficient
calculation or property (B2).

-/

variable {α Jr Sx : Type} {Zt Mt : Sx → Type}
  (ρ : Jr ⊕ Sx → FreeGroup α)
  (bsub : ∀ s : Sx, Mt s → FreeGroup (α ⊕ Zt s))

/-- Replace only the selected original relator, retaining all other entries. -/
abbrev IndividualGroup s :=
  PresGroup (substPresF (oneRel ρ s) fun _ : PUnit.{1} => bsub s)

/-- The actual inclusion of the generators of one individual substitution. -/
def individualGenEmb s :
    α ⊕ (Σ _ : PUnit.{1}, Zt s) → α ⊕ Σ t : Sx, Zt t :=
  Sum.elim Sum.inl fun p => Sum.inr ⟨s, p.2⟩

theorem individualGenEmb_old s (w : FreeGroup α) :
    FreeGroup.map (individualGenEmb  s)
        (FreeGroup.map (Sum.inl ) w) =
      FreeGroup.map (Sum.inl (β := Σ t : Sx, Zt t)) w := by
  have h : (FreeGroup.map (individualGenEmb (α := α)  s)).comp
      (FreeGroup.map Sum.inl) =
      FreeGroup.map (Sum.inl (β := Σ t : Sx, Zt t)) := by
    aesop
  exact DFunLike.congr_fun h w

theorem individualGenEmb_block s (w : FreeGroup (α ⊕ Zt s)) :
    FreeGroup.map (individualGenEmb  s)
        (FreeGroup.map (genEmb  PUnit.unit) w) =
      FreeGroup.map (genEmb  s) w := by
  have h : (FreeGroup.map (individualGenEmb (α := α)  s)).comp
      (FreeGroup.map (genEmb  PUnit.unit)) =
      FreeGroup.map (genEmb (Zt := Zt) s) := by
    aesop
  exact DFunLike.congr_fun h w

/-- The canonical map of an individual substituted factor to the simultaneous group.
Its definition uses the genuine simultaneous fillings to kill the other old entries. -/
def factorToFamily (hfill : FilledF ρ bsub) s :
    IndividualGroup ρ bsub s →* PresGroup (substPresF ρ bsub) :=
  QuotientGroup.lift _
    ((QuotientGroup.mk' _).comp
      (FreeGroup.map (individualGenEmb  s))) (by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨k, rfl⟩
    change (QuotientGroup.mk _ :
      PresGroup (substPresF ρ bsub)) = 1
    rcases k with (r | ⟨p, m⟩)
    · rw [substPresF_inl, individualGenEmb_old]
      rcases r with (r | t)
      · exact (QuotientGroup.eq_one_iff _).2
          (Subgroup.subset_normalClosure ⟨Sum.inl r, rfl⟩)
      aesop
    · cases p
      rw [substPresF_inr, individualGenEmb_block]
      exact (QuotientGroup.eq_one_iff _).2
        (Subgroup.subset_normalClosure ⟨Sum.inr ⟨s, m⟩, rfl⟩))

@[simp] theorem factorToFamily_mk hfill s
    w :
    factorToFamily ρ bsub hfill s (QuotientGroup.mk w) =
      QuotientGroup.mk (FreeGroup.map (individualGenEmb  s) w) := rfl

/-- The original group maps to an individual factor by the single substitution,
with the original relator indexing restored. -/
def individualBase
    (hone : ∀ s, FilledF (oneRel ρ s) fun _ : PUnit.{1} => bsub s)
    s : PresGroup ρ →* IndividualGroup ρ bsub s :=
  (substHomF _ _ (hone s)).comp
    (oneEquiv ρ s).toMonoidHom

@[simp] theorem individualBase_mk
    hone
    s w :
    individualBase ρ bsub hone s (QuotientGroup.mk w) =
      QuotientGroup.mk (FreeGroup.map (Sum.inl ) w) := rfl

/-- The block free group maps to its own individual substituted factor. -/
def individualBlockFree s : FreeGroup (α ⊕ Zt s) →* IndividualGroup ρ bsub s :=
  (QuotientGroup.mk' _).comp
    (FreeGroup.map (genEmb (Zt := fun _ : PUnit.{1} => Zt s) PUnit.unit))

theorem individualBlockFree_mark
    hone
    s a :
    individualBlockFree ρ bsub s (FreeGroup.of (Sum.inl a)) =
      individualBase ρ bsub hone s (QuotientGroup.mk (FreeGroup.of a)) := rfl

theorem individualBlockFree_rel s m :
    individualBlockFree ρ bsub s (bsub s m) = 1 := by
  apply (QuotientGroup.eq_one_iff _).2
  exact Subgroup.subset_normalClosure ⟨Sum.inr ⟨PUnit.unit, m⟩, rfl⟩

/-- A concrete marked receiver in the wide amalgamated product of the individual factors. -/
def familyAmalgamMaps
    hone :
    BlockMaps ρ bsub (Monoid.PushoutI.base (individualBase ρ bsub hone)) where
  b s := (Monoid.PushoutI.of s).comp (individualBlockFree ρ bsub s)
  mark s a := by
    rw [MonoidHom.comp_apply, individualBlockFree_mark ρ bsub hone,
      Monoid.PushoutI.of_apply_eq_base]
  rel s m := by rw [MonoidHom.comp_apply, individualBlockFree_rel, map_one]

/-- The comparison from the simultaneous presentation to the actual wide pushout. -/
def familyToAmalgam
    hone :
    PresGroup (substPresF ρ bsub) →* Monoid.PushoutI (individualBase ρ bsub hone) :=
  (familyAmalgamMaps ρ bsub hone).psi

@[simp] theorem familyToAmalgam_old
    hone a :
    familyToAmalgam ρ bsub hone (QuotientGroup.mk (FreeGroup.of (Sum.inl a))) =
      Monoid.PushoutI.base (individualBase ρ bsub hone)
        (QuotientGroup.mk (FreeGroup.of a)) := by
  rfl

@[simp] theorem familyToAmalgam_internal
    hone
    s z :
    familyToAmalgam ρ bsub hone
        (QuotientGroup.mk (FreeGroup.of (Sum.inr ⟨s, z⟩))) =
      Monoid.PushoutI.of s (individualBlockFree ρ bsub s (FreeGroup.of (Sum.inr z))) := by
  rfl

/-- The factor comparison triangle identifies the composite with the genuine pushout injection. -/
theorem familyToAmalgam_comp_factor hfill
    hone s :
    (familyToAmalgam ρ bsub hone).comp (factorToFamily ρ bsub hfill s) =
      Monoid.PushoutI.of s := by
  apply MonoidHom.ext
  rintro  ⟨w⟩
  exact DFunLike.congr_fun (by
    apply FreeGroup.ext_hom
    rintro (a | ⟨p, z⟩)
    · change familyToAmalgam ρ bsub hone
        (QuotientGroup.mk (FreeGroup.of (Sum.inl a))) =
          Monoid.PushoutI.of s
            (individualBase ρ bsub hone s (QuotientGroup.mk (FreeGroup.of a)))
      rw [familyToAmalgam_old, Monoid.PushoutI.of_apply_eq_base]
    rfl : ((familyToAmalgam ρ bsub hone).comp (factorToFamily ρ bsub hfill s)).comp
      (QuotientGroup.mk' _) =
      (Monoid.PushoutI.of  s).comp
        (QuotientGroup.mk' _)) w

/-- Each individual factor embeds when every individual substitution embeds the original group.
The only injectivity input concerns the already constructed individual base maps. -/
theorem factorToFamily_injective hfill
    (hone : ∀ s, FilledF _ fun _ : PUnit.{1} => bsub s)
    (hinj : ∀ s, Function.Injective
      (substHomF (oneRel ρ s) _ (hone s)))
    s : Function.Injective (factorToFamily ρ bsub hfill s) := by
  have hj : ∀ s, Function.Injective (individualBase ρ bsub hone s) :=
    fun t => (hinj t).comp (oneEquiv ρ t).injective
  intro x y hxy
  apply Monoid.PushoutI.of_injective hj s
  calc
    Monoid.PushoutI.of s x =
        _ :=
      (DFunLike.congr_fun (familyToAmalgam_comp_factor ρ bsub hfill hone s) x).symm
    _ = _ :=
      congrArg (familyToAmalgam ρ bsub hone) hxy
    _ = Monoid.PushoutI.of s y :=
      DFunLike.congr_fun (familyToAmalgam_comp_factor ρ bsub hfill hone s) y

end FiniteChains.BlockFamily
section
end
