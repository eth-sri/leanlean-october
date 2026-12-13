module

public import RequestProject.Quotients
public import RequestProject.SpineCollapse

@[expose] public section

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open scoped Classical

namespace FiniteChains.SurfaceWordExpansion

variable {α Jr I : Type u} (ρ : Jr ⊕ PUnit.{u + 1} → FreeGroup α) (w : I → FreeGroup α)
  (ps : List (I × I))

/-! Naming arbitrary words in a surface relation. The named presentation retains the old
relators, adds one defining relation for each marked word, and replaces the surface word
by the same product of commutators in the new generators. Its group is isomorphic to the
original presentation group. No finiteness of the index sets is needed. -/

/-- The formal surface word in the newly named generators. -/
def formalSurface : FreeGroup (α ⊕ I) :=
  Davis.commWord (fun i => FreeGroup.of (Sum.inr i)) ps

/-- Retained relators, word definitions, and the formal surface relator. -/
def expandedRel : (Jr ⊕ I) ⊕ PUnit.{u + 1} → FreeGroup (α ⊕ I)
  | Sum.inl (Sum.inl j) => FreeGroup.map Sum.inl (ρ (Sum.inl j))
  | Sum.inl (Sum.inr i) => FreeGroup.of (Sum.inr i) * (FreeGroup.map Sum.inl (w i))⁻¹
  | Sum.inr _ => formalSurface ps

/-- Eliminate each new name by substituting the word it names. -/
def foldNames :=
  FreeGroup.lift (Sum.elim FreeGroup.of w)

 theorem foldNames_map_inl v :
    foldNames w (FreeGroup.map Sum.inl v) = v := by
  have h : (foldNames w).comp (FreeGroup.map Sum.inl) = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    simp [foldNames]
  exact DFunLike.congr_fun h v

 theorem foldNames_formalSurface :
    foldNames w (formalSurface ps) = Davis.commWord w ps := by
  simp [formalSurface, Davis.map_commWord, foldNames]

/-- The defining relators identify each new name with the prescribed old word. -/
 theorem name_eq_word i :
    (QuotientGroup.mk (FreeGroup.of (Sum.inr i)) : PresGroup (expandedRel ρ w ps)) =
      QuotientGroup.mk (FreeGroup.map Sum.inl (w i)) := by
  have h : (QuotientGroup.mk
      (FreeGroup.of (Sum.inr i) * (FreeGroup.map Sum.inl (w i))⁻¹) :
        PresGroup (expandedRel ρ w ps)) = 1 :=
    (QuotientGroup.eq_one_iff _).2
      (Subgroup.subset_normalClosure ⟨Sum.inl (Sum.inr i), rfl⟩)
  exact mul_inv_eq_one.mp h

variable (hrho : ρ (Sum.inr PUnit.unit) = Davis.commWord w ps)
include hrho

 theorem old_relator_eq_one j :
    (QuotientGroup.mk (FreeGroup.map (Sum.inl (β := I)) (ρ j)) :
      PresGroup (expandedRel ρ w ps)) = 1 := by
  rcases j with j | s
  · exact (QuotientGroup.eq_one_iff _).2
      (Subgroup.subset_normalClosure ⟨Sum.inl (Sum.inl j), rfl⟩)
  · cases s
    rw [hrho]
    let q := QuotientGroup.mk' (relSub (expandedRel ρ w ps))
    change q (FreeGroup.map Sum.inl (Davis.commWord w ps)) = 1
    rw [Davis.map_commWord, Davis.map_commWord]
    have he : Davis.commWord (fun i => q (FreeGroup.map Sum.inl (w i))) ps =
        q (formalSurface ps) := by
      rw [formalSurface, Davis.map_commWord]
      exact Davis.commWord_congr (fun i => (name_eq_word ρ w ps i).symm) ps
    rw [he]
    exact (QuotientGroup.eq_one_iff _).2
      (Subgroup.subset_normalClosure ⟨Sum.inr PUnit.unit, rfl⟩)

/-- The old generators map into the named presentation group. -/
def inclusion : PresGroup ρ →* PresGroup (expandedRel ρ w ps) :=
  QuotientGroup.lift _
    ((QuotientGroup.mk' (relSub (expandedRel ρ w ps))).comp (FreeGroup.map Sum.inl))
    (by
      refine Subgroup.normalClosure_le_normal ?_
      rintro _ ⟨j, rfl⟩
      exact old_relator_eq_one ρ w ps hrho j)

 theorem folded_relator_eq_one j :
    (QuotientGroup.mk (foldNames w (expandedRel ρ w ps j)) : PresGroup ρ) = 1 := by
  rcases j with j | s
  · rcases j with j | i
    · erw [foldNames_map_inl]
      exact (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure ⟨Sum.inl j, rfl⟩)
    · erw [map_mul, map_inv, foldNames_map_inl]
      simp [foldNames]
  · cases s
    rw [show expandedRel ρ w ps (Sum.inr PUnit.unit) = formalSurface ps from rfl,
      foldNames_formalSurface, ← hrho]
    exact (QuotientGroup.eq_one_iff _).2
      (Subgroup.subset_normalClosure ⟨Sum.inr PUnit.unit, rfl⟩)

/-- Word substitution induces the inverse map on presented groups. -/
def elimination : PresGroup (expandedRel ρ w ps) →* PresGroup ρ :=
  QuotientGroup.lift _ ((QuotientGroup.mk' (relSub ρ)).comp (foldNames w)) (by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨j, rfl⟩
    exact folded_relator_eq_one ρ w ps hrho j)

 theorem elimination_inclusion g :
    elimination ρ w ps hrho (inclusion ρ w ps hrho g) = g := by
  induction g using QuotientGroup.induction_on with
  | H v =>
    change (QuotientGroup.mk (foldNames w (FreeGroup.map Sum.inl v))) = _
    rw [foldNames_map_inl]

 theorem inclusion_elimination g :
    inclusion ρ w ps hrho (elimination ρ w ps hrho g) = g := by
  have h : ((QuotientGroup.mk' (relSub (expandedRel ρ w ps))).comp
      (FreeGroup.map Sum.inl)).comp (foldNames w) =
        QuotientGroup.mk' (relSub (expandedRel ρ w ps)) := by
    apply FreeGroup.ext_hom
    rintro (a | i)
    · simp [foldNames]
    · simpa [foldNames] using (name_eq_word ρ w ps i).symm
  induction g using QuotientGroup.induction_on with
  | H v => exact DFunLike.congr_fun h v

/-- Naming all the marked words preserves the original presentation group. -/
def groupEquiv : PresGroup ρ ≃* PresGroup (expandedRel ρ w ps) where
  toFun := inclusion ρ w ps hrho
  invFun := elimination ρ w ps hrho
  left_inv := elimination_inclusion ρ w ps hrho
  right_inv := inclusion_elimination ρ w ps hrho
  map_mul' := map_mul _

end FiniteChains.SurfaceWordExpansion

namespace FiniteChains.Davis.Genus

section

open RACG Mirror Comb PresModel BlockFamily
variable {α Jr : Type} (ρ : Jr ⊕ PUnit.{1} → FreeGroup α) (q : ℕ) [NeZero q]
  (u : Fin q × Bool → FreeGroup α)

/-! Structural group injectivity for substitution of arbitrary words in a finite genus block. -/

/-- Named generators for the two loops of a handle, extended periodically. -/
def namedA (h : ℕ) : α ⊕ (Fin q × Bool) :=
  Sum.inr (⟨h % q, Nat.mod_lt _ (Nat.pos_of_neZero q)⟩, false)

def namedB (h : ℕ) : α ⊕ (Fin q × Bool) :=
  Sum.inr (⟨h % q, Nat.mod_lt _ (Nat.pos_of_neZero q)⟩, true)

abbrev namedPres := SurfaceWordExpansion.expandedRel ρ u (finitePairs q)

 theorem namedPres_surface : namedPres ρ q u (Sum.inr PUnit.unit) =
    FreeGroup.mk (surfWord (namedA q) (namedB q) q) := by
  change commWord (fun x => FreeGroup.of (Sum.inr x)) (finitePairs q) = _
  have h : (fun x : Fin q × Bool =>
      FreeGroup.mk (genLw (namedA q) (namedB (α := α) q) (x.1.val, x.2))) =
        (fun x => FreeGroup.of (Sum.inr x)) := by
    funext x
    obtain ⟨h, b⟩ := x
    have hm := Nat.mod_eq_of_lt h.isLt
    cases b <;> simp [genLw, namedA, namedB, hm] <;> rfl
  rw [← h, commWord_finitePairs q fun x =>
    FreeGroup.mk (genLw (namedA (α := α) q) (namedB (α := α) q) x)]
  exact (mk_surfWord (namedA q) (namedB q) q).symm

 theorem namedLw_eq s x :
    finiteLw (namedA q) (namedB (α := α) q) q s x = [(Sum.inr x, true)] := by
  obtain ⟨h, b⟩ := x
  have hm := Nat.mod_eq_of_lt h.isLt
  cases b
  · change [sLet (namedA q) (namedB q) (4 * (h.val % q) + 0)] = _
    simp_all [sLet, namedA]
  · change [sLet (namedA q) (namedB q) (4 * (h.val % q) + 1)] = _
    grind [sLet, namedB]

end

open RACG Mirror Comb PresModel
variable {α Jr : Type} (ρ : Jr ⊕ PUnit → FreeGroup α) (a b : ℕ → α) (q : ℕ) [NeZero q]

theorem genusW_ne_nil j : genusW ρ a b q j ≠ [] := by
  cases j with
  | inl j => exact presNonemptyWords_ne_nil ρ (a 0) (Sum.inl j)
  | inr s =>
    intro h
    have hl := congrArg List.length h
    change (surfWord a b q).length = 0 at hl
    simp_all

theorem genusW_isConnected :
    IsConnected (orderCx (PresPos (genusW ρ a b q))) :=
  presPos_isConnected _ (genusW_ne_nil ρ a b q)

end FiniteChains.Davis.Genus

namespace FiniteChains.NamedPresentation

variable {α J I : Type} (ρ : J → FreeGroup α) (w : I → FreeGroup α)

/-! Adjoining names for concrete words preserves a presented group. -/

def rel : J ⊕ I → FreeGroup (α ⊕ I)
  | .inl j => FreeGroup.map Sum.inl (ρ j)
  | .inr i => FreeGroup.of (Sum.inr i) * (FreeGroup.map Sum.inl (w i))⁻¹

theorem name_eq_word i :
    (QuotientGroup.mk (FreeGroup.of (Sum.inr i)) : PresGroup (rel ρ w)) =
      QuotientGroup.mk (FreeGroup.map Sum.inl (w i)) := by
  have h : (QuotientGroup.mk
      (FreeGroup.of (Sum.inr i) * (FreeGroup.map Sum.inl (w i))⁻¹) : PresGroup (rel ρ w)) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨Sum.inr i, rfl⟩)
  exact mul_inv_eq_one.mp h

def inclusion : PresGroup ρ →* PresGroup (rel ρ w) :=
  QuotientGroup.lift _ ((QuotientGroup.mk' (relSub (rel ρ w))).comp (FreeGroup.map Sum.inl)) (by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨j, rfl⟩
    exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨Sum.inl j, rfl⟩))

theorem folded_relator_eq_one j :
    (QuotientGroup.mk (SurfaceWordExpansion.foldNames w (rel ρ w j)) : PresGroup ρ) = 1 := by
  cases j with
  | inl j =>
    erw [SurfaceWordExpansion.foldNames_map_inl]
    exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨j, rfl⟩)
  | inr i =>
    erw [map_mul, map_inv, SurfaceWordExpansion.foldNames_map_inl]
    simp [SurfaceWordExpansion.foldNames]

def elimination : PresGroup (rel ρ w) →* PresGroup ρ :=
  QuotientGroup.lift _ ((QuotientGroup.mk' (relSub ρ)).comp (SurfaceWordExpansion.foldNames w)) (by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨j, rfl⟩
    exact folded_relator_eq_one ρ w j)

theorem elimination_inclusion g :
    elimination ρ w (inclusion ρ w g) = g := by
  induction g using QuotientGroup.induction_on with
  | H v =>
    change (QuotientGroup.mk (SurfaceWordExpansion.foldNames w (FreeGroup.map Sum.inl v))) = _
    rw [SurfaceWordExpansion.foldNames_map_inl]

theorem inclusion_elimination g :
    inclusion ρ w (elimination ρ w g) = g := by
  have h : ((QuotientGroup.mk' (relSub (rel ρ w))).comp
      (FreeGroup.map Sum.inl)).comp (SurfaceWordExpansion.foldNames w) =
        QuotientGroup.mk' (relSub (rel ρ w)) := by
    apply FreeGroup.ext_hom
    rintro (a | i)
    · simp [SurfaceWordExpansion.foldNames]
    · simpa [SurfaceWordExpansion.foldNames] using (name_eq_word ρ w i).symm
  induction g using QuotientGroup.induction_on with
  | H v => exact DFunLike.congr_fun h v

def groupEquiv : PresGroup ρ ≃* PresGroup (rel ρ w) where
  toFun := inclusion ρ w
  invFun := elimination ρ w
  left_inv := elimination_inclusion ρ w
  right_inv := inclusion_elimination ρ w
  map_mul' := map_mul _

end FiniteChains.NamedPresentation

namespace FiniteChains.Davis.Genus

open RACG Mirror Comb
variable (q : ℕ) [NeZero q]

/-! The finite marked block presentation of the actual surviving genus spine. -/

abbrev NamedSpineGen := SpinePresentationGen q ⊕ (Fin q × Bool)

abbrev NamedSpineRel := SpinePresentationRel q ⊕ (Fin q × Bool)

instance : Finite (NamedSpineRel q) := inferInstance

def namedSpinePresentation :=
  NamedPresentation.rel (spinePresentation q) (spinePresentationMarkedWord q)

def namedSpineGroupEquiv :
    PresGroup (spinePresentation q) ≃* PresGroup (namedSpinePresentation q) :=
  NamedPresentation.groupEquiv (spinePresentation q) (spinePresentationMarkedWord q)

/-- Each distinguished generator represents its actual geometric marking word. -/
theorem namedSpine_generator x :
    (QuotientGroup.mk (FreeGroup.of (Sum.inr x))) =
      namedSpineGroupEquiv q
        (QuotientGroup.mk (spinePresentationMarkedWord q x)) :=
  NamedPresentation.name_eq_word (spinePresentation q) (spinePresentationMarkedWord q) x

/-- The formal surface word fills in the genuine finite marked block presentation. -/
theorem namedSpine_surface_filling :
    commWord (fun x : Fin q × Bool =>
      (QuotientGroup.mk (FreeGroup.of (Sum.inr x)) : PresGroup (namedSpinePresentation q)))
      (finitePairs q) = 1 := by
  simpa [commWord_congr (namedSpine_generator q), map_commWord] using (congrArg (namedSpineGroupEquiv q).toMonoidHom (spinePresentationMarkedWord_hfilling q)).trans (map_one _)

def namedSpinePi1Equiv :=
  (spinePresentationPi1Equiv q).trans (namedSpineGroupEquiv q)

end FiniteChains.Davis.Genus

namespace FiniteChains.Comb

variable {X : Complex2} {a b : X.V}

 def pi1BaseEqEquiv (h : a = b) : Pi1 X a ≃* Pi1 X b := by
  subst b
  exact MulEquiv.refl _

 theorem pi1BaseEqEquiv_mk h (p : Loop X a) (q : Loop X b)
    (hpq : p.1 = q.1) : pi1BaseEqEquiv h (Pi1.mk p) = Pi1.mk q := by
  subst b
  have he := Subtype.ext hpq
  subst q
  rfl

end FiniteChains.Comb

namespace FiniteChains.Davis.Genus

open RACG Mirror Comb
variable (q : ℕ) [NeZero q]

def namedSpineToOldEquiv :=
  (namedSpinePi1Equiv q).symm.trans
    ((pi1BaseEqEquiv (markedSpineTree_root q)).trans
      ((markedSpinePi1Equiv q).trans (genusSpineToOldPi1Equiv q)))

def treeMarkedSpineLoop (x : Fin q × Bool) :
    Loop (markedSpineCx q) (markedSpineTree q).root :=
  ⟨(markedSpineLoop q x).1, by rw [markedSpineTree_root]; grind⟩

theorem namedSpinePi1Equiv_marked x :
    namedSpinePi1Equiv q (Pi1.mk (treeMarkedSpineLoop q x)) =
      (QuotientGroup.mk (FreeGroup.of (Sum.inr x))) := (namedSpine_generator q x).symm

/-- The distinguished names correspond exactly to the verified old block marking. -/
theorem namedSpineToOld_marked x :
    namedSpineToOldEquiv q (QuotientGroup.mk (FreeGroup.of (Sum.inr x))) =
      pi1Map (genusSpineToOld q) (spineBase q) (Pi1.mk (spineMarkedLoop q x)) := by
  rw [← namedSpinePi1Equiv_marked]
  change (genusSpineToOldPi1Equiv q)
    ((markedSpinePi1Equiv q)
      (pi1BaseEqEquiv (markedSpineTree_root q)
        ((namedSpinePi1Equiv q).symm
          ((namedSpinePi1Equiv q) (Pi1.mk (treeMarkedSpineLoop q x)))))) = _
  rw [MulEquiv.symm_apply_apply,
    pi1BaseEqEquiv_mk (markedSpineTree_root q) (treeMarkedSpineLoop q x)
      (markedSpineLoop q x) rfl]
  change pi1Map (genusSpineToOld q) (spineBase q)
    (pi1Map (componentIncl (genusSpineCx q) (spineBase q)) (markedSpineBase q)
      (Pi1.mk (markedSpineLoop q x))) = _
  rw [markedSpineLoop_inclusion_class]

end FiniteChains.Davis.Genus

namespace FiniteChains.NamedPresentation

section
variable {α J I : Type} [DecidableEq α] [DecidableEq I] (ρ : J → FreeGroup α) (w : I → FreeGroup α)

/-! The actual Fox matrix after adjoining names for the marked words. -/

def wordCoefficientMap :=
  (quotRingHom ℤ (relSub (rel ρ w))).comp (freeRingMap Sum.inl)

theorem matrix_internal_relator a j :
    foxMatrixPres (rel ρ w) (Sum.inl a) (Sum.inl j) =
      wordCoefficientMap ρ w (fox a (ρ j)) := by
  change quotRingHom ℤ _ (fox (Sum.inl a) (FreeGroup.map Sum.inl (ρ j))) = _
  rw [fox_map Sum.inl Sum.inl_injective]
  rfl

theorem matrix_marked_relator i j :
    foxMatrixPres (rel ρ w) (Sum.inr i) (Sum.inl j) = 0 := by
  change quotRingHom ℤ _ (fox (Sum.inr i) (FreeGroup.map Sum.inl (ρ j))) = 0
  simp [fox_map_of_not_mem_range]

theorem matrix_internal_name a i :
    foxMatrixPres (rel ρ w) (Sum.inl a) (Sum.inr i) =
      -wordCoefficientMap ρ w (fox a (w i)) := by
  have hf : fox (Sum.inl a) (rel ρ w (Sum.inr i)) =
      -(grp (rel ρ w (Sum.inr i)) * freeRingMap Sum.inl (fox a (w i))) := by
    erw [fox_mul, fox_of, if_neg Sum.inl_ne_inr, zero_add, fox_inv,
      fox_map Sum.inl Sum.inl_injective, mul_neg, ← mul_assoc, ← grp_mul]
    rfl
  have hg : quotRingHom ℤ (relSub (rel ρ w)) (grp (rel ρ w (Sum.inr i))) = 1 := by
    have he : (QuotientGroup.mk (rel ρ w (Sum.inr i)) : PresGroup (rel ρ w)) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨Sum.inr i, rfl⟩)
    erw [quotRingHom_single, he]
    rfl
  rw [foxMatrixPres, hf, map_neg, map_mul, hg, one_mul]
  rfl

theorem matrix_marked_name i k :
    foxMatrixPres (rel ρ w) (Sum.inr i) (Sum.inr k) = if i = k then 1 else 0 := by
  have hz : fox (Sum.inr i) (FreeGroup.map Sum.inl (w k)) = 0 :=
    fox_map_of_not_mem_range Sum.inl (fun _ => Sum.inr_ne_inl) _
  by_cases h : i = k <;> simp_all [foxMatrixPres, rel, fox_mul, fox_inv, hz, h]

end

variable {α J I G : Type} [DecidableEq α] [DecidableEq I] [Fintype J] [Fintype I] [Group G]
  (ρ : J → FreeGroup α) (w : I → FreeGroup α) (φ : PresGroup (rel ρ w) →* G)

/-! Exact relative Fox coordinates over an arbitrary receiving group ring. -/

def receivedWordCoefficientMap :=
  (MonoidAlgebra.mapDomainRingHom ℤ φ).comp (wordCoefficientMap ρ w)

def receivedFoxBoundary (β : J ⊕ I → MonoidAlgebra ℤ G)
    g :=
  ∑ m, β m * MonoidAlgebra.mapDomainRingHom ℤ φ (foxMatrixPres (rel ρ w) g m)

/-- Vanishing at the internal generators is an equality between the old
two-boundary and the chain of the marked word paths, not an absolute cycle. -/
theorem receivedFoxBoundary_internal β a :
    receivedFoxBoundary ρ w φ β (Sum.inl a) =
      (∑ j, β (Sum.inl j) * receivedWordCoefficientMap ρ w φ (fox a (ρ j))) -
      ∑ i, β (Sum.inr i) * receivedWordCoefficientMap ρ w φ (fox a (w i)) := by
  rw [receivedFoxBoundary, Fintype.sum_sum_type]
  simp only [matrix_internal_relator, matrix_internal_name, map_neg, mul_neg,
    Finset.sum_neg_distrib, sub_eq_add_neg]
  rfl

theorem receivedFoxBoundary_internal_zero_iff β :
    (∀ a, receivedFoxBoundary ρ w φ β (Sum.inl a) = 0) ↔
      ∀ a, (∑ j, β (Sum.inl j) * receivedWordCoefficientMap ρ w φ (fox a (ρ j))) =
        ∑ i, β (Sum.inr i) * receivedWordCoefficientMap ρ w φ (fox a (w i)) := by
  simp only [receivedFoxBoundary_internal, sub_eq_zero]

end FiniteChains.NamedPresentation

namespace FiniteChains.BlockFamily

/-! Independent block receivers can be combined by a wide amalgamated product. -/

variable {α Jr Sx : Type u} {Zt Mt : Sx → Type u} {ρ : Jr ⊕ Sx → FreeGroup α}
  {bsub : ∀ s : Sx, Mt s → FreeGroup (α ⊕ Zt s)} in
/-- Simultaneous substitution is injective when each block has its own marked receiver.
No common geometric attaching map, or finiteness of the family, is required. -/
theorem injective_substHomF_of_separate_receivers
    (hfill : FilledF ρ bsub) {G : Sx → Type v} [∀ s, Group (G s)]
    (j : ∀ s, PresGroup ρ →* G s) (hj : ∀ s, Function.Injective (j s))
    (b : ∀ s, FreeGroup (α ⊕ Zt s) →* G s)
    (hmark : ∀ s a, b s (FreeGroup.of (Sum.inl a)) =
      j s (QuotientGroup.mk (FreeGroup.of a)))
    (hrel : ∀ s m, b s (bsub s m) = 1) :
    Function.Injective (substHomF ρ bsub hfill) := by
  let B : BlockMaps ρ bsub (Monoid.PushoutI.base j) :=
    { b := fun s => (Monoid.PushoutI.of s).comp (b s)
      mark := fun s a => by
        simp [MonoidHom.comp_apply, hmark, Monoid.PushoutI.of_apply_eq_base]
      rel := fun s m => by simp_all }
  exact B.injective_substHomF hfill (Monoid.PushoutI.base_injective hj)

variable {α Jr Sx : Type} {Zt Mt : Sx → Type} (ρ : Jr ⊕ Sx → FreeGroup α)
  (bsub : ∀ s : Sx, Mt s → FreeGroup (α ⊕ Zt s))

/-- Fillings using only the relators of their own block give simultaneous fillings. -/
theorem filledF_of_block_consequences
    (h : ∀ s, FreeGroup.map Sum.inl (ρ (Sum.inr s)) ∈
      Subgroup.normalClosure (Set.range (bsub s))) : FilledF ρ bsub := by
  intro s
  have hm : (FreeGroup.map (genEmb (Zt := Zt) s)).comp
      (FreeGroup.map Sum.inl) =
      FreeGroup.map (Sum.inl (α := α)) := by
    apply FreeGroup.ext_hom
    simp [genEmb]
  rw [← DFunLike.congr_fun hm (ρ (Sum.inr s))]
  apply Davis.map_mem_normalClosure (FreeGroup.map (genEmb s)) ?_ (h s)
  rintro w ⟨m, rfl⟩
  exact Subgroup.subset_normalClosure ⟨Sum.inr ⟨s, m⟩, rfl⟩

/-- Reindex the source so that just the selected entry is replaced. -/
def oneRel s : (Jr ⊕ {t : Sx // t ≠ s}) ⊕ PUnit.{1} → FreeGroup α :=
  Sum.elim (Sum.elim (fun r => ρ (Sum.inl r)) fun t => ρ (Sum.inr t.val))
    fun _ => ρ (Sum.inr s)

theorem range_oneRel s : Set.range (oneRel ρ s) = Set.range ρ := by
  ext w
  constructor
  · rintro ⟨((r | t) | p), rfl⟩
    · exact ⟨Sum.inl r, rfl⟩
    · exact ⟨Sum.inr t.val, rfl⟩
    · exact ⟨Sum.inr s, rfl⟩
  · rintro ⟨(r | t), rfl⟩
    · exact ⟨Sum.inl (Sum.inl r), rfl⟩
    · by_cases h : t = s
      · subst t; exact ⟨Sum.inr PUnit.unit, rfl⟩
      · exact ⟨Sum.inl (Sum.inr ⟨t, h⟩), rfl⟩

/-- The reindexing preserves the group and every old word. -/
def oneEquiv s : PresGroup ρ ≃* PresGroup (oneRel ρ s) :=
  QuotientGroup.congr _ _ (MulEquiv.refl _) (by
    simp [MulEquiv.coe_monoidHom_refl, Subgroup.map_id, relSub, range_oneRel])

/-- Injectivity of every individual substitution implies injectivity of their simultaneous
substitution, even for an infinite or empty family of entries. -/
theorem injective_substHomF_of_individual
    hfill
    (hone : ∀ s, FilledF (oneRel ρ s) fun _ : PUnit => bsub s)
    (hinj : ∀ s, Function.Injective
      (substHomF (oneRel ρ s) (fun _ : PUnit => bsub s) (hone s))) :
    Function.Injective (substHomF ρ bsub hfill) := by
  let G s := PresGroup (substPresF (oneRel ρ s) fun _ : PUnit => bsub s)
  let j := fun s =>
    (substHomF (oneRel ρ s) (fun _ : PUnit => bsub s) (hone s)).comp
      (oneEquiv ρ s).toMonoidHom
  let b : ∀ s, FreeGroup (α ⊕ Zt s) →* G s := fun s =>
    (QuotientGroup.mk' _).comp
      (FreeGroup.map (genEmb (Zt := fun _ : PUnit.{1} => Zt s) PUnit.unit))
  apply injective_substHomF_of_separate_receivers hfill j
    (fun s => (hinj s).comp (oneEquiv ρ s).injective) b
  · intro s a
    rfl
  · intro s m
    apply (QuotientGroup.eq_one_iff _).2
    exact Subgroup.subset_normalClosure ⟨Sum.inr ⟨PUnit.unit, m⟩, rfl⟩

end FiniteChains.BlockFamily

namespace FiniteChains.Davis.Genus

section

open RACG Mirror Comb
variable (q : ℕ) [NeZero q]

/-! Genuine finite spine relators in the distinguished/internal order used by substitution. -/

abbrev MarkedSpineGen := (Fin q × Bool) ⊕ SpinePresentationGen q

def markedSpineBeta m :=
  FreeGroup.map Sum.swap (namedSpinePresentation q m)

theorem freeGroup_map_swap_swap {α β : Type} (z : FreeGroup (α ⊕ β)) :
    FreeGroup.map Sum.swap (FreeGroup.map Sum.swap z) = z := by
  have h : (FreeGroup.map Sum.swap).comp
      (FreeGroup.map (Sum.swap : α ⊕ β → β ⊕ α)) = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    simp
  exact DFunLike.congr_fun h z

def markedSpineToOldHom :=
  (namedSpineToOldEquiv q).toMonoidHom.comp
    ((QuotientGroup.mk' (relSub (namedSpinePresentation q))).comp (FreeGroup.map Sum.swap))

/-- All genuine marked block relators die under the constructed geometric block map. -/
theorem markedSpineToOldHom_rel m :
    markedSpineToOldHom q (markedSpineBeta q m) = 1 := by
  change (namedSpineToOldEquiv q).toMonoidHom
    (QuotientGroup.mk (FreeGroup.map Sum.swap
      (FreeGroup.map Sum.swap (namedSpinePresentation q m)))) = 1
  rw [freeGroup_map_swap_swap]
  have h : (QuotientGroup.mk (namedSpinePresentation q m) :
      PresGroup (namedSpinePresentation q)) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨m, rfl⟩)
  simp_all

/-- The distinguished generators have exactly the actual geometric marking. -/
theorem markedSpineToOldHom_mark x :
    markedSpineToOldHom q (FreeGroup.of (Sum.inl x)) =
      pi1Map (genusSpineToOld q) (spineBase q) (Pi1.mk (spineMarkedLoop q x)) := namedSpineToOld_marked q x

/-- The surface word is a consequence of the actual reordered finite spine relators. -/
theorem markedSpine_surface_mem :
    commWord (fun x : Fin q × Bool => FreeGroup.of (Sum.inl x))
      (finitePairs q) ∈ relSub (markedSpineBeta q) := by
  have h : commWord (fun x : Fin q × Bool =>
      FreeGroup.of (Sum.inr x)) (finitePairs q) ∈
      relSub (namedSpinePresentation q) := by
    apply (QuotientGroup.eq_one_iff _).mp
    change (QuotientGroup.mk' (relSub (namedSpinePresentation q)))
      (commWord (fun x => FreeGroup.of (Sum.inr x)) (finitePairs q)) = 1
    rw [map_commWord]
    exact namedSpine_surface_filling q
  have hm := map_mem_normalClosure (FreeGroup.map Sum.swap)
    (N := Set.range (markedSpineBeta q)) (fun z hz => by
      obtain ⟨m, rfl⟩ := hz
      exact Subgroup.subset_normalClosure ⟨m, rfl⟩) h
  simp_all [relSub, map_commWord, FreeGroup.map.of, Sum.swap_inr]

/-- Simultaneous replacement by genuine finite spine relators fills each replaced word. -/
theorem markedSpine_filled {α Jr Sx : Type}
    (ρ : Jr ⊕ Sx → FreeGroup α) u
    (hrho : ∀ s, ρ (Sum.inr s) = commWord (u s) (finitePairs q)) :
    BlockFamily.FilledF ρ fun s m =>
      BlockFamily.blockSubst (Zt := fun _ => SpinePresentationGen q) u s
        (markedSpineBeta q m) := by
  apply BlockFamily.filledF_of_block_consequences
  intro s
  have h := map_mem_normalClosure
    (BlockFamily.blockSubst (Zt := fun _ => SpinePresentationGen q) u s)
    (N := Set.range fun m => BlockFamily.blockSubst
      (Zt := fun _ => SpinePresentationGen q) u s (markedSpineBeta q m))
    (fun z hz => by
      obtain ⟨m, rfl⟩ := hz
      exact Subgroup.subset_normalClosure ⟨m, rfl⟩) (markedSpine_surface_mem q)
  simp_all [map_commWord, BlockFamily.blockSubst_of_inl, hrho]

/-- The actual geometric block map supplies the relator checks for substitution.
Only the receiver inclusion and the reading of the prescribed words remain inputs. -/
theorem markedSpine_substitution_injective {α Jr Sx H : Type} [Group H]
    (ρ : Jr ⊕ Sx → FreeGroup α) u
    hrho
    (j : PresGroup ρ →* H) (hj : Function.Injective j)
    (receiver : Sx → Pi1 (orderCx (QOld (cmpRel (GenusVertex q))))
      ((genusSpineToOld q).onV (spineBase q)) →* H)
    (hread : ∀ s x, receiver s
      (pi1Map (genusSpineToOld q) (spineBase q) (Pi1.mk (spineMarkedLoop q x))) =
        j (QuotientGroup.mk (u s x))) :
    Function.Injective (BlockFamily.substHomF ρ (fun s m =>
      BlockFamily.blockSubst (Zt := fun _ => SpinePresentationGen q) u s
        (markedSpineBeta q m)) (markedSpine_filled q ρ u hrho)) := by
  apply BlockFamily.injective_substHomF_of_markedBlock u
    (fun _ => markedSpineBeta q) (markedSpine_filled q ρ u hrho) j hj
    (fun s => (receiver s).comp (markedSpineToOldHom q))
  · simp_all [MonoidHom.comp_apply, markedSpineToOldHom_mark]
  · simp [MonoidHom.comp_apply, markedSpineToOldHom_rel]

end

open RACG Mirror Comb PresModel BlockFamily

section
variable {α Jr : Type} (ρ : Jr ⊕ PUnit.{1} → FreeGroup α) (q : ℕ) [NeZero q]
  (u : Fin q × Bool → FreeGroup α)

/-! Structural injectivity for substitution by the actual finite surviving spine. -/

/-- Genuine finite spine relators with arbitrary prescribed old words substituted. -/
def finiteSpineWordBlock s m :=
  blockSubst (Zt := fun _ : PUnit.{1} => SpinePresentationGen q) (fun _ => u) s
    (markedSpineBeta q m)

variable (hrho : ρ (Sum.inr PUnit.unit) = commWord u (finitePairs q))

include hrho in
theorem finiteSpineWordBlock_filled : FilledF ρ (finiteSpineWordBlock q u) :=
  markedSpine_filled q ρ (fun _ => u) fun s => by assumption

/-- The structural inclusion is injective for the actual finite spine and arbitrary words. -/
theorem finiteSpineWordBlock_injective :
    Function.Injective (substHomF ρ (finiteSpineWordBlock q u)
      (finiteSpineWordBlock_filled ρ q u hrho)) := by
  let ep := namedPres ρ q u
  let aa := namedA (α := α) q
  let bb := namedB (α := α) q
  have he :=
    namedPres_surface ρ q u
  let ww := genusW ep aa bb q
  let att := genusAtt ep aa bb q
  let hh := mk_genusW ep aa bb q he
  let base := baseToQuotientW ep ww hh att
  let incl := SurfaceWordExpansion.inclusion ρ u (finitePairs q) hrho
  let j := base.comp incl
  have hj :=
    (baseToQuotientW_injective ep ww hh att).comp
      (SurfaceWordExpansion.groupEquiv ρ u (finitePairs q) hrho).injective
  letI : Nonempty (GenusVertex q) := ⟨cV (gc q) (cyc (8 * q) 0)⟩
  obtain ⟨T, _⟩ := exists_spanningTree_qOld (posQCube (gBase q))
  let recv := (blockToQW ww att (gBase q) [] T (genus_hcb ep aa bb q)).comp
    (pi1Conj (T.treePath_isPath (posQCube (gBase q))))
  apply markedSpine_substitution_injective q ρ (fun _ => u)
    (fun s => by assumption) j hj fun _ => recv
  intro s x
  rw [spineMarkedLoop_toOld_class]
  erw [blockToQW_surfLoop ww att (gBase q) [] T (genus_hcb ep aa bb q)
    (isPath_gSig q (x.1.val, x.2))]
  let lw := finiteLw aa bb q PUnit.unit
  have hbase : pi1Conj (genus_hcb ep aa bb q)
      (Pi1.mk ⟨mapPath (orderCxMap att att.monotone) (gSig q (x.1.val, x.2)),
        isPath_mapPath _ (isPath_gSig q (x.1.val, x.2))⟩) =
      alphaHomW ep ww hh (QuotientGroup.mk (FreeGroup.mk (lw x))) := by
    rw [alphaHomW_mk, alphaFree_mk]
    exact Quotient.sound (genus_hread ep aa bb q PUnit.unit.{1} (x.1.val, x.2))
  rw [hbase]
  change base (QuotientGroup.mk (FreeGroup.mk (lw x))) =
    base (incl (QuotientGroup.mk (u x)))
  have hnames : FreeGroup.mk (lw x) = FreeGroup.of (Sum.inr x) := by
    rw [show lw x = [(Sum.inr x, true)] from namedLw_eq q PUnit.unit x]
    rfl
  rw [hnames]
  exact congrArg base (SurfaceWordExpansion.name_eq_word ρ u (finitePairs q) x)

end

variable {α Jr Sx : Type} (ρ : Jr ⊕ Sx → FreeGroup α) (q : Sx → ℕ) [∀ s, NeZero (q s)]
  (u : ∀ s, Fin (q s) × Bool → FreeGroup α)

/-! Simultaneous substitution by the actual finite surviving two-dimensional spines. -/

def familyFiniteSpineWordBlock s :=
  finiteSpineWordBlock (q s) (u s) PUnit.unit

variable (hrho : ∀ s, ρ (Sum.inr s) = commWord (u s) (finitePairs (q s)))

section

include hrho

/-- Each replaced word follows from its own genuine finite spine relators. -/
theorem familyFiniteSpineWordBlock_consequence s :
    FreeGroup.map Sum.inl (ρ (Sum.inr s)) ∈
      Subgroup.normalClosure (Set.range (familyFiniteSpineWordBlock q u s)) := by
  let φ := blockSubst (Zt := fun _ : PUnit.{1} => SpinePresentationGen (q s))
    (fun _ => u s) PUnit.unit
  have hv : φ (commWord (fun x => FreeGroup.of (Sum.inl x)) (finitePairs (q s))) =
      FreeGroup.map Sum.inl (ρ (Sum.inr s)) := by
    simp [map_commWord, φ, blockSubst_of_inl, hrho]
  rw [← hv]
  apply map_mem_normalClosure φ ?_ (markedSpine_surface_mem (q s))
  rintro v ⟨m, rfl⟩
  exact Subgroup.subset_normalClosure ⟨m, rfl⟩

theorem familyFiniteSpineWordBlock_filled : FilledF ρ (familyFiniteSpineWordBlock q u) :=
  filledF_of_block_consequences ρ (familyFiniteSpineWordBlock q u)
    (familyFiniteSpineWordBlock_consequence ρ q u hrho)

end

/-- The actual finite-spine structural inclusion is injective for every family,
including infinite families and independently varying genera. -/
theorem familyFiniteSpineWordBlock_injective : Function.Injective
    (substHomF ρ (familyFiniteSpineWordBlock q u)
      (familyFiniteSpineWordBlock_filled ρ q u hrho)) := by
  apply injective_substHomF_of_individual ρ (familyFiniteSpineWordBlock q u)
    (familyFiniteSpineWordBlock_filled ρ q u hrho)
    fun s => finiteSpineWordBlock_filled (oneRel ρ s) (q s) (u s) (hrho s)
  intro s
  exact finiteSpineWordBlock_injective (oneRel ρ s) (q s) (u s) (hrho s)

end FiniteChains.Davis.Genus

namespace FiniteChains.BlockFamily

variable {α Jr Sx : Type} {Zt Mt : Sx → Type} (ρ : Jr ⊕ Sx → FreeGroup α)
  (bsub : ∀ s : Sx, Mt s → FreeGroup (α ⊕ Zt s))

/-! ### Individual factors of a simultaneous substitution -/

/-- Replace only the selected original relator, retaining all other entries. -/
abbrev IndividualGroup s :=
  PresGroup (substPresF (oneRel ρ s) fun _ : PUnit => bsub s)

/-- The actual inclusion of the generators of one individual substitution. -/
def individualGenEmb s :
    α ⊕ (Σ _ : PUnit.{1}, Zt s) → α ⊕ (Σ t : Sx, Zt t) :=
  Sum.elim Sum.inl fun p => Sum.inr ⟨s, p.2⟩

theorem individualGenEmb_old s (w : FreeGroup α) :
    FreeGroup.map (individualGenEmb (Zt := Zt) s)
        (FreeGroup.map Sum.inl w) =
      FreeGroup.map Sum.inl w := by
  have h : (FreeGroup.map (individualGenEmb (α := α) (Zt := Zt) s)).comp
      (FreeGroup.map Sum.inl) =
      FreeGroup.map Sum.inl := by
    apply FreeGroup.ext_hom
    simp [individualGenEmb]
  exact DFunLike.congr_fun h w

theorem individualGenEmb_block s (w : FreeGroup (α ⊕ Zt s)) :
    FreeGroup.map (individualGenEmb s)
        (FreeGroup.map (genEmb PUnit.unit) w) =
      FreeGroup.map (genEmb s) w := by
  have h : (FreeGroup.map (individualGenEmb (α := α) s)).comp
      (FreeGroup.map (genEmb PUnit.unit)) =
      FreeGroup.map (genEmb (Zt := Zt) s) := by
    aesop
  exact DFunLike.congr_fun h w

/-- The canonical map of an individual substituted factor to the simultaneous group.
Its definition uses the genuine simultaneous fillings to kill the other old entries. -/
def factorToFamily (hfill : FilledF ρ bsub) s :
    IndividualGroup ρ bsub s →* PresGroup (substPresF ρ bsub) :=
  QuotientGroup.lift _
    ((QuotientGroup.mk' (relSub (substPresF ρ bsub))).comp
      (FreeGroup.map (individualGenEmb s))) (by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨k, rfl⟩
    change (QuotientGroup.mk (FreeGroup.map (individualGenEmb (Zt := Zt) s)
      (substPresF (oneRel ρ s) (fun _ : PUnit.{1} => bsub s) k))) = 1
    rcases k with (r | ⟨p, m⟩)
    · rw [substPresF_inl, individualGenEmb_old]
      rcases r with (r | t)
      · exact (QuotientGroup.eq_one_iff _).2
          (Subgroup.subset_normalClosure ⟨Sum.inl r, rfl⟩)
      · exact (QuotientGroup.eq_one_iff _).2 (hfill t.val)
    · cases p
      rw [substPresF_inr, individualGenEmb_block]
      exact (QuotientGroup.eq_one_iff _).2
        (Subgroup.subset_normalClosure ⟨Sum.inr ⟨s, m⟩, rfl⟩))

/-- The original group maps to an individual factor by the single substitution,
with the original relator indexing restored. -/
def individualBase
    (hone : ∀ s, FilledF (oneRel ρ s) fun _ : PUnit => bsub s)
    s :=
  (substHomF (oneRel ρ s) (fun _ : PUnit => bsub s) (hone s)).comp
    (oneEquiv ρ s).toMonoidHom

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
  rel s m := by simp [MonoidHom.comp_apply, individualBlockFree_rel]

/-- The comparison from the simultaneous presentation to the actual wide pushout. -/
def familyToAmalgam
    hone :=
  (familyAmalgamMaps ρ bsub hone).psi

@[simp] theorem familyToAmalgam_old
    hone a :
    familyToAmalgam ρ bsub hone (QuotientGroup.mk (FreeGroup.of (Sum.inl a))) =
      Monoid.PushoutI.base (individualBase ρ bsub hone)
        (QuotientGroup.mk (FreeGroup.of a)) := rfl

@[simp] theorem familyToAmalgam_internal
    hone
    s z :
    familyToAmalgam ρ bsub hone
        (QuotientGroup.mk (FreeGroup.of (Sum.inr ⟨s, z⟩))) =
      Monoid.PushoutI.of s (individualBlockFree ρ bsub s (FreeGroup.of (Sum.inr z))) := rfl

/-- The factor comparison triangle identifies the composite with the genuine pushout injection. -/
theorem familyToAmalgam_comp_factor hfill
    hone s :
    (familyToAmalgam ρ bsub hone).comp (factorToFamily ρ bsub hfill s) =
      Monoid.PushoutI.of s := by
  have hw : ((familyToAmalgam ρ bsub hone).comp (factorToFamily ρ bsub hfill s)).comp
      (QuotientGroup.mk' _) =
      (Monoid.PushoutI.of s).comp
        (QuotientGroup.mk' _) := by
    apply FreeGroup.ext_hom
    rintro (a | ⟨p, z⟩)
    · change familyToAmalgam ρ bsub hone
        (QuotientGroup.mk (FreeGroup.of (Sum.inl a))) =
          Monoid.PushoutI.of s
            (individualBase ρ bsub hone s (QuotientGroup.mk (FreeGroup.of a)))
      rw [familyToAmalgam_old, Monoid.PushoutI.of_apply_eq_base]
    · cases p
      exact familyToAmalgam_internal ρ bsub hone s z
  apply MonoidHom.ext
  intro x
  induction x using QuotientGroup.induction_on with
  | _ w => exact DFunLike.congr_fun hw w

/-- Each individual factor embeds when every individual substitution embeds the original group.
The only injectivity input concerns the already constructed individual base maps. -/
theorem factorToFamily_injective hfill
    (hone : ∀ s, FilledF (oneRel ρ s) (fun _ : PUnit => bsub s))
    (hinj : ∀ s, Function.Injective
      (substHomF (oneRel ρ s) (fun _ : PUnit => bsub s) (hone s)))
    s : Function.Injective (factorToFamily ρ bsub hfill s) := by
  have hj : ∀ s, Function.Injective (individualBase ρ bsub hone s) :=
    fun t => (hinj t).comp (oneEquiv ρ t).injective
  have hs := Monoid.PushoutI.of_injective hj s
  intro x y hxy
  apply hs
  calc
    Monoid.PushoutI.of s x =
        familyToAmalgam ρ bsub hone (factorToFamily ρ bsub hfill s x) :=
      (DFunLike.congr_fun (familyToAmalgam_comp_factor ρ bsub hfill hone s) x).symm
    _ = familyToAmalgam ρ bsub hone (factorToFamily ρ bsub hfill s y) :=
      congrArg (familyToAmalgam ρ bsub hone) hxy
    _ = Monoid.PushoutI.of s y :=
      DFunLike.congr_fun (familyToAmalgam_comp_factor ρ bsub hfill hone s) y

end FiniteChains.BlockFamily

namespace FiniteChains.Davis.Genus

open RACG Mirror Comb PresModel BlockFamily
variable {α Jr Sx : Type} (ρ : Jr ⊕ Sx → FreeGroup α) (q : Sx → ℕ) [∀ s, NeZero (q s)]
  (u : ∀ s, Fin (q s) × Bool → FreeGroup α)
  (hrho : ∀ s, ρ (Sum.inr s) = commWord (u s) (finitePairs (q s)))

/-! ### The actual spine factors embed in the simultaneous substituted group -/

include hrho in
/-- The genuine fillings in each individual substitution. -/
theorem finiteSpineIndividualFillings :
    ∀ s, FilledF (oneRel ρ s)
      fun _ : PUnit => familyFiniteSpineWordBlock q u s :=
  fun s => finiteSpineWordBlock_filled (oneRel ρ s) (q s) (u s) (hrho s)

/-- The concrete map of an individual spine substitution into the simultaneous one. -/
def finiteSpineFactorToFamily s :=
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
def finiteSpineFactorRingHom s :=
  MonoidAlgebra.mapDomainRingHom ℤ (finiteSpineFactorToFamily ρ q u hrho s)

end FiniteChains.Davis.Genus
