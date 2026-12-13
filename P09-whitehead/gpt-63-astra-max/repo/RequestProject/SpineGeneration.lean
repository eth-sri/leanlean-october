module

public import RequestProject.ExtensionAlgebra
public import RequestProject.Polygon

@[expose] public section

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
open scoped Classical

namespace FiniteChains

/-! Finite-support generation for the actual arbitrary family of genus spines. -/

/-- Fox chain rule for a finite source alphabet and an arbitrary target alphabet. -/
theorem fox_wordHom_chainRule {A B : Type*} [Fintype A] [DecidableEq A]
    [DecidableEq B] φ (b : B) w :
    fox b (φ w) = ∑ i : A,
      MonoidAlgebra.mapDomainRingHom ℤ φ (fox i w) * fox b (φ (FreeGroup.of i)) := by
  induction w using FreeGroup.induction_on with
  | one => simp
  | of j => simp [fox_of]
  | inv_of j ih =>
      rw [map_inv, fox_inv, ih]
      simp only [fox_inv, map_neg, map_mul, groupRingMap_grp]
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      rw [map_inv]
      simp only [neg_mul, mul_assoc]
  | mul v w hv hw =>
      rw [map_mul, fox_mul, hv, hw]
      simp only [fox_mul, map_add, map_mul, groupRingMap_grp, add_mul]
      rw [Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => (mul_assoc ..).symm

/-- Transport a genuine filling through a word homomorphism and its induced
quotient homomorphism. No injectivity of the word substitution is required. -/
theorem fox_filling_wordHom {A B J : Type*} [Fintype A] [DecidableEq A]
    [DecidableEq B] [Fintype J] σ
    (N : Subgroup (FreeGroup B)) [N.Normal]
    (φ : FreeGroup A →* FreeGroup B) ψ
    (hψ : ∀ w, ψ (QuotientGroup.mk w) = QuotientGroup.mk (φ w))
    (c : J → MonoidAlgebra ℤ (PresGroup σ)) w
    (hc : ∀ i, ∑ j, c j * foxMatrixPres σ i j =
      quotRingHom ℤ (relSub σ) (fox i w)) b :
    (∑ j, MonoidAlgebra.mapDomainRingHom ℤ ψ (c j) *
      quotRingHom ℤ N (fox b (φ (σ j)))) = quotRingHom ℤ N (fox b (φ w)) := by
  let C := MonoidAlgebra.mapDomainRingHom ℤ ψ
  have hcoeff x :
      C (quotRingHom ℤ (relSub σ) x) =
        quotRingHom ℤ N (MonoidAlgebra.mapDomainRingHom ℤ φ x) := by
    change MonoidAlgebra.mapDomainRingHom ℤ ψ
        (MonoidAlgebra.mapDomainRingHom ℤ (QuotientGroup.mk' (relSub σ)) x) =
      MonoidAlgebra.mapDomainRingHom ℤ (QuotientGroup.mk' N)
        (MonoidAlgebra.mapDomainRingHom ℤ φ x)
    have hh : ψ.comp (QuotientGroup.mk' (relSub σ)) =
        (QuotientGroup.mk' N).comp φ := MonoidHom.ext hψ
    rw [BlockMor.mapDomainRingHom_comp', BlockMor.mapDomainRingHom_comp', hh]
  have hfox v : quotRingHom ℤ N (fox b (φ v)) =
      ∑ i : A, C (quotRingHom ℤ (relSub σ) (fox i v)) *
        quotRingHom ℤ N (fox b (φ (FreeGroup.of i))) := by
    rw [fox_wordHom_chainRule, map_sum]
    exact Finset.sum_congr rfl (fun i _ => by rw [map_mul, hcoeff])
  have hcol j := hfox (σ j)
  rw [hfox]
  simp_rw [hcol, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.sum_mul]
  congr 1
  simpa only [map_mul, map_sum, MonoidHom.comp_apply, C, foxMatrixPres] using congrArg C (hc i)

end FiniteChains

namespace FiniteChains.Davis.Genus

open RACG Mirror Comb PresModel BlockFamily

/-- The genuine marked surface word, prior to any substitution in a core. -/
def markedSpineSurfaceWord n [NeZero n] : FreeGroup (MarkedSpineGen n) :=
  commWord (fun x : Fin n × Bool => FreeGroup.of (Sum.inl x)) (finitePairs n)

/-- Choose the degree-one geometric surface class once in the genuine marked
spine. This choice is independent of the core and all substituted words. -/
def markedSpineFilling (n : ℕ) [NeZero n] :=
  normalizedMarkedSpineFilling n (normalizedSpineReference n)

theorem markedSpineFilling_boundary n [NeZero n] i :
    (∑ m, markedSpineFilling n m * foxMatrixPres (markedSpineBeta n) i m) =
      quotRingHom ℤ (relSub (markedSpineBeta n)) (fox i (markedSpineSurfaceWord n)) := normalizedMarkedSpineFilling_boundary n (normalizedSpineReference n)
    (normalizedSpineReference_boundary n) i

@[simp] theorem markedSpineFilling_named_coeff n [NeZero n] m :
    markedSpineFilling n m =
      MonoidAlgebra.mapDomainRingHom ℤ (spineReorderHom n)
        (normalizedNamedSpineVector n (normalizedSpineReference n) m) :=
  normalizedMarkedSpineFilling_apply n (normalizedSpineReference n) m

variable {α Jr Sx : Type} (ρ : Jr ⊕ Sx → FreeGroup α) (q : Sx → ℕ) [∀ s, NeZero (q s)]
  (u : ∀ s, Fin (q s) × Bool → FreeGroup α)
  (hrho : ∀ s, ρ (Sum.inr s) = commWord (u s) (finitePairs (q s)))

/-- The actual marked receiver in an individual substituted factor. -/
def finiteSpineIndividualMarkedHom (s : Sx) :
    PresGroup (markedSpineBeta (q s)) →*
      IndividualGroup ρ (familyFiniteSpineWordBlock q u) s :=
  markedBlockHom (oneRel ρ s) (fun _ : PUnit => u s)
    (fun _ : PUnit => markedSpineBeta (q s)) PUnit.unit

/-- The actual marked receiver in the simultaneous substituted group. -/
def finiteSpineFamilyMarkedHom (s : Sx) :
    PresGroup (markedSpineBeta (q s)) →*
      PresGroup (substPresF ρ (familyFiniteSpineWordBlock q u)) :=
  markedBlockHom ρ u (fun s => markedSpineBeta (q s)) s

def finiteSpineIndividualFilling (s : Sx) : NamedSpineRel (q s) →₀
    MonoidAlgebra ℤ (IndividualGroup ρ (familyFiniteSpineWordBlock q u) s) :=
  (markedSpineFilling (q s)).mapRange
    (MonoidAlgebra.mapDomainRingHom ℤ (finiteSpineIndividualMarkedHom ρ q u s))
    (map_zero _)

def finiteSpineFamilyFilling (s : Sx) : NamedSpineRel (q s) →₀
    MonoidAlgebra ℤ (PresGroup (substPresF ρ (familyFiniteSpineWordBlock q u))) :=
  (markedSpineFilling (q s)).mapRange
    (MonoidAlgebra.mapDomainRingHom ℤ (finiteSpineFamilyMarkedHom ρ q u s))
    (map_zero _)

include hrho in
theorem finiteSpineFamily_surfaceWord s :
    FreeGroup.map (genEmb s)
      (blockSubst u s
        (markedSpineSurfaceWord (q s))) =
    FreeGroup.map (Sum.inl (β := Σ s, SpinePresentationGen (q s))) (ρ (Sum.inr s)) := by
  have hm : (FreeGroup.map (genEmb s)).comp
      (FreeGroup.map Sum.inl) =
      FreeGroup.map (Sum.inl (α := α) (β := Σ s, SpinePresentationGen (q s))) := by
    apply FreeGroup.ext_hom
    simp [genEmb]
  rw [markedSpineSurfaceWord, map_commWord, map_commWord]
  simp only [blockSubst_of_inl]
  simp_rw [← MonoidHom.comp_apply, hm]
  rw [← map_commWord, hrho]

/-- Actual B1 for the arbitrary genus family, with no geometric hypothesis left. -/
theorem finiteSpineFamilyFilling_isFilling :
    IsFillingFS ρ (familyFiniteSpineWordBlock q u)
      (familyFiniteSpineWordBlock_filled ρ q u hrho)
      (finiteSpineFamilyFilling ρ q u) := by
  have hboundary s i :=
    fox_filling_wordHom (markedSpineBeta (q s))
      (relSub (substPresF ρ (familyFiniteSpineWordBlock q u)))
      ((FreeGroup.map (genEmb s)).comp
        (blockSubst (Zt := fun s => SpinePresentationGen (q s)) u s))
      (finiteSpineFamilyMarkedHom ρ q u s) (fun _ => rfl)
      (markedSpineFilling (q s)) (markedSpineSurfaceWord (q s))
      (markedSpineFilling_boundary (q s)) i
  apply isFillingFS_of_finite_blocks
  · intro s i
    have h := hboundary s (Sum.inl i)
    erw [finiteSpineFamily_surfaceWord ρ q u hrho,
      fox_map Sum.inl Sum.inl_injective, ← coeffF_quotRingHom] at h
    exact h
  · intro s z
    have h := hboundary s (Sum.inr ⟨s, z⟩)
    erw [finiteSpineFamily_surfaceWord ρ q u hrho,
      fox_map_of_not_mem_range Sum.inl fun _ => Sum.inr_ne_inl, map_zero] at h
    exact h

theorem finiteSpineFactor_marked s :
    (finiteSpineFactorToFamily ρ q u hrho s).comp
      (finiteSpineIndividualMarkedHom ρ q u s) = finiteSpineFamilyMarkedHom ρ q u s := by
  apply MonoidHom.ext
  intro x
  induction x using QuotientGroup.induction_on with
  | _ w =>
      change QuotientGroup.mk (FreeGroup.map
        (individualGenEmb (Zt := fun s => SpinePresentationGen (q s)) s)
        (FreeGroup.map (genEmb
          PUnit.unit) (blockSubst (Zt := fun s => SpinePresentationGen (q s)) u s w))) = _
      rw [individualGenEmb_block]
      rfl

/-- The reference family filling is the coefficient image of the individual one. -/
theorem finiteSpineFamilyFilling_coeff s m :
    finiteSpineFamilyFilling ρ q u s m =
      finiteSpineFactorRingHom ρ q u hrho s (finiteSpineIndividualFilling ρ q u s m) := by
  change MonoidAlgebra.mapDomainRingHom ℤ (finiteSpineFamilyMarkedHom ρ q u s)
      (markedSpineFilling (q s) m) =
    MonoidAlgebra.mapDomainRingHom ℤ (finiteSpineFactorToFamily ρ q u hrho s)
      (MonoidAlgebra.mapDomainRingHom ℤ (finiteSpineIndividualMarkedHom ρ q u s)
        (markedSpineFilling (q s) m))
  rw [BlockMor.mapDomainRingHom_comp', finiteSpineFactor_marked]

/-- The actual internal Fox matrix commutes with the individual factor inclusion. -/
theorem finiteSpineFactor_internalMatrix s z
    m :
    foxMatrixPres (substPresF ρ (familyFiniteSpineWordBlock q u))
      (Sum.inr ⟨s, z⟩) (Sum.inr ⟨s, m⟩) =
    finiteSpineFactorRingHom ρ q u hrho s
      (foxMatrixPres (substPresF (oneRel ρ s)
        fun _ : PUnit => familyFiniteSpineWordBlock q u s)
        (Sum.inr ⟨PUnit.unit, z⟩) (Sum.inr ⟨PUnit.unit, m⟩)) := by
  have hf : foxMatrixPres (substPresF ρ (familyFiniteSpineWordBlock q u))
      (Sum.inr ⟨s, z⟩) (Sum.inr ⟨s, m⟩) =
      MonoidAlgebra.mapDomainRingHom ℤ (finiteSpineFamilyMarkedHom ρ q u s)
        (foxMatrixPres (markedSpineBeta (q s)) (Sum.inr z) m) := by
    convert foxMatrix_markedBlock_internal ρ u (fun t => markedSpineBeta (q t)) s z m using 1 <;> rfl
  have hi : foxMatrixPres (substPresF (oneRel ρ s)
      fun _ : PUnit => familyFiniteSpineWordBlock q u s)
      (Sum.inr ⟨PUnit.unit, z⟩) (Sum.inr ⟨PUnit.unit, m⟩) =
      MonoidAlgebra.mapDomainRingHom ℤ (finiteSpineIndividualMarkedHom ρ q u s)
        (foxMatrixPres (markedSpineBeta (q s)) (Sum.inr z) m) := by
    convert foxMatrix_markedBlock_internal (oneRel ρ s)
        (fun _ : PUnit => u s) (fun _ : PUnit => markedSpineBeta (q s))
        PUnit.unit z m using 1 <;> rfl
  rw [hf, hi]
  change _ = MonoidAlgebra.mapDomainRingHom ℤ (finiteSpineFactorToFamily ρ q u hrho s)
    (MonoidAlgebra.mapDomainRingHom ℤ (finiteSpineIndividualMarkedHom ρ q u s) _)
  rw [BlockMor.mapDomainRingHom_comp', finiteSpineFactor_marked]

/-- The remaining geometric statement, over each actual individual substituted
group and with the fixed genuine marked-surface coefficients. -/
def FiniteSpineIndividualB2 :=
  ∀ s (v : NamedSpineRel (q s) →
    MonoidAlgebra ℤ (IndividualGroup ρ (familyFiniteSpineWordBlock q u) s)),
    (∀ z : SpinePresentationGen (q s), ∑ m, v m *
      foxMatrixPres (substPresF (oneRel ρ s)
        fun _ : PUnit => familyFiniteSpineWordBlock q u s)
        (Sum.inr ⟨PUnit.unit, z⟩) (Sum.inr ⟨PUnit.unit, m⟩) = 0) →
    ∃ r, ∀ m, v m = r * finiteSpineIndividualFilling ρ q u s m

include hrho in
/-- Individual B2 implies family B2 through the proved injective factor maps.
No finiteness of the old presentation or of the replaced family is imposed. -/
theorem finiteSpineFamilyB2_of_individual (hB2 : FiniteSpineIndividualB2 ρ q u) :
    BlockSurfaceGeneratesFS ρ (familyFiniteSpineWordBlock q u)
      (finiteSpineFamilyFilling ρ q u) := by
  apply blockSurfaceGeneratesFS_of_finite_blocks
  intro s v hv
  obtain ⟨r, hr⟩ := principal_cycles_baseChange
    (finiteSpineFactorToFamily ρ q u hrho s)
    (finiteSpineFactorToFamily_injective ρ q u hrho s)
    (fun z m => foxMatrixPres (substPresF (oneRel ρ s)
      fun _ => familyFiniteSpineWordBlock q u s)
      (Sum.inr ⟨PUnit.unit, z⟩) (Sum.inr ⟨PUnit.unit, m⟩))
    (finiteSpineIndividualFilling ρ q u s) (hB2 s) v (by
      intro z
      simpa only [finiteSpineFactor_internalMatrix ρ q u hrho,
        finiteSpineFactorRingHom] using hv z)
  refine ⟨r, fun m => ?_⟩
  rw [finiteSpineFamilyFilling_coeff]
  exact hr m

/-- Actual arbitrary-family finite-support generation, with B1 and injection
fully discharged. Only the concrete individual B2 remains as an input. -/
theorem finiteSpineFamily_fsGenerates (hB2 : FiniteSpineIndividualB2 ρ q u)
    x
    (hx : coverSecondBoundary (relSub (substPresF ρ (familyFiniteSpineWordBlock q u)))
      (substPresF ρ (familyFiniteSpineWordBlock q u)) x = 0) :
    x ∈ Submodule.span
      (MonoidAlgebra ℤ (PresGroup (substPresF ρ (familyFiniteSpineWordBlock q u))))
      {v | ∃ y : (Jr ⊕ Sx) →₀ MonoidAlgebra ℤ (PresGroup ρ),
        coverSecondBoundary (relSub ρ) ρ y = 0 ∧
        v = fsCellsF ρ (familyFiniteSpineWordBlock q u)
          (familyFiniteSpineWordBlock_filled ρ q u hrho)
          (finiteSpineFamilyFilling ρ q u) y} :=
  fsGenerates_familySubst ρ (familyFiniteSpineWordBlock q u)
    (familyFiniteSpineWordBlock_filled ρ q u hrho) (finiteSpineFamilyFilling ρ q u)
    (finiteSpineFamilyFilling_isFilling ρ q u hrho)
    (finiteSpineFamilyB2_of_individual ρ q u hrho hB2)
    (familyFiniteSpineWordBlock_injective ρ q u hrho) x hx

end FiniteChains.Davis.Genus

namespace FiniteChains.Comb.ReceivedTree

variable {G H E : Type u} [Group G] [Group H] (φ : G →* H)

/-! Exact sheet and marking coordinates of the normalized reference after
arbitrary substitutions. -/

/-- Changing the receiving group retains each cell coordinate and pushes
forward its full group-ring coefficient, including coincident sheets. -/
theorem cellCoefficient_mapSheets e c :
    cellCoefficient e (Finsupp.mapDomain (fun x : G × E => (φ x.1, x.2)) c) =
      MonoidAlgebra.mapDomainRingHom ℤ φ (cellCoefficient e c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [Finsupp.mapDomain_add, map_add, hc, hd]
  | single x n =>
    obtain ⟨g, j⟩ := x
    erw [Finsupp.mapDomain_single, cellCoefficient_single, cellCoefficient_single]
    by_cases hj : j = e <;> simp_all

theorem cellCoordinates_symm_mapSheets [Fintype E] v :
    (cellCoordinates E).symm (fun e => MonoidAlgebra.mapDomainRingHom ℤ φ (v e)) =
      Finsupp.mapDomain (fun x : G × E => (φ x.1, x.2)) ((cellCoordinates E).symm v) := by
  apply (cellCoordinates E).injective
  funext e
  erw [LinearEquiv.apply_symm_apply, ← cellCoefficient_eq_coordinates,
    cellCoefficient_mapSheets, cellCoefficient_coordinates_symm]

end FiniteChains.Comb.ReceivedTree

namespace FiniteChains.Davis.Genus

section

open RACG Mirror Comb BlockFamily
variable {α Jr S : Type} (ρ : Jr ⊕ S → FreeGroup α) (q : S → ℕ) [∀ s, NeZero (q s)]
  (u : ∀ s, Fin (q s) × Bool → FreeGroup α)

theorem finiteSpineFamilyFilling_named_coeff s m :
    finiteSpineFamilyFilling ρ q u s m =
      MonoidAlgebra.mapDomainRingHom ℤ (familySpineHom ρ q u s)
        (normalizedNamedSpineVector (q s) (normalizedSpineReference (q s)) m) := by
  change MonoidAlgebra.mapDomainRingHom ℤ (finiteSpineFamilyMarkedHom ρ q u s)
    (markedSpineFilling (q s) m) = _
  erw [markedSpineFilling_named_coeff, BlockMor.mapDomainRingHom_comp']
  rfl

theorem finiteSpineFamilyFilling_faceChain s :
    receivedSpineFaceChain ρ q u s (finiteSpineFamilyFilling ρ q u s) =
      Finsupp.mapDomain
        (fun x : PresGroup (namedSpinePresentation (q s)) × SpinePresentationRel (q s) =>
          (familySpineHom ρ q u s x.1, x.2)) (normalizedSpineReference (q s)) := by
  apply (ReceivedTree.cellCoordinates (SpinePresentationRel (q s))).injective
  funext j
  erw [← ReceivedTree.cellCoefficient_eq_coordinates,
    receivedSpineFaceChain_coefficient, ← ReceivedTree.cellCoefficient_eq_coordinates,
    ReceivedTree.cellCoefficient_mapSheets, finiteSpineFamilyFilling_named_coeff]
  rfl

theorem finiteSpineFamilyFilling_markingChain s :
    (ReceivedTree.cellCoordinates (Fin (q s) × Bool)).symm
      (fun i => finiteSpineFamilyFilling ρ q u s (Sum.inr i)) =
      Finsupp.mapDomain
        (fun x : PresGroup (namedSpinePresentation (q s)) × (Fin (q s) × Bool) =>
          (familySpineHom ρ q u s x.1, x.2)) (universalReferenceMarkingCoefficients (q s)) := by
  simp only [finiteSpineFamilyFilling_named_coeff, normalizedNamedSpineVector, Sum.elim_inr]
  exact ReceivedTree.cellCoordinates_symm_mapSheets (familySpineHom ρ q u s)
    (namedSpineSurfaceMarkingCoefficient (q s))

end

open RACG Mirror Comb PresModel BlockFamily
variable {α Jr : Type} (ρ : Jr ⊕ PUnit.{1} → FreeGroup α) (q : ℕ) [NeZero q]
  (u : Fin q × Bool → FreeGroup α)

/-! The fixed normalized reference in one actual substituted spine, and its
compatibility with the arbitrary-family reference. -/

def singleFiniteSpineReference : NamedSpineRel q →₀
    MonoidAlgebra ℤ (PresGroup (substPresF ρ (finiteSpineWordBlock q u))) :=
  finiteSpineFamilyFilling ρ (fun _ : PUnit => q) (fun _ => u) PUnit.unit

theorem singleFiniteSpineReference_internal
    (hrho : ρ (Sum.inr PUnit.unit) = commWord u (finitePairs q))
    z :
    (∑ m, singleFiniteSpineReference ρ q u m *
      foxMatrixPres (substPresF ρ (finiteSpineWordBlock q u))
        (Sum.inr ⟨PUnit.unit, z⟩) (Sum.inr ⟨PUnit.unit, m⟩)) = 0 := by
  letI : DecidableEq PUnit.{1} := Classical.decEq _
  have h := (finiteSpineFamilyFilling_isFilling ρ
    (fun _ : PUnit => q) (fun _ => u) fun s => by cases s; exact hrho).internal
      PUnit.unit z
  rw [Finsupp.sum_fintype _ _ fun _ => zero_mul _] at h
  have hwords : familyFiniteSpineWordBlock (fun _ : PUnit => q) (fun _ => u) =
      finiteSpineWordBlock q u := by
    funext s
    cases s
    rfl
  with_reducible
    convert h using 1
    apply Finset.sum_congr rfl
    intro m hm
    congr 2
    all_goals first
      | exact Subsingleton.elim ..
      | (unfold singleFiniteSpineReference; rfl)
      | exact (congrArg (substPresF ρ) hwords).symm
      | exact congrArg (fun r => NamedSpineRel q →₀ MonoidAlgebra ℤ (PresGroup r))
          (congrArg (substPresF ρ) hwords).symm
      | exact congrArg (fun r => fun _ : NamedSpineRel q => MonoidAlgebra ℤ (PresGroup r))
          (congrArg (substPresF ρ) hwords).symm

theorem singleFiniteSpineReference_faceChain :
    receivedSpineFaceChain ρ (fun _ : PUnit => q) (fun _ => u) PUnit.unit
      (singleFiniteSpineReference ρ q u) =
    Finsupp.mapDomain
      (fun x : PresGroup (namedSpinePresentation q) × SpinePresentationRel q =>
        (familySpineHom ρ (fun _ : PUnit => q) (fun _ => u) PUnit.unit x.1, x.2))
      (normalizedSpineReference q) :=
  finiteSpineFamilyFilling_faceChain ρ (fun _ : PUnit => q) (fun _ => u) PUnit.unit

theorem singleFiniteSpineReference_markingChain :
    (ReceivedTree.cellCoordinates (Fin q × Bool)).symm
      (fun i => singleFiniteSpineReference ρ q u (Sum.inr i)) =
    Finsupp.mapDomain
      (fun x : PresGroup (namedSpinePresentation q) × (Fin q × Bool) =>
        (familySpineHom ρ (fun _ : PUnit => q) (fun _ => u) PUnit.unit x.1, x.2))
      (universalReferenceMarkingCoefficients q) :=
  finiteSpineFamilyFilling_markingChain ρ (fun _ : PUnit => q) (fun _ => u) PUnit.unit

variable {S : Type} (σ : Jr ⊕ S → FreeGroup α) (qs : S → ℕ) [∀ s, NeZero (qs s)]
  (us : ∀ s, Fin (qs s) × Bool → FreeGroup α) in
theorem singleFiniteSpineReference_oneRel s :
    singleFiniteSpineReference (oneRel σ s) (qs s) (us s) =
      finiteSpineIndividualFilling σ qs us s := rfl

end FiniteChains.Davis.Genus

namespace FiniteChains.Comb

variable {K X Y : Complex2.{u}}

theorem univLiftV_extendList (f : Hom X Y) a
    v {p : List (X.E × Bool)} {b : X.V}
    (hp : IsPath X.src X.tgt p (endV v) b) :
    univLiftV a f (extendList p v) =
      extendList (mapPath f p) (univLiftV a f v) := by
  induction p generalizing v with
  | nil => rfl
  | cons e p ih =>
      have htail : IsPath X.src X.tgt p (endV (extend e v)) b := by
        simp_all [endV_extend]
      change univLiftV a f (extendList p (extend e v)) =
        extendList (mapPath f p) (extend (f.onE e.1, e.2) (univLiftV a f v))
      simp_all [univLiftV_extend]

theorem SpanningTree.univLiftV_mappedTreeReference (T : SpanningTree K)
    f (j : Hom X Y) a :
    univLiftV (f.onV T.root) j (T.mappedTreeReference f a) =
      T.mappedTreeReference (j.comp f) a := by
  rw [SpanningTree.mappedTreeReference,
    univLiftV_extendList j (f.onV T.root) (UV.base X (f.onV T.root))
      (isPath_mapPath f (T.treePath_isPath a))]
  change extendList (mapPath j (mapPath f (T.treePath a))) (UV.base ..) =
    extendList (mapPath (j.comp f) (T.treePath a)) (UV.base ..)
  rw [mapPath_comp]

end FiniteChains.Comb

namespace FiniteChains.Davis.Genus

open RACG Mirror Comb PresModel BlockFamily Nerve
variable {α Jr : Type} (ρ : Jr ⊕ PUnit.{1} → FreeGroup α) (q : ℕ) [NeZero q]
  (u : Fin q × Bool → FreeGroup α) (hrho : ρ (Sum.inr PUnit.unit) = commWord u (finitePairs q))

/-- Equality on the entire named source group follows from the already
proved compatibility on the surjective tree-presentation inclusion. -/
theorem universalSpineOldReceiver_to_single_old
    g :
    finiteSpineOldRootReceiver q ρ u hrho (singleSpineNamedReceiver ρ q u g) =
      pi1Map (oldIntoNamedQuotient q ρ u) (universalSpineOldBase q)
        (universalSpineOldReceiver q g) := by
  obtain ⟨z, rfl⟩ := (namedSpineGroupEquiv q).surjective g
  have h₁ := DFunLike.congr_fun (finiteSpineOldRootReceiver_compatible q ρ u hrho) z
  have h₂ := DFunLike.congr_fun (universalSpineOldReceiver_compatible q) z
  calc
    _ = pi1Map (markedSpineToNamedQuotient q ρ u) (markedSpineTree q).root
        (SpanningTree.presToPi1 (markedSpineTree q) z) := h₁
    _ = pi1Map (oldIntoNamedQuotient q ρ u) (universalSpineOldBase q)
        (pi1Map (universalSpineToOld q) (markedSpineTree q).root
          (SpanningTree.presToPi1 (markedSpineTree q) z)) :=
      pi1Map_comp_apply (universalSpineToOld q) (oldIntoNamedQuotient q ρ u)
        (markedSpineTree q).root _
    _ = _ := congrArg (pi1Map (oldIntoNamedQuotient q ρ u) (universalSpineOldBase q)) h₂.symm

def universalReceivedSpineToSingle :=
  ReceivedTree.changeGroup (markedSpineTree q) (universalSpineWordReceiver q)
    (singleSpineNamedReceiver ρ q u)

theorem universalNamedSpineComparison_vertex_factor
    g a :
    (receivedSpineToQuotient q ρ u hrho).onV (singleSpineNamedReceiver ρ q u g, a) =
      (universalOldToNamedQuotient ρ q u).onV
        ((universalNamedSpineComparison q).onV (g, a)) := by
  have he : univLiftV (universalSpineOldBase q) (oldIntoNamedQuotient q ρ u)
      (ReceivedTree.receiverVertex (markedSpineTree q) (universalSpineToOld q)
        (universalSpineOldReceiver q) g a) =
      ReceivedTree.receiverVertex (markedSpineTree q) (markedSpineToNamedQuotient q ρ u)
        (finiteSpineOldRootReceiver q ρ u hrho) (singleSpineNamedReceiver ρ q u g) a := by
    rw [ReceivedTree.receiverVertex, univLiftV_deckV,
      SpanningTree.univLiftV_mappedTreeReference,
      ← universalSpineOldReceiver_to_single_old]
    rfl
  exact congrArg (pathTransportV (spineQuotientCylinderPath_isPath q ρ u)) he.symm

/-- The square consists of actual cellular maps, before taking chains. -/
theorem universalNamedSpineComparison_square :
    (receivedSpineToQuotient q ρ u hrho).comp (universalReceivedSpineToSingle ρ q u) =
      (universalOldToNamedQuotient ρ q u).comp (universalNamedSpineComparison q) := by
  apply Hom.ext'
  · funext x
    exact universalNamedSpineComparison_vertex_factor ρ q u hrho x.1 x.2
  · funext e
    apply Subtype.ext
    exact Prod.ext (universalNamedSpineComparison_vertex_factor ρ q u hrho e.1 _ ) rfl
  · funext t
    apply Subtype.ext
    exact Prod.ext (universalNamedSpineComparison_vertex_factor ρ q u hrho t.1 _ ) rfl

theorem universalNamedSpineComparison_chain2_factor
    c :
    chain2 (receivedSpineToQuotient q ρ u hrho)
      (Finsupp.mapDomain (fun x : PresGroup (namedSpinePresentation q) × SpinePresentationRel q =>
        (singleSpineNamedReceiver ρ q u x.1, x.2)) c) =
      chain2 (universalOldToNamedQuotient ρ q u) (chain2 (universalNamedSpineComparison q) c) := by
  change chain2 (receivedSpineToQuotient q ρ u hrho)
    (chain2 (universalReceivedSpineToSingle ρ q u) c) = _
  erw [← chain2_comp_apply, universalNamedSpineComparison_square, chain2_comp_apply]

theorem universalOldToNamedQuotient_deckV
    g
    v :
    (universalOldToNamedQuotient ρ q u).onV (deckV (universalSpineOldReceiver q g) v) =
      deckV (finiteSpineToQuotient ρ q u hrho (singleSpineNamedReceiver ρ q u g))
        ((universalOldToNamedQuotient ρ q u).onV v) := by
  change (uCoverPathTransport (spineQuotientCylinderPath_isPath q ρ u)).onV
    (univLiftV (universalSpineOldBase q) (oldIntoNamedQuotient q ρ u)
      (deckV (universalSpineOldReceiver q g) v)) = _
  rw [univLiftV_deckV, uCoverPathTransport_deckV,
    ← universalSpineOldReceiver_to_single_old]
  erw [pi1Conj_cancel_reverse]
  rfl

theorem universalOldToNamedQuotient_deckF
    g
    t :
    (universalOldToNamedQuotient ρ q u).onF (deckF (universalSpineOldReceiver q g) t) =
      deckF (finiteSpineToQuotient ρ q u hrho (singleSpineNamedReceiver ρ q u g))
        ((universalOldToNamedQuotient ρ q u).onF t) := by
  apply Subtype.ext
  exact Prod.ext (universalOldToNamedQuotient_deckV ρ q u hrho g t.1.1) rfl

theorem universalOldToNamedQuotient_chain2_deck
    g
    c :
    chain2 (universalOldToNamedQuotient ρ q u)
      ((univDeck (spineOldCx q) (universalSpineOldBase q)).faceChains
        (universalSpineOldReceiver q g) c) =
      (univDeck (orderCx (namedQuotientPos ρ q u)) (namedQuotientBase ρ q u)).faceChains
        (finiteSpineToQuotient ρ q u hrho (singleSpineNamedReceiver ρ q u g))
        (chain2 (universalOldToNamedQuotient ρ q u) c) := by
  change Finsupp.mapDomain (universalOldToNamedQuotient ρ q u).onF
      (Finsupp.mapDomain (deckF (universalSpineOldReceiver q g)) c) =
    Finsupp.mapDomain _ (Finsupp.mapDomain (universalOldToNamedQuotient ρ q u).onF c)
  rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  congr 1
  funext t
  exact universalOldToNamedQuotient_deckF ρ q u hrho g t

theorem universalOldToNamedQuotient_baseTransport_vertex
    v :
    (universalOldToNamedQuotient ρ q u).onV ((universalOldBaseTransport q).onV v) =
      (oldCoverToNamedQuotient q ρ u).onV v := by
  induction v using UV.ind <;> rfl

theorem universalOldToNamedQuotient_baseTransport_square :
    (universalOldToNamedQuotient ρ q u).comp (universalOldBaseTransport q) =
      oldCoverToNamedQuotient q ρ u := by
  apply Hom.ext'
  · funext v
    exact universalOldToNamedQuotient_baseTransport_vertex ρ q u v
  · funext e
    apply Subtype.ext
    exact Prod.ext (universalOldToNamedQuotient_baseTransport_vertex ρ q u e.1.1) rfl
  · funext t
    apply Subtype.ext
    exact Prod.ext (universalOldToNamedQuotient_baseTransport_vertex ρ q u t.1.1) rfl

/-- The correction uses exactly the same old-cell filling after substitution. -/
theorem universalOldMarkingCorrection_factor
    g i :
    chain2 (universalOldToNamedQuotient ρ q u) (universalOldMarkingCorrection q g i) =
      quotientMarkingCorrection q ρ u hrho (singleSpineNamedReceiver ρ q u g) i := by
  rw [universalOldMarkingCorrection, universalOldToNamedQuotient_chain2_deck,
    ← chain2_comp_apply, universalOldToNamedQuotient_baseTransport_square]
  rfl

theorem universalOldMarkingCorrections_factor
    c :
    chain2 (universalOldToNamedQuotient ρ q u) (universalOldMarkingCorrections q c) =
      quotientMarkingCorrections q ρ u hrho
        (Finsupp.mapDomain (fun x : PresGroup (namedSpinePresentation q) × (Fin q × Bool) =>
          (singleSpineNamedReceiver ρ q u x.1, x.2)) c) := by
  induction c using Finsupp.induction_linear <;> simp_all [universalOldMarkingCorrections, universalOldMarkingCorrection_factor, quotientMarkingCorrections]

theorem singleFiniteSpineReference_corrected_chain :
    quotientCorrectedRelativeChain q ρ u hrho (singleFiniteSpineReference ρ q u) =
      chain2 (universalOldToNamedQuotient ρ q u)
        (chain2 (universalNamedSpineComparison q) (normalizedSpineReference q) -
          universalOldMarkingCorrections q (universalReferenceMarkingCoefficients q)) := by
  erw [quotientCorrectedRelativeChain, singleFiniteSpineReference_faceChain,
    singleFiniteSpineReference_markingChain, map_sub]
  rw [show chain2 (receivedSpineToQuotient q ρ u hrho)
      (Finsupp.mapDomain (fun x : PresGroup (namedSpinePresentation q) × SpinePresentationRel q =>
        (familySpineHom ρ (fun _ : PUnit => q) (fun _ => u) PUnit.unit x.1, x.2))
        (normalizedSpineReference q)) =
      chain2 (universalOldToNamedQuotient ρ q u)
        (chain2 (universalNamedSpineComparison q) (normalizedSpineReference q)) from
      universalNamedSpineComparison_chain2_factor ρ q u hrho _]
  rw [universalOldMarkingCorrections_factor]
  rfl

/-- The actual canonical coefficient vector has the actual degree-one
attaching reference modulo a genuine old three-boundary. -/
theorem singleFiniteSpineReference_corrected_geometry :
    ∃ y ∈ IncOn fun p => InQOld (uOrderEnd p),
      quotientCorrectedRelativeNerveChain q ρ u hrho (singleFiniteSpineReference ρ q u) =
        cmap Subtype.val (transportedUniversalPolygonAttachingChain ρ q u) + Nerve.bdry y := by
  have h := universalOldToNamedQuotient_polygon_reference ρ q u
    (chain2 (universalNamedSpineComparison q) (normalizedSpineReference q) -
      universalOldMarkingCorrections q (universalReferenceMarkingCoefficients q))
    (normalizedSpineReference_corrected_geometry q)
  simp_all [quotientCorrectedRelativeNerveChain, singleFiniteSpineReference_corrected_chain]

/-! B2 for the actual finite genus spine, and its arbitrary-family
finite-support consequence. All geometric reference hypotheses are discharged
by the explicitly constructed pre-substitution degree-one polygon.

This file does not assert the original topological MainClaim. -/

include hrho in
/-- Actual single-block B2. The only premise on the arbitrary vector is
the original internal Fox-boundary equation, over the original substituted
group ring. No receiver, degree, comparison, or reference assumption remains. -/
theorem finiteSpineActualB2
    (β : NamedSpineRel q → MonoidAlgebra ℤ
      (PresGroup (substPresF ρ (finiteSpineWordBlock q u))))
    (hβ : ∀ z : SpinePresentationGen q,
      (∑ m, β m * foxMatrixPres (substPresF ρ (finiteSpineWordBlock q u))
        (Sum.inr ⟨PUnit.unit, z⟩) (Sum.inr ⟨PUnit.unit, m⟩)) = 0) :
    ∃ a : MonoidAlgebra ℤ (PresGroup (substPresF ρ (finiteSpineWordBlock q u))),
      ∀ m, β m = a * singleFiniteSpineReference ρ q u m := by
  obtain ⟨y, hy, hreference⟩ := singleFiniteSpineReference_corrected_geometry ρ q u hrho
  exact finiteSpine_polygon_reference_generates q ρ u hrho
    (singleFiniteSpineReference ρ q u) (singleFiniteSpineReference_internal ρ q u hrho)
    (transportedUniversalPolygonAttachingChain ρ q u)
    (transportedUniversalPolygonAttachingChain_mem_inc ρ q u)
    (transportedUniversalPolygonAttachingChain_degree ρ q u)
    y hy hreference (transportedUniversalPolygonPole ρ q u)
    (transportedUniversalPolygonAttachingChain_normalized ρ q u) β hβ

variable {S : Type} (σ : Jr ⊕ S → FreeGroup α) (qs : S → ℕ) [∀ s, NeZero (qs s)]
  (us : ∀ s, Fin (qs s) × Bool → FreeGroup α)
  (hσ : ∀ s, σ (Sum.inr s) = commWord (us s) (finitePairs (qs s)))

include hσ in
/-- The concrete individual input required by the already constructed
arbitrary-family base-change theorem, now with every geometric input proved. -/
theorem finiteSpineIndividualB2_actual : FiniteSpineIndividualB2 σ qs us := by
  intro s β hβ
  have h := finiteSpineActualB2 (oneRel σ s) (qs s) (us s) (hσ s) β hβ
  assumption

/-- Actual finite-support cycle generation for simultaneous substitution.
The former individual-B2 assumption is discharged by the genus geometry. -/
theorem finiteSpineFamily_fsGenerates_actual
    x
    (hx : coverSecondBoundary (relSub (substPresF σ (familyFiniteSpineWordBlock qs us)))
      (substPresF σ (familyFiniteSpineWordBlock qs us)) x = 0) :
    x ∈ Submodule.span
      (MonoidAlgebra ℤ (PresGroup (substPresF σ (familyFiniteSpineWordBlock qs us))))
      {v | ∃ y : (Jr ⊕ S) →₀ MonoidAlgebra ℤ (PresGroup σ),
        coverSecondBoundary (relSub σ) σ y = 0 ∧
        v = fsCellsF σ (familyFiniteSpineWordBlock qs us)
          (familyFiniteSpineWordBlock_filled σ qs us hσ)
          (finiteSpineFamilyFilling σ qs us) y} :=
  finiteSpineFamily_fsGenerates σ qs us hσ (finiteSpineIndividualB2_actual σ qs us hσ) x hx

end FiniteChains.Davis.Genus

namespace FiniteChains.BlockFamily

variable {α Jr S : Type u} {Z M : S → Type u} [DecidableEq α] [DecidableEq S]
  [∀ s, DecidableEq (Z s)] (ρ : Jr ⊕ S → FreeGroup α) (b : ∀ s, M s → FreeGroup (α ⊕ Z s))
  (hfill : FilledF ρ b) (c : ∀ s, M s →₀ MonoidAlgebra ℤ (PresGroup (substPresF ρ b)))

/-! The actual genus-block operation as a supported structural map. -/

/-- The finite-support structural map of an arbitrary simultaneous block
replacement, with exactly the original coefficient map and surface fillings. -/
def substMorFS (hc : IsFillingFS ρ b hfill c) : PresMorFS ρ (substPresF ρ b) where
  hom := substHomF ρ b hfill
  cells := fsCellsF ρ b hfill c
  cells_add := by
    intro y z
    ext k : 1
    exact congrFun (cellsF_add ρ b hfill (fun s => c s) y z) k
  cells_smul := by
    intro a y
    ext k : 1
    exact congrFun (cellsF_smul ρ b hfill (fun s => c s) a y) k
  cells_cycle := by
    intro y hy
    change coverSecondBoundary _ _ (fsCellsF ρ b hfill c y) = 0
    rw [fsCellsF_boundary ρ b hfill c hc y, hy]
    simp
  cells_aug := by
    intro y hy k
    change augPres (substPresF ρ b) (cellsF ρ b hfill (fun s => c s) y k) = 0
    exact augPres_cellsF_eq_zero hy k

/-- The structural map preserves the retained two-cells exactly, including
their actual coefficients in the new group ring. -/
theorem substMorFS_retained hc
    j a :
    (substMorFS ρ b hfill c hc).cells (Finsupp.single (Sum.inl j) a) =
      Finsupp.single (Sum.inl j) (coeffF ρ b hfill a) := by
  ext k : 1
  cases k with
  | inl k =>
      change coeffF ρ b hfill (Finsupp.single (Sum.inl j) a (Sum.inl k)) = _
      by_cases h : k = j <;> simp_all
  | inr p =>
      change coeffF ρ b hfill (Finsupp.single (Sum.inl j) a (Sum.inr p.1)) *
        c p.1 p.2 = _
      simp

end FiniteChains.BlockFamily

namespace FiniteChains.Davis.Genus

open BlockFamily
variable {α Jr S : Type} (σ : Jr ⊕ S → FreeGroup α) (q : S → ℕ) [∀ s, NeZero (q s)]
  (u : ∀ s, Fin (q s) × Bool → FreeGroup α)
  (hσ : ∀ s, σ (Sum.inr s) = commWord (u s) (finitePairs (q s)))

/-- Rule 3 with all its geometric inputs supplied, including for an
infinite family over an infinite fixed core. -/
def finiteSpineFamilyStructuralMap :=
  substMorFS σ (familyFiniteSpineWordBlock q u)
    (familyFiniteSpineWordBlock_filled σ q u hσ)
    (finiteSpineFamilyFilling σ q u)
    (finiteSpineFamilyFilling_isFilling σ q u hσ)

/-- Actual equation (3.3) for the simultaneous genus replacement. -/
theorem finiteSpineFamilyStructuralMap_generates :
    FSGenerates (finiteSpineFamilyStructuralMap σ q u hσ) := fun y hy => finiteSpineFamily_fsGenerates_actual σ q u hσ y hy

/-- On a retained core two-cell the structural map is literally the
labelled inclusion with its induced change of group-ring coefficients. -/
theorem finiteSpineFamilyStructuralMap_core_cell
    j a :
    (finiteSpineFamilyStructuralMap σ q u hσ).cells
        (Finsupp.single (Sum.inl j) a) =
      Finsupp.single (Sum.inl j)
        (MonoidAlgebra.mapDomainRingHom ℤ
          (finiteSpineFamilyStructuralMap σ q u hσ).hom a) :=
  substMorFS_retained σ (familyFiniteSpineWordBlock q u)
    (familyFiniteSpineWordBlock_filled σ q u hσ)
    (finiteSpineFamilyFilling σ q u)
    (finiteSpineFamilyFilling_isFilling σ q u hσ) j a

end FiniteChains.Davis.Genus
