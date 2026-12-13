module

public import RequestProject.AlgebraicChains
public import RequestProject.SpineGeneration

@[expose] public section

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v
open scoped Classical

namespace FiniteChains

open scoped commutatorElement
variable {A J B K : Type v} [dA : DecidableEq A] [dB : DecidableEq B] {ρ : J → FreeGroup A}
  {τ : K → FreeGroup B}

/-! A simultaneous labelled relative normal form.

The core relators are retained. Each extra generator is replaced by its own
pair commutator, and each extra relator is corrected using a finite product
of core relators. Correction and surface choices belong to the ambient
relator label, so restricting a stage never repeats a choice. -/

/-- Changing the equality decision procedures preserves the actual group and cell maps. -/
def PresMorFS.redecide (f : PresMorFS ρ τ) dA' dB' :
    @PresMorFS A J B K dA' dB' ρ τ where
  hom := @PresMorFS.hom A J B K dA dB ρ τ f
  cells := @PresMorFS.cells A J B K dA dB ρ τ f
  cells_add := @PresMorFS.cells_add A J B K dA dB ρ τ f
  cells_smul := @PresMorFS.cells_smul A J B K dA dB ρ τ f
  cells_cycle := by
    have hA : dA' = dA := Subsingleton.elim ..
    have hB : dB' = dB := Subsingleton.elim ..
    subst dA'
    subst dB'
    exact f.cells_cycle
  cells_aug := @PresMorFS.cells_aug A J B K dA dB ρ τ f

theorem FSGenerates.redecide {f : PresMorFS ρ τ} (hf : FSGenerates f)
    dA' dB' :
    @FSGenerates A J B K dA' dB' ρ τ
      (@PresMorFS.redecide A J B K dA dB ρ τ f dA' dB') := by
  have hA : dA' = dA := Subsingleton.elim ..
  have hB : dB' = dB := Subsingleton.elim ..
  subst dA'
  subst dB'
  exact hf

end FiniteChains

namespace FiniteChains.RelativeNormalForm

section

open scoped commutatorElement
open Davis Davis.Genus BlockFamily
variable {A C Z S : Type}

/-- All positive stages use these shared ambient pairs. -/
abbrev PairGen (A Z : Type) := A ⊕ (Z × Bool)

def forgetExtra : FreeGroup (A ⊕ Z) →* FreeGroup A :=
  FreeGroup.lift (Sum.elim FreeGroup.of fun _ => 1)

def pairSubstitution : FreeGroup (A ⊕ Z) →* FreeGroup (PairGen A Z) :=
  FreeGroup.lift (Sum.elim (fun a => FreeGroup.of (Sum.inl a))
    fun z => ⁅FreeGroup.of (Sum.inr (α := A) (z, false)),
      FreeGroup.of (Sum.inr (z, true))⁆)

@[simp] theorem forgetExtra_core (a : A) :
    forgetExtra (FreeGroup.of (Sum.inl (β := Z) a)) = FreeGroup.of a := by
  simp [forgetExtra]

@[simp] theorem forgetExtra_extra (z : Z) :
    forgetExtra (FreeGroup.of (Sum.inr (α := A) z)) = 1 := by
  simp [forgetExtra]

@[simp] theorem pairSubstitution_core (a : A) :
    pairSubstitution (FreeGroup.of (Sum.inl (β := Z) a)) =
      FreeGroup.of (Sum.inl a) := by
  simp [pairSubstitution]

@[simp] theorem pairSubstitution_extra (z : Z) :
    pairSubstitution (FreeGroup.of (Sum.inr z)) =
      ⁅FreeGroup.of (Sum.inr (α := A) (z, false)),
        FreeGroup.of (Sum.inr (α := A) (z, true))⁆ := by
  simp [pairSubstitution]

@[simp] theorem forgetExtra_map_core (w : FreeGroup A) :
    forgetExtra (FreeGroup.map (Sum.inl (β := Z)) w) = w := by
  have h : (forgetExtra (Z := Z)).comp (FreeGroup.map Sum.inl) =
      MonoidHom.id (FreeGroup A) := by
    apply FreeGroup.ext_hom
    intro a
    simp
  exact congrArg (fun f : FreeGroup A →* FreeGroup A => f w) h

@[simp] theorem pairSubstitution_map_core (w : FreeGroup A) :
    pairSubstitution (FreeGroup.map (Sum.inl (β := Z)) w) =
      FreeGroup.map Sum.inl w := by
  have h : (pairSubstitution (A := A) (Z := Z)).comp (FreeGroup.map Sum.inl) =
      FreeGroup.map Sum.inl := by
    apply FreeGroup.ext_hom
    intro a
    simp
  exact congrArg (fun f : FreeGroup A →* FreeGroup (PairGen A Z) => f w) h

/-- Rule 1 leaves the core exponent sums unchanged and annihilates every
extra exponent sum. -/
theorem pairSubstitution_exp_core (w : FreeGroup (A ⊕ Z)) a :
    expSum (Sum.inl a) (pairSubstitution w) = expSum a (forgetExtra w) := by
  have h : (expSum (Sum.inl (β := Z × Bool) a)).comp pairSubstitution =
      (expSum a).comp forgetExtra := by
    aesop
  exact congrArg (fun f : FreeGroup (A ⊕ Z) →* Multiplicative ℤ => f w) h

theorem pairSubstitution_exp_pair (w : FreeGroup (A ⊕ Z)) z :
    expSum (Sum.inr z) (pairSubstitution w) = 1 := by
  have h : (expSum (Sum.inr (α := A) z)).comp pairSubstitution =
      1 := by
    apply FreeGroup.ext_hom
    intro x
    cases x with
    | inl x => simp [expSum]
    | inr x =>
        simp only [MonoidHom.comp_apply, pairSubstitution_extra,
          MonoidHom.one_apply, map_commutatorElement]
        exact commutatorElement_eq_one_iff_commute.mpr (Commute.all ..)
  exact congrArg (fun f : FreeGroup (A ⊕ Z) →* Multiplicative ℤ => f w) h

variable (core : C → FreeGroup A) (hcore : Function.Surjective (expMatrix core))

/-- The correction is a finite core chain, chosen once for its ambient word. -/
def correctionCoefficients (w : FreeGroup (A ⊕ Z)) :=
  Classical.choose (exists_correction core (forgetExtra w) hcore)

theorem correctionCoefficients_spec (w : FreeGroup (A ⊕ Z)) :
    expVec (forgetExtra w * correctionWord core (correctionCoefficients core hcore w)) = 0 :=
  Classical.choose_spec (exists_correction core (forgetExtra w) hcore)

/-- Rule 2 is a product with actual retained core relators. -/
def correctedWord (w : FreeGroup (A ⊕ Z)) :=
  w * FreeGroup.map Sum.inl (correctionWord core (correctionCoefficients core hcore w))

/-- The result of simultaneous rules 1 and 2, before genus replacement. -/
def normalizedWord (w : FreeGroup (A ⊕ Z)) :=
  pairSubstitution (correctedWord core hcore w)

theorem normalizedWord_eq (w : FreeGroup (A ⊕ Z)) :
    normalizedWord core hcore w = pairSubstitution w *
      FreeGroup.map Sum.inl (correctionWord core (correctionCoefficients core hcore w)) := by
  simp [normalizedWord, correctedWord, pairSubstitution_map_core]

theorem normalizedWord_exp_zero w (i : PairGen A Z) :
    Multiplicative.toAdd (expSum i (normalizedWord core hcore w)) = 0 := by
  cases i with
  | inl a =>
      rw [normalizedWord, pairSubstitution_exp_core]
      have h := congrArg (fun v : A →₀ ℤ => v a) (correctionCoefficients_spec core hcore w)
      simpa only [expVec_apply, correctedWord, map_mul, forgetExtra_map_core,
        Finsupp.zero_apply] using h
  | inr z =>
      rw [normalizedWord, pairSubstitution_exp_pair]
      rfl

/-- Surface data is constructed from the normalized word; it is not a
hypothesis on the relative presentation. -/
structure SurfaceChoice (w : FreeGroup (PairGen A Z)) where
  genus : ℕ
  genus_ge_two : 2 ≤ genus
  loops : Fin genus × Bool → FreeGroup (PairGen A Z)
  word : w = commWord loops (finitePairs genus)

theorem surfaceChoice_exists (w : FreeGroup (A ⊕ Z)) :
    Nonempty (SurfaceChoice (normalizedWord core hcore w)) := by
  obtain ⟨q, a, b, hq, hword⟩ := exists_commutator_factorization
    (normalizedWord core hcore w) (normalizedWord_exp_zero core hcore w)
  refine ⟨⟨q, hq, (fun x => if x.2 then b x.1 else a x.1), ?_⟩⟩
  rw [hword]
  simp only [commWord, finitePairs, List.map_map, List.ofFn_eq_map,
    commutatorElement_def]
  rfl

def surfaceChoice (w : FreeGroup (A ⊕ Z)) :=
  Classical.choice (surfaceChoice_exists core hcore w)

variable (extra : S → FreeGroup (A ⊕ Z))

def normalizedGenus s := (surfaceChoice core hcore (extra s)).genus

instance normalizedGenus_neZero s : NeZero (normalizedGenus core hcore extra s) :=
  ⟨by have h := (surfaceChoice core hcore (extra s)).genus_ge_two
      change (surfaceChoice core hcore (extra s)).genus ≠ 0
      omega⟩

def normalizedLoops s :=
  (surfaceChoice core hcore (extra s)).loops

def beforeCorrection :=
  Sum.elim (fun c => FreeGroup.map Sum.inl (core c))
    fun s => pairSubstitution (extra s)

def normalizedPresentation :=
  Sum.elim (fun c => FreeGroup.map Sum.inl (core c))
    fun s => normalizedWord core hcore (extra s)

theorem normalizedPresentation_surface s :
    normalizedPresentation core hcore extra (Sum.inr s) =
      commWord (normalizedLoops core hcore extra s)
        (finitePairs (normalizedGenus core hcore extra s)) :=
  (surfaceChoice core hcore (extra s)).word

/-- Every correction belongs to the normal subgroup of retained core
relators, for arbitrary cardinalities of the core and the extra family. -/
theorem coreCorrection_mem (N : Subgroup (FreeGroup (PairGen A Z)))
    (hN : ∀ c, FreeGroup.map Sum.inl (core c) ∈ N)
    v :
    FreeGroup.map Sum.inl (correctionWord core v) ∈ N := by
  rw [correctionWord, map_list_prod, List.map_map]
  refine Subgroup.list_prod_mem _ ?_
  intro x hx
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp hx
  simpa using N.zpow_mem (hN c) (v c)

/-- Simultaneous rule 2 does not change the presented group. No ordering
or enumeration of the entire (possibly infinite) extra family is used. -/
theorem relSub_normalizedPresentation :
    relSub (normalizedPresentation core hcore extra) =
      relSub (beforeCorrection core extra) := by
  apply le_antisymm
  · refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨c | s, rfl⟩
    · exact Subgroup.subset_normalClosure ⟨Sum.inl c, rfl⟩
    · change normalizedWord core hcore (extra s) ∈ _
      rw [normalizedWord_eq]
      exact Subgroup.mul_mem _
        (Subgroup.subset_normalClosure ⟨Sum.inr s, rfl⟩)
        (coreCorrection_mem core (relSub (beforeCorrection core extra)) (fun c =>
          Subgroup.subset_normalClosure ⟨Sum.inl c, rfl⟩) _)
  · refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨c | s, rfl⟩
    · exact Subgroup.subset_normalClosure ⟨Sum.inl c, rfl⟩
    · have hw : normalizedWord core hcore (extra s) ∈
          relSub (normalizedPresentation core hcore extra) :=
          Subgroup.subset_normalClosure ⟨Sum.inr s, rfl⟩
      have hc := coreCorrection_mem core
        (relSub (normalizedPresentation core hcore extra))
        (fun c => Subgroup.subset_normalClosure ⟨Sum.inl c, rfl⟩)
        (correctionCoefficients core hcore (extra s))
      rw [normalizedWord_eq] at hw
      exact (Subgroup.mul_mem_cancel_right _ hc).mp hw

/-- The final actual genus replacement of the normalized relative presentation. -/
def blockPresentation :=
  substPresF (normalizedPresentation core hcore extra)
    (familyFiniteSpineWordBlock (normalizedGenus core hcore extra)
      (normalizedLoops core hcore extra))

/-- The input word equality for the actual B1/B2 construction has been
derived from acyclicity of the core, not assumed of the extra relators. -/
def blockStructuralMap : PresMorFS (normalizedPresentation core hcore extra)
    (blockPresentation core hcore extra) := by
  let dSrc : DecidableEq (PairGen A Z) := inferInstance
  let dTgt : DecidableEq (PairGen A Z ⊕ (Σ s, SpinePresentationGen
      (normalizedGenus core hcore extra s))) := inferInstance
  letI : DecidableEq (PairGen A Z) := Classical.decEq _
  let dFamilyTgt : DecidableEq (PairGen A Z ⊕ (Σ s, SpinePresentationGen
      (normalizedGenus core hcore extra s))) :=
    @instDecidableEqSum _ _ (Classical.decEq _) inferInstance
  exact @PresMorFS.redecide _ _ _ _ (Classical.decEq _) dFamilyTgt _ _
    (finiteSpineFamilyStructuralMap (normalizedPresentation core hcore extra)
    (normalizedGenus core hcore extra) (normalizedLoops core hcore extra)
    (normalizedPresentation_surface core hcore extra)) dSrc dTgt

end

open Davis Davis.Genus BlockFamily
variable {A C Z S : Type} (core : C → FreeGroup A) (hcore : Function.Surjective (expMatrix core))
  (extra : S → FreeGroup (A ⊕ Z))

/-! Restrictions of the single ambient normalization. No correction or
commutator factorization is re-chosen when a stage is restricted.
The actual genus relators respect the resulting labelled inclusions. -/

def restrictedPresentation (p : S → Prop) : C ⊕ {s // p s} → FreeGroup (PairGen A Z) :=
  Sum.elim (fun c => FreeGroup.map Sum.inl (core c))
    fun s => normalizedWord core hcore (extra s.val)

def restrictedGenus (p : S → Prop) (s : {s // p s}) :=
  normalizedGenus core hcore extra s.val

instance restrictedGenus_neZero p s :
    NeZero (restrictedGenus core hcore extra p s) :=
  normalizedGenus_neZero core hcore extra s.val

def restrictedLoops (p : S → Prop) (s : {s // p s}) :=
  normalizedLoops core hcore extra s.val

theorem restrictedPresentation_surface p s :
    restrictedPresentation core hcore extra p (Sum.inr s) =
      commWord (restrictedLoops core hcore extra p s)
        (finitePairs (restrictedGenus core hcore extra p s)) :=
  normalizedPresentation_surface core hcore extra s.val

def restrictedBlockPresentation p :=
  substPresF (restrictedPresentation core hcore extra p)
    (familyFiniteSpineWordBlock (restrictedGenus core hcore extra p)
      (restrictedLoops core hcore extra p))

def restrictedStructuralMap p :
    PresMorFS (restrictedPresentation core hcore extra p)
      (restrictedBlockPresentation core hcore extra p) := by
  let dSrc : DecidableEq (PairGen A Z) := inferInstance
  let dTgt : DecidableEq (PairGen A Z ⊕ (Σ s : {s // p s},
      SpinePresentationGen (restrictedGenus core hcore extra p s))) := inferInstance
  letI : DecidableEq (PairGen A Z) := Classical.decEq _
  letI : DecidableEq {s // p s} := Classical.decEq _
  let dFamilyTgt : DecidableEq (PairGen A Z ⊕ (Σ s : {s // p s},
      SpinePresentationGen (restrictedGenus core hcore extra p s))) :=
    @instDecidableEqSum _ _ (Classical.decEq _) inferInstance
  exact @PresMorFS.redecide _ _ _ _ (Classical.decEq _) dFamilyTgt _ _
    (finiteSpineFamilyStructuralMap (restrictedPresentation core hcore extra p)
    (restrictedGenus core hcore extra p) (restrictedLoops core hcore extra p)
    (restrictedPresentation_surface core hcore extra p)) dSrc dTgt

theorem restrictedStructuralMap_generates p :
    FSGenerates (restrictedStructuralMap core hcore extra p) := by
  let dSrc : DecidableEq (PairGen A Z) := inferInstance
  let dTgt : DecidableEq (PairGen A Z ⊕ (Σ s : {s // p s},
      SpinePresentationGen (restrictedGenus core hcore extra p s))) := inferInstance
  letI : DecidableEq (PairGen A Z) := Classical.decEq _
  letI : DecidableEq {s // p s} := Classical.decEq _
  let dFamilyTgt : DecidableEq (PairGen A Z ⊕ (Σ s : {s // p s},
      SpinePresentationGen (restrictedGenus core hcore extra p s))) :=
    @instDecidableEqSum _ _ (Classical.decEq _) inferInstance
  exact @FSGenerates.redecide _ _ _ _ (Classical.decEq _) dFamilyTgt _ _ _
    (finiteSpineFamilyStructuralMap_generates (restrictedPresentation core hcore extra p)
    (restrictedGenus core hcore extra p) (restrictedLoops core hcore extra p)
    (restrictedPresentation_surface core hcore extra p)) dSrc dTgt

variable {p t : S → Prop} (hpt : ∀ s, p s → t s)

def labelIncl (s : {s // p s}) : {s // t s} := ⟨s.val, hpt s.val s.property⟩

theorem labelIncl_injective : Function.Injective (labelIncl hpt) := fun s s' h => Subtype.ext (congrArg (fun x : {s // t s} => x.val) h)

def oldCellIncl : C ⊕ {s // p s} → C ⊕ {s // t s} := Sum.map id (labelIncl hpt)

theorem oldCellIncl_injective : Function.Injective (oldCellIncl (C := C) hpt) :=
  Function.Injective.sumMap Function.injective_id (labelIncl_injective hpt)

def blockGenIncl :
    (PairGen A Z ⊕ (Σ s : {s // p s}, SpinePresentationGen (restrictedGenus core hcore extra p s))) →
    (PairGen A Z ⊕ (Σ s : {s // t s}, SpinePresentationGen (restrictedGenus core hcore extra t s))) :=
  Sum.map id fun z => ⟨labelIncl hpt z.1, z.2⟩

def blockCellIncl :
    (C ⊕ (Σ s : {s // p s}, NamedSpineRel (restrictedGenus core hcore extra p s))) →
    (C ⊕ (Σ s : {s // t s}, NamedSpineRel (restrictedGenus core hcore extra t s))) :=
  Sum.map id fun m => ⟨labelIncl hpt m.1, m.2⟩

theorem sigma_labelIncl_injective {F : S → Type}
    : Function.Injective fun z : Σ s : {s // p s}, F s.val =>
        (⟨labelIncl hpt z.1, z.2⟩ : Σ s : {s // t s}, F s.val) := by
  rintro ⟨s, x⟩ ⟨s', x'⟩ h
  have hs := labelIncl_injective hpt (congrArg Sigma.fst h)
  simp_all

theorem blockGenIncl_injective :
    Function.Injective (blockGenIncl core hcore extra hpt) :=
  Function.Injective.sumMap Function.injective_id
    (sigma_labelIncl_injective (F := fun s => SpinePresentationGen
      (normalizedGenus core hcore extra s)) hpt)

theorem blockCellIncl_injective :
    Function.Injective (blockCellIncl core hcore extra hpt) :=
  Function.Injective.sumMap Function.injective_id
    (sigma_labelIncl_injective (F := fun s => NamedSpineRel
      (normalizedGenus core hcore extra s)) hpt)

/-- Literal compatibility of the corrected relators, with the core fixed. -/
theorem restrictedPresentation_incl c :
    restrictedPresentation core hcore extra t (oldCellIncl hpt c) =
      restrictedPresentation core hcore extra p c := by
  cases c <;> rfl

theorem blockGenIncl_genEmb s :
    (FreeGroup.map (blockGenIncl core hcore extra hpt)).comp
      (FreeGroup.map (genEmb s)) =
    FreeGroup.map (genEmb
      (Zt := fun r => SpinePresentationGen (restrictedGenus core hcore extra t r))
      (labelIncl hpt s)) := by
  aesop

/-- Actual genus relators, not an abstract presentation assignment, respect
the same ambient-label inclusion. -/
theorem restrictedBlockPresentation_incl
    m :
    restrictedBlockPresentation core hcore extra t (blockCellIncl core hcore extra hpt m) =
      FreeGroup.map (blockGenIncl core hcore extra hpt)
        (restrictedBlockPresentation core hcore extra p m) := by
  cases m with
  | inl c =>
      change FreeGroup.map Sum.inl (FreeGroup.map Sum.inl (core c)) =
        FreeGroup.map (blockGenIncl core hcore extra hpt)
          (FreeGroup.map Sum.inl (FreeGroup.map Sum.inl (core c)))
      have h : (FreeGroup.map (blockGenIncl core hcore extra hpt)).comp
          (FreeGroup.map Sum.inl) = FreeGroup.map Sum.inl := by
        apply FreeGroup.ext_hom
        simp [blockGenIncl]
      exact (congrArg (fun f => f (FreeGroup.map Sum.inl (core c))) h).symm
  | inr m =>
      exact (congrArg (fun f => f
        (familyFiniteSpineWordBlock (restrictedGenus core hcore extra p)
          (restrictedLoops core hcore extra p) m.1 m.2))
        (blockGenIncl_genEmb core hcore extra hpt m.1)).symm

end FiniteChains.RelativeNormalForm

namespace FiniteChains.BlockFamily

/-! Actual chain squares for restricted genus replacement. The filling
coefficients are the fixed marked-spine coefficients, transported by the
actual inclusion of stage groups. No commuting-square hypothesis is used. -/

variable {A C S : Type} {Z M : S → Type} (ρ : C ⊕ S → FreeGroup A)
  (b : ∀ s, M s → FreeGroup (A ⊕ Z s)) (hfill : FilledF ρ b)
  (c : ∀ s, M s →₀ MonoidAlgebra ℤ (PresGroup (substPresF ρ b))) in
theorem fsCellsF_single_extra s a :
    fsCellsF ρ b hfill c (Finsupp.single (Sum.inr s) a) =
      coeffF ρ b hfill a • fsSurfaceChain c s := by
  rw [fsCellsF, Finsupp.mapRange_single,
    ← Finsupp.smul_single_one,
    map_smul, fsCellsBase_single_inr]

end FiniteChains.BlockFamily

namespace FiniteChains.RelativeNormalForm

section

open Davis Davis.Genus BlockFamily
variable {A C Z S : Type} (core : C → FreeGroup A) (hcore : Function.Surjective (expMatrix core))

section
variable (extra : S → FreeGroup (A ⊕ Z)) {p t : S → Prop} (hpt : ∀ s, p s → t s)

def normalizedInclusion : PresMorFS (restrictedPresentation core hcore extra p)
    (restrictedPresentation core hcore extra t) :=
  PresInclusionFS.mor _ _ id (oldCellIncl hpt) Function.injective_id
    (oldCellIncl_injective hpt) (by
      aesop)

def blockInclusion :=
  PresInclusionFS.mor _ _ (blockGenIncl core hcore extra hpt)
    (blockCellIncl core hcore extra hpt)
    (blockGenIncl_injective core hcore extra hpt)
    (blockCellIncl_injective core hcore extra hpt)
    (restrictedBlockPresentation_incl core hcore extra hpt)

theorem blockInclusion_structural_group_square :
    (blockInclusion core hcore extra hpt).hom.comp
      (restrictedStructuralMap core hcore extra p).hom =
    (restrictedStructuralMap core hcore extra t).hom.comp
      (normalizedInclusion core hcore extra hpt).hom := by
  aesop

theorem blockInclusion_marked_group_square s :
    (blockInclusion core hcore extra hpt).hom.comp
      (finiteSpineFamilyMarkedHom (restrictedPresentation core hcore extra p)
        (restrictedGenus core hcore extra p) (restrictedLoops core hcore extra p) s) =
    finiteSpineFamilyMarkedHom (restrictedPresentation core hcore extra t)
      (restrictedGenus core hcore extra t) (restrictedLoops core hcore extra t)
      (labelIncl hpt s) := by
  apply MonoidHom.ext
  intro g
  induction g using QuotientGroup.induction_on with
  | H w =>
      exact congrArg QuotientGroup.mk (congrArg
        (fun f => f (blockSubst
          (Zt := fun s => SpinePresentationGen (restrictedGenus core hcore extra p s))
          (restrictedLoops core hcore extra p) s w))
        (blockGenIncl_genEmb core hcore extra hpt s))

/-- The coefficient choices of a block are carried to the identical choices
in every later stage; no new filling is selected. -/
theorem blockInclusion_filling s :
    (finiteSpineFamilyFilling (restrictedPresentation core hcore extra p)
      (restrictedGenus core hcore extra p) (restrictedLoops core hcore extra p) s).mapRange
        (MonoidAlgebra.mapDomainRingHom ℤ (blockInclusion core hcore extra hpt).hom) (map_zero _) =
    finiteSpineFamilyFilling (restrictedPresentation core hcore extra t)
      (restrictedGenus core hcore extra t) (restrictedLoops core hcore extra t)
      (labelIncl hpt s) := by
  ext m : 1
  change MonoidAlgebra.mapDomainRingHom ℤ (blockInclusion core hcore extra hpt).hom
      (MonoidAlgebra.mapDomainRingHom ℤ
        (finiteSpineFamilyMarkedHom (restrictedPresentation core hcore extra p)
          (restrictedGenus core hcore extra p) (restrictedLoops core hcore extra p) s)
        (markedSpineFilling (restrictedGenus core hcore extra p s) m)) = _
  erw [BlockMor.mapDomainRingHom_comp']
  erw [blockInclusion_marked_group_square]
  rfl

theorem blockInclusion_surface_chain s
    x :
    (blockInclusion core hcore extra hpt).cells
      (Finsupp.mapDomain (fun m => Sum.inr ⟨s, m⟩) x) =
    Finsupp.mapDomain (fun m => Sum.inr ⟨labelIncl hpt s, m⟩)
      (x.mapRange (MonoidAlgebra.mapDomainRingHom ℤ
        (blockInclusion core hcore extra hpt).hom) (map_zero _)) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
      rw [Finsupp.mapDomain_add, PresMorFS.cells_add, hx, hy,
        Finsupp.mapRange_add', Finsupp.mapDomain_add]
  | single m a =>
      simp only [Finsupp.mapDomain_single, Finsupp.mapRange_single]
      change Finsupp.mapDomain (blockCellIncl core hcore extra hpt)
        ((Finsupp.single (Sum.inr ⟨s, m⟩) a).mapRange ..) = _
      rw [Finsupp.mapRange_single, Finsupp.mapDomain_single]
      rfl

/-- The actual two-chain square commutes. This supplies the square required
by zero-map propagation in the fixed-core induction. -/
theorem blockInclusion_structural_chain_square
    x :
    (blockInclusion core hcore extra hpt).cells
      ((restrictedStructuralMap core hcore extra p).cells x) =
    (restrictedStructuralMap core hcore extra t).cells
      ((normalizedInclusion core hcore extra hpt).cells x) := by
  have hcoeff a :
      MonoidAlgebra.mapDomainRingHom ℤ (blockInclusion core hcore extra hpt).hom
        (MonoidAlgebra.mapDomainRingHom ℤ (restrictedStructuralMap core hcore extra p).hom a) =
      MonoidAlgebra.mapDomainRingHom ℤ (restrictedStructuralMap core hcore extra t).hom
        (MonoidAlgebra.mapDomainRingHom ℤ (normalizedInclusion core hcore extra hpt).hom a) := by
    rw [BlockMor.mapDomainRingHom_comp', BlockMor.mapDomainRingHom_comp',
      blockInclusion_structural_group_square]
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
      rw [PresMorFS.cells_add, PresMorFS.cells_add, PresMorFS.cells_add,
        PresMorFS.cells_add, hx, hy]
  | single k a =>
      have hi := PresInclusionFS.cells_single
        (restrictedPresentation core hcore extra p) (restrictedPresentation core hcore extra t)
        id (oldCellIncl hpt)
        (fun j => by simpa only [FreeGroup.map.id] using
          restrictedPresentation_incl core hcore extra hpt j) k a
      change (normalizedInclusion core hcore extra hpt).cells (Finsupp.single k a) = _ at hi
      rw [hi]
      cases k with
      | inl c =>
          dsimp only [oldCellIncl, Sum.map_inl, id]
          rw [show (restrictedStructuralMap core hcore extra p).cells
              (Finsupp.single (Sum.inl c) a) = _ from
            finiteSpineFamilyStructuralMap_core_cell _ (restrictedGenus core hcore extra p) _
              (restrictedPresentation_surface core hcore extra p) c a]
          rw [show (blockInclusion core hcore extra hpt).cells (Finsupp.single (Sum.inl c) _) =
              Finsupp.single (Sum.inl c) _ from
            PresInclusionFS.cells_single ..]
          rw [show (restrictedStructuralMap core hcore extra t).cells
              (Finsupp.single (Sum.inl c) _) = _ from
            finiteSpineFamilyStructuralMap_core_cell _ (restrictedGenus core hcore extra t) _
              (restrictedPresentation_surface core hcore extra t) c _]
          exact congrArg (Finsupp.single (Sum.inl c)) (hcoeff a)
      | inr s =>
          dsimp only [oldCellIncl, Sum.map_inr]
          change (blockInclusion core hcore extra hpt).cells (fsCellsF ..) =
            fsCellsF ..
          rw [fsCellsF_single_extra, fsCellsF_single_extra, PresMorFS.cells_smul]
          erw [blockInclusion_surface_chain, blockInclusion_filling]
          exact congrArg (fun a => a • _) (hcoeff a)

/-- Actual rule-3 replacement preserves every old zero inclusion. -/
theorem blockInclusion_preserves_zero
    (hzero : ∀ x, FSIsFoxCycle (restrictedPresentation core hcore extra p) x →
      (normalizedInclusion core hcore extra hpt).cells x = 0)
    {x} (hx : FSIsFoxCycle (restrictedBlockPresentation core hcore extra p) x) :
    (blockInclusion core hcore extra hpt).cells x = 0 :=
  fsCells_eq_zero_of_generates (restrictedStructuralMap core hcore extra p)
    (restrictedStructuralMap core hcore extra t)
    (normalizedInclusion core hcore extra hpt) (blockInclusion core hcore extra hpt)
    (blockInclusion_structural_chain_square core hcore extra hpt) hzero
    (restrictedStructuralMap_generates core hcore extra p) hx

end

/-! Actual finite-support simultaneous rule 2. The correction chains are
chosen in the core-only presentation, before any extra relators are imposed.
Consequently all later stage maps use the same core chain choices. -/

def pairCorePresentation : C → FreeGroup (PairGen A Z) :=
  fun c => FreeGroup.map Sum.inl (core c)

def pairCorrection (w : FreeGroup (A ⊕ Z)) : FreeGroup (PairGen A Z) :=
  FreeGroup.map Sum.inl (correctionWord core (correctionCoefficients core hcore w))

theorem pairCorrection_mem w :
    pairCorrection core hcore w ∈ relSub (pairCorePresentation (Z := Z) core) :=
  coreCorrection_mem core (relSub (pairCorePresentation core))
    (fun c => Subgroup.subset_normalClosure ⟨c, rfl⟩) _

theorem pairCorrection_filling_exists w :
    ∃ v : C →₀ MonoidAlgebra ℤ (PresGroup (pairCorePresentation core)),
      coverSecondBoundary (relSub (pairCorePresentation core))
        (pairCorePresentation core) v =
      coverFoxGradient (relSub (pairCorePresentation (Z := Z) core))
        (pairCorrection core hcore w) := by
  apply (coverFoxGradient_mem_range_iff (relSub (pairCorePresentation core))
    (pairCorePresentation core)
    (fun c => Subgroup.subset_normalClosure ⟨c, rfl⟩)
    (pairCorrection_mem core hcore w)).mpr
  exact (le_sup_left : relSub (pairCorePresentation (Z := Z) core) ≤
    relSub (pairCorePresentation (Z := Z) core) ⊔
      ⁅relSub (pairCorePresentation (Z := Z) core),
        relSub (pairCorePresentation (Z := Z) core)⁆) (pairCorrection_mem core hcore w)

def pairCorrectionFilling (w : FreeGroup (A ⊕ Z)) :=
  Classical.choose (pairCorrection_filling_exists core hcore w)

theorem pairCorrectionFilling_boundary w :
    coverSecondBoundary (relSub (pairCorePresentation core))
      (pairCorePresentation core) (pairCorrectionFilling core hcore w) =
    coverFoxGradient (relSub (pairCorePresentation (Z := Z) core))
      (pairCorrection core hcore w) :=
  Classical.choose_spec (pairCorrection_filling_exists core hcore w)

variable (extra : S → FreeGroup (A ⊕ Z))

def slideGroupHom : PresGroup (beforeCorrection core extra) →*
    PresGroup (normalizedPresentation core hcore extra) :=
  QuotientGroup.map _ _ (MonoidHom.id _) (by
    simp [Subgroup.comap_id, relSub_normalizedPresentation])

def slideGroupInverse : PresGroup (normalizedPresentation core hcore extra) →*
    PresGroup (beforeCorrection core extra) :=
  QuotientGroup.map _ _ (MonoidHom.id _) (by
    simp [Subgroup.comap_id, relSub_normalizedPresentation])

theorem slideGroupHom_injective :
    Function.Injective (slideGroupHom core hcore extra) := by
  apply Function.LeftInverse.injective (g := slideGroupInverse core hcore extra)
  intro g
  induction g using QuotientGroup.induction_on <;> rfl

def pairCoreToNormalized : PresGroup (pairCorePresentation (Z := Z) core) →*
    PresGroup (normalizedPresentation core hcore extra) :=
  QuotientGroup.map _ _ (MonoidHom.id _) (by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨c, rfl⟩
    exact Subgroup.subset_normalClosure ⟨Sum.inl c, rfl⟩)

theorem ringMap_quotient_word {G H : Subgroup (FreeGroup (PairGen A Z))}
    [G.Normal] [H.Normal] f
    (hf : ∀ w, f (QuotientGroup.mk w) = QuotientGroup.mk w)
    x :
    MonoidAlgebra.mapDomainRingHom ℤ f (proj G x) = proj H x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
  | single w a =>
      simp_all

theorem gradient_groupMap {G H : Subgroup (FreeGroup (PairGen A Z))}
    [G.Normal] [H.Normal] f
    (hf : ∀ w, f (QuotientGroup.mk w) = QuotientGroup.mk w)
    w :
    (coverFoxGradient G w).mapRange (MonoidAlgebra.mapDomainRingHom ℤ f) (map_zero _) =
      coverFoxGradient H w := by
  ext i : 1
  exact ringMap_quotient_word f hf (fox i w)

def slideCoefficients := MonoidAlgebra.mapDomainRingHom ℤ (slideGroupHom core hcore extra)

def slideCoreCoefficients :=
  MonoidAlgebra.mapDomainRingHom ℤ (pairCoreToNormalized core hcore extra)

/-- Actual correction columns in the target ring, obtained from fixed
core-only chains. There is no dependence of the choice on the stage group. -/
def slideColumns s :=
  (pairCorrectionFilling core hcore (extra s)).mapRange
    (slideCoreCoefficients core hcore extra) (map_zero _)

def slideOldBoundary :=
  fsRingMapBoundary (slideCoefficients core hcore extra)
    fun j => coverFoxGradient (relSub (beforeCorrection core extra))
      (beforeCorrection core extra j)

theorem slideOldBoundary_single k
    a :
    slideOldBoundary core hcore extra (Finsupp.single k a) =
      a • coverFoxGradient (relSub (normalizedPresentation core hcore extra))
        (beforeCorrection core extra k) := by
  rw [slideOldBoundary, fsRingMapBoundary, Finsupp.linearCombination_single]
  congr 1
  exact gradient_groupMap (slideGroupHom core hcore extra) (fun _ => rfl) _

theorem slideColumns_boundary s :
    slideOldBoundary core hcore extra (fsOldOneIncl (slideColumns core hcore extra s)) =
      coverFoxGradient (relSub (normalizedPresentation core hcore extra))
        (pairCorrection core hcore (extra s)) := by
  have hm : (slideOldBoundary core hcore extra).comp fsOldOneIncl =
      fsRingMapBoundary (slideCoreCoefficients core hcore extra)
        fun c => coverFoxGradient (relSub (pairCorePresentation core))
          (pairCorePresentation core c) := by
    apply Finsupp.lhom_ext
    intro c a
    simp only [LinearMap.comp_apply, fsOldOneIncl_single, slideOldBoundary_single,
      fsRingMapBoundary, Finsupp.linearCombination_single]
    congr 1
    exact (gradient_groupMap (pairCoreToNormalized core hcore extra) (fun _ => rfl) _).symm
  change ((slideOldBoundary core hcore extra).comp fsOldOneIncl)
    ((pairCorrectionFilling core hcore (extra s)).mapRange
      (slideCoreCoefficients core hcore extra) (map_zero _)) = _
  rw [hm, fsRingMapBoundary_mapRange]
  erw [pairCorrectionFilling_boundary]
  exact gradient_groupMap (pairCoreToNormalized core hcore extra) (fun _ => rfl) _

/-- The actual normalized Fox boundary is the old boundary after the
explicit triangular correction. -/
theorem normalizationSlide_boundary
    x :
    coverSecondBoundary (relSub (normalizedPresentation core hcore extra))
      (normalizedPresentation core hcore extra) x =
    slideOldBoundary core hcore extra (coreSlideReverse (slideColumns core hcore extra) x) := by
  apply coreSlide_boundary (slideColumns core hcore extra)
    (slideOldBoundary core hcore extra) _ ?_ ?_ x
  · intro c
    rw [coverSecondBoundary_single, slideOldBoundary_single]
    rfl
  · intro s
    rw [coverSecondBoundary_single, one_smul, slideOldBoundary_single, one_smul,
      slideColumns_boundary]
    change coverFoxGradient _ (normalizedWord core hcore (extra s)) = _
    rw [normalizedWord_eq]
    exact coverFoxGradient_mul _ (by
      rw [relSub_normalizedPresentation]
      exact Subgroup.subset_normalClosure ⟨Sum.inr s, rfl⟩) _

def normalizationSlideMap : PresMorFS (beforeCorrection core extra)
    (normalizedPresentation core hcore extra) where
  hom := slideGroupHom core hcore extra
  cells := fun x => coreSlideForward (slideColumns core hcore extra)
    (x.mapRange (slideCoefficients core hcore extra) (map_zero _))
  cells_add := by
    intro x y
    rw [Finsupp.mapRange_add, map_add]
    exact map_add _
  cells_smul := by
    intro a x
    have h : (a • x).mapRange (slideCoefficients core hcore extra) (map_zero _) =
        (slideCoefficients core hcore extra a) •
          x.mapRange (slideCoefficients core hcore extra) (map_zero _) := by
      ext k : 1
      simp only [Finsupp.mapRange_apply, Finsupp.smul_apply, smul_eq_mul]
      exact map_mul ..
    rw [h, map_smul]
    rfl
  cells_cycle := by
    intro x hx
    change coverSecondBoundary _ _ _ = 0
    rw [normalizationSlide_boundary, coreSlideReverse_forward]
    erw [fsRingMapBoundary_mapRange]
    erw [hx]
    simp
  cells_aug := by
    intro x hx k
    apply coreSlideForward_aug_zero
    intro j
    change augPres (normalizedPresentation core hcore extra)
      (MonoidAlgebra.mapDomainRingHom ℤ (slideGroupHom core hcore extra) (x j)) = 0
    exact (augQ_mapDomain (slideGroupHom core hcore extra) (x j)).trans (hx j)

/-- Genuine rule-2 generation for arbitrary cores and relator families.
All correction columns and all boundary equations are constructed above. -/
theorem normalizationSlideMap_generates :
    FSGenerates (normalizationSlideMap core hcore extra) := by
  intro x hx
  let y := coreSlideReverse (slideColumns core hcore extra) x
  have hy :=
    (normalizationSlide_boundary core hcore extra x).symm.trans hx
  have hspan := fs_cycle_mem_span_groupMap_cycles (slideGroupHom core hcore extra)
    (slideGroupHom_injective core hcore extra)
    (fun j => coverFoxGradient (relSub (beforeCorrection core extra))
      (beforeCorrection core extra j)) y hy
  have he : coreSlideForward (slideColumns core hcore extra) y = x :=
    coreSlideForward_reverse ..
  rw [← he]
  clear hx hy he
  generalize y = z at hspan ⊢
  clear y x
  induction hspan using Submodule.span_induction with
  | mem z hz =>
      obtain ⟨a, ha, rfl⟩ := hz
      exact Submodule.subset_span ⟨a, ha, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add z w _ _ hz hw => rw [map_add]; exact Submodule.add_mem _ hz hw
  | smul a z _ hz => rw [map_smul]; exact Submodule.smul_mem _ a hz

end

open scoped commutatorElement

section
variable {G : Type} [Group G]

/-! Simultaneous rule 1 is injective for arbitrary presentations. -/

abbrev PairReceiver z :=
  HNNExtension (Monoid.Coprod G (Multiplicative ℤ))
    (Subgroup.zpowers freeGen)
    (Subgroup.zpowers (Monoid.Coprod.inl z * freeGen))
    (zpowersEquivZpowers not_isOfFinOrder_freeGen (not_isOfFinOrder_mul_freeGen z))

def pairReceiverBase z :=
  (HNNExtension.of : Monoid.Coprod G (Multiplicative ℤ) →* PairReceiver z).comp
    Monoid.Coprod.inl

def pairReceiverA (z : G) : PairReceiver z := HNNExtension.t

def pairReceiverB (z : G) : PairReceiver z := HNNExtension.of freeGen

theorem pairReceiver_commutator (z : G) :
    ⁅pairReceiverA z, pairReceiverB z⁆ = pairReceiverBase z z := by
  have hgen :
      (zpowersEquivZpowers not_isOfFinOrder_freeGen (not_isOfFinOrder_mul_freeGen z))
        ⟨freeGen, Subgroup.mem_zpowers _⟩ =
      ⟨Monoid.Coprod.inl z * freeGen, Subgroup.mem_zpowers _⟩ := by
    have hsymm : (zpowersEquivInt (not_isOfFinOrder_freeGen (G := G))).symm
        ⟨freeGen, Subgroup.mem_zpowers _⟩ = Multiplicative.ofAdd 1 := by
      rw [MulEquiv.symm_apply_eq]
      exact Subtype.ext (by simp [zpowersEquivInt])
    change (zpowersEquivInt (not_isOfFinOrder_mul_freeGen z))
      ((zpowersEquivInt not_isOfFinOrder_freeGen).symm _) = _
    rw [hsymm]
    exact Subtype.ext (by simp [zpowersEquivInt])
  have hconj := HNNExtension.equiv_eq_conj
    (φ := zpowersEquivZpowers not_isOfFinOrder_freeGen (not_isOfFinOrder_mul_freeGen z))
    ⟨freeGen, Subgroup.mem_zpowers _⟩
  rw [hgen] at hconj
  erw [map_mul] at hconj
  change pairReceiverBase z z * pairReceiverB z =
    pairReceiverA z * pairReceiverB z * (pairReceiverA z)⁻¹ at hconj
  rw [commutatorElement_def, ← hconj]
  group

theorem pairReceiverBase_injective (z : G) : Function.Injective (pairReceiverBase z) :=
  rule_one_embedding z

end

variable {A Z J : Type} (ρ : J → FreeGroup (A ⊕ Z))

def pairRel := fun j => pairSubstitution (ρ j)

def pairSubGroupHom : PresGroup ρ →* PresGroup (pairRel ρ) :=
  QuotientGroup.lift _ ((QuotientGroup.mk' _).comp pairSubstitution) (by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨j, rfl⟩
    exact (QuotientGroup.eq_one_iff _).mpr
      (Subgroup.subset_normalClosure ⟨j, rfl⟩))

def familyPairBase z : PresGroup ρ →*
    PairReceiver (QuotientGroup.mk (FreeGroup.of (Sum.inr z)) : PresGroup ρ) :=
  pairReceiverBase _

abbrev PairAmalgam := Monoid.PushoutI (familyPairBase ρ)

def pairReceiverLift : FreeGroup (PairGen A Z) →* PairAmalgam ρ :=
  FreeGroup.lift (Sum.elim
    (fun a => Monoid.PushoutI.base (familyPairBase ρ)
      (QuotientGroup.mk (FreeGroup.of (Sum.inl a))))
    fun p => Monoid.PushoutI.of p.1
      (if p.2 then pairReceiverB
        (QuotientGroup.mk (FreeGroup.of (Sum.inr p.1)))
       else pairReceiverA
        (QuotientGroup.mk (FreeGroup.of (Sum.inr p.1)))))

/-- The prescribed commutator of each pair is the corresponding original
generator in the common amalgamated base group. -/
theorem pairReceiverLift_comp :
    (pairReceiverLift ρ).comp pairSubstitution =
      (Monoid.PushoutI.base (familyPairBase ρ)).comp (QuotientGroup.mk' (relSub ρ)) := by
  apply FreeGroup.ext_hom
  intro x
  cases x with
  | inl a => simp [pairReceiverLift]
  | inr z =>
      simp only [MonoidHom.comp_apply, pairSubstitution_extra, map_commutatorElement]
      change ⁅Monoid.PushoutI.of (φ := familyPairBase ρ) z
          (pairReceiverA (QuotientGroup.mk (FreeGroup.of (Sum.inr z)))),
        Monoid.PushoutI.of (φ := familyPairBase ρ) z
          (pairReceiverB (QuotientGroup.mk (FreeGroup.of (Sum.inr z))))⁆ = _
      rw [← map_commutatorElement, pairReceiver_commutator]
      exact Monoid.PushoutI.of_apply_eq_base (familyPairBase ρ) z _

def pairComparison : PresGroup (pairRel ρ) →* PairAmalgam ρ :=
  QuotientGroup.lift _ (pairReceiverLift ρ) (by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨j, rfl⟩
    change pairReceiverLift ρ (pairSubstitution (ρ j)) = 1
    have h := congrArg (fun f : FreeGroup (A ⊕ Z) →* PairAmalgam ρ => f (ρ j))
      (pairReceiverLift_comp ρ)
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply] at h
    rw [h]
    have hj : (QuotientGroup.mk (ρ j) : PresGroup ρ) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨j, rfl⟩)
    rw [QuotientGroup.mk'_apply, hj, map_one])

theorem pairComparison_comp : (pairComparison ρ).comp (pairSubGroupHom ρ) =
    Monoid.PushoutI.base (familyPairBase ρ) := by
  apply MonoidHom.ext
  intro g
  induction g using QuotientGroup.induction_on with
  | H w =>
      exact congrArg (fun f : FreeGroup (A ⊕ Z) →* PairAmalgam ρ => f w)
        (pairReceiverLift_comp ρ)

/-- Actual simultaneous generator substitution is injective, including for
an infinite or empty family of extra generators. -/
theorem pairSubGroupHom_injective : Function.Injective (pairSubGroupHom ρ) := by
  intro g h he
  apply Monoid.PushoutI.base_injective (φ := familyPairBase ρ)
    fun z => pairReceiverBase_injective _
  have hc := congrArg (pairComparison ρ) he
  change ((pairComparison ρ).comp (pairSubGroupHom ρ)) g =
    ((pairComparison ρ).comp (pairSubGroupHom ρ)) h at hc
  simp_all [pairComparison_comp]

end FiniteChains.RelativeNormalForm

namespace FiniteChains

/-! Actual simultaneous rule-1 generation. -/

theorem fox_subst_weighted_coordinate {I K : Type} [DecidableEq I] [DecidableEq K]
    φ
    (a : I) (b : K) d
    (h : ∀ i, fox b (φ (FreeGroup.of i)) = if a = i then d else 0)
    w :
    fox b (φ w) = MonoidAlgebra.mapDomainRingHom ℤ φ (fox a w) * d := by
  induction w using FreeGroup.induction_on with
  | one => simp
  | of i => rw [h, fox_of]; split_ifs <;> simp
  | inv_of i ih =>
      rw [map_inv, fox_inv, fox_inv, map_neg, map_mul, ih, groupRingMap_grp, map_inv]
      noncomm_ring
  | mul v w hv hw =>
      rw [map_mul, fox_mul, fox_mul, map_add, map_mul, groupRingMap_grp, hv, hw]
      noncomm_ring

end FiniteChains

namespace FiniteChains.RelativeNormalForm

section

open BlockFamily
variable {A Z J : Type}

def pairOldCoordinate : PairGen A Z → A ⊕ Z :=
  Sum.elim Sum.inl fun p => Sum.inr p.1

def pairFoxWeight (i : PairGen A Z) :=
  fox i (pairSubstitution (FreeGroup.of (pairOldCoordinate i)))

theorem pairSubstitution_generator_fox i (j : A ⊕ Z) :
    fox i (pairSubstitution (FreeGroup.of j)) =
      if pairOldCoordinate i = j then pairFoxWeight i else 0 := by
  by_cases h : pairOldCoordinate i = j
  · subst j
    rw [if_pos rfl]
    rfl
  · rw [if_neg h]
    cases i with
    | inl a =>
        cases j <;> simp_all [pairOldCoordinate, fox_of, commutatorElement_def, fox_mul, fox_inv]
    | inr p =>
        cases j with
        | inl a => simp [fox_of]
        | inr z =>
            have hpz : p.1 ≠ z := by simpa [pairOldCoordinate] using h
            obtain ⟨p, b⟩ := p
            simp [commutatorElement_def, fox_mul, fox_inv, fox_of, hpz]

theorem pairSubstitution_fox (i : PairGen A Z) w :
    fox i (pairSubstitution w) =
      MonoidAlgebra.mapDomainRingHom ℤ pairSubstitution (fox (pairOldCoordinate i) w) *
        pairFoxWeight i :=
  fox_subst_weighted_coordinate pairSubstitution
    (pairOldCoordinate i) i (pairFoxWeight i) (pairSubstitution_generator_fox i) w

@[simp] theorem pairFoxWeight_core (a : A) : pairFoxWeight (Sum.inl (β := Z × Bool) a) = 1 := by
  simp [pairFoxWeight, pairOldCoordinate, fox_of]

def pairConjugate (z : Z) : FreeGroup (PairGen A Z) :=
  FreeGroup.of (Sum.inr (z, false)) * FreeGroup.of (Sum.inr (z, true)) *
    (FreeGroup.of (Sum.inr (z, false)))⁻¹

theorem pairFoxWeight_left (z : Z) :
    pairFoxWeight (Sum.inr (α := A) (z, false)) = 1 - grp (pairConjugate z) := by
  simp [pairFoxWeight, pairOldCoordinate, commutatorElement_def, fox_mul,
    fox_inv, fox_of, pairConjugate, grp_mul]
  noncomm_ring

variable (ρ : J → FreeGroup (A ⊕ Z))

def pairCoefficients := MonoidAlgebra.mapDomainRingHom ℤ (pairSubGroupHom ρ)

theorem pairCoefficients_proj x :
    pairCoefficients ρ (proj (relSub ρ) x) =
      proj (relSub (pairRel ρ)) (MonoidAlgebra.mapDomainRingHom ℤ pairSubstitution x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp [pairCoefficients]
  | add x y hx hy => simp only [map_add, hx, hy]
  | single w a =>
      apply MonoidAlgebra.coeff_injective
      change Finsupp.mapDomain (pairSubGroupHom ρ)
        (Finsupp.mapDomain (QuotientGroup.mk' (relSub ρ)) (Finsupp.single w a)) =
        Finsupp.mapDomain (QuotientGroup.mk' (relSub (pairRel ρ)))
          (Finsupp.mapDomain pairSubstitution (Finsupp.single w a))
      simp only [Finsupp.mapDomain_single]
      rfl

def pairOldBoundary := fsRingMapBoundary (pairCoefficients ρ)
  fun j => coverFoxGradient (relSub ρ) (ρ j)

theorem pair_boundary_coordinate
    x i :
    coverSecondBoundary (relSub (pairRel ρ)) (pairRel ρ) x i =
      pairOldBoundary ρ x (pairOldCoordinate i) *
        proj (relSub (pairRel ρ)) (pairFoxWeight i) := by
  rw [fsCoverSecondBoundary_apply]
  have hcol j : foxMatrixPres (pairRel ρ) i j =
      pairCoefficients ρ (foxMatrixPres ρ (pairOldCoordinate i) j) *
        proj (relSub (pairRel ρ)) (pairFoxWeight i) := by
    change proj _ (fox i (pairSubstitution (ρ j))) = _
    rw [pairSubstitution_fox, map_mul, ← pairCoefficients_proj]
    rfl
  simp_rw [hcol, ← mul_assoc]
  rw [Finsupp.sum, ← Finset.sum_mul]
  congr 1
  simp only [pairOldBoundary, fsRingMapBoundary, Finsupp.linearCombination_apply,
    Finsupp.sum_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.mapRange_apply]
  rfl

def pairExponent (z : Z) : PresGroup (pairRel ρ) →* Multiplicative ℤ :=
  QuotientGroup.lift _ (expSum (Sum.inr (z, true))) (by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨j, rfl⟩
    exact pairSubstitution_exp_pair (ρ j) (z, true))

theorem pairConjugate_infinite_order z :
    ¬ IsOfFinOrder (QuotientGroup.mk (pairConjugate (A := A) z) : PresGroup (pairRel ρ)) := by
  apply not_isOfFinOrder_of_map (pairExponent ρ z)
  have he : pairExponent ρ z (QuotientGroup.mk (pairConjugate z)) =
      Multiplicative.ofAdd 1 := by
    change expSum (Sum.inr (z, true)) (pairConjugate z) = _
    simp [pairConjugate, expSum]
  rw [he]
  exact not_isOfFinOrder_ofAdd_one

/-- Every new cycle is an actual old Fox cycle over the enlarged coefficient
ring. This is the content of rule 1, before the injective base-change step. -/
theorem pair_cycle_reflection
    x
    (hx : FSIsFoxCycle (pairRel ρ) x) : pairOldBoundary ρ x = 0 := by
  ext i : 1
  cases i with
  | inl a =>
      have h := congrArg (fun c => c (Sum.inl a)) hx
      simpa only [pair_boundary_coordinate, pairOldCoordinate, Sum.elim_inl, Sum.elim_inr, pairFoxWeight_core,
        map_one, mul_one, Finsupp.zero_apply] using h
  | inr z =>
      apply mul_one_sub_single_eq_zero (pairConjugate_infinite_order ρ z)
      have h := congrArg (fun c => c (Sum.inr (z, false))) hx
      simpa only [pair_boundary_coordinate, pairOldCoordinate, Sum.elim_inl, Sum.elim_inr, pairFoxWeight_left,
        map_sub, map_one, proj_grp, qgrp, Finsupp.zero_apply] using h

def pairStructuralMap : PresMorFS ρ (pairRel ρ) where
  hom := pairSubGroupHom ρ
  cells := fun x => x.mapRange (pairCoefficients ρ) (map_zero _)
  cells_add := by
    intro x y
    ext j : 1
    simp only [Finsupp.mapRange_apply, Finsupp.add_apply]
    exact map_add ..
  cells_smul := by
    aesop
  cells_cycle := by
    intro x hx
    change coverSecondBoundary _ _ _ = 0
    ext i : 1
    rw [pair_boundary_coordinate]
    erw [fsRingMapBoundary_mapRange]
    erw [hx]
    simp
  cells_aug := by
    intro x hx j <;> exact (augQ_mapDomain (pairSubGroupHom ρ) (x j)).trans (hx j)

/-- Equation (3.3) for simultaneous rule 1 with every input discharged. -/
theorem pairStructuralMap_generates : FSGenerates (pairStructuralMap ρ) := fun x hx => fs_cycle_mem_span_groupMap_cycles (pairSubGroupHom ρ)
    (pairSubGroupHom_injective ρ)
    (fun j => coverFoxGradient (relSub ρ) (ρ j)) x (pair_cycle_reflection ρ x hx)

end

section
variable {A C Z S : Type} (core : C → FreeGroup A)

section
variable (hcore : Function.Surjective (expMatrix core)) (extra : S → FreeGroup (A ⊕ Z))

/-! All three actual structural rules over a fixed core, in finite-support
coordinates. -/

def rawPresentation :=
  Sum.elim (fun c => FreeGroup.map Sum.inl (core c)) extra

theorem pairRel_rawPresentation : pairRel (rawPresentation core extra) =
    beforeCorrection core extra := by
  funext j
  cases j with
  | inl c => exact pairSubstitution_map_core (core c)
  | inr s => rfl

def relativeRuleOneMap :=
  (pairStructuralMap (rawPresentation core extra)).castTarget (pairRel_rawPresentation core extra)

def pairGroupHomTo {B W J : Type} ρ
    (τ : J → FreeGroup (PairGen B W)) (h : pairRel ρ = τ) : PresGroup ρ →* PresGroup τ :=
  QuotientGroup.lift _ ((QuotientGroup.mk' _).comp pairSubstitution) (by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨j, rfl⟩
    apply (QuotientGroup.eq_one_iff _).mpr
    exact Subgroup.subset_normalClosure ⟨j, (congrFun h j).symm⟩)

theorem pairCast_hom {B W J : Type} ρ
    (τ : J → FreeGroup (PairGen B W)) h :
    ((pairStructuralMap ρ).castTarget h).hom = pairGroupHomTo ρ τ h := by
  cases h
  rfl

theorem pairCast_cells {B W J : Type} ρ
    (τ : J → FreeGroup (PairGen B W)) (h : pairRel ρ = τ)
    x :
    ((pairStructuralMap ρ).castTarget h).cells x =
      x.mapRange (MonoidAlgebra.mapDomainRingHom ℤ ((pairStructuralMap ρ).castTarget h).hom)
        (map_zero _) := by
  cases h
  rfl

@[simp] theorem relativeRuleOneMap_hom_mk w :
    (relativeRuleOneMap core extra).hom (QuotientGroup.mk w) =
      QuotientGroup.mk (pairSubstitution w) := by
  rw [relativeRuleOneMap, pairCast_hom]
  rfl

theorem relativeRuleOneMap_cells
    x :
    (relativeRuleOneMap core extra).cells x =
      x.mapRange (MonoidAlgebra.mapDomainRingHom ℤ (relativeRuleOneMap core extra).hom)
        (map_zero _) := pairCast_cells _ _ _ x

theorem relativeRuleOneMap_generates : FSGenerates (relativeRuleOneMap core extra) :=
  (pairStructuralMap_generates (rawPresentation core extra)).castTarget
    (pairRel_rawPresentation core extra)

/-- Rules 1 and 2 supply the normalized source used by the terminal theorem. -/
def relativeNormalizationMap :=
  (normalizationSlideMap core hcore extra).comp (relativeRuleOneMap core extra)

theorem relativeNormalizationMap_generates :
    FSGenerates (relativeNormalizationMap core hcore extra) :=
  (normalizationSlideMap_generates core hcore extra).comp
    (relativeRuleOneMap_generates core extra)

theorem normalizedPresentation_cockcroft (hP : FSIsCockcroft (rawPresentation core extra)) :
    FSIsCockcroft (normalizedPresentation core hcore extra) :=
  fsIsCockcroft_of_generates (relativeNormalizationMap core hcore extra)
    (relativeNormalizationMap_generates core hcore extra) hP

end

variable (extra : S → FreeGroup (A ⊕ Z)) {p t : S → Prop} (hpt : ∀ s, p s → t s)

/-! Actual rule-1 squares for shared ambient generator labels. -/

def restrictedExtra (p : S → Prop) (s : {s // p s}) := extra s.val

def rawInclusion : PresMorFS (rawPresentation core (restrictedExtra extra p))
    (rawPresentation core (restrictedExtra extra t)) :=
  PresInclusionFS.mor _ _ id (oldCellIncl hpt) Function.injective_id
    (oldCellIncl_injective hpt) (by aesop)

def pairInclusion : PresMorFS (beforeCorrection core (restrictedExtra extra p))
    (beforeCorrection core (restrictedExtra extra t)) :=
  PresInclusionFS.mor _ _ id (oldCellIncl hpt) Function.injective_id
    (oldCellIncl_injective hpt) (by aesop)

theorem ruleOne_group_square :
    (pairInclusion core extra hpt).hom.comp
      (relativeRuleOneMap core (restrictedExtra extra p)).hom =
    (relativeRuleOneMap core (restrictedExtra extra t)).hom.comp
      (rawInclusion core extra hpt).hom := by
  apply MonoidHom.ext
  intro g
  induction g using QuotientGroup.induction_on with
  | H w =>
      simp only [MonoidHom.comp_apply, relativeRuleOneMap_hom_mk]
      change QuotientGroup.mk (FreeGroup.map id (pairSubstitution w)) =
        (relativeRuleOneMap core (restrictedExtra extra t)).hom
          (QuotientGroup.mk (FreeGroup.map id w))
      simp

theorem ruleOne_chain_square
    x :
    (pairInclusion core extra hpt).cells
      ((relativeRuleOneMap core (restrictedExtra extra p)).cells x) =
    (relativeRuleOneMap core (restrictedExtra extra t)).cells
      ((rawInclusion core extra hpt).cells x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
      rw [PresMorFS.cells_add, PresMorFS.cells_add, PresMorFS.cells_add,
        PresMorFS.cells_add, hx, hy]
  | single j a =>
      rw [relativeRuleOneMap_cells, Finsupp.mapRange_single]
      change Finsupp.mapDomain (oldCellIncl hpt)
        ((Finsupp.single j _).mapRange ..) = _
      rw [Finsupp.mapRange_single, Finsupp.mapDomain_single]
      rw [relativeRuleOneMap_cells]
      change _ = (Finsupp.mapDomain (oldCellIncl hpt)
        ((Finsupp.single j a).mapRange ..)).mapRange ..
      rw [Finsupp.mapRange_single, Finsupp.mapDomain_single, Finsupp.mapRange_single]
      congr 1
      change MonoidAlgebra.mapDomainRingHom ℤ (pairInclusion core extra hpt).hom
          (MonoidAlgebra.mapDomainRingHom ℤ
            (relativeRuleOneMap core (restrictedExtra extra p)).hom a) =
        MonoidAlgebra.mapDomainRingHom ℤ (relativeRuleOneMap core (restrictedExtra extra t)).hom
          (MonoidAlgebra.mapDomainRingHom ℤ (rawInclusion core extra hpt).hom a)
      rw [BlockMor.mapDomainRingHom_comp', BlockMor.mapDomainRingHom_comp',
        ruleOne_group_square]

theorem ruleOne_preserves_zero
    (hzero : ∀ x, FSIsFoxCycle (rawPresentation core (restrictedExtra extra p)) x →
      (rawInclusion core extra hpt).cells x = 0)
    {x} (hx : FSIsFoxCycle (beforeCorrection core (restrictedExtra extra p)) x) :
    (pairInclusion core extra hpt).cells x = 0 :=
  fsCells_eq_zero_of_generates
    (relativeRuleOneMap core (restrictedExtra extra p))
    (relativeRuleOneMap core (restrictedExtra extra t))
    (rawInclusion core extra hpt) (pairInclusion core extra hpt)
    (ruleOne_chain_square core extra hpt) hzero
    (relativeRuleOneMap_generates core (restrictedExtra extra p)) hx

end

section

open BlockFamily
variable {A C Z S : Type} (core : C → FreeGroup A) (hcore : Function.Surjective (expMatrix core))
  (extra : S → FreeGroup (A ⊕ Z)) {p t : S → Prop} (hpt : ∀ s, p s → t s)

/-! Simultaneous core slides respect all restrictions of the shared ambient
relator labels. -/

theorem slide_group_square :
    (normalizedInclusion core hcore extra hpt).hom.comp
      (slideGroupHom core hcore (restrictedExtra extra p)) =
    (slideGroupHom core hcore (restrictedExtra extra t)).comp
      (pairInclusion core extra hpt).hom := by
  apply MonoidHom.ext
  intro g
  induction g using QuotientGroup.induction_on with
  | H w =>
      change (QuotientGroup.mk (FreeGroup.map id w)) =
          QuotientGroup.mk (FreeGroup.map id w)
      rfl

theorem slide_core_group_square :
    (normalizedInclusion core hcore extra hpt).hom.comp
      (pairCoreToNormalized core hcore (restrictedExtra extra p)) =
    pairCoreToNormalized core hcore (restrictedExtra extra t) := by
  apply MonoidHom.ext
  intro g
  induction g using QuotientGroup.induction_on with
  | H w =>
      change QuotientGroup.mk (FreeGroup.map id w) = QuotientGroup.mk w
      simp

theorem slide_columns_natural s :
    (slideColumns core hcore (restrictedExtra extra p) s).mapRange
      (MonoidAlgebra.mapDomainRingHom ℤ (normalizedInclusion core hcore extra hpt).hom)
      (map_zero _) =
    slideColumns core hcore (restrictedExtra extra t) (labelIncl hpt s) := by
  ext c : 1
  change MonoidAlgebra.mapDomainRingHom ℤ (normalizedInclusion core hcore extra hpt).hom
    (MonoidAlgebra.mapDomainRingHom ℤ (pairCoreToNormalized core hcore (restrictedExtra extra p))
      (pairCorrectionFilling core hcore (extra s.val) c)) = _
  erw [BlockMor.mapDomainRingHom_comp']
  erw [slide_core_group_square]
  rfl

theorem normalizedInclusion_core_chain
    x :
    (normalizedInclusion core hcore extra hpt).cells (fsOldOneIncl x) =
      fsOldOneIncl (x.mapRange (MonoidAlgebra.mapDomainRingHom ℤ
        (normalizedInclusion core hcore extra hpt).hom) (map_zero _)) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
      rw [map_add, PresMorFS.cells_add, hx, hy, Finsupp.mapRange_add', map_add]
  | single c a =>
      rw [fsOldOneIncl_single, Finsupp.mapRange_single, fsOldOneIncl_single]
      change Finsupp.mapDomain (oldCellIncl hpt)
        ((Finsupp.single (Sum.inl c) a).mapRange ..) = _
      rw [Finsupp.mapRange_single, Finsupp.mapDomain_single]
      rfl

theorem slide_correction_natural
    x :
    (normalizedInclusion core hcore extra hpt).cells
      (coreSlideCorrection (slideColumns core hcore (restrictedExtra extra p)) x) =
    coreSlideCorrection (slideColumns core hcore (restrictedExtra extra t))
      ((normalizedInclusion core hcore extra hpt).cells x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
      rw [map_add, PresMorFS.cells_add, PresMorFS.cells_add, map_add, hx, hy]
  | single k a =>
      have hi : (normalizedInclusion core hcore extra hpt).cells (Finsupp.single k a) =
          Finsupp.single (oldCellIncl hpt k)
            (MonoidAlgebra.mapDomainRingHom ℤ (normalizedInclusion core hcore extra hpt).hom a) := by
        change Finsupp.mapDomain _ ((Finsupp.single k a).mapRange ..) = _
        rw [Finsupp.mapRange_single, Finsupp.mapDomain_single]
        rfl
      rw [hi]
      cases k with
      | inl c => simp [oldCellIncl]
      | inr s =>
          rw [coreSlideCorrection_single_inr, PresMorFS.cells_smul]
          erw [coreSlideCorrection_single_inr]
          exact congrArg (fun z => MonoidAlgebra.mapDomainRingHom ℤ
              (normalizedInclusion core hcore extra hpt).hom a • z)
            ((normalizedInclusion_core_chain core hcore extra hpt
                (slideColumns core hcore (restrictedExtra extra p) s)).trans
              (congrArg fsOldOneIncl
                (slide_columns_natural core hcore extra hpt s)))

theorem slide_forward_natural
    (x : (C ⊕ {s // p s}) →₀ MonoidAlgebra ℤ
      (PresGroup (restrictedPresentation core hcore extra p))) :
    (normalizedInclusion core hcore extra hpt).cells
      (coreSlideForward (slideColumns core hcore (restrictedExtra extra p)) x) =
    coreSlideForward (slideColumns core hcore (restrictedExtra extra t))
      ((normalizedInclusion core hcore extra hpt).cells x) := by
  change (normalizedInclusion core hcore extra hpt).cells (x - _) = _ - _
  simp [PresMorFS.cells_sub, slide_correction_natural]

theorem slide_coefficient_chain_square
    x :
    (normalizedInclusion core hcore extra hpt).cells
      (x.mapRange (slideCoefficients core hcore (restrictedExtra extra p)) (map_zero _)) =
    ((pairInclusion core extra hpt).cells x).mapRange
      (slideCoefficients core hcore (restrictedExtra extra t)) (map_zero _) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
      have hp := Finsupp.mapRange_add'
        (f := slideCoefficients core hcore (restrictedExtra extra p)) x y
      have ht := Finsupp.mapRange_add'
        (f := slideCoefficients core hcore (restrictedExtra extra t))
        ((pairInclusion core extra hpt).cells x) ((pairInclusion core extra hpt).cells y)
      rw [hp, PresMorFS.cells_add, PresMorFS.cells_add, ht, hx, hy]
  | single j a =>
      rw [Finsupp.mapRange_single]
      change Finsupp.mapDomain (oldCellIncl hpt) ((Finsupp.single j _).mapRange ..) =
        (Finsupp.mapDomain (oldCellIncl hpt) ((Finsupp.single j a).mapRange ..)).mapRange ..
      rw [Finsupp.mapRange_single, Finsupp.mapDomain_single,
        Finsupp.mapRange_single, Finsupp.mapDomain_single, Finsupp.mapRange_single]
      congr 1
      change MonoidAlgebra.mapDomainRingHom ℤ (normalizedInclusion core hcore extra hpt).hom
          (MonoidAlgebra.mapDomainRingHom ℤ
            (slideGroupHom core hcore (restrictedExtra extra p)) a) =
        MonoidAlgebra.mapDomainRingHom ℤ (slideGroupHom core hcore (restrictedExtra extra t))
          (MonoidAlgebra.mapDomainRingHom ℤ (pairInclusion core extra hpt).hom a)
      erw [BlockMor.mapDomainRingHom_comp', BlockMor.mapDomainRingHom_comp', slide_group_square]
      rfl

theorem slide_chain_square
    x :
    (normalizedInclusion core hcore extra hpt).cells
      ((normalizationSlideMap core hcore (restrictedExtra extra p)).cells x) =
    (normalizationSlideMap core hcore (restrictedExtra extra t)).cells
      ((pairInclusion core extra hpt).cells x) := by
  change (normalizedInclusion core hcore extra hpt).cells (coreSlideForward _ _) =
    coreSlideForward _ _
  exact (slide_forward_natural core hcore extra hpt
    (x.mapRange (slideCoefficients core hcore (restrictedExtra extra p)) (map_zero _))).trans
      (congrArg (coreSlideForward (slideColumns core hcore (restrictedExtra extra t)))
        (slide_coefficient_chain_square core hcore extra hpt x))

theorem slide_preserves_zero
    (hzero : ∀ x, FSIsFoxCycle (beforeCorrection core (restrictedExtra extra p)) x →
      (pairInclusion core extra hpt).cells x = 0)
    {x} (hx : FSIsFoxCycle (restrictedPresentation core hcore extra p) x) :
    (normalizedInclusion core hcore extra hpt).cells x = 0 :=
  fsCells_eq_zero_of_generates
    (normalizationSlideMap core hcore (restrictedExtra extra p))
    (normalizationSlideMap core hcore (restrictedExtra extra t))
    (pairInclusion core extra hpt) (normalizedInclusion core hcore extra hpt)
    (slide_chain_square core hcore extra hpt) hzero
    (normalizationSlideMap_generates core hcore (restrictedExtra extra p)) hx

/-- The full actual replacement preserves every zero inclusion between
positive stages. All three required chain squares have been proved. -/
theorem relativeReplacement_preserves_zero
    (hzero : ∀ x, FSIsFoxCycle (rawPresentation core (restrictedExtra extra p)) x →
      (rawInclusion core extra hpt).cells x = 0)
    {x} (hx : FSIsFoxCycle (restrictedBlockPresentation core hcore extra p) x) :
    (blockInclusion core hcore extra hpt).cells x = 0 := by
  apply blockInclusion_preserves_zero core hcore extra hpt ?_ hx
  intro y hy
  apply slide_preserves_zero core hcore extra hpt ?_ hy
  intro z hz
  exact ruleOne_preserves_zero core extra hpt hzero hz

end

open Davis Davis.Genus BlockFamily
variable {A C Z S : Type} (core : C → FreeGroup A) (hcore : Function.Surjective (expMatrix core))
  (extra : S → FreeGroup (A ⊕ Z))

/-! One simultaneous replacement, returned in the same ambient-label
format as its input. -/

def NextExtraGen := (Z × Bool) ⊕
  (Σ s, SpinePresentationGen (normalizedGenus core hcore extra s))

instance nextExtraGenDecidableEq : DecidableEq (NextExtraGen core hcore extra) :=
  Classical.decEq _

instance nextExtraGenFinite [Finite Z] [Finite S] : Finite (NextExtraGen core hcore extra) := by
  unfold NextExtraGen
  infer_instance

abbrev NextExtraCell :=
  (Σ s, NamedSpineRel (normalizedGenus core hcore extra s)) ⊕ (Z × Bool)

def flattenBlockGen :
    (PairGen A Z ⊕ (Σ s, SpinePresentationGen (normalizedGenus core hcore extra s))) ≃
      (A ⊕ NextExtraGen core hcore extra) := Equiv.sumAssoc ..

def nextExtra : NextExtraCell core hcore extra → FreeGroup (A ⊕ NextExtraGen core hcore extra)
  | Sum.inl m => FreeGroup.map (flattenBlockGen core hcore extra)
      (blockPresentation core hcore extra (Sum.inr m))
  | Sum.inr k => FreeGroup.of (Sum.inr (Sum.inl k))

def nextPredicate (p : S → Prop) : NextExtraCell core hcore extra → Prop
  | Sum.inl m => p m.1
  | Sum.inr _ => False

theorem nextPredicate_mono {p t : S → Prop} (h : ∀ s, p s → t s) :
    ∀ s, nextPredicate core hcore extra p s → nextPredicate core hcore extra t s := by
  aesop

def stageNextGen p :
    (PairGen A Z ⊕ (Σ s : {s // p s}, SpinePresentationGen
      (restrictedGenus core hcore extra p s))) → A ⊕ NextExtraGen core hcore extra
  | Sum.inl (Sum.inl a) => Sum.inl a
  | Sum.inl (Sum.inr z) => Sum.inr (Sum.inl z)
  | Sum.inr s => Sum.inr (Sum.inr ⟨s.1.val, s.2⟩)

theorem stageNextGen_injective p :
    Function.Injective (stageNextGen core hcore extra p) := by
  rintro (a | ⟨s, x⟩) (b | ⟨t, y⟩) h
  · cases a <;> cases b <;> simp_all [stageNextGen, NextExtraGen]
  · cases a <;> simp_all [stageNextGen]
  · cases b <;> simp_all [stageNextGen]
  · have hh := Sum.inr.inj (Sum.inr.inj h)
    grind

def stageNextCell p :
    (C ⊕ (Σ s : {s // p s}, NamedSpineRel (restrictedGenus core hcore extra p s))) ≃
      (C ⊕ {s // nextPredicate core hcore extra p s}) where
  toFun
    | Sum.inl c => Sum.inl c
    | Sum.inr ⟨s, m⟩ => Sum.inr ⟨Sum.inl ⟨s.val, m⟩, s.property⟩
  invFun
    | Sum.inl c => Sum.inl c
    | Sum.inr ⟨Sum.inl ⟨s, m⟩, hs⟩ => Sum.inr ⟨⟨s, hs⟩, m⟩
    | Sum.inr ⟨Sum.inr _, hs⟩ => hs.elim
  left_inv := by rintro (c | ⟨⟨s, hs⟩, m⟩) <;> rfl
  right_inv := by
    rintro (c | ⟨⟨s, m⟩ | k, hs⟩)
    · rfl
    · rfl
    · exact hs.elim

def nextStage p :=
  rawPresentation core (restrictedExtra (nextExtra core hcore extra)
    (nextPredicate core hcore extra p))

theorem stageNext_rel p
    j :
    nextStage core hcore extra p (stageNextCell core hcore extra p j) =
      FreeGroup.map (stageNextGen core hcore extra p)
        (restrictedBlockPresentation core hcore extra p j) := by
  cases j with
  | inl c =>
      change FreeGroup.map Sum.inl (core c) =
        FreeGroup.map (stageNextGen core hcore extra p)
          (FreeGroup.map Sum.inl (FreeGroup.map Sum.inl (core c)))
      have hm : ((FreeGroup.map (stageNextGen core hcore extra p)).comp
          (FreeGroup.map Sum.inl)).comp (FreeGroup.map Sum.inl) = FreeGroup.map Sum.inl := by
        apply FreeGroup.ext_hom
        intro a
        rfl
      exact (DFunLike.congr_fun hm (core c)).symm
  | inr m =>
      have hm : (FreeGroup.map (stageNextGen core hcore extra p)).comp
          (FreeGroup.map (genEmb m.1)) =
        (FreeGroup.map (flattenBlockGen core hcore extra)).comp
          (FreeGroup.map (genEmb m.1.val)) := by
        apply FreeGroup.ext_hom
        intro x
        cases x with
        | inl x => cases x <;> rfl
        | inr x => rfl
      exact (DFunLike.congr_fun hm
        (familyFiniteSpineWordBlock (restrictedGenus core hcore extra p)
          (restrictedLoops core hcore extra p) m.1 m.2)).symm

def stageNextMap p :=
  PresInclusionFS.mor _ _ (stageNextGen core hcore extra p) (stageNextCell core hcore extra p)
    (stageNextGen_injective core hcore extra p) (stageNextCell core hcore extra p).injective
    (stageNext_rel core hcore extra p)

theorem stageNextMap_generates p : FSGenerates (stageNextMap core hcore extra p) :=
  PresInclusionFS.paddingRelabel_generates _ _ (stageNextGen core hcore extra p)
    (stageNextGen_injective core hcore extra p) (stageNextCell core hcore extra p)
    (stageNext_rel core hcore extra p)

theorem nextStage_cockcroft p
    (hp : FSIsCockcroft (rawPresentation core (restrictedExtra extra p))) :
    FSIsCockcroft (nextStage core hcore extra p) := by
  apply fsIsCockcroft_of_generates (stageNextMap core hcore extra p)
    (stageNextMap_generates core hcore extra p)
  apply fsIsCockcroft_of_generates (restrictedStructuralMap core hcore extra p)
    (restrictedStructuralMap_generates core hcore extra p)
  exact normalizedPresentation_cockcroft core hcore (restrictedExtra extra p) hp

variable {p t : S → Prop} (hpt : ∀ s, p s → t s)

theorem nextStage_square
    x :
    (rawInclusion core (nextExtra core hcore extra)
      (nextPredicate_mono core hcore extra hpt)).cells ((stageNextMap core hcore extra p).cells x) =
    (stageNextMap core hcore extra t).cells ((blockInclusion core hcore extra hpt).cells x) := by
  apply PresInclusionFS.square_cells
  · aesop
  · rintro (c | s) <;> rfl

theorem nextStage_preserves_zero
    (hzero : ∀ x, FSIsFoxCycle (rawPresentation core (restrictedExtra extra p)) x →
      (rawInclusion core extra hpt).cells x = 0)
    {x} (hx : FSIsFoxCycle (nextStage core hcore extra p) x) :
    (rawInclusion core (nextExtra core hcore extra)
      (nextPredicate_mono core hcore extra hpt)).cells x = 0 := by
  apply fsCells_eq_zero_of_generates (stageNextMap core hcore extra p)
    (stageNextMap core hcore extra t) (blockInclusion core hcore extra hpt)
    (rawInclusion core (nextExtra core hcore extra) (nextPredicate_mono core hcore extra hpt))
    (nextStage_square core hcore extra hpt) ?_ (stageNextMap_generates core hcore extra p) hx
  intro y hy
  exact relativeReplacement_preserves_zero core hcore extra hpt hzero hy

theorem nextStage_strict s (hs : t s) (hsp : ¬ p s) :
    ∃ m, nextPredicate core hcore extra t m ∧ ¬ nextPredicate core hcore extra p m := by
  have hq := (surfaceChoice core hcore (extra s)).genus_ge_two
  let m : NamedSpineRel (normalizedGenus core hcore extra s) :=
    Sum.inr (⟨0, by change 0 < (surfaceChoice core hcore (extra s)).genus; omega⟩, false)
  exact ⟨Sum.inl ⟨s, m⟩, hs, hsp⟩

end FiniteChains.RelativeNormalForm

namespace FiniteChains.InitialFS

open RelativeNormalForm
variable {A M : Type}

/-! A concrete initial ambient presentation for every acyclic core.
The added alphabet contains a free padding generator, including when the
core alphabet is empty. All core generators and relators retain their
literal `Sum.inl` labels. No ordering or finiteness of the core is assumed
by the final construction. -/

def chosenOrder (A : Type) :=
  IsWellOrder.linearOrder (@WellOrderingRel A)

abbrev ExtraGen (A : Type) := (A × Bool) ⊕ PUnit

def ExtraCell A :=
  letI := chosenOrder A
  A ⊕ CrossY A

/-- A canonical genuinely new generator, independent of whether `A` is empty. -/
def fresh A : ExtraGen A := Sum.inr PUnit.unit

def generatorEmbedding : GenY A → A ⊕ ExtraGen A
  | Sum.inl a => Sum.inl a
  | Sum.inr b => Sum.inr (Sum.inl b)

theorem generatorEmbedding_injective :
    Function.Injective (generatorEmbedding (A := A)) := by
  intro x y h
  cases x <;> cases y <;> simp_all [generatorEmbedding]

def baseRel (core : M → FreeGroup A) :=
  letI := chosenOrder A
  relY core

def extra (core : M → FreeGroup A) :=
  fun c => FreeGroup.map generatorEmbedding (baseRel core (Sum.inr c))

theorem generatorEmbedding_map_core w :
    FreeGroup.map generatorEmbedding (FreeGroup.map Sum.inl w) =
      FreeGroup.map (Sum.inl (β := ExtraGen A)) w := by
  have h : (FreeGroup.map generatorEmbedding).comp (FreeGroup.map Sum.inl) =
      FreeGroup.map (Sum.inl (β := ExtraGen A)) := by
    apply FreeGroup.ext_hom
    simp [generatorEmbedding]
  exact congrArg (fun f : FreeGroup A →* FreeGroup (A ⊕ ExtraGen A) => f w) h

theorem rawPresentation_eq_padding (core : M → FreeGroup A) :
    rawPresentation core (extra core) = FreePadding.rel (baseRel core) generatorEmbedding := by
  funext c
  cases c with
  | inl m => exact (generatorEmbedding_map_core (core m)).symm
  | inr c => rfl

theorem baseRel_isCockcroft (core : M → FreeGroup A)
    (hcore : Function.Bijective (expMatrix core)) : FSIsCockcroft (baseRel core) := by
  letI := chosenOrder A
  letI := Classical.decEq A
  exact fsIsCockcroft_relY_of_expMatrix_bijective core hcore

theorem baseRel_core_trivial (core : M → FreeGroup A)
    (hcore : Function.Surjective (expMatrix core)) (a : A) :
    (QuotientGroup.mk (FreeGroup.of (Sum.inl a)) : PresGroup (baseRel core)) = 1 := by
  letI : LinearOrder A := chosenOrder A
  exact xEl_eq_one (r := core) (expSurjective_of_expMatrix_surjective core hcore) a

/-- The explicit initial pair is Cockcroft for arbitrary supported core
chains. The extra free generator preserves Cockcroftness by the actual
free-padding structural map and its proved generation theorem. -/
theorem isCockcroft (core : M → FreeGroup A)
    (hcore : Function.Bijective (expMatrix core)) :
    FSIsCockcroft (rawPresentation core (extra core)) := by
  rw [rawPresentation_eq_padding]
  exact fsIsCockcroft_of_generates
    (FreePadding.structuralMap (baseRel core) generatorEmbedding generatorEmbedding_injective)
    (FreePadding.structuralMap_generates (baseRel core) generatorEmbedding generatorEmbedding_injective)
    (baseRel_isCockcroft core hcore)

/-- The original core maps trivially into the actual padded initial group. -/
theorem core_trivial (core : M → FreeGroup A)
    (hcore : Function.Surjective (expMatrix core)) a :
    (QuotientGroup.mk (FreeGroup.of (Sum.inl a)) :
      PresGroup (rawPresentation core (extra core))) = 1 := by
  rw [rawPresentation_eq_padding]
  have h := congrArg (FreePadding.groupHom (baseRel core) generatorEmbedding)
    (baseRel_core_trivial core hcore a)
  assumption

end FiniteChains.InitialFS
