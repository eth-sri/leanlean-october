module

public import RequestProject.Bundle09
public import Mathlib.GroupTheory.PushoutI
public import RequestProject.Bundle03
public import RequestProject.Bundle10
public import RequestProject.Bundle05
public import RequestProject.Bundle08
public import RequestProject.Bundle00
public import RequestProject.Bundle06
public import RequestProject.Bundle07
public import Mathlib.Topology.Connected.TotallyDisconnected
public import RequestProject.Bundle04
public import RequestProject.Bundle02
public import RequestProject.Bundle01
public import Mathlib.AlgebraicTopology.SimplicialSet.NerveNondegenerate
public import Mathlib.Algebra.Category.ModuleCat.Adjunctions
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.AlgebraicTopology.SimplicialSet.Dimension
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Whiskering

@[expose] public section
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
universe u v w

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
    { b := fun s => (Monoid.PushoutI.of s).comp (b s)
      mark := fun s a => by
        rw [MonoidHom.comp_apply, hmark s a, Monoid.PushoutI.of_apply_eq_base]
      rel := fun s m => by rw [MonoidHom.comp_apply, hrel s m, map_one] }
  exact B.injective_substHomF hfill (Monoid.PushoutI.base_injective hj)

end FiniteChains.BlockFamily

namespace FiniteChains.BlockFamily

variable {α Jr Sx : Type} {Zt Mt : Sx → Type}
  (ρ : Jr ⊕ Sx → FreeGroup α)
  (bsub : ∀ s : Sx, Mt s → FreeGroup (α ⊕ Zt s))

/-- Fillings using only the relators of their own block give simultaneous fillings. -/
theorem filledF_of_block_consequences
    (h : ∀ s, FreeGroup.map (Sum.inl (β := Zt s)) (ρ (Sum.inr s)) ∈
      Subgroup.normalClosure (Set.range (bsub s))) : FilledF ρ bsub := by
  intro s
  have hm : (FreeGroup.map (genEmb (Zt := Zt) s)).comp
      (FreeGroup.map (Sum.inl (β := Zt s))) =
      FreeGroup.map (Sum.inl (α := α) (β := Σ s, Zt s)) := by
    apply FreeGroup.ext_hom
    intro a
    simp [genEmb]
  rw [← DFunLike.congr_fun hm (ρ (Sum.inr s))]
  apply Davis.map_mem_normalClosure (FreeGroup.map (genEmb s)) ?_ (h s)
  rintro w ⟨m, rfl⟩
  exact Subgroup.subset_normalClosure ⟨Sum.inr ⟨s, m⟩, rfl⟩

/-- Reindex the source so that just the selected entry is replaced. -/
def oneRel s : (Jr ⊕ {t : Sx // t ≠ s}) ⊕ PUnit.{1} → FreeGroup α :=
  Sum.elim (Sum.elim (fun r => ρ (Sum.inl r)) (fun t => ρ (Sum.inr t.val)))
    (fun _ => ρ (Sum.inr s))

theorem range_oneRel s : Set.range (oneRel ρ s) = Set.range ρ := by
  ext w
  constructor
  · aesop
  · rintro ⟨(r | t), rfl⟩
    · tauto
    · by_cases h : t = s
      · aesop
      · aesop

/-- The reindexing preserves the group and every old word. -/
def oneEquiv s : PresGroup ρ ≃* PresGroup (oneRel ρ s) :=
  QuotientGroup.congr _ _ (MulEquiv.refl _) (by
    rw [MulEquiv.coe_monoidHom_refl, Subgroup.map_id]
    simp only [relSub, range_oneRel])


/-- Injectivity of every individual substitution implies injectivity of their simultaneous
substitution, even for an infinite or empty family of entries. -/
theorem injective_substHomF_of_individual
    hfill
    (hone : ∀ s, FilledF (oneRel ρ s) (fun _ : PUnit.{1} => bsub s))
    (hinj : ∀ s, Function.Injective
      (substHomF (oneRel ρ s) (fun _ : PUnit.{1} => bsub s) (hone s))) :
    Function.Injective (substHomF ρ bsub hfill) := by
  let G s := PresGroup (substPresF (oneRel ρ s) (fun _ : PUnit.{1} => bsub s))
  let j := fun s =>
    (substHomF (oneRel ρ s) (fun _ : PUnit.{1} => bsub s) (hone s)).comp
      (oneEquiv ρ s).toMonoidHom
  let b : ∀ s, FreeGroup (α ⊕ Zt s) →* G s := fun s =>
    (QuotientGroup.mk' _).comp
      (FreeGroup.map (genEmb (Zt := fun _ : PUnit.{1} => Zt s) PUnit.unit))
  apply injective_substHomF_of_separate_receivers hfill j
    (fun s => (hinj s).comp (oneEquiv ρ s).injective) b
  · aesop
  · intro s m
    apply (QuotientGroup.eq_one_iff _).2
    exact Subgroup.subset_normalClosure ⟨Sum.inr ⟨PUnit.unit, m⟩, rfl⟩


abbrev IndividualGroup (s : Sx) :=
  PresGroup (substPresF (oneRel ρ s) (fun _ : PUnit.{1} => bsub s))

/-- The actual inclusion of the generators of one individual substitution. -/
def individualGenEmb s :
    α ⊕ (Σ _ : PUnit.{1}, Zt s) → α ⊕ (Σ t : Sx, Zt t) :=
  Sum.elim Sum.inl (fun p => Sum.inr ⟨s, p.2⟩)

theorem individualGenEmb_old (s : Sx) (w : FreeGroup α) :
    FreeGroup.map (individualGenEmb (Zt := Zt) s)
        (FreeGroup.map (Sum.inl (β := Σ _ : PUnit.{1}, Zt s)) w) =
      FreeGroup.map (Sum.inl (β := Σ t : Sx, Zt t)) w := by
  have h : (FreeGroup.map (individualGenEmb (α := α) (Zt := Zt) s)).comp
      (FreeGroup.map (Sum.inl (β := Σ _ : PUnit.{1}, Zt s))) =
      FreeGroup.map (Sum.inl (β := Σ t : Sx, Zt t)) := by
    apply FreeGroup.ext_hom
    intro a
    simp [individualGenEmb]
  exact DFunLike.congr_fun h w

theorem individualGenEmb_block (s : Sx) (w : FreeGroup (α ⊕ Zt s)) :
    FreeGroup.map (individualGenEmb (Zt := Zt) s)
        (FreeGroup.map (genEmb (Zt := fun _ : PUnit.{1} => Zt s) PUnit.unit) w) =
      FreeGroup.map (genEmb (Zt := Zt) s) w := by
  have h : (FreeGroup.map (individualGenEmb (α := α) (Zt := Zt) s)).comp
      (FreeGroup.map (genEmb (Zt := fun _ : PUnit.{1} => Zt s) PUnit.unit)) =
      FreeGroup.map (genEmb (Zt := Zt) s) := by
    apply FreeGroup.ext_hom
    rintro (a | z) <;> simp [individualGenEmb, genEmb]
  exact DFunLike.congr_fun h w

/-- The canonical map of an individual substituted factor to the simultaneous group.
Its definition uses the genuine simultaneous fillings to kill the other old entries. -/
def factorToFamily (hfill : FilledF ρ bsub) s :
    IndividualGroup ρ bsub s →* PresGroup (substPresF ρ bsub) :=
  QuotientGroup.lift _
    ((QuotientGroup.mk' (relSub (substPresF ρ bsub))).comp
      (FreeGroup.map (individualGenEmb (Zt := Zt) s))) (by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨k, rfl⟩
    change (QuotientGroup.mk (FreeGroup.map (individualGenEmb (Zt := Zt) s)
      (substPresF (oneRel ρ s) (fun _ : PUnit.{1} => bsub s) k)) :
      PresGroup (substPresF ρ bsub)) = 1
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
    (hone : ∀ s, FilledF (oneRel ρ s) (fun _ : PUnit.{1} => bsub s))
    s : PresGroup ρ →* IndividualGroup ρ bsub s :=
  (substHomF (oneRel ρ s) (fun _ : PUnit.{1} => bsub s) (hone s)).comp
    (oneEquiv ρ s).toMonoidHom



/-- The block free group maps to its own individual substituted factor. -/
def individualBlockFree s : FreeGroup (α ⊕ Zt s) →* IndividualGroup ρ bsub s :=
  (QuotientGroup.mk' _).comp
    (FreeGroup.map (genEmb (Zt := fun _ : PUnit.{1} => Zt s) PUnit.unit))

theorem individualBlockFree_mark
    (hone : ∀ s, FilledF (oneRel ρ s) (fun _ : PUnit.{1} => bsub s))
    s a :
    individualBlockFree ρ bsub s (FreeGroup.of (Sum.inl a)) =
      individualBase ρ bsub hone s (QuotientGroup.mk (FreeGroup.of a)) := rfl

theorem individualBlockFree_rel s m :
    individualBlockFree ρ bsub s (bsub s m) = 1 := by
  apply (QuotientGroup.eq_one_iff _).2
  exact Subgroup.subset_normalClosure ⟨Sum.inr ⟨PUnit.unit, m⟩, rfl⟩

/-- A concrete marked receiver in the wide amalgamated product of the individual factors. -/
def familyAmalgamMaps
    (hone : ∀ s, FilledF (oneRel ρ s) (fun _ : PUnit.{1} => bsub s)) :
    BlockMaps ρ bsub (Monoid.PushoutI.base (individualBase ρ bsub hone)) where
  b s := (Monoid.PushoutI.of s).comp (individualBlockFree ρ bsub s)
  mark s a := by
    rw [MonoidHom.comp_apply, individualBlockFree_mark ρ bsub hone,
      Monoid.PushoutI.of_apply_eq_base]
  rel s m := by rw [MonoidHom.comp_apply, individualBlockFree_rel, map_one]

/-- The comparison from the simultaneous presentation to the actual wide pushout. -/
def familyToAmalgam
    (hone : ∀ s, FilledF (oneRel ρ s) (fun _ : PUnit.{1} => bsub s)) :
    PresGroup (substPresF ρ bsub) →* Monoid.PushoutI (individualBase ρ bsub hone) :=
  (familyAmalgamMaps ρ bsub hone).psi

@[simp] theorem familyToAmalgam_old
    (hone : ∀ s, FilledF (oneRel ρ s) (fun _ : PUnit.{1} => bsub s)) a :
    familyToAmalgam ρ bsub hone (QuotientGroup.mk (FreeGroup.of (Sum.inl a))) =
      Monoid.PushoutI.base (individualBase ρ bsub hone)
        (QuotientGroup.mk (FreeGroup.of a)) := rfl


/-- The factor comparison triangle identifies the composite with the genuine pushout injection. -/
theorem familyToAmalgam_comp_factor hfill
    (hone : ∀ s, FilledF (oneRel ρ s) (fun _ : PUnit.{1} => bsub s)) s :
    (familyToAmalgam ρ bsub hone).comp (factorToFamily ρ bsub hfill s) =
      Monoid.PushoutI.of s := by
  have hw : ((familyToAmalgam ρ bsub hone).comp (factorToFamily ρ bsub hfill s)).comp
      (QuotientGroup.mk' _) =
      (Monoid.PushoutI.of (φ := individualBase ρ bsub hone) s).comp
        (QuotientGroup.mk' _) := by
    apply FreeGroup.ext_hom
    rintro (a | ⟨p, z⟩)
    · change familyToAmalgam ρ bsub hone
        (QuotientGroup.mk (FreeGroup.of (Sum.inl a))) =
          Monoid.PushoutI.of s
            (individualBase ρ bsub hone s (QuotientGroup.mk (FreeGroup.of a)))
      rw [familyToAmalgam_old, Monoid.PushoutI.of_apply_eq_base]
    · rfl
  apply MonoidHom.ext
  intro x
  induction x using QuotientGroup.induction_on with
  | _ w => exact DFunLike.congr_fun hw w




/-- Each individual factor embeds when every individual substitution embeds the original group.
The only injectivity input concerns the already constructed individual base maps. -/
theorem factorToFamily_injective hfill
    (hone : ∀ s, FilledF (oneRel ρ s) (fun _ : PUnit.{1} => bsub s))
    (hinj : ∀ s, Function.Injective
      (substHomF (oneRel ρ s) (fun _ : PUnit.{1} => bsub s) (hone s)))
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

/-! The actual core-collapse map, including reversed orientations of surviving cells.
The only input describing the quotient is an equality of free-group words.  The
group map, signed cellular map and Hurewicz reflection are constructed below.
Written proof terms; not compiled in the current proof-first workflow. -/



namespace FiniteChains.CoreSignedCollapse

variable {A B M J : Type}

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
  have h : (dropCore (A := A) (B := B)).comp (FreeGroup.map Sum.inl) = 1 := by aesop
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
      · change (QuotientGroup.mk' (relSub target))
          (dropCore (FreeGroup.map Sum.inl (core m))) = 1
        rw [dropCore_map_inl, map_one]
      · change (QuotientGroup.mk' (relSub target)) (dropCore (extra j)) = 1
        have ht : (QuotientGroup.mk (target j) : PresGroup target) = 1 :=
          (QuotientGroup.eq_one_iff _).mpr
            (Subgroup.subset_normalClosure ⟨j, rfl⟩)
        rw [hword j]
        cases rev j <;> simp [ht])

def coefficientMap : MonoidAlgebra ℤ (PresGroup (corePres core extra)) →+*
    MonoidAlgebra ℤ (PresGroup target) :=
  MonoidAlgebra.mapDomainRingHom ℤ (groupMap core extra target rev hword)

theorem coefficientMap_quot x :
    coefficientMap core extra target rev hword
      (quotRingHom ℤ (relSub (corePres core extra)) x) =
    quotRingHom ℤ (relSub target)
      (MonoidAlgebra.mapDomainRingHom ℤ dropCore x) := by
  induction x using MonoidAlgebra.induction_linear with
  | single g n =>
      change MonoidAlgebra.mapDomain _ (MonoidAlgebra.mapDomain _ (MonoidAlgebra.single g n)) =
        MonoidAlgebra.mapDomain _ (MonoidAlgebra.mapDomain _ (MonoidAlgebra.single g n))
      simp [MonoidAlgebra.mapDomain_single]
      rfl

  | _ => grind
variable [DecidableEq A] [DecidableEq B]

theorem coefficientMap_fox (b : B) (w : FreeGroup (A ⊕ B)) :
    coefficientMap core extra target rev hword
      (quotRingHom ℤ (relSub (corePres core extra)) (fox (Sum.inr b) w)) =
    quotRingHom ℤ (relSub target) (fox b (dropCore w)) := by
  rw [coefficientMap_quot]
  congr 1
  symm
  apply fox_subst_coordinate
  simp_all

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
  rw [fox_map_of_not_mem_range Sum.inl (fun _ => Sum.inr_ne_inl), map_zero]

theorem matrix_extra b j :
    coefficientMap core extra target rev hword
      (foxMatrixPres (corePres core extra) (Sum.inr b) (Sum.inr j)) =
      if rev j then -foxMatrixPres target b j else foxMatrixPres target b j := by
  erw [coefficientMap_fox, hword j]
  cases h : rev j
  · rfl
  · exact quotientFox_inv_relator target b j

variable [Fintype M] [Fintype J]

end FiniteChains.CoreSignedCollapse

/-! The quotient cube cells are the actual coordinate cubes used in the geometric collapse. -/

namespace FiniteChains.Davis
open RACG Mirror
variable {V : Type} [DecidableEq V] [Fintype V] {A : CommRel V}

/-- Zero parity is the positive corner, consistently with the corner removed in `QOld`. -/
def qCubeToCoordinate (c : QCube A) : Cube V := fun v =>
  if v ∈ c.spx then CubeCoord.free else if c.sgn v = 0 then CubeCoord.pos else CubeCoord.neg

@[simp] theorem freeSet_qCubeToCoordinate (c : QCube A) :
    freeSet (qCubeToCoordinate c) = c.spx := by
  ext v
  by_cases hv : v ∈ c.spx <;> by_cases hs : c.sgn v = 0 <;>
    simp [qCubeToCoordinate, hv, hs]

/-- The same admissible cells as the cube-poset quotient, expressed in coordinates. -/
def CoordinateCube (A : CommRel V) := {c : Cube V // IsSimplex A (freeSet c)}

def coordinateToQCube (c : CoordinateCube A) : QCube A where
  spx := freeSet c.1
  sgn v := match c.1 v with
    | CubeCoord.neg => 1
    | _ => 0
  isSimplex := c.2
  sgn_eq_zero v hv := by
    rw [mem_freeSet] at hv
    simp [hv]

@[simp] theorem coordinateToQCube_toCoordinate (c : CoordinateCube A) :
    qCubeToCoordinate (coordinateToQCube c) = c.1 := by
  funext v
  cases h : c.1 v <;> simp [qCubeToCoordinate, coordinateToQCube, mem_freeSet, h]

/-- The coordinate identification is an actual equivalence of cell sets. -/
def qCubeCoordinateEquiv : QCube A ≃ CoordinateCube A where
  toFun c := ⟨qCubeToCoordinate c, by simpa using c.isSimplex⟩
  invFun := coordinateToQCube
  left_inv c := by
    apply QCube.ext'
    · exact freeSet_qCubeToCoordinate c
    · intro v hv
      change (match qCubeToCoordinate c v with | CubeCoord.neg => 1 | _ => 0) = c.sgn v
      have hz : c.sgn v = 0 ∨ c.sgn v = 1 := by
        generalize c.sgn v = z
        revert z
        decide
      rcases hz with hz | hz <;> simp [qCubeToCoordinate, hv, hz]
  right_inv c := Subtype.ext (coordinateToQCube_toCoordinate c)

/-- The positive corner cubes of the quotient are precisely the cubes meeting the cut. -/
theorem qCubeToCoordinate_sgn_zero (c : QCube A) (hc : c.sgn = 0) :
    qCubeToCoordinate c = posCube c.spx := by
  funext v
  simp [qCubeToCoordinate, posCube, hc]

/-- Recover the parity sign from the actual fixed coordinate. -/
theorem qCubeToCoordinate_parity (c : QCube A) (v : V) :
    (match qCubeToCoordinate c v with | CubeCoord.neg => (1 : ZMod 2) | _ => 0) =
      c.sgn v := by
  exact congrArg (fun d => d.sgn v) (qCubeCoordinateEquiv.left_inv c)

/-- A coordinate cube is a face of another when each coordinate of the larger cube is
 free or agrees with the smaller cube. -/
def CoordinateFace (c d : Cube V) : Prop := ∀ v, d v = CubeCoord.free ∨ c v = d v

/-- The poset used in the full Davis nerve is exactly the coordinate-cube face poset. -/
theorem qCubeToCoordinate_face_iff (c d : QCube A) :
    c ≤ d ↔ CoordinateFace (qCubeToCoordinate c) (qCubeToCoordinate d) := by
  constructor
  · intro h v
    by_cases hv : v ∈ d.spx
    · simp_all [qCubeToCoordinate]
    · right
      have hvc : v ∉ c.spx := fun hc => hv (h.1 hc)
      simp [qCubeToCoordinate, hv, hvc, h.2 v hv]
  · intro h
    refine ⟨?_, ?_⟩
    · intro v hv
      have hc : qCubeToCoordinate c v = CubeCoord.free := by
        simp [qCubeToCoordinate, hv]
      have hd : qCubeToCoordinate d v = CubeCoord.free := by
        rcases h v with hd | hd
        · exact hd
        · simp_all
      have hm := mem_freeSet.mpr hd
      simpa using hm
    · intro v hv
      have hd : qCubeToCoordinate d v ≠ CubeCoord.free := by
        intro he
        have hm := mem_freeSet.mpr he
        rw [freeSet_qCubeToCoordinate] at hm
        exact hv hm
      have he := (h v).resolve_left hd
      rw [← qCubeToCoordinate_parity c v, ← qCubeToCoordinate_parity d v, he]


end FiniteChains.Davis

namespace FiniteChains.Davis


variable {P : Type} [PartialOrder P] [DecidableEq P] [Fintype P]

end FiniteChains.Davis

/-! Extending a flat boundary section across the actual triangulated collar. -/
namespace FiniteChains.Comb.OrdCocycle
variable {P : Type u} [Preorder P] {G : Type v} [Group G]
  {Ω : Type w} [MulAction G Ω] (c : OrdCocycle P G) (s : P → Ω)

theorem flat_edge_trans {a b d} (hab : a ≤ b) (hbd : b ≤ d)
    (h₁ : c.val a b • s b = s a) (h₂ : c.val b d • s d = s b) :
    c.val a d • s d = s a := by grind [c.comp, mul_smul]

theorem flat_edge_of_top {a b d} (hab : a ≤ b) (hbd : b ≤ d)
    (h₁ : c.val a d • s d = s a) (h₂ : c.val b d • s d = s b) :
    c.val a b • s b = s a := by grind [mul_smul, c.comp]

theorem flat_edge_of_bottom {a b d} (hab : a ≤ b) (hbd : b ≤ d)
    (h₁ : c.val a b • s b = s a) (h₂ : c.val a d • s d = s a) :
    c.val b d • s d = s b := by
  calc
    c.val b d • s d = (c.val a b)⁻¹ • (c.val a d • s d) := by
      rw [← c.comp hab hbd, mul_smul, inv_smul_smul]
    _ = (c.val a b)⁻¹ • s a := by rw [h₂]
    _ = s b := by rw [← h₁, inv_smul_smul]

end FiniteChains.Comb.OrdCocycle

namespace FiniteChains.Davis.SurfaceSection
open Mirror Comb
variable {κ ι : Type u} {M : ℕ} [NeZero M]
  {vc : Fin M → κ} {ec : Fin M → ι} (hc : Compat vc ec)
  {G : Type v} [Group G] {Ω : Type w} [MulAction G Ω]
  (c : OrdCocycle (SCell vc ec hc) G) (rv : κ → Ω) (re : ι → Ω)

def collarValue (p : Fin M) : Ω :=
  c.val (cW hc p) (cD hc p) • ((c.val (cV hc p) (cD hc p))⁻¹ • rv (vc p))

/-- Values on all actual surface cells. The centre is chosen after proving
that the collar data propagate consistently through the fan. -/
def surfaceSection (centre : Ω) : SCell vc ec hc → Ω
  | .vtx v => rv v
  | .bed e => re e
  | .cvx p => collarValue hc c rv p
  | .ced p => (c.val (cW hc p) (cF hc p))⁻¹ • collarValue hc c rv p
  | .dia p => (c.val (cV hc p) (cD hc p))⁻¹ • rv (vc p)
  | .gdi p => (c.val (cV hc p) (cG hc p))⁻¹ • rv (vc p)
  | .tr1 p => (c.val (cE hc p) (cT1 hc p))⁻¹ • re (ec p)
  | .tr2 p => (c.val (cV hc p) (cT2 hc p))⁻¹ • rv (vc p)
  | .ctr => centre
  | .rad p => (c.val (cC hc) (cR hc p))⁻¹ • centre
  | .inn p => (c.val (cC hc) (cI hc p))⁻¹ • centre

end FiniteChains.Davis.SurfaceSection

namespace FiniteChains.BlockFamily
section Chains

variable {Jr Sx R : Type u} {Mt : Sx → Type u} [Ring R]

/-- The part of a two-chain supported on the substituted blocks. -/
def fsBlockPart (x : (Jr ⊕ (Σ s, Mt s)) →₀ R) : (Σ s, Mt s) →₀ R :=
  x.comapDomain Sum.inr Sum.inr_injective.injOn

/-- The actual finitely supported chain in one block. -/
def fsBlockSlice (x : (Jr ⊕ (Σ s, Mt s)) →₀ R) s : Mt s →₀ R :=
  (fsBlockPart x).split s

@[simp] theorem fsBlockSlice_apply (x : (Jr ⊕ (Σ s, Mt s)) →₀ R)
    s m : fsBlockSlice x s m = x (Sum.inr ⟨s, m⟩) := rfl

/-- Only the finitely many occupied block labels are needed for coefficients. -/
def fsBlockSupport (x : (Jr ⊕ (Σ s, Mt s)) →₀ R) : Finset Sx :=
  (fsBlockPart x).splitSupport

theorem fsBlockSlice_eq_zero_of_not_mem (x : (Jr ⊕ (Σ s, Mt s)) →₀ R)
    {s} (hs : s ∉ fsBlockSupport x) : fsBlockSlice x s = 0 := by
  by_contra h
  exact hs ((Finsupp.mem_splitSupport_iff_nonzero (fsBlockPart x) s).mpr h)

/-- A finitely supported family of polygon coefficients expands along the
actual finitely supported surface chains. -/
def fsFillBlocks (c : ∀ s, Mt s →₀ R) (w : Sx →₀ R) : (Σ s, Mt s) →₀ R := by
  classical
  refine Finsupp.onFinset (w.support.sigma fun s => (c s).support)
    (fun p => w p.1 * c p.1 p.2) ?_
  intro p hp
  apply Finset.mem_sigma.mpr
  constructor
  · apply Finsupp.mem_support_iff.mpr
    intro hw
    exact hp (by change w p.1 * c p.1 p.2 = 0; rw [hw, zero_mul])
  · apply Finsupp.mem_support_iff.mpr
    intro hc
    exact hp (by change w p.1 * c p.1 p.2 = 0; rw [hc, mul_zero])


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
        exact add_mul _ _ _
  map_smul' a y := by
    ext k
    cases k with
    | inl j => rfl
    | inr p =>
        exact mul_assoc _ _ _

@[simp] theorem fsCellsBase_inl (c : ∀ s, Mt s →₀ R)
    (y : (Jr ⊕ Sx) →₀ R) j :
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
  · grind
  · have hz := congrArg (fun b : Mt s →₀ R => b m)
      (fsBlockSlice_eq_zero_of_not_mem x hs)
    simpa [fsBlockSlice_apply, Finsupp.zero_apply, w,
      Finsupp.onFinset_apply, if_neg hs, zero_mul] using hz

/-- Assemble the local surface coefficients and the retained coefficients into
an actual preimage of the full substituted two-chain. -/
theorem exists_fsCellsBase_preimage (c : ∀ s, Mt s →₀ R)
    (x : (Jr ⊕ (Σ s, Mt s)) →₀ R)
    (h : ∀ s, ∃ a : R, ∀ m, x (Sum.inr ⟨s, m⟩) = a * c s m) :
    ∃ y : (Jr ⊕ Sx) →₀ R, fsCellsBase c y = x ∧
      (∀ j, y (Sum.inl j) = x (Sum.inl j)) ∧
      (y.comapDomain Sum.inr Sum.inr_injective.injOn).support ⊆ fsBlockSupport x := by
  obtain ⟨w, hw, he⟩ := exists_fsBlockCoefficients c x h
  let y :=
    Finsupp.sumElim (x.comapDomain Sum.inl Sum.inl_injective.injOn) w
  refine ⟨y, ?_, fun _ => rfl, ?_⟩
  · aesop
  · aesop

end Chains

section Fox

variable {α Jr Sx : Type u} {Zt Mt : Sx → Type u}
  [DecidableEq α] [DecidableEq Sx] [∀ s, DecidableEq (Zt s)]
  (ρ : Jr ⊕ Sx → FreeGroup α)
  (bsub : ∀ s, Mt s → FreeGroup (α ⊕ Zt s))


/-- The existing genuine finitely supported Fox boundary, in matrix coordinates. -/
theorem fsCoverSecondBoundary_apply {A J : Type u} [DecidableEq A]
    (σ : J → FreeGroup A) x i :
    coverSecondBoundary (relSub σ) σ x i =
      x.sum (fun j a => a * foxMatrixPres σ i j) := by
  simp [coverSecondBoundary, Finsupp.linearCombination_apply, Finsupp.sum,
    Finsupp.finset_sum_apply, Finsupp.smul_apply, smul_eq_mul]
  rfl

local notation "R'" => MonoidAlgebra ℤ (PresGroup (substPresF ρ bsub))

/-- Internal coordinates of the actual substituted Fox boundary see exactly
one block, with a finite sum even for an infinite block-relator set. -/
theorem fsCoverSecondBoundary_inr
    x s z :
    coverSecondBoundary (relSub (substPresF ρ bsub)) (substPresF ρ bsub) x
        (Sum.inr ⟨s, z⟩) =
      (fsBlockSlice x s).sum (fun m a => a *
        foxMatrixPres (substPresF ρ bsub) (Sum.inr ⟨s, z⟩) (Sum.inr ⟨s, m⟩)) := by
  rw [fsCoverSecondBoundary_apply]
  let old := x.comapDomain Sum.inl Sum.inl_injective.injOn
  let blocks := fsBlockPart x
  have hx : x = Finsupp.sumElim old blocks := by aesop
  have ho : old.sum (fun j a => a *
      foxMatrixPres (substPresF ρ bsub) (Sum.inr ⟨s, z⟩) (Sum.inl j)) = 0 := by
    simp [foxMatrix_inr_inl ρ bsub]
  calc
    x.sum (fun k a => a * foxMatrixPres (substPresF ρ bsub) (Sum.inr ⟨s, z⟩) k) =
        old.sum (fun j a => a *
          foxMatrixPres (substPresF ρ bsub) (Sum.inr ⟨s, z⟩) (Sum.inl j)) +
        blocks.sum (fun p a => a *
          foxMatrixPres (substPresF ρ bsub) (Sum.inr ⟨s, z⟩) (Sum.inr p)) := by
      rw [hx, Finsupp.sum_sumElim]
      rfl
    _ = blocks.sum (fun p a => a *
        foxMatrixPres (substPresF ρ bsub) (Sum.inr ⟨s, z⟩) (Sum.inr p)) := by
      rw [ho, zero_add]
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
        simp [hz]

/-- The geometric block-local B2 input, with genuine finite support in the
block relators and coefficients in the whole substituted presentation group. -/
def BlockSurfaceGeneratesFS (c : ∀ s, Mt s →₀ R') : Prop :=
  ∀ (s : Sx) (β : Mt s →₀ R'),
    (∀ z, β.sum (fun m a => a *
      foxMatrixPres (substPresF ρ bsub) (Sum.inr ⟨s, z⟩) (Sum.inr ⟨s, m⟩)) = 0) →
    ∃ w, ∀ m, β m = w * c s m

/-- A finite-block geometric B2 calculation feeds the arbitrary-family
assembly directly. Only each individual block's relator set is finite;
the ambient family and the retained presentation have no finiteness bound. -/
theorem blockSurfaceGeneratesFS_of_finite_blocks [∀ s, Fintype (Mt s)]
    c
    (hblock : ∀ (s : Sx) (β : Mt s → R'),
      (∀ z, ∑ m : Mt s, β m *
        foxMatrixPres (substPresF ρ bsub) (Sum.inr ⟨s, z⟩) (Sum.inr ⟨s, m⟩) = 0) →
      ∃ w, ∀ m, β m = w * c s m) :
    BlockSurfaceGeneratesFS ρ bsub c := by
  intro s β hβ
  apply hblock s β
  intro z
  simp_all [Finsupp.sum_fintype, zero_mul]

/-- Block-local B2 supplies a finite global preimage for every chain whose
actual Fox boundary lies entirely on the old generators. No finite-family
assumption and no global generation hypothesis is used. -/
theorem fsCellsBase_preimage_of_internal_zero (c : ∀ s, Mt s →₀ R')
    (hblock : BlockSurfaceGeneratesFS ρ bsub c)
    (x : (Jr ⊕ (Σ s, Mt s)) →₀ R')
    (hx : ∀ (s : Sx) (z : Zt s),
      coverSecondBoundary (relSub (substPresF ρ bsub)) (substPresF ρ bsub) x
        (Sum.inr ⟨s, z⟩) = 0) :
    ∃ y, fsCellsBase c y = x ∧
      (∀ j, y (Sum.inl j) = x (Sum.inl j)) ∧
      (y.comapDomain Sum.inr Sum.inr_injective.injOn).support ⊆ fsBlockSupport x := by
  apply exists_fsCellsBase_preimage c x
  intro s
  apply hblock s (fsBlockSlice x s)
  intro z
  simp_all [fsCoverSecondBoundary_inr]

/-- The actual coefficient-changing structural map has finite support at both
levels; its coefficient map is the already constructed `coeffF`. -/
def fsCellsF (hfill : FilledF ρ bsub) (c : ∀ s, Mt s →₀ R')
    (y : (Jr ⊕ Sx) →₀ MonoidAlgebra ℤ (PresGroup ρ)) :
    (Jr ⊕ (Σ s, Mt s)) →₀ R' :=
  fsCellsBase c (y.mapRange (coeffF ρ bsub hfill) (map_zero _))



end Fox

section
variable {A Jr S : Type u} {I Z M : S → Type u}
  (ρ : Jr ⊕ S → FreeGroup A) (u : ∀ s, I s → FreeGroup A)
  (β : ∀ s, M s → FreeGroup (I s ⊕ Z s))
def markedBlockHom s : PresGroup (β s) →*
    PresGroup (substPresF ρ (fun s m => blockSubst u s (β s m))) :=
  QuotientGroup.lift _
    ((QuotientGroup.mk' (relSub (substPresF ρ (fun s m => blockSubst u s (β s m))))).comp
      ((FreeGroup.map (genEmb s)).comp (blockSubst u s))) (by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨m, rfl⟩
    exact (QuotientGroup.eq_one_iff _).mpr
      (Subgroup.subset_normalClosure ⟨Sum.inr ⟨s, m⟩, rfl⟩))


theorem markedBlockHom_coeff s x :
    MonoidAlgebra.mapDomainRingHom ℤ (markedBlockHom ρ u β s)
      (quotRingHom ℤ (relSub (β s)) x) =
    quotRingHom ℤ (relSub (substPresF ρ (fun s m => blockSubst u s (β s m))))
      (freeRingMap (genEmb s) (MonoidAlgebra.mapDomainRingHom ℤ (blockSubst u s) x)) := by
  change MonoidAlgebra.mapDomainRingHom ℤ (markedBlockHom ρ u β s)
      (MonoidAlgebra.mapDomainRingHom ℤ (QuotientGroup.mk' (relSub (β s))) x) =
    MonoidAlgebra.mapDomainRingHom ℤ
      (QuotientGroup.mk' (relSub (substPresF ρ (fun s m => blockSubst u s (β s m)))))
      (MonoidAlgebra.mapDomainRingHom ℤ (FreeGroup.map (genEmb s))
        (MonoidAlgebra.mapDomainRingHom ℤ (blockSubst u s) x))
  simp only [BlockMor.mapDomainRingHom_comp']
  congr 1

variable [DecidableEq A] [DecidableEq S]
  [∀ s, DecidableEq (I s)] [∀ s, DecidableEq (Z s)]

/-- The internal column of the substituted presentation is precisely the block
column with its coefficients sent through the constructed block homomorphism. -/
theorem foxMatrix_markedBlock_internal s z m :
    foxMatrixPres (substPresF ρ (fun s m => blockSubst u s (β s m)))
      (Sum.inr ⟨s, z⟩) (Sum.inr ⟨s, m⟩) =
    MonoidAlgebra.mapDomainRingHom ℤ (markedBlockHom ρ u β s)
      (foxMatrixPres (β s) (Sum.inr z) m) := by
  rw [foxMatrixPres, foxMatrixPres, markedBlockHom_coeff, substPresF_inr]
  change quotRingHom ℤ _
      (fox (genEmb s (Sum.inr z)) (FreeGroup.map (genEmb s) (blockSubst u s (β s m)))) = _
  rw [fox_map (genEmb s) (genEmb_injective s), fox_blockSubst_internal]
end

end FiniteChains.BlockFamily

/-! Relator reindexing for arbitrary presentations and finitely supported
chains. No finiteness of the generators or relators is imposed.
Pending Lean verification. -/



namespace FiniteChains.RelatorReindex
open BlockFamily

variable {A J K : Type u} [DecidableEq A]
  (ρ : J → FreeGroup A) (τ : K → FreeGroup A) (e : J ≃ K)
  (hrel : ∀ j, τ (e j) = ρ j)

def cellsFS (v : J →₀ MonoidAlgebra ℤ (PresGroup ρ)) :
    K →₀ MonoidAlgebra ℤ (PresGroup τ) :=
  Finsupp.mapDomain e (v.mapRange (coefficientMap ρ τ e hrel) (map_zero _))

@[simp] theorem cellsFS_apply_image
    v j :
    cellsFS ρ τ e hrel v (e j) = coefficientMap ρ τ e hrel (v j) := by simp [cellsFS, Finsupp.mapRange_apply]

theorem cellsFS_apply v k :
    cellsFS ρ τ e hrel v k = coefficientMap ρ τ e hrel (v (e.symm k)) := by grind [Equiv.apply_symm_apply, cellsFS_apply_image]

@[simp] theorem cellsFS_single j a :
    cellsFS ρ τ e hrel (Finsupp.single j a) =
      Finsupp.single (e j) (coefficientMap ρ τ e hrel a) := by
  simp [cellsFS, Finsupp.mapRange_single, Finsupp.mapDomain_single]

theorem cellsFS_add v w :
    cellsFS ρ τ e hrel (v + w) = cellsFS ρ τ e hrel v + cellsFS ρ τ e hrel w := by grind [cellsFS_apply, Finsupp.add_apply]

theorem cellsFS_boundary_apply v a :
    coverSecondBoundary (relSub τ) τ (cellsFS ρ τ e hrel v) a =
      coefficientMap ρ τ e hrel (coverSecondBoundary (relSub ρ) ρ v a) := by
  induction v using Finsupp.induction_linear with
  | zero => simp [cellsFS]
  | add v w hv hw => simp_all [cellsFS_add, map_add, Finsupp.add_apply]
  | single j c =>
      simp only [cellsFS_single, fsCoverSecondBoundary_apply, Finsupp.sum_single_index,
        zero_mul, map_mul, coefficientMap_matrix]

theorem cellsFS_cycle v
    (hv : FSIsFoxCycle ρ v) : FSIsFoxCycle τ (cellsFS ρ τ e hrel v) := by
  change coverSecondBoundary (relSub ρ) ρ v = 0 at hv
  apply Finsupp.ext
  intro a
  simp_all [cellsFS_boundary_apply, Finsupp.zero_apply, map_zero]

theorem cellsFS_aug v k :
    augPres τ (cellsFS ρ τ e hrel v k) = augPres ρ (v (e.symm k)) := by
  rw [cellsFS_apply]
  exact augQ_mapDomain (groupMap ρ τ e hrel) (v (e.symm k))

include hrel in
theorem fsIsCockcroft_of (hτ : FSIsCockcroft τ) : FSIsCockcroft ρ := by
  intro v hv j
  have h := hτ (cellsFS ρ τ e hrel v) (cellsFS_cycle ρ τ e hrel v hv) (e j)
  grind [cellsFS_aug, Equiv.symm_apply_apply]

end FiniteChains.RelatorReindex

/-! Core collapse and Hurewicz reflection for arbitrary cell sets.  Only the
individual chains are finitely supported.  Core H2 vanishing is expressed by
injectivity of the genuine finitely supported exponent-sum map.
Pending Lean verification; no finiteness of the core or family is assumed. -/


namespace FiniteChains

open BlockFamily

variable {A B M J : Type} [DecidableEq A] [DecidableEq B]

theorem expMatrix_augmentation (ρ : J → FreeGroup A)
    v :
    expMatrix ρ (v.mapRange (augPres ρ) (map_zero _)) =
      (coverSecondBoundary (relSub ρ) ρ v).mapRange (augPres ρ) (map_zero _) := by
  have hadd {I : Type} (x y : I →₀ MonoidAlgebra ℤ (PresGroup ρ)) :
      (x + y).mapRange (augPres ρ) (map_zero _) =
        x.mapRange (augPres ρ) (map_zero _) + y.mapRange (augPres ρ) (map_zero _) := by
    ext i : 1
    exact map_add (augPres ρ) _ _
  induction v using Finsupp.induction_linear with
  | single j a =>
      simp only [Finsupp.mapRange_single, expMatrix, coverSecondBoundary,
        Finsupp.linearCombination_single]
      ext i : 1
      change augPres ρ a * expVec (ρ j) i =
        augPres ρ (a * foxMatrixPres ρ i j)
      rw [map_mul, augPres_foxMatrixPres, expVec_apply]
      rfl

  | _ => simp_all
/-- Core rows of a supported chain on retained core cells are unchanged. -/
theorem corePres_expMatrix_retained (core : M → FreeGroup A)
    (extra : J → FreeGroup (A ⊕ B)) (c : M →₀ ℤ) a :
    expMatrix (corePres core extra) (Finsupp.mapDomain Sum.inl c) (Sum.inl a) =
      expMatrix core c a := by
  induction c using Finsupp.induction_linear with
  | single m n =>
      simp only [Finsupp.mapDomain_single, expMatrix, Finsupp.linearCombination_single,
        Finsupp.smul_apply, smul_eq_mul, expVec_apply]
      erw [expSum_map_inl]

  | _ => simp_all [Finsupp.mapDomain_add, map_add, Finsupp.add_apply]
/-- Injectivity on supported core chains reflects vanishing when the extra
coordinates vanish.  This is the actual H2 injection used by terminal B3. -/
theorem corePres_expMatrix_kernel_reflect (core : M → FreeGroup A)
    (extra : J → FreeGroup (A ⊕ B)) (hcore : Function.Injective (expMatrix core))
    (c : (M ⊕ J) →₀ ℤ) (hc : expMatrix (corePres core extra) c = 0)
    (hextra : ∀ j, c (Sum.inr j) = 0) : c = 0 := by
  let d := c.comapDomain Sum.inl Sum.inl_injective.injOn
  have he : Finsupp.mapDomain Sum.inl d = c := by
    apply Finsupp.mapDomain_comapDomain Sum.inl Sum.inl_injective c
    rintro (m | j) h
    · exact ⟨m, rfl⟩
    · simp_all
  have hd : expMatrix core d = 0 := by
    ext a
    rw [← corePres_expMatrix_retained core extra d a, he, hc]
    rfl
  simp_all

theorem corePres_fsAugmentation_reflect (core : M → FreeGroup A)
    (extra : J → FreeGroup (A ⊕ B)) (hcore : Function.Injective (expMatrix core))
    (v : (M ⊕ J) →₀ MonoidAlgebra ℤ (PresGroup (corePres core extra)))
    (hv : FSIsFoxCycle (corePres core extra) v)
    (hextra : ∀ j, augPres (corePres core extra) (v (Sum.inr j)) = 0) :
    ∀ j, augPres (corePres core extra) (v j) = 0 := by
  let c := v.mapRange (augPres (corePres core extra)) (map_zero _)
  have hc : expMatrix (corePres core extra) c = 0 := by
    rw [expMatrix_augmentation, hv, Finsupp.mapRange_zero]
  have hz := corePres_expMatrix_kernel_reflect core extra hcore c hc hextra
  intro j
  exact congrArg (fun c => c j) hz

namespace CoreSignedCollapse

variable (core : M → FreeGroup A) (extra : J → FreeGroup (A ⊕ B))
  (target : J → FreeGroup B) (rev : J → Bool)
  (hword : ∀ j, dropCore (extra j) = if rev j then (target j)⁻¹ else target j)

/-- The supported signed collapse has support contained in the extra part
of the original chain's support. -/
def cellsFS (v : (M ⊕ J) →₀ MonoidAlgebra ℤ (PresGroup (corePres core extra))) :
    J →₀ MonoidAlgebra ℤ (PresGroup target) :=
  Finsupp.onFinset (v.comapDomain Sum.inr Sum.inr_injective.injOn).support
    (fun j => if rev j then -coefficientMap core extra target rev hword (v (Sum.inr j))
      else coefficientMap core extra target rev hword (v (Sum.inr j))) (by
    intro j hj
    apply Finsupp.mem_support_iff.mpr
    intro hz
    have hz' : v (Sum.inr j) = 0 := hz
    apply hj
    simp only [hz', map_zero, neg_zero, ite_self])

@[simp] theorem cellsFS_apply
    v j :
    cellsFS core extra target rev hword v j =
      if rev j then -coefficientMap core extra target rev hword (v (Sum.inr j))
        else coefficientMap core extra target rev hword (v (Sum.inr j)) := rfl

@[simp] theorem cellsFS_zero : cellsFS core extra target rev hword 0 = 0 := by aesop

theorem cellsFS_add v w :
    cellsFS core extra target rev hword (v + w) =
      cellsFS core extra target rev hword v + cellsFS core extra target rev hword w := by
  ext j : 1
  cases h : rev j <;> simp [cellsFS_apply, h, map_add, add_comm]

@[simp] theorem cellsFS_single_core m
    a :
    cellsFS core extra target rev hword (Finsupp.single (Sum.inl m) a) = 0 := by aesop

@[simp] theorem cellsFS_single_extra j
    a :
    cellsFS core extra target rev hword (Finsupp.single (Sum.inr j) a) =
      Finsupp.single j (if rev j then -coefficientMap core extra target rev hword a
        else coefficientMap core extra target rev hword a) := by
  ext k : 1
  by_cases h : j = k
  · simp_all
  · simp_all

theorem cellsFS_boundary_apply
    v b :
    coverSecondBoundary (relSub target) target (cellsFS core extra target rev hword v) b =
      coefficientMap core extra target rev hword
        (coverSecondBoundary (relSub (corePres core extra)) (corePres core extra) v
          (Sum.inr b)) := by
  induction v using Finsupp.induction_linear with
  | single j a =>
      cases j with
      | inl m =>
          rw [fsCoverSecondBoundary_apply, fsCoverSecondBoundary_apply]
          simp [Finsupp.sum_single_index, matrix_core]
      | inr j =>
          rw [cellsFS_single_extra, fsCoverSecondBoundary_apply, fsCoverSecondBoundary_apply]
          simp [Finsupp.sum_single_index, matrix_extra]

  | _ => simp_all [cellsFS_add, map_add, Finsupp.add_apply]
theorem cellsFS_cycle
    v
    (hv : FSIsFoxCycle (corePres core extra) v) :
    FSIsFoxCycle target (cellsFS core extra target rev hword v) := by
  ext b : 1
  rw [cellsFS_boundary_apply, hv, Finsupp.zero_apply, map_zero]
  rfl

theorem hurewiczFS_reflect (hcore : Function.Injective (expMatrix core))
    (v : (M ⊕ J) →₀ MonoidAlgebra ℤ (PresGroup (corePres core extra)))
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
  grind [cellsFS_apply]

include hword in
theorem fsIsCockcroft (hcore : Function.Injective (expMatrix core))
    (htarget : FSIsCockcroft target) : FSIsCockcroft (corePres core extra) := by
  intro v hv
  exact hurewiczFS_reflect core extra target rev hword hcore v hv
    (htarget _ (cellsFS_cycle core extra target rev hword v hv))

end CoreSignedCollapse
end FiniteChains

/-! The actual initial presentation `relY` is Cockcroft for an arbitrary
acyclic core. All cycle computations use finite-support chains. The
pointwise Fox and first-order augmentation calculations are those of the
original construction; no finite presentation is substituted for the core. -/



namespace FiniteChains
open BlockFamily

variable {I J : Type} [LinearOrder I] [DecidableEq I] (r : J → FreeGroup I)

theorem expSurjective_of_expMatrix_surjective
    (h : Function.Surjective (expMatrix r)) : ExpSurjective r := by tauto

/-- A supported cycle can be read through any additive coefficient
functional which detects one cell. -/
theorem fs_boundary_extract {A L : Type} [DecidableEq A]
    (ρ : L → FreeGroup A) (ψ : MonoidAlgebra ℤ (PresGroup ρ) →+ ℤ)
    a k s
    (hterm : ∀ (j : L) (z : MonoidAlgebra ℤ (PresGroup ρ)),
      ψ (z * foxMatrixPres ρ a j) = if j = k then s * augPres ρ z else 0)
    v :
    ψ (coverSecondBoundary (relSub ρ) ρ v a) = s * augPres ρ (v k) := by
  induction v using Finsupp.induction_linear with
  | single j z =>
      rw [fsCoverSecondBoundary_apply, Finsupp.sum_single_index (zero_mul _), hterm]
      by_cases hj : j = k
      · simp_all
      · simp [hj]

  | _ => simp_all [map_add, Finsupp.add_apply, mul_add]
theorem psiY_mid_cross_zero (hM : ExpSurjective r) i
    c z :
    psiY r (i, true)
      (z * foxMatrixPres (relY r) (Sum.inr (i, false)) (Sum.inr (Sum.inr c))) = 0 := by
  obtain ⟨⟨⟨p, q⟩, hpq⟩, u, w⟩ := c
  rw [psiY_cross_term hM]
  have hfirst : ((i, false) : I × Bool) = (p, u) → (q, w) ≠ (i, true) := by grind
  have hsecond : ((i, false) : I × Bool) = (q, w) → (p, u) ≠ (i, true) := by grind
  by_cases h₁ : ((i, false) : I × Bool) = (p, u) <;>
    by_cases h₂ : ((i, false) : I × Bool) = (q, w)
  · simp_all
  · simp_all
  · simp_all
  · grind

theorem psiY_mid_cell (hM : ExpSurjective r) i
    c z :
    psiY r (i, true) (z * foxMatrixPres (relY r) (Sum.inr (i, false)) c) =
      if c = Sum.inr (Sum.inl i) then augPres (relY r) z else 0 := by
  cases c with
  | inl j => simp [foxMatrix_inr_inl, mul_zero, map_zero]
  | inr c =>
    cases c with
    | inl k =>
      by_cases hk : k = i
      · subst k
        rw [foxMatrix_inr_mid hM, if_pos rfl]
        simpa using psiY_mul_sub_one r (i, true) (i, true) z
      · simp_all [foxMatrix_inr_mid]
    | inr c => simp_all [psiY_mid_cross_zero]

theorem fs_aug_cycle_mid (hM : ExpSurjective r)
    {v}
    (hv : FSIsFoxCycle (relY r) v) i :
    augPres (relY r) (v (Sum.inr (Sum.inl i))) = 0 := by
  have h := fs_boundary_extract (relY r) (psiY r (i, true)).toAddMonoidHom
    (Sum.inr (i, false)) (Sum.inr (Sum.inl i)) 1
    (by intro c z; simpa using psiY_mid_cell r hM i c z) v
  rw [hv, Finsupp.zero_apply, map_zero, one_mul] at h
  exact h.symm

theorem psiY_cross_mid_zero (hM : ExpSurjective r) {p q} (hpq : p < q)
    u w k z :
    psiY r (q, w)
      (z * foxMatrixPres (relY r) (Sum.inr (p, u)) (Sum.inr (Sum.inl k))) = 0 := by
  rw [foxMatrix_inr_mid hM]
  by_cases hk : k = p
  · subst k
    have hne (b : Bool) : ((p, b) : I × Bool) ≠ (q, w) :=
      fun h => (ne_of_lt hpq) (congrArg Prod.fst h)
    rw [if_pos rfl]
    cases u
    · change psiY r (q, w) (z * (yRing p true - 1)) = 0
      rw [psiY_mul_sub_one r (q, w) (p, true), if_neg (hne true), mul_zero]
    · change psiY r (q, w) (z * -(yRing p false - 1)) = 0
      rw [mul_neg, map_neg, psiY_mul_sub_one r (q, w) (p, false),
        if_neg (hne false), mul_zero, neg_zero]
  · simp_all

theorem psiY_cross_cross_extract (hM : ExpSurjective r)
    c₀ c z :
    psiY r (c₀.1.1.2, c₀.2.2)
      (z * foxMatrixPres (relY r) (Sum.inr (c₀.1.1.1, c₀.2.1))
        (Sum.inr (Sum.inr c))) =
      if c = c₀ then -augPres (relY r) z else 0 := by
  obtain ⟨⟨⟨p, q⟩, hpq⟩, u, w⟩ := c₀
  by_cases hc : c = (⟨(p, q), hpq⟩, u, w)
  · simp_all [psiY_cross_term, ne_of_lt]
  · obtain ⟨⟨⟨p', q'⟩, hpq'⟩, u', w'⟩ := c
    rw [psiY_cross_term hM, if_neg hc]
    by_cases h₁ : ((p, u) : I × Bool) = (p', u') <;>
      by_cases h₂ : ((p, u) : I × Bool) = (q', w')
    · simp_all
    · grind
    · grind
    · grind

theorem psiY_cross_cell (hM : ExpSurjective r) c₀
    c z :
    psiY r (c₀.1.1.2, c₀.2.2)
      (z * foxMatrixPres (relY r) (Sum.inr (c₀.1.1.1, c₀.2.1)) c) =
      if c = Sum.inr (Sum.inr c₀) then -augPres (relY r) z else 0 := by
  cases c with
  | inl j => simp [foxMatrix_inr_inl, mul_zero, map_zero]
  | inr c =>
    cases c with
    | inl k => grind [psiY_cross_mid_zero]
    | inr c => simp_all [psiY_cross_cross_extract]

theorem fs_aug_cycle_cross (hM : ExpSurjective r)
    {v}
    (hv : FSIsFoxCycle (relY r) v) c₀ :
    augPres (relY r) (v (Sum.inr (Sum.inr c₀))) = 0 := by
  have h := fs_boundary_extract (relY r)
    (psiY r (c₀.1.1.2, c₀.2.2)).toAddMonoidHom
    (Sum.inr (c₀.1.1.1, c₀.2.1)) (Sum.inr (Sum.inr c₀)) (-1)
    (by intro c z; simpa using psiY_cross_cell r hM c₀ c z) v
  rw [hv, Finsupp.zero_apply, map_zero, neg_one_mul] at h
  simp_all

/-- The same concrete initial presentation as in Lemma 3.1, now for any
sets of core generators and core relators. -/
theorem fsIsCockcroft_relY (hMs : ExpSurjective r)
    (hMi : Function.Injective (expMatrix r)) : FSIsCockcroft (relY r) := by
  let extra := fun c => relY r (Sum.inr c)
  have he : corePres r extra = relY r := by aesop
  have href := corePres_fsAugmentation_reflect r extra hMi
  rw [he] at href
  intro v hv
  apply href v hv
  intro c
  cases c with
  | inl i => exact fs_aug_cycle_mid r hMs hv i
  | inr c => exact fs_aug_cycle_cross r hMs hv c

theorem fsIsCockcroft_relY_of_expMatrix_bijective
    (hM : Function.Bijective (expMatrix r)) : FSIsCockcroft (relY r) :=
  fsIsCockcroft_relY r (expSurjective_of_expMatrix_surjective r hM.2) hM.1

end FiniteChains

/-! The terminal inclusion and the Cockcroft/trivial-group vanishing argument
for arbitrary presentations.  Only chains, not cell sets, are finite.
Pending Lean verification. -/



namespace FiniteChains

open BlockFamily

variable {A B J L I : Type} [DecidableEq A] [DecidableEq B]

theorem PresMorFS.cells_finset_sum {ρ : J → FreeGroup A} {τ : L → FreeGroup B}
    (f : PresMorFS ρ τ) s
    (v : I → J →₀ MonoidAlgebra ℤ (PresGroup ρ)) :
    f.cells (∑ i ∈ s, v i) = ∑ i ∈ s, f.cells (v i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp_all [Finset.sum_insert, f.cells_add]

theorem fsCells_eq_zero_of_hom_trivial {ρ : J → FreeGroup A} {τ : L → FreeGroup B}
    (f : PresMorFS ρ τ) (htriv : ∀ g, f.hom g = 1)
    (v : J →₀ MonoidAlgebra ℤ (PresGroup ρ))
    (hv : ∀ j, augPres ρ (v j) = 0) : f.cells v = 0 := by
  have hdec : v = ∑ j ∈ v.support, Finsupp.single j (v j) := (Finsupp.sum_single v).symm
  have hsingle (j : J) :
      Finsupp.single j (v j) = v j • Finsupp.single j (1 : MonoidAlgebra ℤ (PresGroup ρ)) := by
    ext k : 1
    by_cases h : j = k
    · subst k
      simp
    · simp
  rw [hdec, f.cells_finset_sum]
  apply Finset.sum_eq_zero
  intro j hj
  rw [hsingle, f.cells_smul, mapDomainRingHom_eq_single_augPres f.hom htriv, hv j]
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

@[simp] theorem addRelsCellsFS_inl v j :
    addRelsCellsFS ρ ν v (Sum.inl j) = addRelsRingHom ρ ν (v j) := by
  simp [addRelsCellsFS, Finsupp.mapDomain_apply_of_injective Sum.inl_injective, Finsupp.mapRange_apply]

@[simp] theorem addRelsCellsFS_inr v l :
    addRelsCellsFS ρ ν v (Sum.inr l) = 0 := by
  apply Finsupp.mapDomain_notin_range
  rintro ⟨j, h⟩
  exact Sum.inl_ne_inr h

@[simp] theorem addRelsCellsFS_single j a :
    addRelsCellsFS ρ ν (Finsupp.single j a) =
      Finsupp.single (Sum.inl j) (addRelsRingHom ρ ν a) := by
  simp [addRelsCellsFS, Finsupp.mapRange_single, Finsupp.mapDomain_single]

theorem addRelsCellsFS_add v w :
    addRelsCellsFS ρ ν (v + w) = addRelsCellsFS ρ ν v + addRelsCellsFS ρ ν w := by aesop

theorem addRelsCellsFS_boundary v a :
    coverSecondBoundary (relSub (addRels ρ ν)) (addRels ρ ν) (addRelsCellsFS ρ ν v) a =
      addRelsRingHom ρ ν (coverSecondBoundary (relSub ρ) ρ v a) := by
  induction v using Finsupp.induction_linear with
  | zero => simp [addRelsCellsFS]
  | add v w hv hw => simp_all [addRelsCellsFS_add, map_add, Finsupp.add_apply]
  | single j c =>
      simp only [addRelsCellsFS_single, fsCoverSecondBoundary_apply,
        Finsupp.sum_single_index, zero_mul, foxMatrix_addRels_inl, map_mul]

def addRelsMorFS : PresMorFS ρ (addRels ρ ν) where
  hom := addRelsHom ρ ν
  cells := addRelsCellsFS ρ ν
  cells_add := addRelsCellsFS_add ρ ν
  cells_smul := by
    intro a v
    ext j : 1
    cases j <;>
      simp [Finsupp.smul_apply, smul_eq_mul, map_mul, addRelsRingHom]
  cells_cycle := by
    intro v hv
    ext a : 1
    rw [addRelsCellsFS_boundary, hv, Finsupp.zero_apply, map_zero]
    rfl
  cells_aug := by
    intro v hv j
    cases j with
    | inl j => rw [addRelsCellsFS_inl, augPres_addRelsRingHom, hv]
    | inr l => rw [addRelsCellsFS_inr, map_zero]

end FiniteChains

/-! An arbitrary wedge of finite Cockcroft presentations is Cockcroft for
actual supported chains.  Retraction onto one factor reads its finite cycle
directly; no finiteness of the family or ambient alphabet is imposed.
Pending Lean verification. -/



namespace FiniteChains

open BlockFamily

variable {A B J L : Type} [DecidableEq A] [DecidableEq B] [Fintype J]
  {ρ : J → FreeGroup A} {τ : L → FreeGroup B}
  {f : A → B} {g : J → L} {r : FreeGroup B →* FreeGroup A}
  (hb : IsBlock ρ τ f g r)

theorem IsBlock.retract_hom_apply x : hb.retract (hb.hom x) = x := by
  induction x using QuotientGroup.induction_on with
  | H w =>
      change (QuotientGroup.mk (r (FreeGroup.map f w)) : PresGroup ρ) = QuotientGroup.mk w
      rw [hb.retract_map]

def IsBlock.retractCoefficient :
    MonoidAlgebra ℤ (PresGroup τ) →+* MonoidAlgebra ℤ (PresGroup ρ) :=
  MonoidAlgebra.mapDomainRingHom ℤ hb.retract

theorem IsBlock.retractCoefficient_ringHom x :
    hb.retractCoefficient (hb.ringHom x) = x := by
  induction x using MonoidAlgebra.induction_linear with
  | single a n =>
      change MonoidAlgebra.mapDomain hb.retract (MonoidAlgebra.mapDomain hb.hom (MonoidAlgebra.single a n)) = _
      rw [MonoidAlgebra.mapDomain_single, MonoidAlgebra.mapDomain_single, hb.retract_hom_apply]

  | _ => simp_all
/-- Reading a factor's coefficients through its actual retraction commutes
with the boundary at every generator in that factor. -/
theorem IsBlock.fsRetract_boundary v a :
    (∑ j : J, hb.retractCoefficient (v (g j)) * foxMatrixPres ρ a j) =
      hb.retractCoefficient (coverSecondBoundary (relSub τ) τ v (f a)) := by
  induction v using Finsupp.induction_linear with
  | single l c =>
      by_cases hl : l ∈ Set.range g
      · obtain ⟨j, rfl⟩ := hl
        simp only [Finsupp.single_apply, hb.cell_injective.eq_iff,
          apply_ite hb.retractCoefficient, map_zero, ite_mul, zero_mul]
        rw [Fintype.sum_ite_eq]
        simp only [fsCoverSecondBoundary_apply, Finsupp.sum_single_index, zero_mul,
          map_mul, hb.foxMatrix_block, hb.retractCoefficient_ringHom]
      · have hn (j : J) : l ≠ g j := fun he => hl ⟨j, he.symm⟩
        have hz : foxMatrixPres τ (f a) l = 0 := by
          change quotRingHom ℤ _ (fox (f a) (τ l)) = 0
          rw [hb.fox_outside a l hl, map_zero]
        rw [fsCoverSecondBoundary_apply, Finsupp.sum_single_index (zero_mul _), hz,
          mul_zero, map_zero]
        simp [hn]

  | _ => simp_all [Finsupp.add_apply, map_add, add_mul, Finset.sum_add_distrib]
/-- The actual finitely supported ambient cycle gives a cycle of the finite
factor after applying the actual group retraction. -/
theorem IsBlock.fsRetract_cycle v
    (hv : FSIsFoxCycle τ v) :
    IsFoxCycle ρ (fun j => hb.retractCoefficient (v (g j))) := by
  intro a
  rw [hb.fsRetract_boundary, hv, Finsupp.zero_apply, map_zero]

include hb in
theorem IsBlock.fsAugmentation_zero (hρ : IsCockcroft ρ)
    v (hv : FSIsFoxCycle τ v) j :
    augPres τ (v (g j)) = 0 := by
  have h := hρ _ (hb.fsRetract_cycle v hv) j
  exact (augQ_mapDomain hb.retract (v (g j))).symm.trans h

variable {S : Type} {X C : S → Type} [DecidableEq S]
  [∀ s, DecidableEq (X s)] [∀ s, Fintype (C s)]

/-- The indexing family is arbitrary.  Only each individual block has a
finite cell set, as do the genuine genus spines. -/
theorem fsIsCockcroft_sigmaWedgeRel (rels : ∀ s, C s → FreeGroup (X s))
    (h : ∀ s, IsCockcroft (rels s)) : FSIsCockcroft (sigmaWedgeRel rels) := by
  intro v hv p
  obtain ⟨s, j⟩ := p
  exact (isBlock_sigmaWedge rels s).fsAugmentation_zero (h s) v hv j

end FiniteChains

namespace FiniteChains
section RingMap

variable {R S : Type*} [Ring R] [Ring S] {J I : Type*}

/-- Extend every finite matrix column along a coefficient ring homomorphism. -/
def fsRingMapBoundary (φ : R →+* S) (A : J → I →₀ R) :
    (J →₀ S) →ₗ[S] (I →₀ S) :=
  Finsupp.linearCombination S (fun j => (A j).mapRange φ (map_zero _))

/-- The base-changed boundary commutes with the actual coefficient map. -/
theorem fsRingMapBoundary_mapRange (φ : R →+* S) (A : J → I →₀ R)
    (y : J →₀ R) :
    fsRingMapBoundary φ A (y.mapRange φ (map_zero _)) =
      (Finsupp.linearCombination R A y).mapRange φ (map_zero _) := by
  induction y using Finsupp.induction_linear with
  | single j a =>
      simp [Finsupp.mapRange_single, fsRingMapBoundary,
        Finsupp.linearCombination_single]
      ext i
      exact (map_mul φ a (A j i)).symm

  | _ => simp_all [Finsupp.mapRange_add, map_add]
end RingMap

section GroupMap

variable {G G' : Type*} [Group G] [Group G'] {J I : Type*}

/-- For an injective group map, the cycles of the base-changed finite-support
matrix are generated by coefficient images of original-group cycles. -/
theorem fs_cycle_mem_span_groupMap_cycles (f : G →* G') (hf : Function.Injective f)
    (A : J → I →₀ MonoidAlgebra ℤ G) (x : J →₀ MonoidAlgebra ℤ G')
    (hx : fsRingMapBoundary (MonoidAlgebra.mapDomainRingHom ℤ f) A x = 0) :
    x ∈ Submodule.span (MonoidAlgebra ℤ G')
      {v : J →₀ MonoidAlgebra ℤ G' | ∃ y,
        Finsupp.linearCombination (MonoidAlgebra ℤ G) A y = 0 ∧
        v = y.mapRange (MonoidAlgebra.mapDomainRingHom ℤ f) (map_zero _)} := by
  let H := f.range
  let e := MonoidHom.ofInjective hf
  let φ : MonoidAlgebra ℤ G →+* MonoidAlgebra ℤ H :=
    MonoidAlgebra.mapDomainRingHom ℤ e.toMonoidHom
  let ψ : MonoidAlgebra ℤ H →+* MonoidAlgebra ℤ G :=
    MonoidAlgebra.mapDomainRingHom ℤ e.symm.toMonoidHom
  let θ : MonoidAlgebra ℤ G →+* MonoidAlgebra ℤ G' :=
    MonoidAlgebra.mapDomainRingHom ℤ f
  have hφ : ∀ a, subRingHom H (φ a) = θ a := by
    intro a
    change MonoidAlgebra.mapDomain _ (MonoidAlgebra.mapDomain _ a) = MonoidAlgebra.mapDomain _ a
    rw [← MonoidAlgebra.mapDomain_comp]
    rfl
  have hφψ : ∀ a, φ (ψ a) = a := by
    intro a
    change MonoidAlgebra.mapDomain _ (MonoidAlgebra.mapDomain _ a) = a
    rw [← MonoidAlgebra.mapDomain_comp]
    have he : (e.toMonoidHom : G → H) ∘ (e.symm.toMonoidHom : H → G) = id := by simp
    rw [he, MonoidAlgebra.mapDomain_id]
  have hφinj : Function.Injective φ := fun _ _ h => MonoidAlgebra.coeff_injective (Finsupp.mapDomain_injective e.injective (congrArg MonoidAlgebra.coeff h))
  let A' :=
    fun j => (A j).mapRange φ (map_zero _)
  have hboundary : fsExtendedBoundary H A' = fsRingMapBoundary θ A := by
    apply Finsupp.lhom_ext
    intro j a
    simp only [fsExtendedBoundary, fsRingMapBoundary, Finsupp.linearCombination_single]
    congr 1
    ext i : 1
    exact hφ (A j i)
  have hx' : fsExtendedBoundary H A' x = 0 := by grind
  have hmem := fs_cycle_mem_span_subgroup_cycles H A' x hx'
  refine Submodule.span_mono ?_ hmem
  rintro v ⟨w, hw, rfl⟩
  let y := w.mapRange ψ (map_zero _)
  have hy : y.mapRange φ (map_zero _) = w := by aesop
  refine ⟨y, ?_, ?_⟩
  · have hb : (Finsupp.linearCombination (MonoidAlgebra ℤ G) A y).mapRange
        φ (map_zero _) = 0 := by
      rw [← fsRingMapBoundary_mapRange]
      rw [hy]
      exact hw
    apply Finsupp.ext
    intro i
    apply hφinj
    have hi := congrArg (fun z => z i) hb
    simpa using hi
  · grind

end GroupMap

namespace BlockFamily


section ChainColumns

variable {Jr Sx R : Type u} {Mt : Sx → Type u} [Ring R]

/-- The filling of one block, in the actual substituted cell coordinates. -/
def fsSurfaceChain (c : ∀ s, Mt s →₀ R) (s : Sx) : (Jr ⊕ (Σ s, Mt s)) →₀ R :=
  (c s).mapDomain (fun m => Sum.inr ⟨s, m⟩)

@[simp] theorem fsSurfaceChain_inl (c : ∀ s, Mt s →₀ R) (s : Sx) (j : Jr) :
    fsSurfaceChain c s (Sum.inl j) = 0 := by
  apply Finsupp.mapDomain_notin_range
  rintro ⟨m, h⟩
  exact Sum.inr_ne_inl h

@[simp] theorem fsSurfaceChain_inr (c : ∀ s, Mt s →₀ R) s m :
    fsSurfaceChain (Jr := Jr) c s (Sum.inr ⟨s, m⟩) = c s m := by
  apply Finsupp.mapDomain_apply_of_injective
  intro a b h
  simp_all

theorem fsSurfaceChain_inr_of_ne (c : ∀ s, Mt s →₀ R) {s t}
    (hst : s ≠ t) m :
    fsSurfaceChain (Jr := Jr) c s (Sum.inr ⟨t, m⟩) = 0 := by
  apply Finsupp.mapDomain_notin_range
  simp_all

@[simp] theorem fsCellsBase_single_inl (c : ∀ s, Mt s →₀ R) (j : Jr) :
    fsCellsBase c (Finsupp.single (Sum.inl j) 1) = Finsupp.single (Sum.inl j) 1 := by
  ext k
  cases k with
  | inl i => simp [fsCellsBase_inl, Finsupp.single_apply, Sum.inl.injEq]
  | inr p => simp [fsCellsBase, fsFillBlocks]

@[simp] theorem fsCellsBase_single_inr (c : ∀ s, Mt s →₀ R) (s : Sx) :
    fsCellsBase (Jr := Jr) c (Finsupp.single (Sum.inr s) 1) = fsSurfaceChain c s := by
  ext k
  cases k with
  | inl j => simp
  | inr p =>
      obtain ⟨t, m⟩ := p
      by_cases hst : s = t
      · subst t
        simp [fsCellsBase, fsFillBlocks]
      · simp [hst, fsCellsBase, fsFillBlocks, fsSurfaceChain_inr_of_ne]

/-- Include old generator chains by extension by zero on the internal ones. -/
def fsOldOneIncl {α Z : Type u} : (α →₀ R) →ₗ[R] ((α ⊕ Z) →₀ R) where
  toFun x := Finsupp.sumElim x 0
  map_add' x y := by ext k; cases k <;> simp [Finsupp.sumElim_apply]
  map_smul' a x := by ext k; cases k <;> simp [Finsupp.sumElim_apply]

@[simp] theorem fsOldOneIncl_inl {α Z : Type u} (x : α →₀ R) i :
    fsOldOneIncl (Z := Z) x (Sum.inl i) = x i := rfl

@[simp] theorem fsOldOneIncl_inr {α Z : Type u} (x : α →₀ R) (z : Z) :
    fsOldOneIncl x (Sum.inr z) = 0 := rfl

theorem fsOldOneIncl_injective {α Z : Type u} :
    Function.Injective (fsOldOneIncl (α := α) (Z := Z) (R := R)) := by
  intro x y h
  ext i
  exact congrArg (fun z => z (Sum.inl i)) h

end ChainColumns

section Substitution

variable {α Jr Sx : Type u} {Zt Mt : Sx → Type u}
  [DecidableEq α] [DecidableEq Sx] [∀ s, DecidableEq (Zt s)]
  (ρ : Jr ⊕ Sx → FreeGroup α)
  (bsub : ∀ s, Mt s → FreeGroup (α ⊕ Zt s))
  (hfill : FilledF ρ bsub)

local notation "R'" => MonoidAlgebra ℤ (PresGroup (substPresF ρ bsub))
local notation "R₀" => MonoidAlgebra ℤ (PresGroup ρ)

/-- The old Fox boundary over the actual substituted group ring. -/
def fsFoxPushBoundary : ((Jr ⊕ Sx) →₀ R') →ₗ[R'] (α →₀ R') :=
  fsRingMapBoundary (coeffF ρ bsub hfill)
    (fun k => coverFoxGradient (relSub ρ) (ρ k))

@[simp] theorem fsFoxPushBoundary_single k i :
    fsFoxPushBoundary ρ bsub hfill (Finsupp.single k 1) i =
      coeffF ρ bsub hfill (foxMatrixPres ρ i k) := by
  simp [fsFoxPushBoundary, fsRingMapBoundary, Finsupp.linearCombination_single,
    one_smul, Finsupp.mapRange_apply]
  rfl

/-- B1 in finite-support coordinates: the surface filling has the replaced
polygon's old boundary and zero internal boundary in its own block. -/
structure IsFillingFS (c : ∀ s, Mt s →₀ R') : Prop where
  base : ∀ (s : Sx) (i : α),
    (c s).sum (fun m a => a *
      foxMatrixPres (substPresF ρ bsub) (Sum.inl i) (Sum.inr ⟨s, m⟩)) =
        coeffF ρ bsub hfill (foxMatrixPres ρ i (Sum.inr s))
  internal : ∀ (s : Sx) (z : Zt s),
    (c s).sum (fun m a => a *
      foxMatrixPres (substPresF ρ bsub) (Sum.inr ⟨s, z⟩) (Sum.inr ⟨s, m⟩)) = 0

/-- A geometric B1 calculation on each finite block supplies the supported
input without imposing any finiteness on the family or the old presentation. -/
theorem isFillingFS_of_finite_blocks [∀ s, Fintype (Mt s)]
    c
    (hbase : ∀ (s : Sx) (i : α), ∑ m : Mt s, c s m *
      foxMatrixPres (substPresF ρ bsub) (Sum.inl i) (Sum.inr ⟨s, m⟩) =
        coeffF ρ bsub hfill (foxMatrixPres ρ i (Sum.inr s)))
    (hinternal : ∀ (s : Sx) (z : Zt s), ∑ m : Mt s, c s m *
      foxMatrixPres (substPresF ρ bsub) (Sum.inr ⟨s, z⟩) (Sum.inr ⟨s, m⟩) = 0) :
    IsFillingFS ρ bsub hfill c where
  base s i := by
    rw [Finsupp.sum_fintype _ _ (fun _ => zero_mul _)]
    exact hbase s i
  internal s z := by
    rw [Finsupp.sum_fintype _ _ (fun _ => zero_mul _)]
    exact hinternal s z

theorem fsSurfaceChain_boundary_apply c s
    i :
    coverSecondBoundary (relSub (substPresF ρ bsub)) (substPresF ρ bsub)
        (fsSurfaceChain c s) i =
      (c s).sum (fun m a => a *
        foxMatrixPres (substPresF ρ bsub) i (Sum.inr ⟨s, m⟩)) := by
  rw [fsCoverSecondBoundary_apply]
  exact Finsupp.sum_mapDomain_index (fun _ => zero_mul _)
    (fun _ _ _ => add_mul _ _ _)

/-- B1 extends from every single actual surface filling to the full
simultaneous substitution chain map, without finite index assumptions. -/
theorem fsCellsBase_chainMap (c : ∀ s, Mt s →₀ R')
    (hc : IsFillingFS ρ bsub hfill c) :
    (coverSecondBoundary (relSub (substPresF ρ bsub)) (substPresF ρ bsub)).comp
        (fsCellsBase c) =
      fsOldOneIncl.comp (fsFoxPushBoundary ρ bsub hfill) := by
  apply Finsupp.lhom_ext
  intro k a
  rw [← Finsupp.smul_single_one k a, map_smul, map_smul]
  congr 1
  simp [LinearMap.comp_apply]
  cases k with
  | inl j =>
      rw [fsCellsBase_single_inl]
      ext i : 1
      cases i with
      | inl i =>
          rw [fsOldOneIncl_inl, fsFoxPushBoundary_single, fsCoverSecondBoundary_apply]
          simp [foxMatrix_inl_inl ρ bsub hfill]
      | inr p =>
          rw [fsOldOneIncl_inr, fsCoverSecondBoundary_apply]
          simp [foxMatrix_inr_inl ρ bsub]
  | inr s =>
      rw [fsCellsBase_single_inr]
      ext i : 1
      cases i with
      | inl i =>
          rw [fsOldOneIncl_inl, fsFoxPushBoundary_single, fsSurfaceChain_boundary_apply]
          exact hc.base s i
      | inr p =>
          obtain ⟨t, z⟩ := p
          rw [fsOldOneIncl_inr, fsSurfaceChain_boundary_apply]
          by_cases hst : s = t
          · subst t
            exact hc.internal s z
          · simp_all [foxMatrix_inr_inr_of_ne]

/-- The supported structural map carries the actual old boundary to the
actual new boundary using the existing coefficient homomorphism. -/
theorem fsCellsF_boundary (c : ∀ s, Mt s →₀ R')
    (hc : IsFillingFS ρ bsub hfill c) (y : (Jr ⊕ Sx) →₀ R₀) :
    coverSecondBoundary (relSub (substPresF ρ bsub)) (substPresF ρ bsub)
        (fsCellsF ρ bsub hfill c y) =
      fsOldOneIncl ((coverSecondBoundary (relSub ρ) ρ y).mapRange
        (coeffF ρ bsub hfill) (map_zero _)) := by
  have h := LinearMap.congr_fun (fsCellsBase_chainMap ρ bsub hfill c hc)
    (y.mapRange (coeffF ρ bsub hfill) (map_zero _))
  change _ = fsOldOneIncl (fsFoxPushBoundary ρ bsub hfill
    (y.mapRange (coeffF ρ bsub hfill) (map_zero _))) at h
  rw [fsFoxPushBoundary, fsRingMapBoundary_mapRange] at h
  exact h

/-- Under B1, every cycle preimage constructed by block-local B2 is an
actual cycle for the base-changed old Fox boundary. -/
theorem fsCycle_preimage c
    (hc : IsFillingFS ρ bsub hfill c)
    (hblock : BlockSurfaceGeneratesFS ρ bsub c)
    x
    (hx : coverSecondBoundary (relSub (substPresF ρ bsub)) (substPresF ρ bsub) x = 0) :
    ∃ y, fsFoxPushBoundary ρ bsub hfill y = 0 ∧
      fsCellsBase c y = x := by
  obtain ⟨y, hy, _, _⟩ := fsCellsBase_preimage_of_internal_zero ρ bsub c hblock x
    (fun s z => congrArg (fun v => v (Sum.inr ⟨s, z⟩)) hx)
  refine ⟨y, ?_, hy⟩
  apply fsOldOneIncl_injective (Z := Σ s, Zt s)
  rw [map_zero]
  have h := LinearMap.congr_fun (fsCellsBase_chainMap ρ bsub hfill c hc) y
  simp_all

/-- Full arbitrary-family generation by actual original-group cycles. The
only remaining inputs are the geometric B1 filling, block-local B2, and the
already separately constructed injection of presentation groups. -/
theorem fsGenerates_familySubst (c : ∀ s, Mt s →₀ R')
    (hc : IsFillingFS ρ bsub hfill c)
    (hblock : BlockSurfaceGeneratesFS ρ bsub c)
    (hinj : Function.Injective (substHomF ρ bsub hfill))
    (x : (Jr ⊕ (Σ s, Mt s)) →₀ R')
    (hx : coverSecondBoundary (relSub (substPresF ρ bsub)) (substPresF ρ bsub) x = 0) :
    x ∈ Submodule.span R'
      {v : (Jr ⊕ (Σ s, Mt s)) →₀ R' | ∃ y,
        coverSecondBoundary (relSub ρ) ρ y = 0 ∧ v = fsCellsF ρ bsub hfill c y} := by
  obtain ⟨y, hy, hxy⟩ := fsCycle_preimage ρ bsub hfill c hc hblock x hx
  have hmem := fs_cycle_mem_span_groupMap_cycles (substHomF ρ bsub hfill) hinj
    (fun k => coverFoxGradient (relSub ρ) (ρ k)) y hy
  rw [← hxy]
  clear hy hxy
  induction hmem using Submodule.span_induction with
  | mem v hv => aesop
  | zero => simp
  | add v w hv hw hv' hw' => aesop
  | smul a v hv hv' => aesop

end Substitution

end BlockFamily

section
open BlockFamily
variable {C S I R : Type u} [Ring R]
@[simp] theorem fsOldOneIncl_single (c : C) (a : R) :
    fsOldOneIncl (Z := S) (Finsupp.single c a) = Finsupp.single (Sum.inl c) a := by
  ext i
  cases i <;> simp [Finsupp.single_apply]

/-- The off-diagonal correction has values entirely in the retained core. -/
def coreSlideCorrection (lam : S → C →₀ R) :
    ((C ⊕ S) →₀ R) →ₗ[R] ((C ⊕ S) →₀ R) :=
  Finsupp.linearCombination R
    (Sum.elim (fun _ => 0) (fun s => fsOldOneIncl (lam s)))

@[simp] theorem coreSlideCorrection_single_inl (lam : S → C →₀ R) c a :
    coreSlideCorrection lam (Finsupp.single (Sum.inl c) a) = 0 := by
  simp [coreSlideCorrection]

@[simp] theorem coreSlideCorrection_single_inr (lam : S → C →₀ R) s a :
    coreSlideCorrection lam (Finsupp.single (Sum.inr s) a) = a • fsOldOneIncl (lam s) := by
  simp [coreSlideCorrection]

theorem coreSlideCorrection_core (lam : S → C →₀ R) (x : C →₀ R) :
    coreSlideCorrection lam (fsOldOneIncl x) = 0 := by
  induction x using Finsupp.induction_linear with
  | single c a => rw [fsOldOneIncl_single, coreSlideCorrection_single_inl]

  | _ => simp_all
theorem coreSlideCorrection_square (lam : S → C →₀ R) (x : (C ⊕ S) →₀ R) :
    coreSlideCorrection lam (coreSlideCorrection lam x) = 0 := by
  induction x using Finsupp.induction_linear with
  | single c a =>
      cases c with
      | inl c => simp
      | inr s =>
          rw [coreSlideCorrection_single_inr, map_smul, coreSlideCorrection_core, smul_zero]

  | _ => simp_all
def coreSlideForward (lam : S → C →₀ R) :
    ((C ⊕ S) →₀ R) →ₗ[R] ((C ⊕ S) →₀ R) :=
  LinearMap.id - coreSlideCorrection lam

def coreSlideReverse (lam : S → C →₀ R) :
    ((C ⊕ S) →₀ R) →ₗ[R] ((C ⊕ S) →₀ R) :=
  LinearMap.id + coreSlideCorrection lam

@[simp] theorem coreSlideForward_reverse (lam : S → C →₀ R) (x : (C ⊕ S) →₀ R) :
    coreSlideForward lam (coreSlideReverse lam x) = x := by
  simp only [coreSlideForward, coreSlideReverse, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.id_apply, map_add, coreSlideCorrection_square]
  abel

@[simp] theorem coreSlideReverse_forward (lam : S → C →₀ R) (x : (C ⊕ S) →₀ R) :
    coreSlideReverse lam (coreSlideForward lam x) = x := by
  simp only [coreSlideForward, coreSlideReverse, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.id_apply, map_sub, coreSlideCorrection_square]
  abel

/-- A column calculation suffices for the simultaneous boundary identity. -/
theorem coreSlide_boundary (lam : S → C →₀ R)
    (old new : ((C ⊕ S) →₀ R) →ₗ[R] (I →₀ R))
    (hcore : ∀ c, new (Finsupp.single (Sum.inl c) 1) = old (Finsupp.single (Sum.inl c) 1))
    (hextra : ∀ s, new (Finsupp.single (Sum.inr s) 1) =
      old (Finsupp.single (Sum.inr s) 1) + old (fsOldOneIncl (lam s)))
    (x : (C ⊕ S) →₀ R) : new x = old (coreSlideReverse lam x) := by
  have hm : new = old.comp (coreSlideReverse lam) := by
    apply Finsupp.lhom_ext
    intro k a
    rw [← Finsupp.smul_single_one k a, map_smul, map_smul]
    congr 1
    cases k with
    | inl c => simp_all [coreSlideReverse]
    | inr s => simp_all [coreSlideReverse, map_add]
  simp_all

theorem coreSlideForward_aug_zero (lam : S → C →₀ R) (ε : R →+* ℤ)
    (x : (C ⊕ S) →₀ R) (hx : ∀ k, ε (x k) = 0) j :
    ε (coreSlideForward lam x j) = 0 := by
  have hc : ε (coreSlideCorrection lam x j) = 0 := by
    rw [coreSlideCorrection, Finsupp.linearCombination_apply, Finsupp.sum_apply,
      map_finsuppSum]
    apply Finset.sum_eq_zero
    intro k hk
    change ε (x k * _) = 0
    rw [map_mul, hx k, zero_mul]
  erw [map_sub, hx j, hc, sub_self]
end

end FiniteChains

namespace FiniteChains.ClassicalCW
section
open ClassicalSkeletonAttachment ClassicalGraphModel RelativeAttachment
open Set Topology
open scoped unitInterval
variable {X : Type} [TopologicalSpace X] [T2Space X] [CWComplex (Set.univ : Set X)]
  {C D E : CWComplex.Subcomplex (Set.univ : Set X)}
theorem subcomplex_cell_mono (h : (C : Set X) ⊆ D) n : C.I n ⊆ D.I n := by
  intro j hj
  have hx := CWComplex.map_zero_mem_openCell (C := (Set.univ : Set X)) n j
  have hxD := h (C.openCell_subset_of_mem hj hx)
  by_contra hn
  exact Set.disjoint_left.mp (D.disjoint_openCell_subcomplex_of_not_mem hn) hx hxD

def subcomplexCellInclusion (h : (C : Set X) ⊆ D) (n : ℕ) :
    RelCWComplex.cell (C : Set X) n ↪ RelCWComplex.cell (D : Set X) n :=
  ⟨fun j => ⟨j.val, subcomplex_cell_mono h n j.property⟩,
    fun _ _ he => Subtype.ext (congrArg (fun z : RelCWComplex.cell (D : Set X) n => z.val) he)⟩

theorem subcomplex_skeleton_mono (h : (C : Set X) ⊆ D) n :
    (CWComplex.skeletonLT (C : Set X) (n : ℕ∞) : Set X) ⊆
      CWComplex.skeletonLT (D : Set X) (n : ℕ∞) := by
  intro x hx
  rw [← CWComplex.iUnion_openCell_eq_skeletonLT] at hx ⊢
  obtain ⟨m, hm, j, hxj⟩ := by simpa only [Set.mem_iUnion] using hx
  exact Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨hm,
    Set.mem_iUnion.mpr ⟨subcomplexCellInclusion h m j, hxj⟩⟩⟩

def subcomplexSkeletonInclusion (h : (C : Set X) ⊆ D) n :
    C(SkeletonCarrier (C : Set X) n, SkeletonCarrier (D : Set X) n) :=
  ⟨fun x => ⟨x.val, subcomplex_skeleton_mono h n x.property⟩,
    continuous_subtype_val.subtype_mk _⟩

theorem subcomplexSkeletonInclusion_injective (h : (C : Set X) ⊆ D) n :
    Function.Injective (subcomplexSkeletonInclusion h n) :=
  fun _ _ he => Subtype.ext (congrArg (fun z => z.val) he)

def subcomplexGraph (C : CWComplex.Subcomplex (Set.univ : Set X)) : Comb.Complex2 :=
  graphCx (skeletonAttachingMap (C : Set X) 1)

def subcomplexGraphInclusion (h : (C : Set X) ⊆ D) :
    Comb.Hom (subcomplexGraph C) (subcomplexGraph D) where
  onV := subcomplexSkeletonInclusion h 1
  onE := subcomplexCellInclusion h 1
  onF := Empty.elim
  src_onE _ := Subtype.ext rfl
  tgt_onE _ := Subtype.ext rfl
  base_onF f := Empty.elim f
  att_onF f := Empty.elim f

theorem subcomplexGraphInclusion_injective_V (h : (C : Set X) ⊆ D) :
    Function.Injective (subcomplexGraphInclusion h).onV :=
  subcomplexSkeletonInclusion_injective h 1

theorem subcomplexGraphInclusion_injective_E (h : (C : Set X) ⊆ D) :
    Function.Injective (subcomplexGraphInclusion h).onE :=
  (subcomplexCellInclusion h 1).injective

theorem subcomplexGraphInclusion_comp (h : (C : Set X) ⊆ D)
    (k : (D : Set X) ⊆ E) :
    (subcomplexGraphInclusion k).comp (subcomplexGraphInclusion h) =
      subcomplexGraphInclusion (h.trans k) := by
  refine Comb.Hom.ext' ?_ ?_ ?_
  · rfl
  · rfl
  · funext f
    exact Empty.elim f

theorem subcomplexZeroSkeleton_discrete (C : CWComplex.Subcomplex (Set.univ : Set X)) :
    DiscreteTopology (SkeletonCarrier (C : Set X) 1) := by
  have hs : (CWComplex.skeletonLT (C : Set X) (1 : ℕ∞) : Set X) ⊆
      (CWComplex.skeletonLT (Set.univ : Set X) (1 : ℕ∞) : Set X) := by
    intro x hx
    rw [← CWComplex.iUnion_openCell_eq_skeletonLT] at hx ⊢
    obtain ⟨n, hn, j, hj⟩ := by simpa only [Set.mem_iUnion] using hx
    exact Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨hn,
      Set.mem_iUnion.mpr ⟨j.val, hj⟩⟩⟩
  exact ((zeroSkeleton_cellSeparated (X := X)).mono hs).isDiscrete.to_subtype

def subcomplexDiskMap (h : (C : Set X) ⊆ D) n :
    C(DiskAttachment (skeletonAttachingMap (C : Set X) n),
      DiskAttachment (skeletonAttachingMap (D : Set X) n)) :=
  (⟨_, (skeletonAsDiskAttachment (D : Set X) n).continuous⟩ :
      C(SkeletonCarrier (D : Set X) (n + 1), _)).comp
    ((subcomplexSkeletonInclusion h (n + 1)).comp
      ⟨_, (skeletonAttachmentHomeomorph (C : Set X) n).continuous⟩)

theorem subcomplexDiskMap_skeleton h n
    z :
    skeletonAttachmentHomeomorph (D : Set X) n (subcomplexDiskMap h n z) =
      subcomplexSkeletonInclusion h (n + 1) (skeletonAttachmentHomeomorph (C : Set X) n z) :=
  (skeletonAttachmentHomeomorph (D : Set X) n).apply_symm_apply _

theorem subcomplexDiskMap_old h n
    x :
    subcomplexDiskMap h n (old (skeletonAttachingMap (C : Set X) n) _ x) =
      old (skeletonAttachingMap (D : Set X) n) _ (subcomplexSkeletonInclusion h n x) := by
  apply (skeletonAttachmentHomeomorph (D : Set X) n).injective
  rw [subcomplexDiskMap_skeleton]
  ext
  rfl

theorem subcomplexDiskMap_cell h n
    j x :
    subcomplexDiskMap h n (cell (skeletonAttachingMap (C : Set X) n) _ ⟨j, x⟩) =
      cell (skeletonAttachingMap (D : Set X) n) _ ⟨subcomplexCellInclusion h n j, x⟩ := by
  apply (skeletonAttachmentHomeomorph (D : Set X) n).injective
  rw [subcomplexDiskMap_skeleton]
  ext
  erw [skeletonAttachmentHomeomorph_cell, skeletonAttachmentHomeomorph_cell]
  rfl

def subcomplexGraphDiskMap (h : (C : Set X) ⊆ D) :
    C(DiskAttachment (skeletonAttachingMap (C : Set X) 1),
      DiskAttachment (skeletonAttachingMap (D : Set X) 1)) := subcomplexDiskMap h 1

theorem subcomplexGraphDiskMap_skeleton h
    z :
    skeletonAttachmentHomeomorph (D : Set X) 1 (subcomplexGraphDiskMap h z) =
      subcomplexSkeletonInclusion h 2 (skeletonAttachmentHomeomorph (C : Set X) 1 z) :=
  (skeletonAttachmentHomeomorph (D : Set X) 1).apply_symm_apply _

theorem subcomplexGraphDiskMap_old h
    v :
    subcomplexGraphDiskMap h
      (old (skeletonAttachingMap (C : Set X) 1) _ v) =
      old (skeletonAttachingMap (D : Set X) 1) _ ((subcomplexGraphInclusion h).onV v) := by
  apply (skeletonAttachmentHomeomorph (D : Set X) 1).injective
  rw [subcomplexGraphDiskMap_skeleton]
  ext
  rfl

theorem subcomplexGraphDiskMap_edge h
    j t :
    subcomplexGraphDiskMap h (graphEdgePath (skeletonAttachingMap (C : Set X) 1) j t) =
      graphEdgePath (skeletonAttachingMap (D : Set X) 1)
        ((subcomplexGraphInclusion h).onE j) t := by
  apply (skeletonAttachmentHomeomorph (D : Set X) 1).injective
  rw [subcomplexGraphDiskMap_skeleton]
  ext
  erw [skeletonAttachmentHomeomorph_cell, skeletonAttachmentHomeomorph_cell]
  rfl

theorem subcomplexGraphDiskMap_comp (h : (C : Set X) ⊆ D)
    (k : (D : Set X) ⊆ E) :
    (subcomplexGraphDiskMap k).comp (subcomplexGraphDiskMap h) =
      subcomplexGraphDiskMap (h.trans k) := by
  ext z
  apply (skeletonAttachmentHomeomorph (E : Set X) 1).injective
  erw [subcomplexGraphDiskMap_skeleton, subcomplexGraphDiskMap_skeleton,
    subcomplexGraphDiskMap_skeleton]
  rfl
end

section
open ClassicalSkeletonAttachment ClassicalGraphModel RelativeAttachment
open Set Topology
variable {X : Type} [TopologicalSpace X] [T2Space X] [CWComplex (Set.univ : Set X)]
  {C D : CWComplex.Subcomplex (Set.univ : Set X)}
def subcomplexCellBoundary (C : CWComplex.Subcomplex (Set.univ : Set X))
    (j : RelCWComplex.cell (C : Set X) 2) :
    C(UnitBoundary (Fin 2 → ℝ), DiskAttachment (skeletonAttachingMap (C : Set X) 1)) := by
  let a : C(UnitBoundary (Fin 2 → ℝ),
      BoundaryFamily (RelCWComplex.cell (C : Set X) 2) (Fin 2 → ℝ)) :=
    ⟨fun x => ⟨j, x⟩, continuous_sigmaMk
      (σ := fun _ : RelCWComplex.cell (C : Set X) 2 => UnitBoundary (Fin 2 → ℝ)) (i := j)⟩
  exact (skeletonAsDiskAttachment (C : Set X) 1).toContinuousMap.comp
    ((skeletonAttachingMap (C : Set X) 2).comp a)

theorem subcomplexCellBoundary_natural h
    j :
    (subcomplexGraphDiskMap h).comp (subcomplexCellBoundary C j) =
      subcomplexCellBoundary D (subcomplexCellInclusion h 2 j) := by
  ext a
  apply (skeletonAttachmentHomeomorph (D : Set X) 1).injective
  erw [subcomplexGraphDiskMap_skeleton]
  erw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]
  ext
  rfl

theorem subcomplexCellBoundary_word_exists
    (C : CWComplex.Subcomplex (Set.univ : Set X))
    (j : RelCWComplex.cell (C : Set X) 2) :
    ∃ W : BoundaryWords (skeletonAttachingMap (C : Set X) 1),
      (subcomplexCellBoundary C j).Homotopic W.boundaryMap := by
  letI := subcomplexZeroSkeleton_discrete C
  exact boundaryMap_homotopic_boundaryWords (skeletonAttachingMap (C : Set X) 1)
    (skeletonAttachingMap (C : Set X) 1).continuous (subcomplexCellBoundary C j)

theorem subcomplexBoundaryWord_map (h : (C : Set X) ⊆ D)
    (W : BoundaryWords (skeletonAttachingMap (C : Set X) 1)) :
    (subcomplexGraphDiskMap h).comp W.boundaryMap =
      (W.map (subcomplexGraphInclusion h)).boundaryMap :=
  W.boundaryMap_map (subcomplexGraphInclusion h) (subcomplexGraphDiskMap h)
    (subcomplexGraphDiskMap_old h) (subcomplexGraphDiskMap_edge h)
end

end FiniteChains.ClassicalCW

namespace FiniteChains.ClassicalCW.ChainWords
section
open ClassicalSkeletonAttachment ClassicalGraphModel RelativeAttachment
open Set Topology
variable {X : Type} [TopologicalSpace X] [T2Space X] [CWComplex (Set.univ : Set X)]
  {n : ℕ} (C : Fin (n + 1) → CWComplex.Subcomplex (Set.univ : Set X))
  (hC : Monotone C)
class Choices where
  cellWord : ∀ (i : Fin (n + 1)) (_j : RelCWComplex.cell (C i : Set X) 2),
    BoundaryWords (skeletonAttachingMap (C i : Set X) 1)
  cellWord_spec : ∀ i j,
    (subcomplexCellBoundary (C i) j).Homotopic (cellWord i j).boundaryMap


abbrev TopCell := RelCWComplex.cell (C (Fin.last n) : Set X) 2

def topCell i (j : RelCWComplex.cell (C i : Set X) 2) : TopCell C :=
  subcomplexCellInclusion (hC (Fin.le_last i)) 2 j

def birthSet (j : TopCell C) : Finset (Fin (n + 1)) :=
  Finset.univ.filter (fun i => j.val ∈ (C i).I 2)

theorem birthSet_nonempty j : (birthSet C j).Nonempty :=
  ⟨Fin.last n, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.property⟩⟩

def birth (j : TopCell C) : Fin (n + 1) := (birthSet C j).min' (birthSet_nonempty C j)

theorem birth_mem j : j.val ∈ (C (birth C j)).I 2 :=
  (Finset.mem_filter.mp (Finset.min'_mem (birthSet C j) (birthSet_nonempty C j))).2

theorem birth_le j i (hj : j.val ∈ (C i).I 2) :
    birth C j ≤ i :=
  Finset.min'_le (birthSet C j) i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)

def birthCell (j : TopCell C) : RelCWComplex.cell (C (birth C j) : Set X) 2 :=
  ⟨j.val, birth_mem C j⟩

variable [Choices C]

def birthWord (j : TopCell C) : BoundaryWords (skeletonAttachingMap (C (birth C j) : Set X) 1) :=
  Choices.cellWord (birth C j) (birthCell C j)

theorem birthWord_spec j :
    (subcomplexCellBoundary (C (birth C j)) (birthCell C j)).Homotopic
      (birthWord C j).boundaryMap :=
  Choices.cellWord_spec (birth C j) (birthCell C j)

def word (i : Fin (n + 1)) (j : RelCWComplex.cell (C i : Set X) 2) :
    BoundaryWords (skeletonAttachingMap (C i : Set X) 1) :=
  (birthWord C (topCell C hC i j)).map
    (subcomplexGraphInclusion (hC (birth_le C (topCell C hC i j) i j.property)))

theorem word_natural {i k} hik
    j :
    word C hC k (subcomplexCellInclusion (hC hik) 2 j) =
      (word C hC i j).map (subcomplexGraphInclusion (hC hik)) := by
  unfold word
  rw [BoundaryWords.map_comp, subcomplexGraphInclusion_comp]
  rfl



end

end FiniteChains.ClassicalCW.ChainWords

namespace FiniteChains.ClassicalGraphModel
section
open RelativeAttachment
open scoped unitInterval Topology
variable {V J M : Type} [TopologicalSpace V] [DiscreteTopology V]
  (r : BoundaryFamily J (Fin 1 → ℝ) → V)
def graphComponentSetoid : Setoid V where
  r := Comb.Reach (graphCx r)
  iseqv := {
    refl := Comb.reach_self (graphCx r)
    symm := by
      rintro a b ⟨l, hl⟩
      exact ⟨Comb.revPath l, Comb.isPath_revPath hl⟩
    trans := by
      rintro a b c ⟨l, hl⟩ ⟨m, hm⟩
      exact ⟨l ++ m, hl.append hm⟩ }

abbrev GraphComponents := Quotient (graphComponentSetoid r)
local instance : TopologicalSpace (GraphComponents r) := ⊥
local instance : DiscreteTopology (GraphComponents r) := ⟨rfl⟩

def graphComponentMap : C(DiskAttachment r, GraphComponents r) :=
  desc r (boundaryFamilyInclusion J (Fin 1 → ℝ))
    ⟨Quotient.mk _, continuous_of_discreteTopology⟩
    ⟨fun d => Quotient.mk _ (graphSrc r d.1),
      continuous_sigma (fun j =>
        (continuous_const : Continuous (fun _ =>
          Quotient.mk (graphComponentSetoid r) (graphSrc r j))))⟩
    (fun a => by
      rcases a with ⟨j, a⟩
      rcases graphBoundary_cases a with rfl | rfl
      · rfl
      · apply Eq.symm
        exact Quotient.sound (show Comb.Reach (graphCx r) (graphSrc r j) (graphTgt r j)
          from ⟨[(j, true)], rfl, rfl⟩))

theorem graphComponentMap_path {x y : V}
    (p : Path (old r (boundaryFamilyInclusion J _) x)
      (old r (boundaryFamilyInclusion J _) y)) (t : I) :
    graphComponentMap r (p t) = Quotient.mk (graphComponentSetoid r) x := by
  have h := TotallyDisconnectedSpace.eq_of_continuous
    (fun t => graphComponentMap r (p t)) ((graphComponentMap r).continuous.comp p.continuous) t 0
  aesop

theorem graphComponentMap_boundaryWord (W : BoundaryWords r)
    a :
    graphComponentMap r (W.boundaryMap a) =
      Quotient.mk (graphComponentSetoid r) (W.vertex (squareSideMap (0, false) 0)) := by
  have hedge (s : SquareSide) :
      Quotient.mk (graphComponentSetoid r) (W.vertex (squareSideMap s 0)) =
        Quotient.mk (graphComponentSetoid r) (W.vertex (squareSideMap s 1)) := by
    exact Quotient.sound ⟨W.word s, W.isPath s⟩
  have hcorner (s : SquareSide) :
      Quotient.mk (graphComponentSetoid r) (W.vertex (squareSideMap s 0)) =
        Quotient.mk (graphComponentSetoid r) (W.vertex (squareSideMap (0, false) 0)) := by
    rcases s with ⟨i, b⟩
    fin_cases i <;> cases b
    · rfl
    · have h₁ : squareSideMap (0, true) 0 = squareSideMap (1, false) 1 := by
        apply Subtype.ext
        funext i
        fin_cases i <;> rfl
      have h₀ : squareSideMap (1, false) 0 = squareSideMap (0, false) 0 := by
        apply Subtype.ext
        funext i
        fin_cases i <;> rfl
      exact (congrArg (fun z => Quotient.mk (graphComponentSetoid r) (W.vertex z)) h₁).trans
        ((hedge (1, false)).symm.trans
          (congrArg (fun z => Quotient.mk (graphComponentSetoid r) (W.vertex z)) h₀))
    · have h₀ : squareSideMap (1, false) 0 = squareSideMap (0, false) 0 := by
        apply Subtype.ext
        funext i
        fin_cases i <;> rfl
      exact congrArg (fun z => Quotient.mk (graphComponentSetoid r) (W.vertex z)) h₀
    · have h₀ : squareSideMap (1, true) 0 = squareSideMap (0, false) 1 := by
        apply Subtype.ext
        funext i
        fin_cases i <;> rfl
      exact (congrArg (fun z => Quotient.mk (graphComponentSetoid r) (W.vertex z)) h₀).trans
        (hedge (0, false)).symm
  obtain ⟨⟨s, t⟩, hs⟩ := squareSideQuotient_surjective (unitBoundarySquareHomeomorph a)
  change squareSideMap s t = unitBoundarySquareHomeomorph a at hs
  change graphComponentMap r (W.squareMap (unitBoundarySquareHomeomorph a)) = _
  rw [← hs, W.squareMap_side, graphComponentMap_path]
  exact hcorner s

variable (W : M → BoundaryWords r)

def boundaryWordsAttaching : C(BoundaryFamily M (Fin 2 → ℝ), DiskAttachment r) :=
  ⟨fun a => (W a.1).boundaryMap a.2, continuous_sigma (fun m => (W m).boundaryMap.continuous)⟩

def wordDiskComponentMap : C(DiskAttachment (boundaryWordsAttaching r W), GraphComponents r) :=
  desc (boundaryWordsAttaching r W) (boundaryFamilyInclusion M (Fin 2 → ℝ))
    (graphComponentMap r)
    ⟨fun d => Quotient.mk _ ((W d.1).vertex (squareSideMap (0, false) 0)),
      continuous_sigma (fun j =>
        (continuous_const : Continuous (fun _ =>
          Quotient.mk (graphComponentSetoid r) ((W j).vertex (squareSideMap (0, false) 0)))))⟩
    (fun a => graphComponentMap_boundaryWord r (W a.1) a.2)

theorem graphCx_isConnected_of_wordDisks
    [PreconnectedSpace (DiskAttachment (boundaryWordsAttaching r W))] :
    Comb.IsConnected (graphCx r) := by
  intro a b
  apply Quotient.exact (s := graphComponentSetoid r)
  exact TotallyDisconnectedSpace.eq_of_continuous (wordDiskComponentMap r W)
    (wordDiskComponentMap r W).continuous
    (old _ _ (old r _ a)) (old _ _ (old r _ b))

theorem graph_vertices_nonempty_of_wordDisks
    [Nonempty (DiskAttachment (boundaryWordsAttaching r W))] : Nonempty V := by
  obtain ⟨x⟩ := (inferInstance : Nonempty (DiskAttachment (boundaryWordsAttaching r W)))
  obtain ⟨z, rfl⟩ := quotientMap_surjective (boundaryWordsAttaching r W)
    (boundaryFamilyInclusion M (Fin 2 → ℝ)) x
  cases z with
  | inr d => exact ⟨(W d.1).vertex (squareSideMap (0, false) 0)⟩
  | inl x =>
    obtain ⟨z, rfl⟩ := quotientMap_surjective r (boundaryFamilyInclusion J (Fin 1 → ℝ)) x
    cases z with
    | inl v => exact ⟨v⟩
    | inr d => exact ⟨graphSrc r d.1⟩
end

end FiniteChains.ClassicalGraphModel

namespace FiniteChains.Comb
section
variable {X Y : Complex2.{u}}
def chain0 (f : Hom X Y) : (X.V →₀ ℤ) →ₗ[ℤ] (Y.V →₀ ℤ) :=
  Finsupp.lmapDomain ℤ ℤ f.onV

/-- Actual cellular maps commute with the edge-to-vertex boundary. -/
theorem bdry1_chain1 f z :
    bdry1 Y (chain1 f z) = chain0 f (bdry1 X z) := by
  induction z using Finsupp.induction_linear with
  | single e n =>
      change bdry1 Y (Finsupp.mapDomain f.onE (Finsupp.single e n)) = _
      rw [Finsupp.mapDomain_single, bdry1_single, bdry1_single, map_smul, map_sub]
      simp [chain0, f.src_onE, f.tgt_onE]
  | _ => simp_all
end

section
variable {X Y : Complex2.{u}} (f : Hom X Y)
theorem augC_chain0 z : augC Y (chain0 f z) = augC X z := by
  induction z using Finsupp.induction_linear with
  | single v n => simp [chain0, augC_single]

  | _ => simp_all
theorem isAcyclic_iff_of_cell_bijections
    (hV : Function.Bijective f.onV) (hE : Function.Bijective f.onE)
    (hF : Function.Bijective f.onF) : IsAcyclic X ↔ IsAcyclic Y := by
  have iV : Function.Injective (chain0 f) := Finsupp.mapDomain_injective hV.1
  have iE : Function.Injective (chain1 f) := Finsupp.mapDomain_injective hE.1
  have iF : Function.Injective (chain2 f) := Finsupp.mapDomain_injective hF.1
  have sV : Function.Surjective (chain0 f) := Finsupp.mapDomain_surjective (M := ℤ) hV.2
  have sE : Function.Surjective (chain1 f) := Finsupp.mapDomain_surjective (M := ℤ) hE.2
  have sF : Function.Surjective (chain2 f) := Finsupp.mapDomain_surjective (M := ℤ) hF.2
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro a b hab
      obtain ⟨a', rfl⟩ := sF a
      obtain ⟨b', rfl⟩ := sF b
      rw [bdry2_chain2, bdry2_chain2] at hab
      exact congrArg (chain2 f) (h.h2 (iE hab))
    · intro a ha
      obtain ⟨a', rfl⟩ := sE a
      have hcycle : bdry1 X a' = 0 := by simp_all [bdry1_chain1]
      obtain ⟨b, hb⟩ := h.h1 a' hcycle
      exact ⟨chain2 f b, by rw [bdry2_chain2, hb]⟩
    · intro a ha
      obtain ⟨a', rfl⟩ := sV a
      rw [augC_chain0] at ha
      obtain ⟨b, hb⟩ := h.h0 a' ha
      exact ⟨chain1 f b, by rw [bdry1_chain1, hb]⟩
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro a b hab
      apply iF
      apply h.h2
      rw [bdry2_chain2, bdry2_chain2, hab]
    · intro a ha
      have hcycle : bdry1 Y (chain1 f a) = 0 := by
        rw [bdry1_chain1, ha, map_zero]
      obtain ⟨b, hb⟩ := h.h1 (chain1 f a) hcycle
      obtain ⟨b', rfl⟩ := sF b
      exact ⟨b', iE (by rwa [← bdry2_chain2])⟩
    · intro a ha
      have hcycle : augC Y (chain0 f a) = 0 := by rw [augC_chain0, ha]
      obtain ⟨b, hb⟩ := h.h0 (chain0 f a) hcycle
      obtain ⟨b', rfl⟩ := sE b
      exact ⟨b', iV (by rwa [← bdry1_chain1])⟩
end

section
variable {X : Complex2.{u}}
theorem pathChain_revPath (p : List (X.E × Bool)) :
    pathChain (revPath p) = -pathChain p := by
  induction p with
  | nil => simp
  | cons e p ih =>
    rw [revPath_cons, pathChain_append, ih, pathChain_cons]
    obtain ⟨e, b⟩ := e
    cases b <;> simp [revGerm, pathChain_cons]

/-- An elementary path cancellation has an explicit cellular two-chain witness. -/
theorem Cancels.exists_boundary {p q} (h : Cancels X p q) :
    ∃ c, bdry2 X c = pathChain p - pathChain q := by
  rcases h with ⟨l, r, e, rfl, rfl⟩ | ⟨l, r, f, rfl, rfl⟩
  · refine ⟨0, ?_⟩
    obtain ⟨e, b⟩ := e
    cases b <;> simp [pathChain_append, pathChain_cons, revGerm]
  · refine ⟨Finsupp.single f 1, ?_⟩
    rw [bdry2_single, one_smul, pathChain_append, pathChain_append, pathChain_append]
    abel

/-- Homotopic paths differ by the boundary of a finitely supported integral two-chain. -/
theorem Htpy.exists_boundary {a b} {p q}
    (h : Htpy X a b p q) :
    ∃ c, bdry2 X c = pathChain p - pathChain q := by
  induction h with
  | refl => exact ⟨0, by simp⟩
  | @tail q r h hstep ih =>
    obtain ⟨c, hc⟩ := ih
    have hs : ∃ d, bdry2 X d = pathChain q - pathChain r := by
      rcases hstep with hs | hs
      · exact hs.2.2.exists_boundary
      · obtain ⟨d, hd⟩ := hs.2.2.exists_boundary
        exact ⟨-d, by rw [map_neg, hd]; abel⟩
    obtain ⟨d, hd⟩ := hs
    refine ⟨c + d, ?_⟩
    rw [map_add, hc, hd]
    abel
end

section
variable (X : Complex2.{u})
abbrev EdgeBoundaryQuotient := (X.E →₀ ℤ) ⧸ LinearMap.range (bdry2 X)

/-- The chain of a based loop, in the actual cellular boundary quotient. -/
def loopBoundaryClass a :
    Pi1 X a →* Multiplicative (EdgeBoundaryQuotient X) where
  toFun := Quotient.lift (fun p =>
    Multiplicative.ofAdd (Submodule.Quotient.mk (pathChain p.val))) (by
      intro p q h
      apply congrArg Multiplicative.ofAdd
      apply (Submodule.Quotient.eq _).mpr
      exact h.exists_boundary)
  map_one' := by
    change Multiplicative.ofAdd (Submodule.Quotient.mk (pathChain [])) = 1
    simp
  map_mul' g h := by
    induction g using Quotient.inductionOn with
    | h p =>
      induction h using Quotient.inductionOn with
      | h q =>
        change Multiplicative.ofAdd (Submodule.Quotient.mk (pathChain (p.val ++ q.val))) = _
        rw [pathChain_append, Submodule.Quotient.mk_add]
        rfl

/-- A commutator loop has a genuine finite integral face filling. -/
theorem loop_bounds_of_mem_commutator a p
    (hp : Pi1.mk p ∈ commutator (Pi1 X a)) :
    ∃ d, bdry2 X d = pathChain p.val := by
  have hz := Abelianization.commutator_subset_ker (loopBoundaryClass X a) hp
  have he :=
    congrArg Multiplicative.toAdd hz
  exact (Submodule.Quotient.mk_eq_zero _).mp he

/-- Actual loop fillings give actual finite one-cycle fillings in a connected complex. -/
theorem oneCycle_filling_of_loop_fillings (a : X.V) (hX : IsConnected X)
    (hloop : ∀ p : Loop X a, ∃ d : X.F →₀ ℤ, bdry2 X d = pathChain p.val)
    (c : X.E →₀ ℤ) (hc : bdry1 X c = 0) :
    ∃ d : X.F →₀ ℤ, bdry2 X d = c := by
  choose p hp using hX a
  have hface (e : X.E) : ∃ y : X.F →₀ ℤ,
      bdry2 X y = Finsupp.single e 1 + pathChain (p (X.src e)) -
        pathChain (p (X.tgt e)) := by
    let l := p (X.src e) ++ [(e, true)] ++ revPath (p (X.tgt e))
    have hl :=
      ((hp _).append (show IsPath X.src X.tgt [(e, true)] (X.src e) (X.tgt e)
        from ⟨rfl, rfl⟩)).append (isPath_revPath (hp _))
    obtain ⟨y, hy⟩ := hloop ⟨l, hl⟩
    refine ⟨y, ?_⟩
    simpa [l, pathChain_append, pathChain_cons, pathChain_revPath,
      sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hy
  choose f hf using hface
  let s :=
    Finsupp.linearCombination ℤ (fun v => pathChain (p v))
  let t := Finsupp.linearCombination ℤ f
  have hs (v : X.V) : s (Finsupp.single v 1) = pathChain (p v) := by simp [s]
  have ht (z : X.E →₀ ℤ) : bdry2 X (t z) = z - s (bdry1 X z) := by
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add z w hz hw => rw [map_add, map_add, hz, hw, map_add, map_add]; abel
    | single e n =>
      rw [Finsupp.linearCombination_single, map_smul, hf, bdry1_single,
        map_smul, map_sub, hs, hs, smul_sub, smul_add, smul_sub]
      simp
      abel
  exact ⟨t c, by rw [ht, hc, map_zero, sub_zero]⟩

/-- Perfect fundamental group kills every actual finite one-cycle. -/
theorem oneCycle_filling_of_perfect_pi1 a (hX : IsConnected X)
    (hperfect : commutator (Pi1 X a) = ⊤)
    c (hc : bdry1 X c = 0) :
    ∃ d : X.F →₀ ℤ, bdry2 X d = c := by
  apply oneCycle_filling_of_loop_fillings X a hX _ c hc
  intro p
  simp [hperfect, loop_bounds_of_mem_commutator]
end

section
variable {α J : Type u} [DecidableEq α] (N : Subgroup (FreeGroup α)) [N.Normal]
def fsCoords (β : Type u) :
    (((FreeGroup α ⧸ N) × β) →₀ ℤ) ≃ₗ[ℤ] (β →₀ CoverRing N) :=
  (Finsupp.domLCongr (Equiv.prodComm (FreeGroup α ⧸ N) β)).trans
    ((Finsupp.curryLinearEquiv (R := ℤ)).trans
      (Finsupp.mapRange.linearEquiv (MonoidAlgebra.coeffLinearEquiv ℤ).symm))

theorem fsCoords_apply (β : Type u) c
    i q : (fsCoords N β c i).coeff q = c (q, i) := rfl

theorem fsCoords_single (β : Type u) q i n :
    fsCoords N β (Finsupp.single (q, i) n) =
      Finsupp.single i (MonoidAlgebra.single q n : CoverRing N) := by
  apply Finsupp.ext
  intro j
  apply MonoidAlgebra.coeff_injective
  apply Finsupp.ext
  intro r
  rw [fsCoords_apply]
  by_cases hj : j = i <;> by_cases hr : r = q <;>
    simp [hj, hr]

theorem fsCoords_pathChain_liftPath_apply L
    q i :
    fsCoords N α (pathChain (liftPath L q)) i =
      (MonoidAlgebra.single q (1 : ℤ) : CoverRing N) * proj N (fox i (FreeGroup.mk L)) := by
  induction L generalizing q with
  | nil => aesop
  | cons a L ih =>
      obtain ⟨k, b⟩ := a
      cases b
      · have hq : (MonoidAlgebra.single (q * (qof N k)⁻¹) (1 : ℤ) : CoverRing N) =
            (MonoidAlgebra.single q (1 : ℤ) : CoverRing N) * proj N (grp (FreeGroup.of k)⁻¹) := by
          rw [proj_grp, qgrp, QuotientGroup.mk_inv, MonoidAlgebra.single_mul_single, mul_one]
          rfl
        rw [liftPath_cons_false, pathChain_cons]
        simp [Bool.false_eq_true, map_add, map_neg, Finsupp.add_apply, Finsupp.neg_apply]
        rw [ih, fsCoords_single, mk_cons_false, fox_mul, fox_inv,
          map_add, map_neg, map_mul, map_mul, mul_add, mul_neg,
          ← mul_assoc, ← mul_assoc, ← hq]
        congr 1
        by_cases h : i = k <;> simp [fox_of, h]
      · have hq : (MonoidAlgebra.single (q * qof N k) (1 : ℤ) : CoverRing N) =
            (MonoidAlgebra.single q (1 : ℤ) : CoverRing N) * proj N (grp (FreeGroup.of k)) := by
          rw [proj_grp, qgrp, MonoidAlgebra.single_mul_single, mul_one]
          rfl
        rw [liftPath_cons_true, pathChain_cons]
        simp
        rw [ih, fsCoords_single, mk_cons_true, fox_mul, map_add, map_mul, mul_add,
          ← mul_assoc, ← hq]
        congr 1
        by_cases h : i = k <;> simp [fox_of, h]

variable (ρ : J → FreeGroup α) (hρ : ∀ j, ρ j ∈ N)

include hρ in
theorem fs_coverComplex_bdry2 c :
    coverSecondBoundary N ρ (fsCoords N J c) =
      fsCoords N α (bdry2 (coverComplex N ρ hρ) c) := by
  classical
  induction c using Finsupp.induction_linear with
  | single f n =>
      obtain ⟨q, j⟩ := f
      rw [fsCoords_single, bdry2_single, map_smul, coverSecondBoundary_single]
      apply Finsupp.ext
      intro i
      simp only [Finsupp.smul_apply, smul_eq_mul]
      rw [fsCoords_pathChain_liftPath_apply, FreeGroup.mk_toWord]
      change (MonoidAlgebra.single q n : CoverRing N) * proj N (fox i (ρ j)) =
        n • ((MonoidAlgebra.single q 1 : CoverRing N) * proj N (fox i (ρ j)))
      rw [show (MonoidAlgebra.single q n : CoverRing N) =
          n • (MonoidAlgebra.single q 1 : CoverRing N) by
        rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one], smul_mul_assoc]
  | _ => simp_all
end

section
variable {X : Complex2.{u}} {G : Type v} [Group G]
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

theorem DeckAction.faceChains_boundary (D : DeckAction X G) g c :
    bdry2 X (D.faceChains g c) = chain1 (D.cellHom g) (bdry2 X c) :=
  bdry2_chain2 _ _

theorem DeckAction.faceChains_mul (D : DeckAction X G) g h c :
    D.faceChains (g * h) c = D.faceChains g (D.faceChains h c) := by
  change Finsupp.mapDomain (D.smulF (g * h)) c =
    Finsupp.mapDomain (D.smulF g) (Finsupp.mapDomain (D.smulF h) c)
  rw [← Finsupp.mapDomain_comp]
  exact congrArg (fun f => Finsupp.mapDomain f c) (funext (D.mul_smulF g h))

/-- Transport a concrete filling along a deck transformation. -/
theorem DeckAction.transport_filling (D : DeckAction X G) g
    c p (hc : bdry2 X c = pathChain p) :
    bdry2 X (D.faceChains g c) = pathChain (mapPath (D.cellHom g) p) := by
  rw [D.faceChains_boundary, hc]
  exact (pathChain_map _ _).symm

/-- Forgetting the deck coordinate is invariant under the actual universal-cover action. -/
theorem hurewicz_deck_faceChains a g
    c :
    hurewicz X a ((univDeck X a).faceChains g c) = hurewicz X a c := by
  change Finsupp.mapDomain (univProj X a).onF
    (Finsupp.mapDomain (deckF g) c) = Finsupp.mapDomain (univProj X a).onF c
  rw [← Finsupp.mapDomain_comp]
  rfl
end

section
variable {X Y : Complex2.{u}}
def FreshLoopOrFace (h : Hom X Y) : Prop :=
  (∃ e, Y.src e = Y.tgt e ∧ e ∉ Set.range h.onE) ∨
    ∃ f, f ∉ Set.range h.onF

namespace SpanningTree

theorem height_step_of_isTree (T : SpanningTree X) {e} (he : T.isTree e) :
    T.ht (X.src e) + 1 = T.ht (X.tgt e) ∨
      T.ht (X.tgt e) + 1 = T.ht (X.src e) := by
  obtain ⟨a, ha, hea⟩ := (T.isTree_iff e).mp he
  have hs := T.up_src a ha
  have hh := T.up_ht a ha
  cases hb : (T.up a ha).2 with
  | false =>
      left
      have hsrc : X.tgt e = a := by simp_all [germSrc]
      have hheight : T.ht (X.src e) + 1 = T.ht a := by simp_all [germTgt]
      simp_all
  | true =>
      right
      have hsrc : X.src e = a := by simp_all [germSrc]
      have hheight : T.ht (X.tgt e) + 1 = T.ht a := by simp_all [germTgt]
      simp_all

theorem not_isTree_of_loop (T : SpanningTree X) {e}
    (he : X.src e = X.tgt e) : ¬T.isTree e := by
  intro ht
  have hs := T.height_step_of_isTree ht
  simp_all

theorem nonTree_or_face_fresh {h} {T : SpanningTree X}
    {U} (ht : ∀ e, U.isTree (h.onE e) ↔ T.isTree e)
    (hp : FreshLoopOrFace h) :
    (∃ a : NonTree U, a ∉ Set.range (nonTreeIncl ht)) ∨
      ∃ f : Y.F, f ∉ Set.range h.onF := by
  rcases hp with ⟨e, hloop, he⟩ | hf
  · left
    refine ⟨⟨e, U.not_isTree_of_loop hloop⟩, ?_⟩
    rintro ⟨a, ha⟩
    exact he ⟨a.val, congrArg Subtype.val ha⟩
  · exact Or.inr hf

end SpanningTree
end

section
variable {X Y : Complex2.{u}} (a : X.V) (f : Hom X Y)
theorem hurewicz_univLift_chain2 d :
    hurewicz Y (f.onV a) (chain2 (univLift X f a) d) =
      chain2 f (hurewicz X a d) := by
  change Finsupp.mapDomain (univProj Y (f.onV a)).onF
    (Finsupp.mapDomain (univLift X f a).onF d) =
      Finsupp.mapDomain f.onF (Finsupp.mapDomain (univProj X a).onF d)
  rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  rfl

/-- A homotopy lifts to a finite chain correction, whose cellular image has the exact boundary. -/
theorem exists_mapped_lifted_homotopy_chain {v} {p q} {b}
    (hp : IsPath X.src X.tgt p (endV v) b) (h : Htpy X (endV v) b p q) :
    ∃ d,
      bdry2 (uCover Y (f.onV a)) (chain2 (univLift X f a) d) =
        pathChain (uLiftPath (mapPath f p) (univLiftV a f v)) -
          pathChain (uLiftPath (mapPath f q) (univLiftV a f v)) := by
  obtain ⟨d, hd⟩ := (htpy_uLiftPath hp h).exists_boundary
  refine ⟨d, ?_⟩
  rw [bdry2_chain2, hd, map_sub]
  have key (r : List (X.E × Bool)) (hr : IsPath X.src X.tgt r (endV v) b) :
      chain1 (univLift X f a) (pathChain (uLiftPath r v)) =
        pathChain (uLiftPath (mapPath f r) (univLiftV a f v)) := by
    change Finsupp.mapDomain (univLift X f a).onE (pathChain _) = _
    rw [← pathChain_map]
    exact congrArg pathChain (uLiftPath_univLiftV a f r v b hr).symm
  rw [key p hp, key q (h.isPath hp)]
end

section
variable {P : Type} [PartialOrder P]
theorem germ_into_maximal_lt {C : P → Prop} {t}
    (hmax : ∀ x, C x → t ≤ x → x = t) e
    (he : C e.1.1.1 ∧ C e.1.1.2)
    (ht : germTgt (orderCx P).src (orderCx P).tgt e = t)
    (hne : germSrc (orderCx P).src (orderCx P).tgt e ≠ t) :
    (germSrc (orderCx P).src (orderCx P).tgt e : P) < t := by
  obtain ⟨e, b⟩ := e
  cases b with
  | true =>
    exact lt_of_le_of_ne (ht ▸ e.2) hne
  | false =>
    exact False.elim (hne (hmax e.1.2 he.2 (ht ▸ e.2)))

 theorem maximal_detour_germs {C : P → Prop} {t u v : P}
    (hmax : ∀ x, C x → t ≤ x → x = t)
    (hconn : ConnectedIn (fun x => C x ∧ x < t))
    (e f : (orderCx P).E × Bool)
    (he : IsPath (orderCx P).src (orderCx P).tgt [e] u t)
    (hf : IsPath (orderCx P).src (orderCx P).tgt [f] t v)
    (hC : PathIn C [e, f]) (hu : u ≠ t) (hv : v ≠ t) :
    ∃ l, IsPath (orderCx P).src (orderCx P).tgt l u v ∧
      PathIn (fun x => C x ∧ x ≠ t) l ∧ Htpy (orderCx P) u v [e, f] l := by
  have heC := (pathIn_of_cons hC).1
  have hfC := (pathIn_of_cons (pathIn_of_cons hC).2).1
  have heends := germ_ends heC
  have hfends := germ_ends hfC
  have hes := he.1.symm
  have het := he.2
  have hfs := hf.1.symm
  have hft : germTgt (orderCx P).src (orderCx P).tgt f = v := hf.2
  have hut : u < t := by
    simpa [hes] using germ_into_maximal_lt hmax e heC het (hes ▸ hu)
  have hvt : v < t := by
    have hrC := hfC
    have hr := germ_into_maximal_lt hmax (revGerm f) hrC
      (by simpa using hfs) (by simpa [hft] using hv)
    rwa [germSrc_revGerm, hft] at hr
  obtain ⟨l, hl, hB⟩ := hconn u v ⟨hes ▸ heends.1, hut⟩ ⟨hft ▸ hfends.2, hvt⟩
  have hp := he.append hf
  have hT : PathIn (fun x => x ≤ t) [e, f] := by
    apply pathIn_cons
    · obtain ⟨e, b⟩ := e
      cases b with
      | false =>
        change e.1.2 = u at hes
        exact ⟨het ▸ le_refl t, hes ▸ hut.le⟩
      | true =>
        change e.1.1 = u at hes
        exact ⟨hes ▸ hut.le, het ▸ le_refl t⟩
    · apply pathIn_cons
      · obtain ⟨f, b⟩ := f
        cases b with
        | false =>
          change f.1.2 = t at hfs
          change f.1.1 = v at hft
          exact ⟨hft ▸ hvt.le, hfs ▸ le_refl t⟩
        | true =>
          change f.1.1 = t at hfs
          change f.1.2 = v at hft
          exact ⟨hfs ▸ le_refl t, hft ▸ hvt.le⟩
      · exact pathIn_nil _
  refine ⟨l, hl, pathIn_mono (fun _ hx => ⟨hx.1, hx.2.ne⟩) hB, ?_⟩
  apply Davis.htpy_of_loop_nil hp hl
  exact htpy_nil_of_pathIn_le_top (A := fun x => x ≤ t) (le_refl t)
    (fun _ h => h) hut.le (hp.append (isPath_revPath hl))
    (pathIn_append hT (pathIn_revPath (pathIn_mono (fun _ hx => hx.2.le) hB)))

theorem germ_ends_iff {B : P → Prop} e :
    (B e.1.1.1 ∧ B e.1.1.2) ↔
      (B (germSrc (orderCx P).src (orderCx P).tgt e) ∧
        B (germTgt (orderCx P).src (orderCx P).tgt e)) := by
  obtain ⟨e, b⟩ := e
  cases b <;> simp
  · exact and_comm
  · rfl

/-- A nondegenerate path with endpoints away from a maximal cell has a homotopic
representative avoiding that cell. -/
theorem maximal_path_representative_nondegenerate {C : P → Prop} {t}
    (hmax : ∀ x, C x → t ≤ x → x = t)
    (hconn : ConnectedIn (fun x => C x ∧ x < t))
    p {a b}
    (ha : C a ∧ a ≠ t) (hb : C b ∧ b ≠ t)
    (hp : IsPath (orderCx P).src (orderCx P).tgt p a b) (hC : PathIn C p)
    (hnd : ∀ e ∈ p, germSrc (orderCx P).src (orderCx P).tgt e ≠
      germTgt (orderCx P).src (orderCx P).tgt e) :
    ∃ l, IsPath (orderCx P).src (orderCx P).tgt l a b ∧
      PathIn (fun x => C x ∧ x ≠ t) l ∧ Htpy (orderCx P) a b p l := by
  induction p using List.twoStepInduction generalizing a with
  | nil => grind [pathIn_nil, Htpy.refl]
  | singleton e =>
    refine ⟨[e], hp, pathIn_cons ?_ (pathIn_nil _), Htpy.refl _⟩
    apply (germ_ends_iff (B := fun x => C x ∧ x ≠ t) e).mpr
    exact ⟨hp.1 ▸ ha, hp.2.symm ▸ hb⟩
  | cons_cons e f p ih ihTail =>
    have heC := (pathIn_of_cons hC).1
    have htail := (pathIn_of_cons hC).2
    have hfC := (pathIn_of_cons htail).1
    have hrest := (pathIn_of_cons htail).2
    have he : IsPath (orderCx P).src (orderCx P).tgt [e] a
        (germTgt (orderCx P).src (orderCx P).tgt e) := ⟨hp.1, rfl⟩
    have hwC := (germ_ends heC).2
    by_cases hw : germTgt (orderCx P).src (orderCx P).tgt e = t
    · have hf : IsPath (orderCx P).src (orderCx P).tgt [f] t
          (germTgt (orderCx P).src (orderCx P).tgt f) := ⟨hw ▸ hp.2.1, rfl⟩
      have hv : germTgt (orderCx P).src (orderCx P).tgt f ≠ t := by
        intro hvt
        exact hnd f (by simp) (by rw [← hf.1, hvt])
      have hpair := pathIn_cons heC (pathIn_cons hfC (pathIn_nil _))
      obtain ⟨l, hl, hB, hh⟩ := maximal_detour_germs hmax hconn e f
        (hw ▸ he) hf hpair ha.2 hv
      obtain ⟨r, hr, hrB, hhr⟩ := ih ⟨(germ_ends hfC).2, hv⟩ hp.2.2 hrest
        (fun g hg => hnd g (by simp [hg]))
      exact ⟨l ++ r, hl.append hr, pathIn_append hB hrB,
        Htpy.append_congr (he.append (by simpa [hw] using hf)) hp.2.2 hh hhr⟩
    · obtain ⟨r, hr, hrB, hh⟩ := ihTail f ⟨hwC, hw⟩ hp.2 htail
        (fun g hg => hnd g (List.mem_cons_of_mem e hg))
      have heB : PathIn (fun x => C x ∧ x ≠ t) [e] := by
        apply pathIn_cons
        · exact (germ_ends_iff (B := fun x => C x ∧ x ≠ t) e).mpr ⟨hp.1 ▸ ha, ⟨hwC, hw⟩⟩
        · exact pathIn_nil _
      exact ⟨[e] ++ r, he.append hr, pathIn_append heB hrB,
        Htpy.append_congr he hp.2 (Htpy.refl _) hh⟩

theorem normalizeOrdGerm_properties {C : P → Prop} e
    (hC : C e.1.1.1 ∧ C e.1.1.2) :
    PathIn C (mapPath (strictOrderIncl P) (normalizeOrdGerm e)) ∧
      ∀ g ∈ mapPath (strictOrderIncl P) (normalizeOrdGerm e),
        germSrc (orderCx P).src (orderCx P).tgt g ≠
          germTgt (orderCx P).src (orderCx P).tgt g := by
  unfold normalizeOrdGerm
  split_ifs with h
  · tauto
  · constructor
    · exact pathIn_cons hC (pathIn_nil _)
    · intro g hg
      have hg' : g = (⟨e.1.1, e.1.2⟩, e.2) := by simpa [mapPath, strictOrderIncl] using hg
      subst g
      obtain ⟨e, b⟩ := e
      cases b with
      | false => exact Ne.symm h
      | true => exact h

theorem normalizeOrdPath_properties {C : P → Prop}
    p (hC : PathIn C p) :
    PathIn C (mapPath (strictOrderIncl P) (normalizeOrdPath p)) ∧
      ∀ g ∈ mapPath (strictOrderIncl P) (normalizeOrdPath p),
        germSrc (orderCx P).src (orderCx P).tgt g ≠
          germTgt (orderCx P).src (orderCx P).tgt g := by
  induction p with
  | nil => tauto
  | cons e p ih =>
    have he := normalizeOrdGerm_properties e (pathIn_of_cons hC).1
    have hp := ih (pathIn_of_cons hC).2
    change PathIn C (mapPath (strictOrderIncl P) (normalizeOrdGerm e ++ normalizeOrdPath p)) ∧ _
    rw [mapPath_append]
    refine ⟨pathIn_append he.1 hp.1, ?_⟩
    intro g hg
    have hg' : g ∈ mapPath (strictOrderIncl P) (normalizeOrdGerm e) ++
        mapPath (strictOrderIncl P) (normalizeOrdPath p) := by
      simpa only [normalizeOrdPath, List.flatMap_cons, mapPath_append] using hg
    grind

/-- Complete maximal-cell path replacement, with no nondegeneracy assumption. -/
theorem maximal_path_representative {C : P → Prop} {t}
    (hmax : ∀ x, C x → t ≤ x → x = t)
    (hconn : ConnectedIn (fun x => C x ∧ x < t))
    p {a b}
    (ha : C a ∧ a ≠ t) (hb : C b ∧ b ≠ t)
    (hp : IsPath (orderCx P).src (orderCx P).tgt p a b) (hC : PathIn C p) :
    ∃ l, IsPath (orderCx P).src (orderCx P).tgt l a b ∧
      PathIn (fun x => C x ∧ x ≠ t) l ∧ Htpy (orderCx P) a b p l := by
  have hn := normalizeOrdPath_properties p hC
  have hpath := isPath_mapPath (strictOrderIncl P) (normalizeOrdPath_isPath hp)
  obtain ⟨l, hl, hB, hh⟩ := maximal_path_representative_nondegenerate hmax hconn
    _ ha hb hpath hn.1 hn.2
  exact ⟨l, hl, hB, (normalizeOrdPath_htpy hp).symm.trans hh⟩
end

section
variable (P : Type u) [Preorder P]
def orderComponentSetoid : Setoid P where
  r := Reach (orderCx P)
  iseqv := ⟨reach_self (orderCx P), fun ⟨p, hp⟩ => ⟨revPath p, isPath_revPath hp⟩,
    fun hab ⟨_, hp⟩ => hab.trans_path hp⟩

def OrderComponent := Quotient (orderComponentSetoid P)

def orderComponentLabel (p : P) : OrderComponent P := Quotient.mk _ p

variable {P}

theorem orderComponentLabel_eq_iff a b :
    orderComponentLabel P a = orderComponentLabel P b ↔ Reach (orderCx P) a b :=
  Quotient.eq_iff_equiv

theorem orderComponentLabel_eq_of_le {a b} (h : a ≤ b) :
    orderComponentLabel P a = orderComponentLabel P b :=
  Quotient.sound ⟨[ordPos h], isPath_ordPos h⟩
end

section
variable {P Q : Type u} [Preorder P] [Preorder Q]
  (f : P → Q) (hf : Monotone f) (c : Q) (hc : ∀ x, c ≤ f x)
def coneRadial (x : P) : (orderCx Q).E := ⟨(c, f x), hc x⟩
def coneEdgeTriangle (e : (orderCx P).E) : (orderCx Q).F :=
  ⟨(c, f e.1.1, f e.1.2), hc _, hf e.2⟩
def coneEdgeChain : ((orderCx P).E →₀ ℤ) →ₗ[ℤ] ((orderCx Q).F →₀ ℤ) :=
  Finsupp.linearCombination ℤ (fun e => Finsupp.single (coneEdgeTriangle f hf c hc e) (1 : ℤ))
end

section
variable {P Q : Type u} [Preorder P] [Preorder Q]
  (f : P → Q) (hf : Monotone f) (c : Q) (hc : ∀ x, c ≤ f x)
  {o : Q} (k : UV (orderCx Q) o) (hk : endV k = c)
def coneCoverReference (a : P) : UV (orderCx Q) o :=
  extend (coneRadial f c hc a, true) k

include hk
theorem coneCoverReference_end a :
    endV (coneCoverReference f c hc k a) = f a :=
  endV_extend hk

/-- The actual surface edge connects the reference vertices in the lifted cone fan. -/
theorem coneCoverReference_edge e :
    extend ((orderCxMap f hf).onE e, true) (coneCoverReference f c hc k e.1.1) =
      coneCoverReference f c hc k e.1.2 := by
  let t := coneEdgeTriangle f hf c hc e
  have ht := hk
  have hloop := extendList_att (c := k) (f := t) ht
  change extend (coneRadial f c hc e.1.2, false)
    (extend ((orderCxMap f hf).onE e, true)
      (coneCoverReference f c hc k e.1.1)) = k at hloop
  have hsrc : endV (coneCoverReference f c hc k e.1.1) =
      germSrc (orderCx Q).src (orderCx Q).tgt ((orderCxMap f hf).onE e, true) := by
    rw [coneCoverReference_end f c hc k hk]
    rfl
  have hend :=
    endV_extend hsrc
  have h := congrArg (extend (coneRadial f c hc e.1.2, true)) hloop
  have hcancel := extend_revGerm (eb := (coneRadial f c hc e.1.2, false)) hend
  erw [hcancel] at h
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
theorem coneCoverFace_att e :
    uAtt (coneCoverFace f hf c hc k hk e) =
      [(coneCoverRadialEdge f c hc k hk e.1.1, true),
       (coneCoverSurfaceEdge f hf c hc k hk e, true),
       (coneCoverRadialEdge f c hc k hk e.1.2, false)] := by
  have hs : endV (coneCoverReference f c hc k e.1.1) =
      germSrc (orderCx Q).src (orderCx Q).tgt ((orderCxMap f hf).onE e, true) := by
    rw [coneCoverReference_end f c hc k hk]
    rfl
  have hb : endV (coneCoverReference f c hc k e.1.2) =
      germSrc (orderCx Q).src (orderCx Q).tgt (coneRadial f c hc e.1.2, false) :=
    coneCoverReference_end f c hc k hk _
  have he := coneCoverReference_edge f hf c hc k hk e
  have hcancel := extend_revGerm (eb := (coneRadial f c hc e.1.2, true)) hk
  change extend (coneRadial f c hc e.1.2, false)
    (coneCoverReference f c hc k e.1.2) = k at hcancel
  change uLiftPath [(coneRadial f c hc e.1.1, true),
    ((orderCxMap f hf).onE e, true), (coneRadial f c hc e.1.2, false)] k = _
  rw [uLiftPath_cons hk]
  change (Comb.liftGerm k (coneRadial f c hc e.1.1, true) hk) ::
    uLiftPath [((orderCxMap f hf).onE e, true), (coneRadial f c hc e.1.2, false)]
      (coneCoverReference f c hc k e.1.1) = _
  rw [uLiftPath_cons hs, he, uLiftPath_cons hb, uLiftPath_nil]
  simp only [Comb.liftGerm, hcancel]
  rfl

/-- Exact cellular boundary of the actual lifted cone triangle. -/
theorem coneCoverFace_boundary e :
    bdry2 (uCover (orderCx Q) o) (Finsupp.single (coneCoverFace f hf c hc k hk e) (1 : ℤ)) =
      Finsupp.single (coneCoverSurfaceEdge f hf c hc k hk e) (1 : ℤ) +
      Finsupp.single (coneCoverRadialEdge f c hc k hk e.1.1) (1 : ℤ) -
      Finsupp.single (coneCoverRadialEdge f c hc k hk e.1.2) (1 : ℤ) := by
  rw [bdry2_single, one_smul]
  change pathChain (uAtt (coneCoverFace f hf c hc k hk e)) = _
  rw [coneCoverFace_att]
  simp [pathChain_cons]
  abel
def coneCoverFan :
    ((orderCx P).E →₀ ℤ) →ₗ[ℤ] ((uCover (orderCx Q) o).F →₀ ℤ) :=
  Finsupp.linearCombination ℤ (fun e => Finsupp.single (coneCoverFace f hf c hc k hk e) 1)

def coneCoverPath (p : List ((orderCx P).E × Bool)) :
    List ((uCover (orderCx Q) o).E × Bool) :=
  p.map (fun eb => (coneCoverSurfaceEdge f hf c hc k hk eb.1, eb.2))

/-- A lifted fan has the surface path boundary plus the initial radial edge minus the final one. -/
theorem coneCoverFan_path_boundary {a b} {p}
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
      · have he := coneCoverFace_boundary f hf c hc k hk e
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [map_neg, map_neg, coneCoverFan, Finsupp.linearCombination_single, one_smul, he]
        simp [coneCoverPath, pathChain_cons, germSrc, germTgt, orderCx]
        abel
      · have he := coneCoverFace_boundary f hf c hc k hk e
        simp only [↓reduceIte]
        rw [coneCoverFan, Finsupp.linearCombination_single, one_smul, he]
        simp [coneCoverPath, pathChain_cons, germSrc, germTgt, orderCx]
        abel

/-- The radial terms cancel for a loop, giving a concrete finite universal-cover filling. -/
theorem coneCoverFan_loop_boundary {a} {p}
    (hp : IsPath (orderCx P).src (orderCx P).tgt p a a) :
    bdry2 _ (coneCoverFan f hf c hc k hk (pathChain p)) =
      pathChain (coneCoverPath f hf c hc k hk p) := by
  rw [coneCoverFan_path_boundary f hf c hc k hk hp]
  abel

theorem coneCoverSurfaceGerm_src eb :
    germSrc (uCover (orderCx Q) o).src (uCover (orderCx Q) o).tgt
      (coneCoverSurfaceEdge f hf c hc k hk eb.1, eb.2) =
      coneCoverReference f c hc k (germSrc (orderCx P).src (orderCx P).tgt eb) := by
  obtain ⟨e, d⟩ := eb
  cases d
  · exact coneCoverReference_edge f hf c hc k hk e
  · rfl

theorem coneCoverSurfaceGerm_tgt eb :
    germTgt (uCover (orderCx Q) o).src (uCover (orderCx Q) o).tgt
      (coneCoverSurfaceEdge f hf c hc k hk eb.1, eb.2) =
      coneCoverReference f c hc k (germTgt (orderCx P).src (orderCx P).tgt eb) := by
  obtain ⟨e, d⟩ := eb
  cases d
  · rfl
  · exact coneCoverReference_edge f hf c hc k hk e

/-- The fan's surface path is an actual path between the lifted reference vertices. -/
theorem coneCoverPath_isPath {a b} {p}
    (hp : IsPath (orderCx P).src (orderCx P).tgt p a b) :
    IsPath (uCover (orderCx Q) o).src (uCover (orderCx Q) o).tgt
      (coneCoverPath f hf c hc k hk p)
      (coneCoverReference f c hc k a) (coneCoverReference f c hc k b) := by
  induction p generalizing a with
  | nil => subst b; rfl
  | cons eb p ih =>
      obtain ⟨ha, hp⟩ := hp
      subst a
      constructor
      · simp [coneCoverSurfaceGerm_src]
      · rw [coneCoverSurfaceGerm_tgt]
        exact ih hp

/-- The fan follows the canonical actual lift of the included surface path. -/
theorem coneCoverPath_eq_lift {a b} {p}
    (hp : IsPath (orderCx P).src (orderCx P).tgt p a b) :
    coneCoverPath f hf c hc k hk p =
      uLiftPath (mapPath (orderCxMap f hf) p) (coneCoverReference f c hc k a) := by
  have h := eq_uLiftPath_of_isPath _ _ _ (coneCoverPath_isPath f hf c hc k hk hp)
  have he : mapPath (univProj (orderCx Q) o) (coneCoverPath f hf c hc k hk p) =
      mapPath (orderCxMap f hf) p := by
    simp only [mapPath, coneCoverPath, List.map_map]
    rfl
  simp_all

/-- The explicit lifted fan fills the canonical universal-cover lift of any surface loop. -/
theorem coneCoverFan_loop_lift_boundary {a} {p}
    (hp : IsPath (orderCx P).src (orderCx P).tgt p a a) :
    bdry2 _ (coneCoverFan f hf c hc k hk (pathChain p)) =
      pathChain (uLiftPath (mapPath (orderCxMap f hf) p) (coneCoverReference f c hc k a)) := by
  rw [coneCoverFan_loop_boundary f hf c hc k hk hp, coneCoverPath_eq_lift f hf c hc k hk hp]

/-- Forgetting the deck coordinate gives exactly the explicit ordinary cone fan. -/
theorem coneCoverFan_hurewicz z :
    hurewicz (orderCx Q) o (coneCoverFan f hf c hc k hk z) = coneEdgeChain f hf c hc z := by
  induction z using Finsupp.induction_linear with
  | single e n =>
      rw [coneCoverFan, coneEdgeChain, Finsupp.linearCombination_single,
        Finsupp.linearCombination_single, map_smul]
      congr 1
      change Finsupp.mapDomain (univProj (orderCx Q) o).onF
        (Finsupp.single (coneCoverFace f hf c hc k hk e) (1 : ℤ)) =
          Finsupp.single (coneEdgeTriangle f hf c hc e) (1 : ℤ)
      rw [Finsupp.mapDomain_single]
      rfl

  | _ => simp_all
end

section
theorem cylP_isConnected {X S : Type u} [Preorder X] [Preorder S]
    (a : S →o X) (hc : IsConnected (orderCx X)) : IsConnected (orderCx (CylP a)) := by
  intro p q
  obtain ⟨l, hl⟩ := hc (cylRetr (X := X) a p) (cylRetr (X := X) a q)
  have hm : Reach (orderCx (CylP a)) (cylCollapse a p) (cylCollapse a q) :=
    ⟨_, isPath_mapPath (orderCxMap (cylIn a) (cylIn_monotone a)) hl⟩
  exact (orderComponentLabel_eq_iff _ _).mp
    ((orderComponentLabel_eq_of_le (le_cylIn_cylRetr (X := X) a p)).trans
      (((orderComponentLabel_eq_iff _ _).mpr hm).trans
        (orderComponentLabel_eq_of_le (le_cylIn_cylRetr (X := X) a q)).symm))

theorem coneAdj_isConnected {P T : Type u} [Preorder P] (S : T → P → Prop)
    (hc : IsConnected (orderCx P)) (hs : ∀ t, ∃ p, S t p) :
    IsConnected (orderCx (ConeAdj S)) := by
  have hv : ∀ v, ∃ p,
      orderComponentLabel _ v = orderComponentLabel _ (ConeAdj.inc (S := S) p) := by
    intro v
    cases v with
    | inl p => exact ⟨p, rfl⟩
    | inr t =>
      obtain ⟨p, hp⟩ := hs t
      exact ⟨p, (orderComponentLabel_eq_of_le (ConeAdj.inc_le_apex_of_mem hp)).symm⟩
  intro v w
  obtain ⟨p, hp⟩ := hv v
  obtain ⟨q, hq⟩ := hv w
  obtain ⟨l, hl⟩ := hc p q
  have hm : Reach (orderCx (ConeAdj S)) (ConeAdj.inc (S := S) p) (ConeAdj.inc (S := S) q) :=
    ⟨_, isPath_mapPath (orderCxMap (ConeAdj.inc (S := S)) (ConeAdj.inc_monotone (S := S))) hl⟩
  exact (orderComponentLabel_eq_iff _ _).mp
    (hp.trans (((orderComponentLabel_eq_iff _ _).mpr hm).trans hq.symm))
end

section
variable {K : Complex2.{u}} {P : Type u} [Preorder P]
  (k : Hom K (orderCx P)) (S : P → Prop) (hk : ∀ v, S (k.onV v))
include hk in
theorem orderCxRestrict_edge_support e :
    S (k.onE e).1.1 ∧ S (k.onE e).1.2 := by
  constructor
  · change S ((orderCx P).src (k.onE e))
    rw [k.src_onE]
    exact hk _
  · change S ((orderCx P).tgt (k.onE e))
    rw [k.tgt_onE]
    exact hk _

include hk in
/-- The middle and final vertices of the image triangle occur as targets of
its attaching edges, so vertex support suffices even for a general two-complex. -/
theorem orderCxRestrict_face_support t :
    S (k.onF t).1.1 ∧ S (k.onF t).1.2.1 ∧ S (k.onF t).1.2.2 := by
  have he : ∀ e, (e, true) ∈ (orderCx P).att (k.onF t) → S e.1.2 := by simp_all [k.att_onF, orderCxRestrict_edge_support]
  refine ⟨?_, ?_, ?_⟩
  · change S ((orderCx P).base (k.onF t))
    rw [k.base_onF]
    exact hk _
  · simp_all [orderCx]
  · simp_all [orderCx]

def orderCxRestrictEdge (e : K.E) : OrdEdge {p : P // S p} :=
  ⟨(⟨(k.onE e).1.1, (orderCxRestrict_edge_support k S hk e).1⟩,
    ⟨(k.onE e).1.2, (orderCxRestrict_edge_support k S hk e).2⟩), (k.onE e).2⟩

def orderCxRestrictFace (t : K.F) : OrdTri {p : P // S p} :=
  ⟨(⟨(k.onF t).1.1, (orderCxRestrict_face_support k S hk t).1⟩,
    ⟨(k.onF t).1.2.1, (orderCxRestrict_face_support k S hk t).2.1⟩,
    ⟨(k.onF t).1.2.2, (orderCxRestrict_face_support k S hk t).2.2⟩), (k.onF t).2⟩

theorem orderCxRestrict_germ_injective :
    Function.Injective (fun eb : (orderCx {p : P // S p}).E × Bool =>
      ((subposetHom S).onE eb.1, eb.2)) := by
  intro x y h
  refine Prod.ext ?_ (congrArg (fun e : OrdEdge P × Bool => e.2) h)
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    exact congrArg (fun e : OrdEdge P × Bool => e.1.1.1) h
  · apply Subtype.ext
    exact congrArg (fun e : OrdEdge P × Bool => e.1.1.2) h

/-- The actual codomain restriction; no edge or face support premise is added. -/
def orderCxRestrict : Hom K (orderCx {p : P // S p}) where
  onV v := ⟨k.onV v, hk v⟩
  onE := orderCxRestrictEdge k S hk
  onF := orderCxRestrictFace k S hk
  src_onE e := Subtype.ext (k.src_onE e)
  tgt_onE e := Subtype.ext (k.tgt_onE e)
  base_onF t := Subtype.ext (k.base_onF t)
  att_onF t := by
    apply List.map_injective_iff.mpr (orderCxRestrict_germ_injective S)
    rw [← (subposetHom S).att_onF]
    change (orderCx P).att (k.onF t) =
      ((K.att t).map (fun eb => (orderCxRestrictEdge k S hk eb.1, eb.2))).map
        (fun eb => ((subposetHom S).onE eb.1, eb.2))
    rw [List.map_map, k.att_onF]
    congr 1


/-- Forgetting the support proofs recovers the original cellular map on every cell. -/
theorem orderCxRestrict_projects :
    (orderCxMap Subtype.val (fun _ _ h => h)).comp (orderCxRestrict k S hk) = k := rfl
end

section
variable {P : Type u} [PartialOrder P] {a : P}


/-- The constructed cellular map identifies the lifted-order cells with the existing
path-class universal-cover cells, and preserves their actual attaching paths. -/
def uOrderHom : Hom (orderCx (UOrder P a)) (uCover (orderCx P) a) where
  onV := id
  onE := uOrderEdge
  onF := uOrderFace
  src_onE _ := rfl
  tgt_onE := (fun e => e.2.2)
  base_onF _ := rfl
  att_onF := (fun t => by
      obtain ⟨⟨v, w, z⟩, hvw, hwz⟩ := t
      have hvw' : extend (ordPos (uOrderEnd_monotone hvw)) v = w := hvw.2
      have hwz' : extend (ordPos (uOrderEnd_monotone hwz)) w = z := hwz.2
      have hvz' : extend (ordPos (uOrderEnd_monotone (hvw.trans hwz))) v = z :=
        (hvw.trans hwz).2
      have hback : extend (ordNeg (uOrderEnd_monotone (hvw.trans hwz))) z = v := by
        have h := extend_revGerm (c := (v : UV (orderCx P) a))
          (eb := ordPos (uOrderEnd_monotone (hvw.trans hwz))) rfl
        rwa [hvz'] at h
      change uLiftPath [ordPos (uOrderEnd_monotone hvw), ordPos (uOrderEnd_monotone hwz),
        ordNeg (uOrderEnd_monotone (hvw.trans hwz))] v =
          [(uOrderEdge ⟨(v, w), hvw⟩, true), (uOrderEdge ⟨(w, z), hwz⟩, true),
            (uOrderEdge ⟨(v, z), hvw.trans hwz⟩, false)]
      rw [uLiftPath_cons rfl, hvw', uLiftPath_cons rfl, hwz', uLiftPath_cons rfl,
        uLiftPath_nil]
      simp only [ordPos, ordNeg, liftGerm_true, liftGerm_false]
      congr 1
      congr 1
      congr 1
      congr 1
      apply Subtype.ext
      exact Prod.ext hback rfl)

theorem uOrderHom_chain2_injective :
    Function.Injective (chain2 (uOrderHom (P := P) (a := a))) :=
  Finsupp.mapDomain_injective uOrderFace_injective

theorem uOrderHom_chain2_surjective :
    Function.Surjective (chain2 (uOrderHom (P := P) (a := a))) :=
  Finsupp.mapDomain_surjective uOrderFace_surjective

theorem uOrderHom_cycle_iff c :
    bdry2 (uCover (orderCx P) a) (chain2 uOrderHom c) = 0 ↔
      bdry2 (orderCx (UOrder P a)) c = 0 := by
  rw [bdry2_chain2]
  constructor
  · intro h
    apply Finsupp.mapDomain_injective uOrderEdge_injective
    rw [Finsupp.mapDomain_zero]
    exact h
  · simp_all

/-- Every actual universal-cover two-cycle has a unique finite cycle in the
constructed lifted-order complex as its preimage. -/
theorem exists_unique_uOrder_cycle c
    (hc : bdry2 (uCover (orderCx P) a) c = 0) :
    ∃! d : OrdTri (UOrder P a) →₀ ℤ,
      chain2 uOrderHom d = c ∧ bdry2 (orderCx (UOrder P a)) d = 0 := by
  obtain ⟨d, hd⟩ := uOrderHom_chain2_surjective c
  refine ⟨d, ⟨hd, (uOrderHom_cycle_iff d).mp (hd.symm ▸ hc)⟩, ?_⟩
  intro e he
  grind [uOrderHom_chain2_injective]
def uOrderHomInv : Hom (uCover (orderCx P) a) (orderCx (UOrder P a)) :=
  homInv uOrderHom Function.bijective_id
    ⟨uOrderEdge_injective, uOrderEdge_surjective⟩
    ⟨uOrderFace_injective, uOrderFace_surjective⟩

theorem uOrderHomInv_vertex (v : UOrder P a) : uOrderHomInv.onV v = v :=
  homInv_onV_comp uOrderHom Function.bijective_id
    ⟨uOrderEdge_injective, uOrderEdge_surjective⟩
    ⟨uOrderFace_injective, uOrderFace_surjective⟩ v

theorem uOrderHomInv_path (p : List ((orderCx (UOrder P a)).E × Bool)) :
    mapPath uOrderHomInv (mapPath uOrderHom p) = p :=
  mapPath_homInv uOrderHom Function.bijective_id
    ⟨uOrderEdge_injective, uOrderEdge_surjective⟩
    ⟨uOrderFace_injective, uOrderFace_surjective⟩ p

/-- The actual lifted-order complex is connected, without any connectivity assumption
on the original poset: path classes use only the component of the chosen base point. -/
theorem uOrder_complex_isConnected : IsConnected (orderCx (UOrder P a)) := by
  intro v w
  obtain ⟨p, hp⟩ := isConnected_univCover (X := orderCx P) (x₀ := a) v w
  refine ⟨mapPath uOrderHomInv p, ?_⟩
  simpa [uOrderHomInv_vertex] using isPath_mapPath uOrderHomInv hp

/-- Actual loops in the lifted-order complex contract, by the inverse of the
constructed cellular comparison with the path-class universal cover. -/
theorem uOrder_complex_simplyConnected : SimplyConnected (orderCx (UOrder P a)) := by
  intro v p hp
  have h := simplyConnected_univCover (X := orderCx P) (x₀ := a) v
    (mapPath uOrderHom p) (isPath_mapPath uOrderHom hp)
  have hi := mapPath_htpy uOrderHomInv h
  erw [uOrderHomInv_path p] at hi
  simpa [uOrderHomInv_vertex] using hi

end

section
variable {α J : Type u} {Nsub : Subgroup (FreeGroup α)} [Nsub.Normal]
variable {Q K : Type u} [Group Q]
theorem fs_mapDomain_prodMap_id_apply (Φ : (FreeGroup α ⧸ Nsub) →* Q)
    u q j :
    Finsupp.mapDomain (Prod.map (⇑Φ) (id : J → J)) u (q, j)
      = (MonoidAlgebra.mapDomainRingHom ℤ Φ (fsCoords Nsub J u j)).coeff q := by
  induction u using Finsupp.induction_linear with
  | single p n =>
      obtain ⟨q₀, j₀⟩ := p
      rw [Finsupp.mapDomain_single, fsCoords_single]
      show (Finsupp.single (Φ q₀, j₀) n : ((Q × J) →₀ ℤ)) (q, j)
        = (MonoidAlgebra.mapDomain Φ ((Finsupp.single j₀ (MonoidAlgebra.single q₀ n) : J →₀ CoverRing Nsub) j)).coeff q
      by_cases hj : j = j₀
      · subst hj
        rw [Finsupp.single_eq_same, MonoidAlgebra.mapDomain_single, MonoidAlgebra.coeff_single, Finsupp.single_apply,
          Finsupp.single_apply]
        by_cases hq : Φ q₀ = q
        · simp [hq]
        · simp
      · simp_all

  | _ => simp_all [Finsupp.mapDomain_add, Finsupp.add_apply, map_add]
/-- **Pushing a two-chain of the cover to the next stage is zero iff its Fox coordinates
die.**  Here `Φ` is the map of deck groups and `g` the (injective) inclusion of the sets of
two-cells. -/
theorem fs_mapDomain_prodMap_eq_zero_iff (Φ : (FreeGroup α ⧸ Nsub) →* Q) (g : J → K)
    (hg : Function.Injective g) (u : ((FreeGroup α ⧸ Nsub) × J) →₀ ℤ) :
    Finsupp.mapDomain (Prod.map (⇑Φ) g) u = 0 ↔
      ∀ j, MonoidAlgebra.mapDomainRingHom ℤ Φ (fsCoords Nsub J u j) = 0 := by
  have hfac : (Prod.map (⇑Φ) g) = (Prod.map (id : Q → Q) g) ∘ (Prod.map (⇑Φ) (id : J → J)) := by grind
  have hinj : Function.Injective (Prod.map (id : Q → Q) g) :=
    Function.Injective.prodMap Function.injective_id hg
  rw [hfac, Finsupp.mapDomain_comp]
  constructor
  · intro h j
    have h0 : Finsupp.mapDomain (Prod.map (⇑Φ) (id : J → J)) u = 0 := by
      refine Finsupp.mapDomain_injective hinj ?_
      rw [h, Finsupp.mapDomain_zero]
    apply MonoidAlgebra.coeff_injective
    refine Finsupp.ext fun q => ?_
    rw [← fs_mapDomain_prodMap_id_apply Φ u q j, h0]
    simp
  · intro h
    have h0 : Finsupp.mapDomain (Prod.map (⇑Φ) (id : J → J)) u = 0 := by
      refine Finsupp.ext fun p => ?_
      obtain ⟨q, j⟩ := p
      rw [fs_mapDomain_prodMap_id_apply Φ u q j, h j]
      simp
    rw [h0, Finsupp.mapDomain_zero]


variable [DecidableEq α]

/-- The actual cellular two-cycle condition, for arbitrary cell sets. -/
theorem fs_univCover_zero_pi2_iff (ρ : J → FreeGroup α)
    (Φ : PresGroup ρ →* Q) (g : J → K) (hg : Function.Injective g) :
    (∀ u : ((PresGroup ρ) × J) →₀ ℤ, bdry2 (univCover ρ) u = 0 →
        Finsupp.mapDomain (Prod.map (⇑Φ) g) u = 0) ↔
    (∀ v : J →₀ CoverRing (relSub ρ),
        (∀ i, ∑ j ∈ v.support, v j * foxMatrixPres ρ i j = 0) →
        Finsupp.mapDomain g
          (v.mapRange (MonoidAlgebra.mapDomainRingHom ℤ Φ) (map_zero _)) = 0) := by
  have hcycle : ∀ u : ((PresGroup ρ) × J) →₀ ℤ,
      bdry2 (univCover ρ) u = 0 ↔
      coverSecondBoundary (relSub ρ) ρ (fsCoords (relSub ρ) J u) = 0 := by
    intro u
    rw [fs_coverComplex_bdry2]
    exact (map_eq_zero_iff _ (fsCoords (relSub ρ) α).injective).symm
  constructor
  · intro H v hv
    let u := (fsCoords (relSub ρ) J).symm v
    have he : fsCoords (relSub ρ) J u = v := LinearEquiv.apply_symm_apply _ v
    have hc : bdry2 (univCover ρ) u = 0 := by
      rw [hcycle, he]
      apply Finsupp.ext
      intro i
      simpa [fs_coverSecondBoundary_apply, Finsupp.zero_apply] using hv i
    have hz := H u hc
    rw [fs_mapDomain_prodMap_eq_zero_iff Φ g hg] at hz
    rw [mapDomain_mapRange_eq_zero_iff Φ g hg]
    simpa [he] using hz
  · intro H u hu
    have hc := (hcycle u).mp hu
    have hz := H (fsCoords (relSub ρ) J u) (fun i => by
      have hi := congrArg (fun c => c i) hc
      simpa [fs_coverSecondBoundary_apply, Finsupp.zero_apply] using hi)
    rw [mapDomain_mapRange_eq_zero_iff Φ g hg] at hz
    exact (fs_mapDomain_prodMap_eq_zero_iff Φ g hg u).mpr hz
end

section
variable {P : Type u} [PartialOrder P]
def normalizeOrdEdge (e : OrdEdge P) : StrictOrdEdge P →₀ ℤ := by
  classical
  exact if h : e.1.1 = e.1.2 then 0 else
    Finsupp.single ⟨e.1, lt_of_le_of_ne e.2 h⟩ 1

def normalizeOrdChain1 : (OrdEdge P →₀ ℤ) →ₗ[ℤ]
    (StrictOrdEdge P →₀ ℤ) :=
  Finsupp.linearCombination ℤ normalizeOrdEdge

def normalizeOrdTriangle (t : OrdTri P) : StrictOrdTri P →₀ ℤ := by
  classical
  exact if h : t.1.1 < t.1.2.1 ∧ t.1.2.1 < t.1.2.2 then
    Finsupp.single ⟨t.1, h⟩ 1 else 0

def normalizeOrdChain2 : (OrdTri P →₀ ℤ) →ₗ[ℤ]
    (StrictOrdTri P →₀ ℤ) :=
  Finsupp.linearCombination ℤ normalizeOrdTriangle

@[simp] theorem normalizeOrdChain1_single (e : OrdEdge P) (n : ℤ) :
    normalizeOrdChain1 (Finsupp.single e n) = n • normalizeOrdEdge e := by
  simp [normalizeOrdChain1]

@[simp] theorem normalizeOrdChain2_single (t : OrdTri P) (n : ℤ) :
    normalizeOrdChain2 (Finsupp.single t n) = n • normalizeOrdTriangle t := by
  simp [normalizeOrdChain2]

theorem normalizeOrdChain1_pathChain (p : List ((orderCx P).E × Bool)) :
    normalizeOrdChain1 (pathChain p) = pathChain (normalizeOrdPath p) := by
  induction p with
  | nil => simp [normalizeOrdPath]
  | cons e p ih =>
    rw [pathChain_cons, map_add, ih]
    erw [pathChain_append]
    congr 1
    rcases e with ⟨e, b⟩
    cases b <;> by_cases h : e.1.1 = e.1.2 <;>
      simp [normalizeOrdGerm, normalizeOrdEdge, h, pathChain, map_neg]

theorem bdry1_normalizeOrdEdge e :
    bdry1 (strictOrderCx P) (normalizeOrdEdge e) =
      Finsupp.single e.1.2 1 - Finsupp.single e.1.1 1 := by
  by_cases h : e.1.1 = e.1.2
  · simp [normalizeOrdEdge, h]
  · simp [normalizeOrdEdge, h, strictOrderCx, bdry1]

/-- Normalization commutes with the first cellular boundary. -/
theorem bdry1_normalizeOrdChain1 (c : OrdEdge P →₀ ℤ) :
    bdry1 (strictOrderCx P) (normalizeOrdChain1 c) = bdry1 (orderCx P) c := by
  induction c using Finsupp.induction_linear with
  | single e n =>
    rw [normalizeOrdChain1_single, map_smul, bdry1_normalizeOrdEdge, bdry1_single]
    rfl

  | _ => simp_all
/-- Degenerate triangles normalize to zero; genuine triangles retain their boundary. -/
theorem bdry2_normalizeOrdTriangle t :
    bdry2 (strictOrderCx P) (normalizeOrdTriangle t) =
      pathChain (normalizeOrdPath ((orderCx P).att t)) := by
  rcases t with ⟨⟨a, b, c⟩, hab, hbc⟩
  by_cases heab : a = b
  · subst b
    by_cases hac : a = c <;> simp [normalizeOrdTriangle, normalizeOrdPath, normalizeOrdGerm, orderCx,
      pathChain, bdry2, Finsupp.linearCombination_apply, strictOrderCx, hac]
  · by_cases hebc : b = c
    · subst c
      simp [normalizeOrdTriangle, normalizeOrdPath, normalizeOrdGerm, orderCx,
        pathChain, bdry2, Finsupp.linearCombination_apply, strictOrderCx, heab]
    · have hab' := lt_of_le_of_ne hab heab
      have hbc' := lt_of_le_of_ne hbc hebc
      simp [normalizeOrdTriangle, normalizeOrdPath, normalizeOrdGerm, orderCx,
        pathChain, bdry2, Finsupp.linearCombination_apply, strictOrderCx, bdry2, hab', hbc', hab'.ne, hbc'.ne, (hab'.trans hbc').ne]

/-- Normalization commutes with the second cellular boundary. -/
theorem bdry2_normalizeOrdChain2 (c : OrdTri P →₀ ℤ) :
    bdry2 (strictOrderCx P) (normalizeOrdChain2 c) =
      normalizeOrdChain1 (bdry2 (orderCx P) c) := by
  induction c using Finsupp.induction_linear with
  | single t n =>
    rw [normalizeOrdChain2_single, map_smul, bdry2_normalizeOrdTriangle,
      bdry2_single, map_smul, normalizeOrdChain1_pathChain]

  | _ => simp_all
/-- Normalization is a retraction of the inclusion on one-chains. -/
theorem normalizeOrdChain1_inclusion (c : StrictOrdEdge P →₀ ℤ) :
    normalizeOrdChain1 (Finsupp.mapDomain (strictOrderIncl P).onE c) = c := by
  induction c using Finsupp.induction_linear with
  | single e n =>
    simp [normalizeOrdEdge, strictOrderIncl, e.2.ne]

  | _ => simp_all [Finsupp.mapDomain_add, map_add]
/-- Normalization is a retraction of the inclusion on two-chains. -/
theorem normalizeOrdChain2_inclusion (c : StrictOrdTri P →₀ ℤ) :
    normalizeOrdChain2 (Finsupp.mapDomain (strictOrderIncl P).onF c) = c := by
  induction c using Finsupp.induction_linear with
  | single t n =>
    simp [normalizeOrdTriangle, strictOrderIncl, t.2.1, t.2.2]

  | _ => simp_all [Finsupp.mapDomain_add, map_add]
/-- Every weak cellular two-cycle has a normalized strict cellular two-cycle. -/
theorem normalizeOrdChain2_cycle c
    (hc : bdry2 (orderCx P) c = 0) :
    bdry2 (strictOrderCx P) (normalizeOrdChain2 c) = 0 := by
  rw [bdry2_normalizeOrdChain2, hc, map_zero]
end

section
theorem zeroCycle_filling_of_connected (X : Complex2.{u}) (a : X.V)
    (hX : IsConnected X) c (hc : augC X c = 0) :
    ∃ b, bdry1 X b = c := by
  choose p hp using hX a
  let s :=
    Finsupp.linearCombination ℤ (fun v => pathChain (p v))
  have hs (z : X.V →₀ ℤ) : bdry1 X (s z) = z - augC X z • Finsupp.single a 1 := by
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add z t hz ht =>
      rw [map_add, map_add, hz, ht, map_add, add_smul]
      abel
    | single v n =>
      rw [Finsupp.linearCombination_single, map_smul, bdry1_pathChain_of_isPath (hp v),
        augC_single, smul_sub]
      simp
  exact ⟨s c, by rw [hs, hc, zero_smul, sub_zero]⟩

/-- Normalizing a weak edge filling gives the required strict cellular filling. -/
theorem strict_order_zeroCycle_filling_of_connected {P : Type u} [PartialOrder P]
    (a : P) (hP : IsConnected (orderCx P)) c
    (hc : augC (strictOrderCx P) c = 0) :
    ∃ b, bdry1 (strictOrderCx P) b = c := by
  obtain ⟨b, hb⟩ := zeroCycle_filling_of_connected (orderCx P) a hP c hc
  exact ⟨normalizeOrdChain1 b, by rw [bdry1_normalizeOrdChain1, hb]⟩
end

section
variable {P : Type u} [PartialOrder P]
def OrdTet (P : Type u) [PartialOrder P] :=
  {t : P × P × P × P // t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2.1 ∧ t.2.2.1 ≤ t.2.2.2}

def ordTetBoundary (t : OrdTet P) : OrdTri P →₀ ℤ :=
  Finsupp.single ⟨(t.1.2.1, t.1.2.2.1, t.1.2.2.2), t.2.2⟩ 1 -
  Finsupp.single ⟨(t.1.1, t.1.2.2.1, t.1.2.2.2), t.2.1.trans t.2.2.1, t.2.2.2⟩ 1 +
  Finsupp.single ⟨(t.1.1, t.1.2.1, t.1.2.2.2), t.2.1, t.2.2.1.trans t.2.2.2⟩ 1 -
  Finsupp.single ⟨(t.1.1, t.1.2.1, t.1.2.2.1), t.2.1, t.2.2.1⟩ 1

def ordBoundary3 : (OrdTet P →₀ ℤ) →ₗ[ℤ] (OrdTri P →₀ ℤ) :=
  Finsupp.linearCombination ℤ ordTetBoundary

/-- The alternating three-simplex boundary is a genuine cellular two-cycle. -/
theorem bdry2_ordTetBoundary t :
    bdry2 (orderCx P) (ordTetBoundary t) = 0 := by
  simp [ordTetBoundary, map_sub, map_add, bdry2_single (X := orderCx P), one_smul]
  simp [orderCx, pathChain]
  all_goals abel

theorem bdry2_ordBoundary3 c :
    bdry2 (orderCx P) (ordBoundary3 c) = 0 := by
  induction c using Finsupp.induction_linear with
  | single t n =>
    simp [ordBoundary3, Finsupp.linearCombination_single, map_smul,
      bdry2_ordTetBoundary, smul_zero]

  | _ => simp_all
def ordNormalizationHomotopy1 : (OrdEdge P →₀ ℤ) →ₗ[ℤ]
    (OrdTri P →₀ ℤ) := by
  classical
  exact Finsupp.linearCombination ℤ (fun e =>
    if e.1.1 = e.1.2 then
      Finsupp.single ⟨(e.1.1, e.1.1, e.1.1), le_rfl, le_rfl⟩ 1 else 0)

def ordNormalizationTriangleHomotopy (t : OrdTri P) : OrdTet P →₀ ℤ := by
  classical
  exact if h : t.1.1 = t.1.2.1 then
    Finsupp.single ⟨(t.1.1, t.1.1, t.1.1, t.1.2.2), le_rfl, le_rfl,
      h ▸ t.2.2⟩ 1 else if h' : t.1.2.1 = t.1.2.2 then
    -Finsupp.single ⟨(t.1.1, t.1.2.1, t.1.2.1, t.1.2.1), t.2.1, le_rfl, le_rfl⟩ 1
    else 0

def ordNormalizationHomotopy2 : (OrdTri P →₀ ℤ) →ₗ[ℤ]
    (OrdTet P →₀ ℤ) :=
  Finsupp.linearCombination ℤ ordNormalizationTriangleHomotopy

/-- The discrepancy on a triangle is an explicit three-boundary plus the homotopy of
its edge boundary. This includes triangles with coinciding vertices. -/
theorem ordNormalization_triangle_identity t :
    Finsupp.single t (1 : ℤ) -
      (Finsupp.mapDomain (strictOrderIncl P).onF (normalizeOrdTriangle t) : OrdTri P →₀ ℤ) =
    ordNormalizationHomotopy1 (pathChain ((orderCx P).att t)) +
      ordBoundary3 (ordNormalizationTriangleHomotopy t) := by
  rcases t with ⟨⟨a, b, c⟩, hab, hbc⟩
  by_cases heab : a = b
  · subst b
    by_cases hac : a = c
    · subst c
      simp [normalizeOrdTriangle, ordNormalizationHomotopy1, pathChain, orderCx,
        ordNormalizationTriangleHomotopy, ordBoundary3, ordTetBoundary]
    · simp [normalizeOrdTriangle, ordNormalizationHomotopy1, pathChain, orderCx,
        ordNormalizationTriangleHomotopy, ordBoundary3, ordTetBoundary]
  · by_cases hebc : b = c
    · subst c
      simp [normalizeOrdTriangle, ordNormalizationHomotopy1, pathChain, orderCx,
        ordNormalizationTriangleHomotopy, ordBoundary3, ordTetBoundary, heab]
    · have hab' := lt_of_le_of_ne hab heab
      have hbc' := lt_of_le_of_ne hbc hebc
      simp [normalizeOrdTriangle, strictOrderIncl, ordNormalizationHomotopy1,
        pathChain, orderCx, ordNormalizationTriangleHomotopy, ordBoundary3,
        hab', hbc', heab, hebc, (hab'.trans hbc').ne]

/-- The inclusion on strict two-chains, as an integer-linear map. -/
def ordStrictInclusion2 : (StrictOrdTri P →₀ ℤ) →ₗ[ℤ]
    (OrdTri P →₀ ℤ) := Finsupp.lmapDomain ℤ ℤ (strictOrderIncl P).onF

/-- The explicit normalization homotopy on arbitrary finitely supported two-chains. -/
theorem ordNormalization_chain_identity (c : OrdTri P →₀ ℤ) :
    c - ordStrictInclusion2 (normalizeOrdChain2 c) =
    ordNormalizationHomotopy1 (bdry2 (orderCx P) c) +
      ordBoundary3 (ordNormalizationHomotopy2 c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd =>
    simp [map_add]
    rw [add_sub_add_comm, hc, hd]
    abel
  | single t n =>
    rw [bdry2_single]
    have h := congrArg (fun x => n • x)
      (ordNormalization_triangle_identity t)
    simpa [ordStrictInclusion2, ordNormalizationHomotopy2, smul_sub,
      smul_add, Finsupp.smul_single] using h

/-- A cellular two-cycle differs from its normalized image by an explicit three-boundary
in the full order nerve. No identification of the truncated second homotopy groups is used. -/
theorem ordNormalization_cycle_boundary (c : OrdTri P →₀ ℤ)
    (hc : bdry2 (orderCx P) c = 0) :
    c - ordStrictInclusion2 (normalizeOrdChain2 c) =
      ordBoundary3 (ordNormalizationHomotopy2 c) := by
  rw [ordNormalization_chain_identity, hc, map_zero, zero_add]
end

section
open CategoryTheory
variable (P : Type u) [PartialOrder P]
def ordEdgeNerveEquiv : OrdEdge P ≃ ComposableArrows P 1 where
  toFun e := ComposableArrows.mk₁ (homOfLE e.2)
  invFun s := ⟨(s.obj 0, s.obj 1), s.monotone (by decide : (0 : Fin 2) ≤ 1)⟩
  left_inv e := Subtype.ext rfl
  right_inv s := by
    apply CategoryTheory.Functor.ext (fun i => by fin_cases i <;> rfl)

/-- The project's actual weak triangles are precisely Mathlib poset-nerve two-simplices. -/
def ordTriNerveEquiv : OrdTri P ≃ ComposableArrows P 2 where
  toFun t := ComposableArrows.mk₂ (homOfLE t.2.1) (homOfLE t.2.2)
  invFun s := ⟨(s.obj 0, s.obj 1, s.obj 2),
    s.monotone (by decide : (0 : Fin 3) ≤ 1),
    s.monotone (by decide : (1 : Fin 3) ≤ 2)⟩
  left_inv t := Subtype.ext rfl
  right_inv s := ComposableArrows.ext₂ rfl rfl rfl
    (Subsingleton.elim _ _) (Subsingleton.elim _ _)

/-- The project's actual weak tetrahedra are precisely Mathlib poset-nerve three-simplices. -/
def ordTetNerveEquiv : OrdTet P ≃ ComposableArrows P 3 where
  toFun t := ComposableArrows.mk₃ (homOfLE t.2.1) (homOfLE t.2.2.1) (homOfLE t.2.2.2)
  invFun s := ⟨(s.obj 0, s.obj 1, s.obj 2, s.obj 3),
    s.monotone (by decide : (0 : Fin 4) ≤ 1),
    s.monotone (by decide : (1 : Fin 4) ≤ 2),
    s.monotone (by decide : (2 : Fin 4) ≤ 3)⟩
  left_inv t := Subtype.ext rfl
  right_inv s := by
    apply CategoryTheory.Functor.ext (fun i => by fin_cases i <;> rfl)

/-- The actual alternating tetrahedron boundary is Mathlib's four nerve faces. -/
theorem ordTetBoundary_nerve_faces t :
    Finsupp.mapDomain (ordTriNerveEquiv P) (ordTetBoundary t) =
      Finsupp.single ((nerve P).δ (0 : Fin 4) (ordTetNerveEquiv P t)) 1 -
      Finsupp.single ((nerve P).δ (1 : Fin 4) (ordTetNerveEquiv P t)) 1 +
      Finsupp.single ((nerve P).δ (2 : Fin 4) (ordTetNerveEquiv P t)) 1 -
      Finsupp.single ((nerve P).δ (3 : Fin 4) (ordTetNerveEquiv P t)) 1 := by
  change (Finsupp.lmapDomain ℤ ℤ (ordTriNerveEquiv P)) (ordTetBoundary t) = _
  simp only [ordTetBoundary, map_sub, map_add, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single]
  have h0 : ordTriNerveEquiv P
      ⟨(t.1.2.1, t.1.2.2.1, t.1.2.2.2), t.2.2⟩ =
      (nerve P).δ (0 : Fin 4) (ordTetNerveEquiv P t) := by
    apply CategoryTheory.Functor.ext (fun i => by fin_cases i <;> rfl)
  have h1 : ordTriNerveEquiv P
      ⟨(t.1.1, t.1.2.2.1, t.1.2.2.2), t.2.1.trans t.2.2.1, t.2.2.2⟩ =
      (nerve P).δ (1 : Fin 4) (ordTetNerveEquiv P t) := by
    apply CategoryTheory.Functor.ext (fun i => by fin_cases i <;> rfl)
  have h2 : ordTriNerveEquiv P
      ⟨(t.1.1, t.1.2.1, t.1.2.2.2), t.2.1, t.2.2.1.trans t.2.2.2⟩ =
      (nerve P).δ (2 : Fin 4) (ordTetNerveEquiv P t) := by
    apply CategoryTheory.Functor.ext (fun i => by fin_cases i <;> rfl)
  have h3 : ordTriNerveEquiv P
      ⟨(t.1.1, t.1.2.1, t.1.2.2.1), t.2.1, t.2.2.1⟩ =
      (nerve P).δ (3 : Fin 4) (ordTetNerveEquiv P t) := by
    apply CategoryTheory.Functor.ext (fun i => by fin_cases i <;> rfl)
  simp_all

/-- The actual two-cell boundary agrees with Mathlib's alternating nerve faces. -/
theorem ordTriangleBoundary_nerve_faces t :
    Finsupp.mapDomain (ordEdgeNerveEquiv P)
      (bdry2 (orderCx P) (Finsupp.single t 1)) =
      Finsupp.single ((nerve P).δ (0 : Fin 3) (ordTriNerveEquiv P t)) 1 -
      Finsupp.single ((nerve P).δ (1 : Fin 3) (ordTriNerveEquiv P t)) 1 +
      Finsupp.single ((nerve P).δ (2 : Fin 3) (ordTriNerveEquiv P t)) 1 := by
  have h0 : ordEdgeNerveEquiv P ⟨(t.1.2.1, t.1.2.2), t.2.2⟩ =
      (nerve P).δ (0 : Fin 3) (ordTriNerveEquiv P t) := by
    apply CategoryTheory.Functor.ext (fun i => by fin_cases i <;> rfl)
  have h1 : ordEdgeNerveEquiv P ⟨(t.1.1, t.1.2.2), t.2.1.trans t.2.2⟩ =
      (nerve P).δ (1 : Fin 3) (ordTriNerveEquiv P t) := by
    apply CategoryTheory.Functor.ext (fun i => by fin_cases i <;> rfl)
  have h2 : ordEdgeNerveEquiv P ⟨(t.1.1, t.1.2.1), t.2.1⟩ =
      (nerve P).δ (2 : Fin 3) (ordTriNerveEquiv P t) := by
    apply CategoryTheory.Functor.ext (fun i => by fin_cases i <;> rfl)
  have hb : bdry2 (orderCx P) (Finsupp.single t 1) =
      Finsupp.single (⟨(t.1.1, t.1.2.1), t.2.1⟩ : OrdEdge P) 1 +
      Finsupp.single (⟨(t.1.2.1, t.1.2.2), t.2.2⟩ : OrdEdge P) 1 -
      Finsupp.single (⟨(t.1.1, t.1.2.2), t.2.1.trans t.2.2⟩ : OrdEdge P) 1 := by
    simp [bdry2, orderCx, pathChain]
    abel
  change (Finsupp.lmapDomain ℤ ℤ (ordEdgeNerveEquiv P))
    (bdry2 (orderCx P) (Finsupp.single t 1)) = _
  rw [hb, map_sub, map_add]
  simp [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, h0, h1, h2]
  abel
end

section
open CategoryTheory
variable (P : Type) [PartialOrder P]
def mathlibOrderNerveModule : SimplicialObject (ModuleCat ℤ) :=
  nerve P ⋙ ModuleCat.free ℤ

/-- The actual Mathlib alternating-face differential on a triangle agrees with
its actual cellular second boundary in order coordinates. -/
theorem mathlibOrderNerve_d2_single t :
    (AlgebraicTopology.AlternatingFaceMapComplex.objD (mathlibOrderNerveModule P) 1).hom
      (Finsupp.single (ordTriNerveEquiv P t) 1) =
        Finsupp.mapDomain (ordEdgeNerveEquiv P)
          (bdry2 (orderCx P) (Finsupp.single t 1)) := by
  rw [ordTriangleBoundary_nerve_faces]
  simp [AlgebraicTopology.AlternatingFaceMapComplex.objD, mathlibOrderNerveModule,
    SimplicialObject.δ, Fin.sum_univ_succ, ModuleCat.free]
  abel


/-- Actual finite two-chains satisfy the Mathlib/cellular boundary comparison. -/
theorem mathlibOrderNerve_d2 c :
    (AlgebraicTopology.AlternatingFaceMapComplex.objD (mathlibOrderNerveModule P) 1).hom
      (Finsupp.mapDomain (ordTriNerveEquiv P) c) =
        Finsupp.mapDomain (ordEdgeNerveEquiv P) (bdry2 (orderCx P) c) := by
  change ((AlgebraicTopology.AlternatingFaceMapComplex.objD
    (mathlibOrderNerveModule P) 1).hom.comp
      (Finsupp.lmapDomain ℤ ℤ (ordTriNerveEquiv P))) c =
    ((Finsupp.lmapDomain ℤ ℤ (ordEdgeNerveEquiv P)).comp (bdry2 (orderCx P))) c
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => rw [map_add, map_add, hc, hd]
  | single t n =>
    have hn : Finsupp.single t n = n • Finsupp.single t (1 : ℤ) := by simp
    rw [hn, map_smul, map_smul]
    congr 1
    change (AlgebraicTopology.AlternatingFaceMapComplex.objD
      (mathlibOrderNerveModule P) 1).hom
      (Finsupp.mapDomain (ordTriNerveEquiv P) (Finsupp.single t 1)) = _
    rw [Finsupp.mapDomain_single]
    exact mathlibOrderNerve_d2_single P t

/-- Actual finite three-chains satisfy the Mathlib/order-nerve boundary comparison. -/
theorem mathlibOrderNerve_d3 c :
    (AlgebraicTopology.AlternatingFaceMapComplex.objD (mathlibOrderNerveModule P) 2).hom
      (Finsupp.mapDomain (ordTetNerveEquiv P) c) =
        Finsupp.mapDomain (ordTriNerveEquiv P) (ordBoundary3 c) := by
  change ((AlgebraicTopology.AlternatingFaceMapComplex.objD
    (mathlibOrderNerveModule P) 2).hom.comp
      (Finsupp.lmapDomain ℤ ℤ (ordTetNerveEquiv P))) c =
    ((Finsupp.lmapDomain ℤ ℤ (ordTriNerveEquiv P)).comp ordBoundary3) c
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => rw [map_add, map_add, hc, hd]
  | single t n =>
    have hn : Finsupp.single t n = n • Finsupp.single t (1 : ℤ) := by simp
    rw [hn, map_smul, map_smul]
    congr 1
    change _ = Finsupp.mapDomain (ordTriNerveEquiv P)
      (ordBoundary3 (Finsupp.single t 1))
    rw [ordBoundary3, Finsupp.linearCombination_single, one_smul]
    change (AlgebraicTopology.AlternatingFaceMapComplex.objD
      (mathlibOrderNerveModule P) 2).hom
      (Finsupp.mapDomain (ordTetNerveEquiv P) (Finsupp.single t 1)) = _
    rw [Finsupp.mapDomain_single]
    exact (fun P t => by
        rw [ordTetBoundary_nerve_faces]
        simp [AlgebraicTopology.AlternatingFaceMapComplex.objD, mathlibOrderNerveModule,
          SimplicialObject.δ, Fin.sum_univ_succ, ModuleCat.free]
        abel) P t
end

section
variable {P : Type u} [PartialOrder P] (p : P)
def cornerTriangleEdge (t : OrdTri P) :
    (orderCx (Set.Ioi p)).E →₀ ℤ := by
  classical
  exact if h : t.1.1 = p ∧ p < t.1.2.1 then
    Finsupp.single ⟨(⟨t.1.2.1, h.2⟩, ⟨t.1.2.2, h.2.trans_le t.2.2⟩), t.2.2⟩ 1 else 0

def cornerChain2 : (OrdTri P →₀ ℤ) →ₗ[ℤ]
    ((orderCx (Set.Ioi p)).E →₀ ℤ) :=
  Finsupp.linearCombination ℤ (cornerTriangleEdge p)

def cornerTetrahedronTriangle (t : OrdTet P) :
    (orderCx (Set.Ioi p)).F →₀ ℤ := by
  classical
  exact if h : t.1.1 = p ∧ p < t.1.2.1 then
    Finsupp.single ⟨(⟨t.1.2.1, h.2⟩,
      ⟨t.1.2.2.1, h.2.trans_le t.2.2.1⟩,
      ⟨t.1.2.2.2, (h.2.trans_le t.2.2.1).trans_le t.2.2.2⟩), t.2.2⟩ 1 else 0

def cornerChain3 : (OrdTet P →₀ ℤ) →ₗ[ℤ]
    ((orderCx (Set.Ioi p)).F →₀ ℤ) :=
  Finsupp.linearCombination ℤ (cornerTetrahedronTriangle p)

/-- Extracting a minimal corner from a three-boundary gives the negative boundary
of its actual upper-interval triangle chain. -/
theorem cornerTriangleEdge_ordTetBoundary
    (hp : ∀ v, v ≤ p → v = p) t :
    cornerChain2 p (ordTetBoundary t) =
      -bdry2 (orderCx (Set.Ioi p)) (cornerTetrahedronTriangle p t) := by
  obtain ⟨⟨a, b, c, d⟩, hab, hbc, hcd⟩ := t
  by_cases ha : a = p
  · subst a
    by_cases hb : b = p
    · subst b
      simp [ordTetBoundary, cornerChain2, cornerTriangleEdge,
        cornerTetrahedronTriangle]
    · have hpb := lt_of_le_of_ne hab (Ne.symm hb)
      have hpc := hpb.trans_le hbc
      simp [ordTetBoundary, cornerChain2, map_add, map_sub, Finsupp.linearCombination_single]
      simp [cornerTriangleEdge,
        cornerTetrahedronTriangle, hpb, hpc, hb,
        Finsupp.linearCombination_single,
        bdry2, orderCx, pathChain]
      abel
  · have hb : b ≠ p := by
      intro h
      exact ha (hp a (h ▸ hab))
    simp [ordTetBoundary, cornerChain2, cornerTriangleEdge,
      cornerTetrahedronTriangle, ha, hb]

theorem cornerChain2_ordBoundary3 (hp : ∀ v, v ≤ p → v = p)
    c :
    cornerChain2 p (ordBoundary3 c) = -bdry2 (orderCx (Set.Ioi p)) (cornerChain3 p c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => grind [neg_add]
  | single t n =>
      rw [ordBoundary3, Finsupp.linearCombination_single, map_smul,
        cornerTriangleEdge_ordTetBoundary p hp, cornerChain3,
        Finsupp.linearCombination_single, map_smul, smul_neg]
end

section
variable {P : Type u} [PartialOrder P]
def ordNerveChain1 : (OrdEdge P →₀ ℤ) →ₗ[ℤ] Nerve.Ch P :=
  Finsupp.linearCombination ℤ (fun e => FreeAbelianGroup.of [e.1.1, e.1.2])

def ordNerveChain2 : (OrdTri P →₀ ℤ) →ₗ[ℤ] Nerve.Ch P :=
  Finsupp.linearCombination ℤ (fun t => FreeAbelianGroup.of [t.1.1, t.1.2.1, t.1.2.2])

def ordNerveChain3 : (OrdTet P →₀ ℤ) →ₗ[ℤ] Nerve.Ch P :=
  Finsupp.linearCombination ℤ (fun t =>
    FreeAbelianGroup.of [t.1.1, t.1.2.1, t.1.2.2.1, t.1.2.2.2])

/-- A triangle's attaching edge chain is its alternating simplicial boundary. -/
theorem ordNerveChain1_bdry2 c :
    ordNerveChain1 (bdry2 (orderCx P) c) = Nerve.bdry (ordNerveChain2 c) := by
  induction c using Finsupp.induction_linear with
  | single t n =>
    rw [bdry2_single]
    simp [ordNerveChain1, ordNerveChain2, pathChain, orderCx, Nerve.bdryOn,
      Nerve.consMap_of, smul_add, smul_sub]
    abel

  | _ => simp_all
/-- The cellular three-boundary is exactly the full nerve three-boundary. -/
theorem ordNerveChain2_ordBoundary3 (c : OrdTet P →₀ ℤ) :
    ordNerveChain2 (ordBoundary3 c) = Nerve.bdry (ordNerveChain3 c) := by
  induction c using Finsupp.induction_linear with
  | single t n =>
    simp [ordNerveChain2, ordNerveChain3, ordBoundary3, ordTetBoundary,
      Nerve.bdryOn, Nerve.consMap_of, smul_add, smul_sub]
    abel

  | _ => simp_all
/-- The normalized image of every weak two-cycle represents the same full-nerve class. -/
theorem ordNerve_normalization_cycle (c : OrdTri P →₀ ℤ)
    (hc : bdry2 (orderCx P) c = 0) :
    ordNerveChain2 c - ordNerveChain2 (ordStrictInclusion2 (normalizeOrdChain2 c)) =
      Nerve.bdry (ordNerveChain3 (ordNormalizationHomotopy2 c)) := by grind [ordNormalization_cycle_boundary, ordNerveChain2_ordBoundary3]
end

section
open FreeAbelianGroup
variable {P : Type u} [PartialOrder P]
def decodeOrdEdgeList : List P → OrdEdge P →₀ ℤ
  | [a, b] => by
    classical
    exact if h : a ≤ b then Finsupp.single ⟨(a, b), h⟩ 1 else 0
  | _ => 0

def decodeOrdNerve1 : Nerve.Ch P →+ (OrdEdge P →₀ ℤ) := lift decodeOrdEdgeList

@[simp] theorem decodeOrdNerve1_of (l : List P) :
    decodeOrdNerve1 (of l) = decodeOrdEdgeList l := lift_apply_of _ _

theorem decodeOrdNerve1_encode (c : OrdEdge P →₀ ℤ) :
    decodeOrdNerve1 (ordNerveChain1 c) = c := by
  induction c using Finsupp.induction_linear with
  | single e n => simp [ordNerveChain1, decodeOrdEdgeList, e.2]

  | _ => simp_all
theorem ordNerveChain1_injective : Function.Injective (ordNerveChain1 (P := P)) := by
  intro c d h
  simpa [decodeOrdNerve1_encode] using congrArg decodeOrdNerve1 h

def decodeOrdTriList : List P → OrdTri P →₀ ℤ
  | [a, b, c] => by
    classical
    exact if h : a ≤ b ∧ b ≤ c then Finsupp.single ⟨(a, b, c), h⟩ 1 else 0
  | _ => 0

def decodeOrdTetList : List P → OrdTet P →₀ ℤ
  | [a, b, c, d] => by
    classical
    exact if h : a ≤ b ∧ b ≤ c ∧ c ≤ d then Finsupp.single ⟨(a, b, c, d), h⟩ 1 else 0
  | _ => 0

def decodeOrdNerve2 : Nerve.Ch P →+ (OrdTri P →₀ ℤ) := lift decodeOrdTriList
def decodeOrdNerve3 : Nerve.Ch P →+ (OrdTet P →₀ ℤ) := lift decodeOrdTetList

@[simp] theorem decodeOrdNerve2_of (l : List P) :
    decodeOrdNerve2 (of l) = decodeOrdTriList l := lift_apply_of _ _
@[simp] theorem decodeOrdNerve3_of (l : List P) :
    decodeOrdNerve3 (of l) = decodeOrdTetList l := lift_apply_of _ _

/-- Cellular coordinates are recovered exactly, including every integer coefficient. -/
theorem decodeOrdNerve2_encode (c : OrdTri P →₀ ℤ) :
    decodeOrdNerve2 (ordNerveChain2 c) = c := by
  induction c using Finsupp.induction_linear with
  | single t n =>
    simp [ordNerveChain2, decodeOrdTriList, t.2.1, t.2.2]

  | _ => simp_all
/-- On an increasing basis list, decoding followed by encoding retains its degree-two part. -/
theorem ordNerveChain2_decode_of {l : List P} (hl : List.IsChain (· ≤ ·) l) :
    ordNerveChain2 (decodeOrdTriList l) = Nerve.lengthProjection 3 (of l) := by
  cases l with
  | nil => simp [decodeOrdTriList]
  | cons a l =>
    cases l with
    | nil => simp [decodeOrdTriList]
    | cons b l =>
      cases l with
      | nil => simp [decodeOrdTriList]
      | cons c l =>
        cases l with
        | nil =>
          have h : a ≤ b ∧ b ≤ c := by simpa [List.isChain_cons] using hl
          simp [decodeOrdTriList, h, ordNerveChain2]
        | cons d l => simp [decodeOrdTriList]

/-- Every increasing homogeneous degree-two nerve chain is an actual cellular two-chain. -/
theorem ordNerveChain2_decode {c} (hc : c ∈ Nerve.Inc P) :
    ordNerveChain2 (decodeOrdNerve2 c) = Nerve.lengthProjection 3 c := by
  induction hc using AddSubgroup.closure_induction with
  | mem x hx => grind [decodeOrdNerve2_of, ordNerveChain2_decode_of]
  | zero => simp
  | add x y _ _ hx hy => simp_all
  | neg x _ hx => simp_all

theorem ordNerveChain3_decode_of {l : List P} (hl : List.IsChain (· ≤ ·) l) :
    ordNerveChain3 (decodeOrdTetList l) = Nerve.lengthProjection 4 (of l) := by
  cases l with
  | nil => simp [decodeOrdTetList]
  | cons a l =>
    cases l with
    | nil => simp [decodeOrdTetList]
    | cons b l =>
      cases l with
      | nil => simp [decodeOrdTetList]
      | cons c l =>
        cases l with
        | nil => simp [decodeOrdTetList]
        | cons d l =>
          cases l with
          | nil =>
            have h : a ≤ b ∧ b ≤ c ∧ c ≤ d := by simpa [List.isChain_cons] using hl
            simp [decodeOrdTetList, h, ordNerveChain3]
          | cons e l => simp [decodeOrdTetList]

theorem ordNerveChain3_decode {c} (hc : c ∈ Nerve.Inc P) :
    ordNerveChain3 (decodeOrdNerve3 c) = Nerve.lengthProjection 4 c := by
  induction hc using AddSubgroup.closure_induction with
  | mem x hx => grind [decodeOrdNerve3_of, ordNerveChain3_decode_of]
  | zero => simp
  | add x y _ _ hx hy => simp_all
  | neg x _ hx => simp_all

theorem ordNerveChain2_injective : Function.Injective (ordNerveChain2 (P := P)) := by
  intro c d h
  simpa [decodeOrdNerve2_encode] using congrArg decodeOrdNerve2 h

/-- Zero nerve boundary is equivalent to the actual zero cellular boundary. -/
theorem ordNerveChain2_cycle_iff (c : OrdTri P →₀ ℤ) :
    Nerve.bdry (ordNerveChain2 c) = 0 ↔ bdry2 (orderCx P) c = 0 := by
  rw [← ordNerveChain1_bdry2]
  exact ⟨fun h => ordNerveChain1_injective (h.trans (map_zero _).symm),
    fun h => by rw [h, map_zero]⟩

theorem ordNerveChain2_lengthProjection (c : OrdTri P →₀ ℤ) :
    Nerve.lengthProjection 3 (ordNerveChain2 c) = ordNerveChain2 c := by
  induction c using Finsupp.induction_linear with
  | single t n => simp [ordNerveChain2]

  | _ => simp_all
theorem ordNerveChain2_mem_inc c :
    ordNerveChain2 c ∈ Nerve.Inc P := by
  induction c using Finsupp.induction_linear with
  | single t n =>
    simp [ordNerveChain2, Finsupp.linearCombination_single]
    apply AddSubgroup.zsmul_mem
    apply Nerve.of_mem_inc
    simpa [List.isChain_cons] using t.2

  | _ => aesop
/-- Triangles lying in a subposet, with all three vertices required to lie in it. -/
def ordTriOn (A : P → Prop) : Set (OrdTri P) :=
  {t | A t.1.1 ∧ A t.1.2.1 ∧ A t.1.2.2}


theorem decodeOrdNerve2_supported {A : P → Prop} {c}
    (hc : c ∈ Nerve.IncOn A) :
    decodeOrdNerve2 c ∈ Finsupp.supported ℤ ℤ (ordTriOn A) := by
  induction hc using AddSubgroup.closure_induction with
  | mem x hx =>
    rcases hx with ⟨l, hl, rfl⟩
    rw [decodeOrdNerve2_of]
    exact (fun hl hA => by
        cases l with
        | nil => simp [decodeOrdTriList]
        | cons a l =>
          cases l with
          | nil => simp [decodeOrdTriList]
          | cons b l =>
            cases l with
            | nil => simp [decodeOrdTriList]
            | cons c l =>
              cases l with
              | nil =>
                have h : a ≤ b ∧ b ≤ c := by simpa [List.isChain_cons] using hl
                simp [decodeOrdTriList, dif_pos h]
                exact Finsupp.single_mem_supported ℤ 1
                  ⟨hA a (by simp), hA b (by simp), hA c (by simp)⟩
              | cons d l => simp [decodeOrdTriList]) hl.1 hl.2
  | zero => simp
  | add x y _ _ hx hy => aesop
  | neg x _ hx => simp_all
end

section
open CategoryTheory
theorem orderNerve_nonDegenerate_dimension_le {P : Type u} [PartialOrder P]
    (rank : P → ℕ) (hrank : StrictMono rank) d (hbound : ∀ p, rank p ≤ d)
    {n} s (hs : s ∈ (nerve P).nonDegenerate n) : n ≤ d := by
  have hstrict := hrank.comp ((PartialOrder.mem_nerve_nonDegenerate_iff_strictMono s).mp hs)
  let g : Fin (n + 1) → Fin (d + 1) := fun i => ⟨rank (s.obj i), Nat.lt_succ_of_le (hbound _)⟩
  have hg : Function.Injective g := by
    intro i j hij
    apply hstrict.injective
    exact congrArg Fin.val hij
  have hcard := Fintype.card_le_of_injective g hg
  simp_all

/-- The actual Mathlib nerve of a bounded ranked poset has the asserted dimension. -/
theorem orderNerve_hasDimensionLE {P : Type u} [PartialOrder P]
    (rank : P → ℕ) (hrank : StrictMono rank) d (hbound : ∀ p, rank p ≤ d) :
    (nerve P).HasDimensionLE d := by
  constructor
  intro n hn
  apply Set.eq_univ_of_forall
  intro s
  rw [SSet.mem_degenerate_iff_notMem_nonDegenerate]
  intro hs
  have h := orderNerve_nonDegenerate_dimension_le rank hrank d hbound s hs
  omega
end

section
variable (P : Type u) [PartialOrder P]
def ordBoundary3Cycles : (OrdTet P →₀ ℤ) →ₗ[ℤ]
    LinearMap.ker (bdry2 (orderCx P)) :=
  (ordBoundary3 (P := P)).codRestrict (LinearMap.ker (bdry2 (orderCx P)))
    (fun y => bdry2_ordBoundary3 y)

/-- Second integral homology of the genuine order nerve, defined by its actual boundaries. -/
abbrev OrderNerveH2 :=
  (LinearMap.ker (bdry2 (orderCx P))) ⧸ LinearMap.range (ordBoundary3Cycles P)

/-- The actual homology class of an actual finite order-nerve two-cycle. -/
def orderNerveH2Class (c : OrdTri P →₀ ℤ)
    (hc : bdry2 (orderCx P) c = 0) : OrderNerveH2 P :=
  Submodule.Quotient.mk ⟨c, hc⟩

/-- An actual order-nerve cycle class vanishes exactly when the cycle has an actual finite three-filling. -/
theorem orderNerveH2Class_eq_zero_iff c
    hc :
    orderNerveH2Class P c hc = 0 ↔ ∃ y, ordBoundary3 y = c := by
  rw [orderNerveH2Class, Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y, congrArg Subtype.val hy⟩
  · aesop
end

section
variable (P : Type) [PartialOrder P]
theorem mathlibOrderNerve_cycle_iff c :
    (AlgebraicTopology.AlternatingFaceMapComplex.objD (mathlibOrderNerveModule P) 1).hom
      (Finsupp.mapDomain (ordTriNerveEquiv P) c) = 0 ↔ FiniteChains.Comb.bdry2 (orderCx P) c = 0 := by
  rw [mathlibOrderNerve_d2]
  constructor
  · intro h
    apply Finsupp.mapDomain_injective (ordEdgeNerveEquiv P).injective
    simpa using h
  · simp_all

/-- The actual Mathlib alternating-face two-cycle kernel has genuine order-cell coordinates. -/
def mathlibOrderNerveCycleEquiv :
    LinearMap.ker (FiniteChains.Comb.bdry2 (orderCx P)) ≃ₗ[ℤ]
      LinearMap.ker ((AlgebraicTopology.AlternatingFaceMapComplex.objD
        (mathlibOrderNerveModule P) 1).hom) where
  toFun c := ⟨Finsupp.domLCongr (R := ℤ) (M := ℤ) (ordTriNerveEquiv P) c.val,
    by simpa only [LinearMap.mem_ker, Finsupp.domLCongr_apply, Finsupp.domCongr_apply,
      Finsupp.equivMapDomain_eq_mapDomain] using
        (mathlibOrderNerve_cycle_iff P c.val).mpr c.property⟩
  invFun c := ⟨(Finsupp.domLCongr (R := ℤ) (M := ℤ) (ordTriNerveEquiv P)).symm c.val, by
    apply (mathlibOrderNerve_cycle_iff P _).mp
    have he := (Finsupp.domLCongr (R := ℤ) (M := ℤ)
      (ordTriNerveEquiv P)).apply_symm_apply c.val
    simp only [Finsupp.domLCongr_apply, Finsupp.domCongr_apply,
      Finsupp.equivMapDomain_eq_mapDomain] at he
    rw [he]
    exact c.property⟩
  left_inv c := Subtype.ext (LinearEquiv.symm_apply_apply _ c.val)
  right_inv c := Subtype.ext (LinearEquiv.apply_symm_apply _ c.val)
  map_add' c d := Subtype.ext (map_add _ _ _)
  map_smul' n c := Subtype.ext (map_smul _ _ _)

/-- The actual Mathlib three-differential lands in its actual two-cycle kernel. -/
theorem mathlibOrderNerve_d2_d3 c :
    (AlgebraicTopology.AlternatingFaceMapComplex.objD (mathlibOrderNerveModule P) 1).hom
      ((AlgebraicTopology.AlternatingFaceMapComplex.objD
        (mathlibOrderNerveModule P) 2).hom c) = 0 := by
  obtain ⟨d, rfl⟩ := Finsupp.mapDomain_surjective (ordTetNerveEquiv P).surjective c
  rw [mathlibOrderNerve_d3, mathlibOrderNerve_d2, bdry2_ordBoundary3,
    Finsupp.mapDomain_zero]

/-- The actual Mathlib third differential with its genuine cycle-kernel codomain. -/
def mathlibOrderNerveBoundary3Cycles :
    (CategoryTheory.ComposableArrows P 3 →₀ ℤ) →ₗ[ℤ]
      LinearMap.ker ((AlgebraicTopology.AlternatingFaceMapComplex.objD
        (mathlibOrderNerveModule P) 1).hom) :=
  ((AlgebraicTopology.AlternatingFaceMapComplex.objD
    (mathlibOrderNerveModule P) 2).hom).codRestrict _ (mathlibOrderNerve_d2_d3 P)


/-- Actual order-cell second homology agrees with the quotient formed from
Mathlib's genuine alternating-face differentials. -/
def mathlibOrderNerveH2Equiv : OrderNerveH2 P ≃ₗ[ℤ]
    (LinearMap.ker ((AlgebraicTopology.AlternatingFaceMapComplex.objD
      (mathlibOrderNerveModule P) 1).hom)) ⧸
        LinearMap.range (mathlibOrderNerveBoundary3Cycles P) :=
  Submodule.Quotient.equiv _ _ (mathlibOrderNerveCycleEquiv P)
    ((by
       ext c
       constructor
       · rintro ⟨d, ⟨y, rfl⟩, rfl⟩
         refine ⟨Finsupp.mapDomain (ordTetNerveEquiv P) y, ?_⟩
         apply Subtype.ext
         change _ = (Finsupp.domLCongr (R := ℤ) (M := ℤ)
           (ordTriNerveEquiv P)) (ordBoundary3 y)
         rw [Finsupp.domLCongr_apply, Finsupp.domCongr_apply,
           Finsupp.equivMapDomain_eq_mapDomain]
         exact mathlibOrderNerve_d3 P y
       · rintro ⟨y, rfl⟩
         obtain ⟨d, rfl⟩ := Finsupp.mapDomain_surjective (ordTetNerveEquiv P).surjective y
         refine ⟨ordBoundary3Cycles P d, ⟨d, rfl⟩, ?_⟩
         apply Subtype.ext
         change (Finsupp.domLCongr (R := ℤ) (M := ℤ)
           (ordTriNerveEquiv P)) (ordBoundary3 d) = _
         rw [Finsupp.domLCongr_apply, Finsupp.domCongr_apply,
           Finsupp.equivMapDomain_eq_mapDomain]
         exact (mathlibOrderNerve_d3 P d).symm))
end

section
open CategoryTheory
variable (P : Type) [PartialOrder P]
def mathlibOrderNerveShortComplex : ShortComplex (ModuleCat ℤ) :=
  ShortComplex.mk
    (AlgebraicTopology.AlternatingFaceMapComplex.objD (mathlibOrderNerveModule P) 2)
    (AlgebraicTopology.AlternatingFaceMapComplex.objD (mathlibOrderNerveModule P) 1)
    (by
      apply ModuleCat.hom_ext
      ext c
      exact mathlibOrderNerve_d2_d3 P c)

/-- The genuine order-cell quotient is linearly equivalent to Mathlib's
categorical homology of its actual alternating-face differential segment. -/
def mathlibOrderNerveCategoricalH2Equiv :
    OrderNerveH2 P ≃ₗ[ℤ] (mathlibOrderNerveShortComplex P).homology :=
  (mathlibOrderNerveH2Equiv P).trans
    ((mathlibOrderNerveShortComplex P).moduleCatHomologyIso.symm.toLinearEquiv)

/-- The explicit differential segment is the actual degree-two short complex. -/
def mathlibOrderNerveShortComplexIso :
    mathlibOrderNerveShortComplex P ≅
      (AlgebraicTopology.AlternatingFaceMapComplex.obj (mathlibOrderNerveModule P)).sc 2 :=
  (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by
      change 𝟙 _ ≫ (AlgebraicTopology.AlternatingFaceMapComplex.obj
        (mathlibOrderNerveModule P)).d 3 2 =
          AlgebraicTopology.AlternatingFaceMapComplex.objD (mathlibOrderNerveModule P) 2 ≫ 𝟙 _
      rw [Category.id_comp, Category.comp_id]
      exact AlgebraicTopology.AlternatingFaceMapComplex.obj_d_eq _ 2)
    (by
      change 𝟙 _ ≫ (AlgebraicTopology.AlternatingFaceMapComplex.obj
        (mathlibOrderNerveModule P)).d 2 1 =
          AlgebraicTopology.AlternatingFaceMapComplex.objD (mathlibOrderNerveModule P) 1 ≫ 𝟙 _
      rw [Category.id_comp, Category.comp_id]
      exact AlgebraicTopology.AlternatingFaceMapComplex.obj_d_eq _ 1) :
      mathlibOrderNerveShortComplex P ≅
        (AlgebraicTopology.AlternatingFaceMapComplex.obj
          (mathlibOrderNerveModule P)).sc' 3 2 1) ≪≫
    ((AlgebraicTopology.AlternatingFaceMapComplex.obj
      (mathlibOrderNerveModule P)).isoSc' 3 2 1
        ((ComplexShape.down ℕ).prev_eq' (by decide : (ComplexShape.down ℕ).Rel 3 2))
        ((ComplexShape.down ℕ).next_eq' (by decide : (ComplexShape.down ℕ).Rel 2 1))).symm

/-- The order-cell quotient is the actual degree-two categorical homology of
Mathlib's alternating-face chain complex. -/
def mathlibOrderNerveComplexH2Equiv :
    OrderNerveH2 P ≃ₗ[ℤ]
      (AlgebraicTopology.AlternatingFaceMapComplex.obj (mathlibOrderNerveModule P)).homology 2 :=
  (mathlibOrderNerveCategoricalH2Equiv P).trans
    (((ShortComplex.homologyFunctor (ModuleCat ℤ)).mapIso
      (mathlibOrderNerveShortComplexIso P)).toLinearEquiv)
end

section
variable {P Q : Type u} [PartialOrder P] [PartialOrder Q]
def ordTetMap (f : P → Q) (hf : Monotone f) (t : OrdTet P) : OrdTet Q :=
  ⟨(f t.1.1, f t.1.2.1, f t.1.2.2.1, f t.1.2.2.2),
    hf t.2.1, hf t.2.2.1, hf t.2.2.2⟩

namespace IsPosetCover
variable {f : P → Q} (hf : IsPosetCover f)

/-- Every full-nerve three-cell lifts uniquely from a specified lift of its first vertex. -/
theorem existsUnique_tetLift s a (ha : f a = s.1.1) :
    ∃! t : OrdTet P, t.1.1 = a ∧ ordTetMap f hf.mono t = s := by
  obtain ⟨b, ⟨hab, hfb⟩, -⟩ := hf.up a s.1.2.1 (by rw [ha]; exact s.2.1)
  obtain ⟨c, ⟨hbc, hfc⟩, -⟩ := hf.up b s.1.2.2.1 (by rw [hfb]; exact s.2.2.1)
  obtain ⟨d, ⟨hcd, hfd⟩, -⟩ := hf.up c s.1.2.2.2 (by rw [hfc]; exact s.2.2.2)
  refine ⟨⟨(a, b, c, d), hab, hbc, hcd⟩, ⟨rfl, ?_⟩, ?_⟩
  · exact Subtype.ext (Prod.ext ha (Prod.ext hfb (Prod.ext hfc hfd)))
  · intro t ht
    have hb := hf.up_inj (by rw [← ht.1]; exact t.2.1) hab
      ((congrArg (fun s => s.1.2.1) ht.2).trans hfb.symm)
    have hc := hf.up_inj
      (by rw [← ht.1]; exact t.2.1.trans t.2.2.1) (hab.trans hbc)
      ((congrArg (fun s => s.1.2.2.1) ht.2).trans hfc.symm)
    have hd := hf.up_inj
      (by rw [← ht.1]; exact (t.2.1.trans t.2.2.1).trans t.2.2.2)
      ((hab.trans hbc).trans hcd)
      ((congrArg (fun s => s.1.2.2.2) ht.2).trans hfd.symm)
    exact Subtype.ext (Prod.ext ht.1 (Prod.ext hb (Prod.ext hc hd)))

end IsPosetCover

/-- The full-nerve three-cell map commutes with the actual cellular three-boundary. -/
theorem ordTetMap_boundary (f : P → Q) hf t :
    Finsupp.mapDomain (orderCxMap f hf).onF (ordTetBoundary t) =
      ordTetBoundary (ordTetMap f hf t) := by
  have hsub (x y : OrdTri P →₀ ℤ) :
      Finsupp.mapDomain (orderCxMap f hf).onF (x - y) =
        Finsupp.mapDomain (orderCxMap f hf).onF x -
          Finsupp.mapDomain (orderCxMap f hf).onF y :=
    (Finsupp.lmapDomain ℤ ℤ (orderCxMap f hf).onF).map_sub x y
  simp [ordTetBoundary, hsub, Finsupp.mapDomain_add,
    Finsupp.mapDomain_single]
  rfl
end

section
variable {P Q : Type u} [PartialOrder P] [PartialOrder Q]
theorem ordNerveChain2_chain2 (f : P → Q) hf (c : OrdTri P →₀ ℤ) :
    ordNerveChain2 (chain2 (orderCxMap f hf) c) = Nerve.cmap f (ordNerveChain2 c) := by
  induction c using Finsupp.induction_linear with
  | single t n =>
      change ordNerveChain2 (Finsupp.mapDomain (orderCxMap f hf).onF
        (Finsupp.single t n)) = _
      rw [Finsupp.mapDomain_single]
      simp [ordNerveChain2, Nerve.cmap_of, orderCxMap]

  | _ => simp_all
/-- The full cellular three-boundary is natural under actual monotone maps. -/
theorem chain2_ordBoundary3 (f : P → Q) hf (c : OrdTet P →₀ ℤ) :
    chain2 (orderCxMap f hf) (ordBoundary3 c) =
      ordBoundary3 (Finsupp.mapDomain (ordTetMap f hf) c) := by
  induction c using Finsupp.induction_linear with
  | single t n =>
      rw [ordBoundary3, Finsupp.linearCombination_single, map_smul,
        Finsupp.mapDomain_single, ordBoundary3, Finsupp.linearCombination_single]
      congr 1
      exact ordTetMap_boundary f hf t
  | _ => simp_all [map_add, Finsupp.mapDomain_add]
end

section
open CategoryTheory Simplicial Opposite
variable {P Q : Type} [PartialOrder P] [PartialOrder Q]
theorem ordTriNerveEquiv_map f hf t :
    ordTriNerveEquiv Q ((orderCxMap f hf).onF t) =
      (nerveMap hf.functor).app (op ⦋2⦌) (ordTriNerveEquiv P t) := by
  apply CategoryTheory.Functor.ext (fun i => by fin_cases i <;> rfl)

/-- The tetrahedron dictionary commutes with the actual Mathlib nerve map. -/
theorem ordTetNerveEquiv_map f hf t :
    ordTetNerveEquiv Q (ordTetMap f hf t) =
      (nerveMap hf.functor).app (op ⦋3⦌) (ordTetNerveEquiv P t) := by
  apply CategoryTheory.Functor.ext (fun i => by fin_cases i <;> rfl)

/-- The actual Mathlib simplicial-module map induced by a monotone map. -/
def mathlibOrderNerveModuleMap (f : P → Q) (hf : Monotone f) :
    mathlibOrderNerveModule P ⟶ mathlibOrderNerveModule Q :=
  CategoryTheory.Functor.whiskerRight (nerveMap hf.functor) (ModuleCat.free ℤ)

/-- The actual Mathlib chain map induced by a monotone map. -/
def mathlibOrderNerveChainMap (f : P → Q) (hf : Monotone f) :
    AlgebraicTopology.AlternatingFaceMapComplex.obj (mathlibOrderNerveModule P) ⟶
      AlgebraicTopology.AlternatingFaceMapComplex.obj (mathlibOrderNerveModule Q) :=
  AlgebraicTopology.AlternatingFaceMapComplex.map (mathlibOrderNerveModuleMap f hf)

/-- The actual cellular two-chain pushforward is the actual Mathlib chain map
under the proved order-simplex coordinates. -/
theorem mathlibOrderNerveChainMap_two f hf
    c :
    ((mathlibOrderNerveChainMap f hf).f 2).hom
      (Finsupp.mapDomain (ordTriNerveEquiv P) c) =
        Finsupp.mapDomain (ordTriNerveEquiv Q) (chain2 (orderCxMap f hf) c) := by
  change Finsupp.mapDomain ((nerveMap hf.functor).app (op ⦋2⦌))
    (Finsupp.mapDomain (ordTriNerveEquiv P) c) =
      Finsupp.mapDomain (ordTriNerveEquiv Q)
        (Finsupp.mapDomain (orderCxMap f hf).onF c)
  rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  apply Finsupp.mapDomain_congr
  intro t _
  simp [ordTriNerveEquiv_map]

/-- The actual three-chain dictionary also commutes with the actual Mathlib chain map. -/
theorem mathlibOrderNerveChainMap_three f hf
    c :
    ((mathlibOrderNerveChainMap f hf).f 3).hom
      (Finsupp.mapDomain (ordTetNerveEquiv P) c) =
        Finsupp.mapDomain (ordTetNerveEquiv Q)
          (Finsupp.mapDomain (ordTetMap f hf) c) := by
  change Finsupp.mapDomain ((nerveMap hf.functor).app (op ⦋3⦌))
    (Finsupp.mapDomain (ordTetNerveEquiv P) c) =
      Finsupp.mapDomain (ordTetNerveEquiv Q)
        (Finsupp.mapDomain (ordTetMap f hf) c)
  rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  apply Finsupp.mapDomain_congr
  intro t _
  simp [ordTetNerveEquiv_map]
end

section
variable {P : Type u} [PartialOrder P]
def downwardOrdTriangleMap (g : P → P) (hg : Monotone g) : OrdTri P → OrdTri P :=
  fun t => ⟨(g t.1.1, g t.1.2.1, g t.1.2.2), hg t.2.1, hg t.2.2⟩

theorem ordCycle_downward_boundary (g : P → P) hg
    (hgle : ∀ x, g x ≤ x) (c : OrdTri P →₀ ℤ)
    (hc : bdry2 (orderCx P) c = 0) :
    ∃ y, ordBoundary3 y = c -
      Finsupp.mapDomain (downwardOrdTriangleMap g hg) c := by
  let p := Nerve.prism g id (ordNerveChain2 c)
  have hp :=
    Nerve.prism_mem_inc hg monotone_id hgle (ordNerveChain2_mem_inc c)
  have hd := (ordNerveChain2_cycle_iff c).mpr hc
  have hb : Nerve.bdry p = ordNerveChain2 c - Nerve.cmap g (ordNerveChain2 c) := by
    simpa [p, hd] using Nerve.bdry_prism_add_prism_bdry g id (ordNerveChain2 c)
  let b := Nerve.lengthProjection 4 p
  have hbi : b ∈ Nerve.Inc P := Nerve.lengthProjection_mem_inc _ hp
  have hdeg : Nerve.lengthProjection 4 b = b := Nerve.lengthProjection_idempotent _ _
  have hbdry : Nerve.bdry b = ordNerveChain2 c -
      Nerve.lengthProjection 3 (Nerve.cmap g (ordNerveChain2 c)) := by
    rw [← Nerve.lengthProjection_bdry, hb, map_sub, ordNerveChain2_lengthProjection]
  refine ⟨decodeOrdNerve3 b, ?_⟩
  apply ordNerveChain2_injective
  rw [ordNerveChain2_ordBoundary3, ordNerveChain3_decode hbi, hdeg, map_sub, hbdry, ← ordNerveChain2_chain2 g hg, ordNerveChain2_lengthProjection]
  rfl
end

section
variable {P Q : Type u} [PartialOrder P] [PartialOrder Q]
def orderNerveCycleMap (f : P → Q) (hf : Monotone f) :
    LinearMap.ker (bdry2 (orderCx P)) →ₗ[ℤ] LinearMap.ker (bdry2 (orderCx Q)) where
  toFun c := ⟨chain2 (orderCxMap f hf) c.val, by
    change bdry2 (orderCx Q) (chain2 (orderCxMap f hf) c.val) = 0
    rw [bdry2_chain2, c.property]; exact map_zero _⟩
  map_add' c d := Subtype.ext (map_add _ _ _)
  map_smul' n c := Subtype.ext (map_smul _ _ _)

/-- The actual induced map on second integral order-nerve homology. -/
def orderNerveH2Map (f : P → Q) (hf : Monotone f) :
    OrderNerveH2 P →ₗ[ℤ] OrderNerveH2 Q :=
  (LinearMap.range (ordBoundary3Cycles P)).mapQ
    (LinearMap.range (ordBoundary3Cycles Q)) (orderNerveCycleMap f hf) (by
      intro c hc
      obtain ⟨y, rfl⟩ := hc
      exact ⟨Finsupp.mapDomain (ordTetMap f hf) y,
        Subtype.ext (chain2_ordBoundary3 f hf y).symm⟩)

/-- The induced homology map sends a cycle class to the class of its actual pushforward. -/
theorem orderNerveH2Map_class (f : P → Q) hf
    (c : OrdTri P →₀ ℤ) (hc : bdry2 (orderCx P) c = 0) :
    orderNerveH2Map f hf (orderNerveH2Class P c hc) =
      orderNerveH2Class Q (chain2 (orderCxMap f hf) c)
        (by rw [bdry2_chain2, hc]; exact map_zero _) := rfl
end

end FiniteChains.Comb

