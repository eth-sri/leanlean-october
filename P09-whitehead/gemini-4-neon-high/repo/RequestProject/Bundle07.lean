module

public import RequestProject.Bundle06
public import RequestProject.Statement
public import RequestProject.Bundle01
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.LinearAlgebra.Finsupp.Supported
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.Algebra.Module.LinearMapPiProd
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.ContinuousMap.Basic
public import RequestProject.Bundle00
public import RequestProject.Bundle05
public import Mathlib.Topology.Homotopy.Path
public import Mathlib.Topology.Homotopy.Equiv
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Topology.Homeomorph.Lemmas

@[expose] public section
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
universe u v

section
open scoped ContinuousMap



namespace FiniteChains.TopologicalSingular
open CategoryTheory AlgebraicTopology

/-- Removing the universe lift from singular simplices is a simplicial
isomorphism, not merely a degreewise bijection. -/
def simplicesMathlibIso (X : TopCat.{0}) :
    simplices X ≅ TopCat.toSSet.obj X :=
  NatIso.ofComponents (fun n => (((simplexCoordinates n.unop.len).symm.arrowCongr (Homeomorph.refl X)).toEquiv.trans
      (TopCat.toSSetObjEquiv X n).symm).toIso) (by
    intro n m a
    apply ConcreteCategory.hom_ext
    intro σ
    change Simplex X n.unop.len at σ
    apply (TopCat.toSSetObjEquiv X m).injective
    apply ContinuousMap.ext
    intro z
    exact congrArg σ (simplexCoordinates_map a.unop z).symm)

/-- The explicit integral chains agree with Mathlib's free singular chains. -/
def freeComplexMathlibIso (X : TopCat.{0}) :
    complex X ≅ AlternatingFaceMapComplex.obj (TopCat.toSSet.obj X ⋙ ModuleCat.free ℤ) :=
  (alternatingFaceMapComplex (ModuleCat.{0} ℤ)).mapIso
    (Functor.isoWhiskerRight (simplicesMathlibIso X) (ModuleCat.free ℤ))

theorem freeComplexMathlibIso_natural {X Y : TopCat.{0}} f :
    chainMap f.hom ≫ (freeComplexMathlibIso Y).hom =
      (freeComplexMathlibIso X).hom ≫ AlternatingFaceMapComplex.map
        (Functor.whiskerRight (TopCat.toSSet.map f) (ModuleCat.free ℤ)) := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply Finsupp.lhom_ext
  intro σ r
  change Finsupp.mapDomain _ (Finsupp.mapDomain _ (Finsupp.single σ r)) =
    Finsupp.mapDomain _ (Finsupp.mapDomain _ (Finsupp.single σ r))
  simp [Finsupp.mapDomain_single]
  rfl

/-- The actual explicit singular chain complex computes the coefficients and
singular-homology functor occurring in `Whitehead.Acyclic`. -/
def complexMathlibIso (X : TopCat.{0}) :
    complex X ≅ ((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ ℤ)).obj X :=
  freeComplexMathlibIso X ≪≫ FiniteChains.freeSingularChainComplexIso X

theorem complexMathlibIso_natural {X Y : TopCat.{0}} f :
    chainMap f.hom ≫ (complexMathlibIso Y).hom =
      (complexMathlibIso X).hom ≫ ((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ ℤ)).map f := by grind [complexMathlibIso, Iso.trans_hom, freeComplexMathlibIso_natural, FiniteChains.freeSingularChainComplexIso_natural]

def homologyMathlibIso (X : TopCat.{0}) n :
    (complex X).homology n ≅ ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
      (ModuleCat.of ℤ ℤ)).obj X :=
  (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) n).mapIso
    (complexMathlibIso X)

theorem homologyMathlibIso_natural {X Y : TopCat.{0}} f n :
    HomologicalComplex.homologyMap (chainMap f.hom) n ≫ (homologyMathlibIso Y n).hom =
      (homologyMathlibIso X n).hom ≫ ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
        (ModuleCat.of ℤ ℤ)).map f := by
  change (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) n).map _ ≫
      (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) n).map _ =
    (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) n).map _ ≫
      (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) n).map _
  rw [← Functor.map_comp, ← Functor.map_comp, complexMathlibIso_natural]

/-- Homotopy equivalent spaces have isomorphic actual integral singular homology. -/
def mathlibHomologyIsoOfHomotopyEquiv {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₕ Y) n :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of X) ≅
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of Y) :=
  (homologyMathlibIso (TopCat.of X) n).symm ≪≫ homologyIsoOfHomotopyEquiv e n ≪≫
    homologyMathlibIso (TopCat.of Y) n

end FiniteChains.TopologicalSingular

namespace Whitehead
open CategoryTheory

/-- Acyclicity in the original statement is invariant under homotopy equivalence. -/
theorem acyclic_iff_of_homotopyEquiv {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₕ Y) : Acyclic X ↔ Acyclic Y := by
  constructor
  · intro h n hn
    exact (h n hn).of_iso
      (FiniteChains.TopologicalSingular.mathlibHomologyIsoOfHomotopyEquiv e n).symm
  · intro h n hn
    exact (h n hn).of_iso
      (FiniteChains.TopologicalSingular.mathlibHomologyIsoOfHomotopyEquiv e n)

end Whitehead
end

namespace FiniteChains.VertexChains
section
open CategoryTheory AlgebraicTopology
abbrev Vertices (V : Type u) (n : ℕ) := Fin (n + 1) → V
abbrev Chain (V : Type u) (n : ℕ) := Vertices V n →₀ ℤ

def simplices (V : Type u) : SimplicialObject (Type u) where
  obj n := Vertices V n.unop.len
  map f := TypeCat.ofHom (fun v => v ∘ f.unop.toOrderHom)

def modules (V : Type u) := simplices V ⋙ TopologicalSingular.freeZ

variable {V : Type u} {W : Type v}

theorem linearMap_ext_basis {ι M : Type*} [AddCommGroup M] [Module ℤ M]
    {f g : (ι →₀ ℤ) →ₗ[ℤ] M} (h : ∀ v, f (Finsupp.single v 1) = g (Finsupp.single v 1)) : f = g := by aesop

def face {n} (i : Fin (n + 2)) (v : Vertices V (n + 1)) : Vertices V n :=
  v ∘ i.succAbove

def boundary (n : ℕ) : Chain V (n + 1) →ₗ[ℤ] Chain V n :=
  (AlternatingFaceMapComplex.objD (modules V) n).hom

theorem boundary_eq_sum n :
    boundary (V := V) n = ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • Finsupp.lmapDomain ℤ ℤ (face i) := by
  simp [boundary, AlternatingFaceMapComplex.objD, ModuleCat.hom_sum]
  rfl

theorem boundary_single (n : ℕ) (v : Vertices V (n + 1)) (r : ℤ) :
    boundary n (Finsupp.single v r) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • Finsupp.single (face i v) r := by simp [boundary_eq_sum, LinearMap.sum_apply, LinearMap.smul_apply]

theorem boundary_boundary (n : ℕ) (c : Chain V (n + 2)) : boundary n (boundary (n + 1) c) = 0 := by
  have h := congrArg ModuleCat.Hom.hom (AlternatingFaceMapComplex.d_squared (modules V) n)
  exact DFunLike.congr_fun h c

def augmentation : Chain V 0 →ₗ[ℤ] ℤ :=
  Finsupp.linearCombination ℤ (fun _ => 1)

@[simp] theorem augmentation_single (v : Vertices V 0) (r : ℤ) :
    augmentation (Finsupp.single v r) = r := by simp [augmentation]

theorem augmentation_boundary (c : Chain V 1) : augmentation (boundary 0 c) = 0 := by
  have he : augmentation.comp (boundary (V := V) 0) = 0 := by
    apply Finsupp.lhom_ext
    intro v r
    change augmentation (boundary 0 (Finsupp.single v r)) = 0
    rw [boundary_single, Fin.sum_univ_two]
    simp
  exact DFunLike.congr_fun he c

def map (f : V → W) (n : ℕ) : Chain V n →ₗ[ℤ] Chain W n :=
  Finsupp.lmapDomain ℤ ℤ (fun v => f ∘ v)

@[simp] theorem map_single (f : V → W) n v r :
    map f n (Finsupp.single v r) = Finsupp.single (f ∘ v) r := Finsupp.mapDomain_single

theorem map_boundary (f : V → W) (n : ℕ) (c : Chain V (n + 1)) :
    map f n (boundary n c) = boundary n (map f (n + 1) c) := by
  have he : (map f n).comp (boundary n) = (boundary n).comp (map f (n + 1)) := by
    apply Finsupp.lhom_ext
    intro v r
    simp only [LinearMap.comp_apply, boundary_single, map_single, map_sum, map_zsmul]
    rfl
  exact DFunLike.congr_fun he c

def cone (p : V) n : Chain V n →ₗ[ℤ] Chain V (n + 1) :=
  Finsupp.lmapDomain ℤ ℤ (fun v => Fin.cons p v)

@[simp] theorem cone_single (p : V) (n : ℕ) (v : Vertices V n) (r : ℤ) :
    cone p n (Finsupp.single v r) = Finsupp.single (Fin.cons p v) r := Finsupp.mapDomain_single

theorem face_cone_zero (p : V) {n : ℕ} (v : Vertices V n) : face 0 (Fin.cons p v) = v := by
  funext j
  simp [face]

theorem face_cone_succ (p : V) {n : ℕ} (v : Vertices V (n + 1)) (i : Fin (n + 2)) :
    face i.succ (Fin.cons p v) = Fin.cons p (face i v) := by
  funext j
  refine Fin.cases ?_ (fun k => ?_) j
  · simp [face]
  · simp [face]

theorem face_cone_one (p : V) (v : Vertices V 0) :
    face 1 (Fin.cons p v) = fun _ => p := by
  funext j
  have hj : j = 0 := by apply Fin.ext; omega
  subst j
  rfl

theorem boundary_cone_zero_single (p : V) (v : Vertices V 0) (r : ℤ) :
    boundary 0 (cone p 0 (Finsupp.single v r)) =
      Finsupp.single v r - r • Finsupp.single (fun _ => p) 1 := by
  rw [cone_single, boundary_single, Fin.sum_univ_two, face_cone_zero, face_cone_one]
  simp [sub_eq_add_neg]

theorem boundary_cone_zero (p : V) (c : Chain V 0) :
    boundary 0 (cone p 0 c) = c - augmentation c • Finsupp.single (fun _ => p) 1 := by
  induction c using Finsupp.induction with
  | zero => simp
  | single_add v r c _ _ ih =>
    rw [map_add, map_add, boundary_cone_zero_single, ih, map_add, augmentation_single, add_smul]
    abel

theorem boundary_cone_single (p : V) (n : ℕ) (v : Vertices V (n + 1)) (r : ℤ) :
    boundary (n + 1) (cone p (n + 1) (Finsupp.single v r)) =
      Finsupp.single v r - cone p n (boundary n (Finsupp.single v r)) := by
  rw [cone_single, boundary_single, Fin.sum_univ_succ, face_cone_zero, boundary_single]
  simp only [Fin.val_zero, pow_zero, one_smul, face_cone_succ, Fin.val_succ, pow_succ,
    mul_neg_one, neg_smul, Finset.sum_neg_distrib, map_sum, map_zsmul, cone_single, sub_eq_add_neg]

theorem boundary_cone (p : V) (n : ℕ) (c : Chain V (n + 1)) :
    boundary (n + 1) (cone p (n + 1) c) = c - cone p n (boundary n c) := by
  have he : (boundary (n + 1)).comp (cone p (n + 1)) =
      LinearMap.id - (cone p n).comp (boundary n) := by
    apply Finsupp.lhom_ext
    exact boundary_cone_single p n
  exact DFunLike.congr_fun he c

theorem map_cone (f : V → W) p n c :
    map f (n + 1) (cone p n c) = cone (f p) n (map f n c) := by
  have he : (map f (n + 1)).comp (cone p n) = (cone (f p) n).comp (map f n) := by
    apply Finsupp.lhom_ext
    intro v r
    simp
    congr 1
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  exact DFunLike.congr_fun he c
end

section
variable {V : Type u} {W : Type v}
variable (center : ∀ n, Vertices V n → V)
def subdivide : (n : ℕ) → Chain V n →ₗ[ℤ] Chain V n
  | 0 => LinearMap.id
  | n + 1 => Finsupp.linearCombination ℤ (fun v : Vertices V (n + 1) =>
      cone (center (n + 1) v) n (subdivide n (boundary n (Finsupp.single v 1))))

theorem subdivide_zero c : subdivide center 0 c = c := rfl

theorem subdivide_succ_single n v r :
    subdivide center (n + 1) (Finsupp.single v r) =
      r • cone (center (n + 1) v) n (subdivide center n (boundary n (Finsupp.single v 1))) := by
  simp [subdivide, Finsupp.linearCombination_single]

theorem boundary_subdivide n :
    (boundary n).comp (subdivide center (n + 1)) = (subdivide center n).comp (boundary n) := by
  induction n with
  | zero =>
    apply linearMap_ext_basis
    intro v
    simp [LinearMap.comp_apply, subdivide_succ_single, one_smul, subdivide_zero]
    rw [boundary_cone_zero, augmentation_boundary, zero_smul, sub_zero]
  | succ n ih =>
    apply linearMap_ext_basis
    intro v
    simp [LinearMap.comp_apply, subdivide_succ_single, one_smul]
    rw [boundary_cone]
    have hz : boundary n (subdivide center (n + 1)
        (boundary (n + 1) (Finsupp.single v 1))) = 0 := by
      rw [← LinearMap.comp_apply, ih, LinearMap.comp_apply, boundary_boundary, map_zero]
    rw [hz, map_zero, sub_zero]

theorem subdivide_boundary n c :
    subdivide center n (boundary n c) = boundary n (subdivide center (n + 1) c) :=
  (DFunLike.congr_fun (boundary_subdivide center n) c).symm

theorem subdivide_naturality (other : ∀ n, Vertices W n → W) (f : V → W)
    (hf : ∀ n v, f (center n v) = other n (f ∘ v)) n :
    (map f n).comp (subdivide center n) = (subdivide other n).comp (map f n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    apply linearMap_ext_basis
    intro v
    simp only [LinearMap.comp_apply, subdivide_succ_single, one_smul, map_single]
    rw [map_cone, hf]
    have he := DFunLike.congr_fun ih (boundary n (Finsupp.single v 1))
    grind [LinearMap.comp_apply, map_boundary, map_single]
def subdivideHomotopy : (n : ℕ) → Chain V n →ₗ[ℤ] Chain V (n + 1)
  | 0 => 0
  | n + 1 => Finsupp.linearCombination ℤ (fun v : Vertices V (n + 1) =>
      cone (v 0) (n + 1) (subdivide center (n + 1) (Finsupp.single v 1) -
        Finsupp.single v 1 - subdivideHomotopy n (boundary n (Finsupp.single v 1))))

theorem subdivideHomotopy_zero c : subdivideHomotopy center 0 c = 0 := rfl

theorem subdivideHomotopy_succ_single n v r :
    subdivideHomotopy center (n + 1) (Finsupp.single v r) =
      r • cone (v 0) (n + 1) (subdivide center (n + 1) (Finsupp.single v 1) -
        Finsupp.single v 1 - subdivideHomotopy center n (boundary n (Finsupp.single v 1))) := by
  simp [subdivideHomotopy, Finsupp.linearCombination_single]

theorem subdivideHomotopy_identity_zero c :
    boundary 0 (subdivideHomotopy center 0 c) = subdivide center 0 c - c := by
  rw [subdivideHomotopy_zero, map_zero, subdivide_zero, sub_self]

theorem subdivideHomotopy_step n
    (h : ∀ c, boundary n (subdivideHomotopy center n (boundary n c)) =
      subdivide center n (boundary n c) - boundary n c) :
    (boundary (n + 1)).comp (subdivideHomotopy center (n + 1)) +
      (subdivideHomotopy center n).comp (boundary n) = subdivide center (n + 1) - LinearMap.id := by
  apply linearMap_ext_basis
  intro v
  change boundary (n + 1) (subdivideHomotopy center (n + 1) (Finsupp.single v 1)) +
    subdivideHomotopy center n (boundary n (Finsupp.single v 1)) =
    subdivide center (n + 1) (Finsupp.single v 1) - Finsupp.single v 1
  rw [subdivideHomotopy_succ_single, one_smul, boundary_cone]
  have hz : boundary n (subdivide center (n + 1) (Finsupp.single v 1) - Finsupp.single v 1 -
      subdivideHomotopy center n (boundary n (Finsupp.single v 1))) = 0 := by
    rw [map_sub, map_sub, ← subdivide_boundary, h, sub_self]
  simp_all

theorem subdivideHomotopy_identity n :
    (boundary (n + 1)).comp (subdivideHomotopy center (n + 1)) +
      (subdivideHomotopy center n).comp (boundary n) = subdivide center (n + 1) - LinearMap.id := by
  induction n with
  | zero => simp [subdivideHomotopy_step, subdivideHomotopy_identity_zero]
  | succ n ih =>
    apply subdivideHomotopy_step
    intro c
    have he := DFunLike.congr_fun ih (boundary (n + 1) c)
    grind [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, boundary_boundary]

theorem subdivideHomotopy_identity_succ n c :
    boundary (n + 1) (subdivideHomotopy center (n + 1) c) +
      subdivideHomotopy center n (boundary n c) = subdivide center (n + 1) c - c :=
  DFunLike.congr_fun (subdivideHomotopy_identity center n) c

theorem subdivideHomotopy_naturality (other : ∀ n, Vertices W n → W) (f : V → W)
    (hf : ∀ n v, f (center n v) = other n (f ∘ v)) n :
    (map f (n + 1)).comp (subdivideHomotopy center n) =
      (subdivideHomotopy other n).comp (map f n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    apply linearMap_ext_basis
    intro v
    simp only [LinearMap.comp_apply, subdivideHomotopy_succ_single, one_smul, map_single]
    rw [map_cone]
    simp only [map_sub]
    have hs := DFunLike.congr_fun (subdivide_naturality center other f hf (n + 1)) (Finsupp.single v 1)
    have ht := DFunLike.congr_fun ih (boundary n (Finsupp.single v 1))
    grind [LinearMap.comp_apply, map_boundary, map_single]

end

section
variable {V : Type u}
theorem map_mem_of_supported {ι M : Type*} [AddCommGroup M] [Module ℤ M]
    (S : Set ι) (T : Submodule ℤ M) (L : (ι →₀ ℤ) →ₗ[ℤ] M)
    (hL : ∀ v ∈ S, L (Finsupp.single v 1) ∈ T)
    {c : ι →₀ ℤ} (hc : c ∈ Finsupp.supported ℤ ℤ S) : L c ∈ T := by
  have he : Finsupp.supported ℤ ℤ S ≤ T.comap L := by
    rw [Finsupp.supported_eq_span_single]
    apply Submodule.span_le.mpr
    rintro _ ⟨v, hv, rfl⟩
    exact hL v hv
  exact he hc

def carried (S : Set V) (n : ℕ) : Submodule ℤ (Chain V n) :=
  Finsupp.supported ℤ ℤ {v | ∀ i, v i ∈ S}

theorem single_mem_carried (S : Set V) {n : ℕ} (v : Vertices V n) (r : ℤ) (hv : ∀ i, v i ∈ S) :
    Finsupp.single v r ∈ carried S n := Finsupp.single_mem_supported ℤ r hv

theorem boundary_mem_carried (S : Set V) (n : ℕ) {c : Chain V (n + 1)}
    (hc : c ∈ carried S (n + 1)) : boundary n c ∈ carried S n := by
  apply map_mem_of_supported _ _ (boundary n) ?_ hc
  intro v hv
  rw [boundary_single]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  exact single_mem_carried S _ 1 (fun j => hv (i.succAbove j))

theorem cone_mem_carried (S : Set V) (p : V) (hp : p ∈ S) (n : ℕ) {c : Chain V n}
    (hc : c ∈ carried S n) : cone p n c ∈ carried S (n + 1) := by
  apply map_mem_of_supported _ _ (cone p n) ?_ hc
  intro v hv
  rw [cone_single]
  apply single_mem_carried
  intro i
  exact Fin.cases hp (fun j => hv j) i

variable (center : ∀ n, Vertices V n → V) (S : Set V)
variable (hcenter : ∀ n v, (∀ i, v i ∈ S) → center n v ∈ S)

include hcenter in
theorem subdivide_mem_carried n {c} (hc : c ∈ carried S n) :
    subdivide center n c ∈ carried S n := by
  induction n with
  | zero => exact hc
  | succ n ih =>
    apply map_mem_of_supported _ _ (subdivide center (n + 1)) ?_ hc
    intro v hv
    grind [subdivide_succ_single, one_smul, cone_mem_carried, boundary_mem_carried, single_mem_carried]
end

end FiniteChains.VertexChains

namespace FiniteChains.AffineVertexChains
section
open Set VertexChains
variable {E : Type u} {F : Type v}
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {A : Set E} {B : Set F} (hA : Convex ℝ A) (hB : Convex ℝ B)
def affineEval {n} (v : Vertices A n) : TopologicalSingular.Simplex A n :=
  ⟨fun z => ⟨∑ i, z.val i • (v i).val,
    hA.sum_mem (fun i _ => z.property.1 i) z.property.2 (fun i _ => (v i).property)⟩, by
    apply Continuous.subtype_mk
    apply continuous_finset_sum
    intro i _
    exact ((continuous_apply i).comp continuous_subtype_val).smul continuous_const⟩

theorem affineEval_apply {n : ℕ} (v : Vertices A n) (z : TopologicalSingular.Domain n) :
    (affineEval hA v z).val = ∑ i, z.val i • (v i).val := rfl

theorem affineEval_reindex {m n} (f : Fin (m + 1) → Fin (n + 1))
    v z :
    affineEval hA (v ∘ f) z = affineEval hA v (stdSimplex.map f z) := by
  ext
  change (∑ i, z.val i • (v (f i)).val) = ∑ j, (stdSimplex.map f z).val j • (v j).val
  symm
  calc
    _ = ∑ j, ∑ i ∈ Finset.univ.filter (fun i => f i = j), z.val i • (v (f i)).val := by
      apply Finset.sum_congr rfl
      intro j _
      change (FunOnFinite.linearMap ℝ ℝ f z.val) j • (v j).val = _
      rw [FunOnFinite.linearMap_apply_apply, Finset.sum_smul]
      apply Finset.sum_congr rfl
      intro i hi
      rw [(Finset.mem_filter.mp hi).2]
    _ = _ := Finset.sum_fiberwise Finset.univ f (fun i => z.val i • (v (f i)).val)

theorem face_affineEval {n : ℕ} (i : Fin (n + 2)) (v : Vertices A (n + 1)) :
    TopologicalSingular.face i (affineEval hA v) = affineEval hA (face i v) := by
  apply ContinuousMap.ext
  intro z
  exact (affineEval_reindex hA i.succAbove v z).symm

def realize n : VertexChains.Chain A n →ₗ[ℤ] TopologicalSingular.Chain A n :=
  Finsupp.lmapDomain ℤ ℤ (affineEval hA)

@[simp] theorem realize_single n v r :
    realize hA n (Finsupp.single v r) = Finsupp.single (affineEval hA v) r :=
  Finsupp.mapDomain_single

theorem realize_boundary (n : ℕ) (c : VertexChains.Chain A (n + 1)) :
    realize hA n (VertexChains.boundary n c) = TopologicalSingular.boundary n (realize hA (n + 1) c) := by
  have he : (realize hA n).comp (VertexChains.boundary n) =
      (TopologicalSingular.boundary n).comp (realize hA (n + 1)) := by
    apply Finsupp.lhom_ext
    intro v r
    simp only [LinearMap.comp_apply, VertexChains.boundary_single, realize_single,
      TopologicalSingular.boundary_single, map_sum, map_zsmul, face_affineEval]
  exact DFunLike.congr_fun he c

def center (n : ℕ) (v : Vertices A n) : A := affineEval hA v stdSimplex.barycenter

theorem center_val (n : ℕ) (v : Vertices A n) :
    (center hA n v).val = ∑ i, ((n + 1 : ℕ) : ℝ)⁻¹ • (v i).val := by simp [center, affineEval_apply, stdSimplex.barycenter_apply]

def restriction (f : E →L[ℝ] F) (hf : MapsTo f A B) : C(A, B) :=
  ⟨fun a => ⟨f a.val, hf a.property⟩,
    (f.continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem affineEval_naturality f hf {n} v :
    TopologicalSingular.simplexMap (restriction f hf) n (affineEval hA v) =
      affineEval hB (restriction f hf ∘ v) := by
  apply ContinuousMap.ext
  intro z
  ext
  change f (∑ i, z.val i • (v i).val) = ∑ i, z.val i • f (v i).val
  simp

theorem center_naturality f hf n v :
    restriction f hf (center hA n v) = center hB n (restriction f hf ∘ v) :=
  DFunLike.congr_fun (affineEval_naturality hA hB f hf v) stdSimplex.barycenter

theorem realize_naturality f hf n
    c :
    TopologicalSingular.map (restriction f hf) n (realize hA n c) =
      realize hB n (VertexChains.map (restriction f hf) n c) := by
  have he : (TopologicalSingular.map (restriction f hf) n).comp (realize hA n) =
      (realize hB n).comp (VertexChains.map (restriction f hf) n) := by
    apply Finsupp.lhom_ext
    intro v r
    simp [LinearMap.comp_apply, realize_single, TopologicalSingular.map_single,
      VertexChains.map_single]
    rw [affineEval_naturality hA hB f hf]
  exact DFunLike.congr_fun he c

def standardVertices d : Vertices (TopologicalSingular.Domain d) d :=
  fun i => stdSimplex.vertex i

theorem affineEval_standardVertices d :
    affineEval (convex_stdSimplex ℝ (Fin (d + 1))) (standardVertices d) =
      ContinuousMap.id (TopologicalSingular.Domain d) := by
  apply ContinuousMap.ext
  intro z
  apply Subtype.ext
  funext j
  simp [affineEval, standardVertices, Finset.sum_apply, Pi.single_apply]
end

section
open Topology VertexChains
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {A : Set E} (hA : Convex ℝ A)
theorem affineEval_mem_of_vertices {S : Set E} (hS : Convex ℝ S) {n : ℕ}
    (v : Vertices A n) (hv : ∀ i, (v i).val ∈ S) (z : TopologicalSingular.Domain n) :
    (affineEval hA v z).val ∈ S :=
  hS.sum_mem (fun i _ => z.property.1 i) z.property.2 (fun i _ => hv i)

theorem center_mem_of_vertices {S : Set E} (hS : Convex ℝ S) (n : ℕ)
    (v : Vertices A n) (hv : ∀ i, (v i).val ∈ S) : (center hA n v).val ∈ S :=
  affineEval_mem_of_vertices hA hS v hv stdSimplex.barycenter

theorem subdivide_mem_convex_carrier {S} (hS : Convex ℝ S) n
    {c} (hc : c ∈ carried {x : A | x.val ∈ S} n) :
    subdivide (center hA) n c ∈ carried {x : A | x.val ∈ S} n :=
  subdivide_mem_carried (center hA) _ (fun n v hv => center_mem_of_vertices hA hS n v hv) n hc

theorem subdivide_vertices_mem_convexHull {n} v
    {w} (hw : w ∈ (subdivide (center hA) n (Finsupp.single v 1)).support) i :
    (w i).val ∈ convexHull ℝ (Set.range (fun j => (v j).val)) := by
  have hc := subdivide_mem_convex_carrier hA (convex_convexHull ℝ _) n
    (single_mem_carried {x : A | x.val ∈ convexHull ℝ (Set.range (fun j => (v j).val))} v 1
      (fun j => subset_convexHull ℝ _ ⟨j, rfl⟩))
  exact hc hw i

def shrink (n : ℕ) : ℝ := (n : ℝ) / (n + 1)

theorem shrink_nonneg n : 0 ≤ shrink n := by unfold shrink; positivity

theorem shrink_lt_one n : shrink n < 1 :=
  (div_lt_one (by positivity)).mpr (by linarith)

theorem center_dist_vertex_le {n} v D
    (hD : ∀ i j, dist (v i).val (v j).val ≤ D) j :
    dist (center hA n v).val (v j).val ≤ shrink n * D := by
  let a : ℝ := ((n + 1 : ℕ) : ℝ)⁻¹
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hsum : ∑ i : Fin (n + 1), a = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, a]
    exact mul_inv_cancel₀ (by positivity)
  have hv : (center hA n v).val - (v j).val = ∑ i, a • ((v i).val - (v j).val) := by
    rw [center_val]
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum, one_smul]
    rfl
  have hd : (∑ i : Fin (n + 1), dist (v i).val (v j).val) ≤ (n : ℝ) * D := by
    calc
      _ = ∑ i ∈ Finset.univ.erase j, dist (v i).val (v j).val := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j), dist_self, add_zero]
      _ ≤ ∑ _i ∈ Finset.univ.erase j, D := Finset.sum_le_sum (fun i _ => hD i j)
      _ = _ := by simp
  rw [dist_eq_norm, hv]
  calc
    _ ≤ ∑ i, ‖a • ((v i).val - (v j).val)‖ := norm_sum_le _ _
    _ = a * ∑ i, dist (v i).val (v j).val := by
      simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, ← dist_eq_norm, Finset.mul_sum]
    _ ≤ a * ((n : ℝ) * D) := mul_le_mul_of_nonneg_left hd ha
    _ = shrink n * D := by simp only [a, shrink, Nat.cast_add, Nat.cast_one, div_eq_mul_inv]; ring

theorem center_dist_convexHull_le {n} v D
    (hD : ∀ i j, dist (v i).val (v j).val ≤ D) {x}
    (hx : x ∈ convexHull ℝ (Set.range (fun j => (v j).val))) :
    dist (center hA n v).val x ≤ shrink n * D := by
  obtain ⟨y, ⟨j, rfl⟩, hj⟩ := convexHull_exists_dist_ge hx (center hA n v).val
  rw [dist_comm] at hj
  exact hj.trans (by simpa [dist_comm] using center_dist_vertex_le hA v D hD j)

theorem affineEval_dist_le {n : ℕ} (v : Vertices A n) (D : ℝ)
    (hD : ∀ i j, dist (v i).val (v j).val ≤ D) (z w : TopologicalSingular.Domain n) :
    dist (affineEval hA v z).val (affineEval hA v w).val ≤ D := by
  have hm (t : TopologicalSingular.Domain n) :=
    affineEval_mem_of_vertices hA (convex_convexHull ℝ (Set.range (fun j => (v j).val))) v
      (fun j => subset_convexHull ℝ _ ⟨j, rfl⟩) t
  obtain ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, hij⟩ := convexHull_exists_dist_ge2 (hm z) (hm w)
  grind
end

section
open Set VertexChains
variable {E : Type u} {F : Type v}
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {A : Set E} {B : Set F} (hA : Convex ℝ A) (hB : Convex ℝ B)
theorem realize_subdivide_naturality f hf n
    c :
    TopologicalSingular.map (restriction f hf) n (realize hA n (subdivide (center hA) n c)) =
      realize hB n (subdivide (center hB) n (VertexChains.map (restriction f hf) n c)) := by
  rw [realize_naturality hA hB]
  have he := DFunLike.congr_fun
    (subdivide_naturality (center hA) (center hB) (restriction f hf)
      (center_naturality hA hB f hf) n) c
  tauto

theorem realize_subdivideHomotopy_naturality f hf n
    c :
    TopologicalSingular.map (restriction f hf) (n + 1)
        (realize hA (n + 1) (subdivideHomotopy (center hA) n c)) =
      realize hB (n + 1) (subdivideHomotopy (center hB) n (VertexChains.map (restriction f hf) n c)) := by
  rw [realize_naturality hA hB]
  have he := DFunLike.congr_fun
    (subdivideHomotopy_naturality (center hA) (center hB) (restriction f hf)
      (center_naturality hA hB f hf) n) c
  tauto

def standardMap {m n} (f : Fin (m + 1) → Fin (n + 1)) :
    C(TopologicalSingular.Domain m, TopologicalSingular.Domain n) :=
  ⟨stdSimplex.map f, stdSimplex.continuous_map f⟩

def standardLinearMap {m n} (f : Fin (m + 1) → Fin (n + 1)) :
    (Fin (m + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
  ⟨FunOnFinite.linearMap ℝ ℝ f, FunOnFinite.continuous_linearMap ℝ ℝ f⟩

theorem standardLinearMap_mapsTo {m n} f :
    MapsTo (standardLinearMap f) (TopologicalSingular.Domain m) (TopologicalSingular.Domain n) := by
  intro z hz
  exact (stdSimplex.map f ⟨z, hz⟩).property

theorem standardMap_vertices {m n} f :
    standardMap f ∘ standardVertices m = standardVertices n ∘ f := by
  funext i
  exact stdSimplex.map_vertex f i

theorem realize_standard_subdivide_naturality {d e k}
    f c :
    TopologicalSingular.map (standardMap f) k
        (realize (convex_stdSimplex ℝ (Fin (d + 1))) k
          (subdivide (center (convex_stdSimplex ℝ (Fin (d + 1)))) k c)) =
      realize (convex_stdSimplex ℝ (Fin (e + 1))) k
        (subdivide (center (convex_stdSimplex ℝ (Fin (e + 1)))) k
          (VertexChains.map (standardMap f) k c)) :=
  realize_subdivide_naturality _ _ (standardLinearMap f) (standardLinearMap_mapsTo f) k c

theorem realize_standard_homotopy_naturality {d e k}
    f c :
    TopologicalSingular.map (standardMap f) (k + 1)
        (realize (convex_stdSimplex ℝ (Fin (d + 1))) (k + 1)
          (subdivideHomotopy (center (convex_stdSimplex ℝ (Fin (d + 1)))) k c)) =
      realize (convex_stdSimplex ℝ (Fin (e + 1))) (k + 1)
        (subdivideHomotopy (center (convex_stdSimplex ℝ (Fin (e + 1)))) k
          (VertexChains.map (standardMap f) k c)) :=
  realize_subdivideHomotopy_naturality _ _ (standardLinearMap f) (standardLinearMap_mapsTo f) k c
end

section
open Topology VertexChains
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {A : Set E} (hA : Convex ℝ A)
def MeshBound {n} (v : Vertices A n) (D : ℝ) : Prop :=
  ∀ i j, dist (v i).val (v j).val ≤ D

def meshChains n (D : ℝ) : Submodule ℤ (VertexChains.Chain A n) :=
  Finsupp.supported ℤ ℤ {v | MeshBound v D}


theorem subdivide_single_mem_mesh n v D (hD₀ : 0 ≤ D)
    (hD : MeshBound v D) :
    subdivide (center hA) n (Finsupp.single v 1) ∈ meshChains n (shrink n * D) := by
  induction n generalizing D with
  | zero =>
    rw [subdivide_zero]
    refine Finsupp.single_mem_supported ℤ 1 ?_
    intro i j
    have hij : i = j := by apply Fin.ext; omega
    rw [hij, dist_self]
    simp [shrink]
  | succ n ih =>
    rw [subdivide_succ_single, one_smul, VertexChains.boundary_single]
    simp only [map_sum, map_zsmul]
    apply Submodule.sum_mem
    intro i _
    apply Submodule.smul_mem
    apply map_mem_of_supported
      {w : Vertices A n | (∀ j, (w j).val ∈ convexHull ℝ (Set.range (fun j => (v j).val))) ∧
        MeshBound w (shrink n * D)} _ (cone (center hA (n + 1) v) n) ?_ ?_
    · intro w hw
      rw [cone_single]
      refine Finsupp.single_mem_supported ℤ 1 ?_
      intro a b
      refine Fin.cases ?_ (fun a => ?_) a
      · refine Fin.cases ?_ (fun b => ?_) b
        · simp_all [dist_self, mul_nonneg, shrink_nonneg]
        · exact center_dist_convexHull_le hA v D hD (hw.1 b)
      · refine Fin.cases ?_ (fun b => ?_) b
        · rw [dist_comm]
          exact center_dist_convexHull_le hA v D hD (hw.1 a)
        · exact (hw.2 a b).trans (mul_le_mul_of_nonneg_right ((fun n => by
            simp [shrink, Nat.cast_add, Nat.cast_one]
            apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
            nlinarith) n) hD₀)
    · intro w hw
      refine ⟨?_, (ih (face i v) D hD₀ (fun a b => hD (i.succAbove a) (i.succAbove b))) hw⟩
      intro j
      apply convexHull_mono ?_ (subdivide_vertices_mem_convexHull hA (face i v) hw j)
      rintro x ⟨k, rfl⟩
      exact ⟨i.succAbove k, rfl⟩

theorem subdivide_mem_mesh n D (hD₀ : 0 ≤ D) {c}
    (hc : c ∈ meshChains n D) : subdivide (center hA) n c ∈ meshChains n (shrink n * D) :=
  map_mem_of_supported _ _ (subdivide (center hA) n)
    (fun v hv => subdivide_single_mem_mesh hA n v D hD₀ hv) hc

theorem iterated_subdivide_mem_mesh k n D (hD₀ : 0 ≤ D) {c}
    (hc : c ∈ meshChains n D) :
    ((subdivide (center hA) n)^[k]) c ∈ meshChains n ((shrink n) ^ k * D) := by
  induction k with
  | zero => simpa using hc
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have he := subdivide_mem_mesh hA n ((shrink n) ^ k * D)
      (mul_nonneg (pow_nonneg (shrink_nonneg n) k) hD₀) ih
    grind
end

end FiniteChains.AffineVertexChains

namespace FiniteChains.SingularSubdivision
section
open AffineVertexChains
def generator n : VertexChains.Chain (TopologicalSingular.Domain n) n :=
  Finsupp.single (standardVertices n) 1

def model n : TopologicalSingular.Chain (TopologicalSingular.Domain n) n :=
  realize (convex_stdSimplex ℝ (Fin (n + 1))) n
    (VertexChains.subdivide (center (convex_stdSimplex ℝ (Fin (n + 1)))) n (generator n))

def homotopyModel n : TopologicalSingular.Chain (TopologicalSingular.Domain n) (n + 1) :=
  realize (convex_stdSimplex ℝ (Fin (n + 1))) (n + 1)
    (VertexChains.subdivideHomotopy (center (convex_stdSimplex ℝ (Fin (n + 1)))) n (generator n))

theorem boundary_model n :
    TopologicalSingular.boundary n (model (n + 1)) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val •
        TopologicalSingular.map (standardMap i.succAbove) n (model n) := by
  rw [model, ← realize_boundary, ← VertexChains.subdivide_boundary, generator,
    VertexChains.boundary_single]
  simp only [map_sum, map_zsmul]
  apply Finset.sum_congr rfl
  intro i _
  simp [VertexChains.map_single, standardMap_vertices, VertexChains.face, model, generator, realize_standard_subdivide_naturality]

theorem homotopy_on_boundary n :
    realize (convex_stdSimplex ℝ (Fin (n + 2))) (n + 1)
        (VertexChains.subdivideHomotopy (center (convex_stdSimplex ℝ (Fin (n + 2)))) n
          (VertexChains.boundary n (generator (n + 1)))) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val •
        TopologicalSingular.map (standardMap i.succAbove) (n + 1) (homotopyModel n) := by
  rw [generator, VertexChains.boundary_single]
  simp only [map_sum, map_zsmul]
  apply Finset.sum_congr rfl
  intro i _
  simp [VertexChains.map_single, standardMap_vertices, VertexChains.face, homotopyModel, generator, realize_standard_homotopy_naturality]

theorem homotopyModel_identity n :
    TopologicalSingular.boundary (n + 1) (homotopyModel (n + 1)) +
      (∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val •
        TopologicalSingular.map (standardMap i.succAbove) (n + 1) (homotopyModel n)) =
      model (n + 1) - Finsupp.single (ContinuousMap.id (TopologicalSingular.Domain (n + 1))) 1 := by
  have he := congrArg (realize (convex_stdSimplex ℝ (Fin (n + 2))) (n + 1))
    (VertexChains.subdivideHomotopy_identity_succ
      (center (convex_stdSimplex ℝ (Fin (n + 2)))) n (generator (n + 1)))
  rw [map_add, map_sub, realize_boundary, homotopy_on_boundary] at he
  simpa [homotopyModel, model, generator, realize_single, affineEval_standardVertices] using he
end

section
open TopologicalSingular AffineVertexChains
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
def fromModel {k l} (m : Chain (Domain k) l) : Chain X k →ₗ[ℤ] Chain X l :=
  Finsupp.linearCombination ℤ (fun σ : Simplex X k => TopologicalSingular.map σ l m)

theorem fromModel_single {k l} m (σ : Simplex X k) r :
    fromModel m (Finsupp.single σ r) = r • TopologicalSingular.map σ l m :=
  Finsupp.linearCombination_single ℤ r σ

theorem fromModel_naturality {k l : ℕ} (m : Chain (Domain k) l) (f : C(X, Y)) (c : Chain X k) :
    TopologicalSingular.map f l (fromModel m c) = fromModel m (TopologicalSingular.map f k c) := by
  have he : (TopologicalSingular.map f l).comp (fromModel m) =
      (fromModel m).comp (TopologicalSingular.map f k) := by
    apply VertexChains.linearMap_ext_basis
    intro σ
    simp [LinearMap.comp_apply, fromModel_single, one_smul, map_single]
    exact (DFunLike.congr_fun (map_comp σ f l) m).symm
  exact DFunLike.congr_fun he c

def subdivide n : Chain X n →ₗ[ℤ] Chain X n := fromModel (model n)

def homotopy (n : ℕ) : Chain X n →ₗ[ℤ] Chain X (n + 1) := fromModel (homotopyModel n)

theorem subdivide_single n (σ : Simplex X n) r :
    subdivide n (Finsupp.single σ r) = r • TopologicalSingular.map σ n (model n) := fromModel_single _ _ _

theorem homotopy_single n (σ : Simplex X n) r :
    homotopy n (Finsupp.single σ r) = r • TopologicalSingular.map σ (n + 1) (homotopyModel n) :=
  fromModel_single _ _ _

theorem push_face {n k} (σ : Simplex X (n + 1)) i c :
    TopologicalSingular.map σ k (TopologicalSingular.map (standardMap i.succAbove) k c) =
      TopologicalSingular.map (face i σ) k c :=
  (DFunLike.congr_fun (map_comp (standardMap i.succAbove) σ k) c).symm

theorem subdivide_boundary (n : ℕ) (c : Chain X (n + 1)) :
    subdivide n (boundary n c) = boundary n (subdivide (n + 1) c) := by
  have he : (subdivide n).comp (boundary n) = (boundary n).comp (subdivide (X := X) (n + 1)) := by
    apply VertexChains.linearMap_ext_basis
    intro σ
    simp [LinearMap.comp_apply, boundary_single, map_sum, subdivide_single, one_smul]
    rw [← map_boundary, boundary_model]
    simp [map_sum, push_face]
  exact DFunLike.congr_fun he c

theorem homotopy_identity_succ (n : ℕ) (c : Chain X (n + 1)) :
    boundary (n + 1) (homotopy (n + 1) c) + homotopy n (boundary n c) = subdivide (n + 1) c - c := by
  have he : (boundary (n + 1)).comp (homotopy (X := X) (n + 1)) +
      (homotopy n).comp (boundary n) = subdivide (n + 1) - LinearMap.id := by
    apply VertexChains.linearMap_ext_basis
    intro σ
    have hm := congrArg (TopologicalSingular.map σ (n + 1)) (homotopyModel_identity n)
    simp [map_add, map_sub, map_sum, map_boundary, push_face, map_single] at hm
    simpa [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      simplexMap, ContinuousMap.comp_id, homotopy_single, subdivide_single, boundary_single, map_sum, map_zsmul, one_smul] using hm
  exact DFunLike.congr_fun he c

theorem subdivide_naturality (f : C(X, Y)) (n : ℕ) (c : Chain X n) :
    TopologicalSingular.map f n (subdivide n c) = subdivide n (TopologicalSingular.map f n c) :=
  fromModel_naturality (model n) f c
end

end FiniteChains.SingularSubdivision

/- Adapted from the local 2026-09-11 Lean audit; see PROVENANCE.json. -/



/-! # Iterated subdivision agrees with the explicit affine models -/


namespace FiniteChains.AffineVertexChains

open Set VertexChains

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {A : Set E} (hA : Convex ℝ A)

def simplexLinearMap {n} (v : Vertices A n) : (Fin (n + 1) → ℝ) →L[ℝ] E :=
  ∑ i, (ContinuousLinearMap.proj i).smulRight (v i).val

theorem simplexLinearMap_apply {n : ℕ} (v : Vertices A n) (z : Fin (n + 1) → ℝ) :
    simplexLinearMap v z = ∑ i, z i • (v i).val := by
  simp [simplexLinearMap]

include hA in
theorem simplexLinearMap_mapsTo {n : ℕ} (v : Vertices A n) :
    MapsTo (simplexLinearMap v) (TopologicalSingular.Domain n) A := by
  intro z hz
  rw [simplexLinearMap_apply]
  exact (affineEval hA v ⟨z, hz⟩).property

theorem restriction_simplexLinearMap {n : ℕ} (v : Vertices A n) :
    restriction (simplexLinearMap v) (simplexLinearMap_mapsTo hA v) = affineEval hA v := by
  apply ContinuousMap.ext
  intro z
  ext
  exact simplexLinearMap_apply v z.val

theorem affineEval_vertex {n : ℕ} (v : Vertices A n) (i : Fin (n + 1)) :
    affineEval hA v (stdSimplex.vertex i) = v i := by
  ext
  simp [affineEval, Pi.single_apply]

theorem affineEval_vertices {n : ℕ} (v : Vertices A n) : affineEval hA v ∘ standardVertices n = v := by
  funext i
  exact affineEval_vertex hA v i

theorem subdivide_realize (n : ℕ) (c : VertexChains.Chain A n) :
    SingularSubdivision.subdivide n (realize hA n c) = realize hA n (subdivide (center hA) n c) := by
  have he : (SingularSubdivision.subdivide n).comp (realize hA n) =
      (realize hA n).comp (subdivide (center hA) n) := by
    apply VertexChains.linearMap_ext_basis
    intro v
    simp [LinearMap.comp_apply, realize_single, SingularSubdivision.subdivide_single, one_smul]
    have hn := realize_subdivide_naturality (convex_stdSimplex ℝ (Fin (n + 1))) hA
      (simplexLinearMap v) (simplexLinearMap_mapsTo hA v) n (Finsupp.single (standardVertices n) 1)
    rw [restriction_simplexLinearMap, VertexChains.map_single, affineEval_vertices] at hn
    exact hn
  exact DFunLike.congr_fun he c

theorem iterated_subdivide_realize k n c :
    ((SingularSubdivision.subdivide n)^[k]) (realize hA n c) =
      realize hA n (((subdivide (center hA) n)^[k]) c) := by
  induction k with
  | zero => rfl
  | succ k ih => simp_all [Function.iterate_succ_apply', subdivide_realize]

end FiniteChains.AffineVertexChains

namespace FiniteChains.SingularSubdivision

open TopologicalSingular AffineVertexChains

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

theorem iterated_subdivide_naturality (f : C(X, Y)) (k n : ℕ) (c : Chain X n) :
    TopologicalSingular.map f n (((subdivide n)^[k]) c) =
      ((subdivide n)^[k]) (TopologicalSingular.map f n c) := by
  induction k with
  | zero => rfl
  | succ k ih => simp_all [Function.iterate_succ_apply', subdivide_naturality]

theorem iterated_subdivide_single_model (k n : ℕ) (σ : Simplex X n) :
    ((subdivide n)^[k]) (Finsupp.single σ 1) =
      TopologicalSingular.map σ n
        (realize (convex_stdSimplex ℝ (Fin (n + 1))) n
          (((VertexChains.subdivide (center (convex_stdSimplex ℝ (Fin (n + 1)))) n)^[k]) (generator n))) := by
  have hg : Finsupp.single σ 1 =
      TopologicalSingular.map σ n (realize (convex_stdSimplex ℝ (Fin (n + 1))) n (generator n)) := by
    rw [generator, realize_single, affineEval_standardVertices, map_single]
    rfl
  conv_lhs => rw [hg]
  rw [← iterated_subdivide_naturality, iterated_subdivide_realize]

end FiniteChains.SingularSubdivision

namespace FiniteChains.SingularSubdivision
section
open Topology TopologicalSingular AffineVertexChains
variable {X : Type u} [TopologicalSpace X] {ι : Type v}
def smallChains (U : ι → Set X) (n : ℕ) : Submodule ℤ (Chain X n) :=
  Finsupp.supported ℤ ℤ {σ | ∃ i, ∀ z, σ z ∈ U i}

theorem single_mem_small (U : ι → Set X) n (σ : Simplex X n) r
    (hσ : ∃ i, ∀ z, σ z ∈ U i) : Finsupp.single σ r ∈ smallChains U n :=
  Finsupp.single_mem_supported ℤ r hσ

theorem boundary_mem_small (U : ι → Set X) (n : ℕ) {c : Chain X (n + 1)}
    (hc : c ∈ smallChains U (n + 1)) : boundary n c ∈ smallChains U n := by
  apply VertexChains.map_mem_of_supported _ _ (boundary n) ?_ hc
  rintro σ ⟨j, hj⟩
  rw [boundary_single]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  exact single_mem_small U n _ 1 ⟨j, fun z => hj _⟩

theorem push_mem_small (U : ι → Set X) {k} (σ : Simplex X k)
    (hσ : ∃ i, ∀ z, σ z ∈ U i) l c :
    TopologicalSingular.map σ l c ∈ smallChains U l := by
  obtain ⟨j, hj⟩ := hσ
  induction c using Finsupp.induction with
  | zero => simp
  | single_add τ r c _ _ ih =>
    rw [map_add, map_single]
    exact Submodule.add_mem _ (single_mem_small U l _ r ⟨j, fun z => hj (τ z)⟩) ih

theorem fromModel_mem_small (U : ι → Set X) {k l : ℕ} (m : Chain (Domain k) l)
    {c : Chain X k} (hc : c ∈ smallChains U k) : fromModel m c ∈ smallChains U l := by
  apply VertexChains.map_mem_of_supported _ _ (fromModel m) ?_ hc
  intro σ hσ
  simp_all [fromModel_single, one_smul, push_mem_small]

theorem subdivide_mem_small (U : ι → Set X) n {c}
    (hc : c ∈ smallChains U n) : subdivide n c ∈ smallChains U n :=
  fromModel_mem_small U (model n) hc

theorem homotopy_mem_small (U : ι → Set X) n {c}
    (hc : c ∈ smallChains U n) : homotopy n c ∈ smallChains U (n + 1) :=
  fromModel_mem_small U (homotopyModel n) hc

theorem iterated_subdivide_mem_small (U : ι → Set X) k n {c}
    (hc : c ∈ smallChains U n) : ((subdivide n)^[k]) c ∈ smallChains U n := by
  induction k with
  | zero => exact hc
  | succ k ih => simp_all [Function.iterate_succ_apply', subdivide_mem_small]

theorem iterated_subdivide_small_of_le (U : ι → Set X) {k l} (hkl : k ≤ l)
    n {c} (hc : ((subdivide n)^[k]) c ∈ smallChains U n) :
    ((subdivide n)^[l]) c ∈ smallChains U n := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hkl
  rw [Nat.add_comm k a, Function.iterate_add_apply]
  exact iterated_subdivide_mem_small U a n hc

theorem standardVertices_mesh n : MeshBound (standardVertices n) 1 := by
  intro i j
  exact (Metric.dist_le_diam_of_mem (bounded_stdSimplex (Fin (n + 1)))
    (standardVertices n i).property (standardVertices n j).property).trans diam_stdSimplex_le

theorem exists_subdivision_small_single (U : ι → Set X) (hU : ∀ i, IsOpen (U i))
    (n : ℕ) (σ : Simplex X n) (hcover : ∀ z, ∃ i, σ z ∈ U i) :
    ∃ k, ((subdivide n)^[k]) (Finsupp.single σ 1) ∈ smallChains U n := by
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric
    (isCompact_univ : IsCompact (Set.univ : Set (Domain n)))
    (fun i => (hU i).preimage σ.continuous)
    (by
      intro z _
      obtain ⟨i, hi⟩ := hcover z
      exact Set.mem_iUnion.mpr ⟨i, hi⟩)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hδ (shrink_lt_one n)
  refine ⟨k, ?_⟩
  rw [iterated_subdivide_single_model]
  apply VertexChains.map_mem_of_supported {v | MeshBound v ((shrink n) ^ k * 1)} (smallChains U n)
    ((TopologicalSingular.map σ n).comp (realize (convex_stdSimplex ℝ (Fin (n + 1))) n)) ?_ ?_
  · intro v hv
    rw [LinearMap.comp_apply, realize_single, map_single]
    obtain ⟨i, hi⟩ := hball (affineEval (convex_stdSimplex ℝ (Fin (n + 1))) v (stdSimplex.vertex 0))
      (Set.mem_univ _)
    apply single_mem_small
    refine ⟨i, fun z => hi ?_⟩
    exact (affineEval_dist_le _ v _ hv z (stdSimplex.vertex 0)).trans_lt (by simpa using hk)
  · exact iterated_subdivide_mem_mesh (convex_stdSimplex ℝ (Fin (n + 1))) k n 1 zero_le_one
      (Finsupp.single_mem_supported ℤ 1 (standardVertices_mesh n))

theorem exists_subdivision_small (U : ι → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : ∀ x, ∃ i, x ∈ U i) n c :
    ∃ k, ((subdivide n)^[k]) c ∈ smallChains U n := by
  choose K hK using fun σ : Simplex X n => exists_subdivision_small_single U hU n σ (fun z => hcover (σ z))
  let N := c.support.sup K
  refine ⟨N, ?_⟩
  rw [← Module.End.pow_apply]
  apply VertexChains.map_mem_of_supported (c.support : Set (Simplex X n)) (smallChains U n)
    ((subdivide n) ^ N) ?_ (fun _ h => h)
  intro σ hσ
  grind [Module.End.pow_apply, iterated_subdivide_small_of_le, Finset.le_sup]
end

section
open Topology TopologicalSingular
variable {X : Type u} [TopologicalSpace X] {ι : Type v}
theorem iterated_subdivide_zero k n : ((subdivide (X := X) n)^[k]) 0 = 0 := by simp

theorem iterated_subdivide_boundary (k n : ℕ) (c : Chain X (n + 1)) :
    ((subdivide n)^[k]) (boundary n c) = boundary n (((subdivide (n + 1))^[k]) c) := by
  induction k with
  | zero => rfl
  | succ k ih => simp_all [Function.iterate_succ_apply', subdivide_boundary]

def iteratedHomotopy (n : ℕ) : ℕ → Chain X n →ₗ[ℤ] Chain X (n + 1)
  | 0 => 0
  | k + 1 => (homotopy n).comp ((subdivide n) ^ k) + iteratedHomotopy n k

theorem iteratedHomotopy_zero (n : ℕ) (c : Chain X n) : iteratedHomotopy n 0 c = 0 := rfl

theorem iteratedHomotopy_succ (n k : ℕ) (c : Chain X n) :
    iteratedHomotopy n (k + 1) c = homotopy n (((subdivide n)^[k]) c) + iteratedHomotopy n k c := by
  simp [iteratedHomotopy, LinearMap.add_apply, LinearMap.comp_apply, Module.End.pow_apply]

theorem iteratedHomotopy_identity_succ (k n : ℕ) (c : Chain X (n + 1)) :
    boundary (n + 1) (iteratedHomotopy (n + 1) k c) + iteratedHomotopy n k (boundary n c) =
      ((subdivide (n + 1))^[k]) c - c := by
  induction k with
  | zero => simp [iteratedHomotopy_zero, map_zero, add_zero]
  | succ k ih =>
    rw [iteratedHomotopy_succ, iteratedHomotopy_succ, map_add, iterated_subdivide_boundary]
    calc
      _ = (boundary (n + 1) (homotopy (n + 1) (((subdivide (n + 1))^[k]) c)) +
            homotopy n (boundary n (((subdivide (n + 1))^[k]) c))) +
          (boundary (n + 1) (iteratedHomotopy (n + 1) k c) +
            iteratedHomotopy n k (boundary n c)) := by abel
      _ = (subdivide (n + 1) (((subdivide (n + 1))^[k]) c) - ((subdivide (n + 1))^[k]) c) +
          (((subdivide (n + 1))^[k]) c - c) := by rw [homotopy_identity_succ, ih]
      _ = _ := by rw [Function.iterate_succ_apply']; abel

theorem iteratedHomotopy_mem_small (U : ι → Set X) (k n : ℕ) {c : Chain X n}
    (hc : c ∈ smallChains U n) : iteratedHomotopy n k c ∈ smallChains U (n + 1) := by
  induction k with
  | zero => tauto
  | succ k ih => grind [iteratedHomotopy_succ, Submodule.add_mem, homotopy_mem_small, iterated_subdivide_mem_small]

variable (U : ι → Set X) (hU : ∀ i, IsOpen (U i)) (hcover : ∀ x, ∃ i, x ∈ U i)

include hU hcover in
theorem exists_small_cycle_representative (n : ℕ) (c : Chain X (n + 1)) (hc : boundary n c = 0) :
    ∃ d, d ∈ smallChains U (n + 1) ∧ boundary n d = 0 ∧
      d - c ∈ LinearMap.range (boundary (n + 1)) := by
  obtain ⟨k, hk⟩ := exists_subdivision_small U hU hcover (n + 1) c
  refine ⟨_, hk, ?_, iteratedHomotopy (n + 1) k c, ?_⟩
  · rw [← iterated_subdivide_boundary, hc, iterated_subdivide_zero]
  · grind [add_zero, iteratedHomotopy_identity_succ]
end

section
open CategoryTheory.Limits TopologicalSingular
variable {X : Type u} [TopologicalSpace X] {ι : Type v}
def smallBoundary (U : ι → Set X) (n : ℕ) :
    smallChains U (n + 1) →ₗ[ℤ] smallChains U n :=
  ((boundary n).comp (smallChains U (n + 1)).subtype).codRestrict _
    (fun c => boundary_mem_small U n c.property)

theorem smallBoundary_squared (U : ι → Set X) n :
    (smallBoundary U n).comp (smallBoundary U (n + 1)) = 0 := by
  apply LinearMap.ext
  intro c
  apply Subtype.ext
  exact boundary_boundary n c.val
end

end FiniteChains.SingularSubdivision

namespace FiniteChains.TopologicalSingular
variable {X : Type u} [TopologicalSpace X]

/-- Subspace chains are precisely chains whose basis simplices stay in the subspace. -/
theorem subChains_eq_supported A n :
    subChains A n = Finsupp.supported ℤ ℤ {σ : Simplex X n | ∀ z, σ z ∈ A} := by
  apply le_antisymm
  · rintro c ⟨b, rfl⟩
    induction b using Finsupp.induction_linear with
    | single σ r =>
      rw [map_single]
      exact Finsupp.single_mem_supported ℤ r (fun z => (σ z).property)
    | _ => aesop
  · intro c hc
    have he := VertexChains.map_mem_of_supported
      {σ : Simplex X n | ∀ z, σ z ∈ A} (subChains A n) (LinearMap.id : Chain X n →ₗ[ℤ] _) 
      (fun σ hσ => single_mem_subChains A n σ 1 hσ) hc
    exact he

theorem single_mem_range_subChains {n} (σ : Simplex X n) r :
    Finsupp.single σ r ∈ subChains (Set.range σ) n :=
  single_mem_subChains _ _ _ _ (fun z => ⟨z, rfl⟩)

/-- A map carried by each basis simplex preserves every subspace chain module. -/
theorem carried_linearMap_mem_subChains {n k} (f : Chain X n →ₗ[ℤ] Chain X k)
    (hf : ∀ σ : Simplex X n, f (Finsupp.single σ 1) ∈ subChains (Set.range σ) k)
    A {c} (hc : c ∈ subChains A n) : f c ∈ subChains A k := by
  rw [subChains_eq_supported] at hc
  apply VertexChains.map_mem_of_supported _ _ f ?_ hc
  intro σ hσ
  exact subChains_mono (by rintro _ ⟨z, rfl⟩; exact hσ z) k (hf σ)

end FiniteChains.TopologicalSingular

namespace FiniteChains.SingularSubdivision
open TopologicalSingular
variable {X : Type u} [TopologicalSpace X]

theorem fromModel_mem_subChains (A : Set X) {k l : ℕ} (m : Chain (Domain k) l)
    {c : Chain X k} (hc : c ∈ subChains A k) : fromModel m c ∈ subChains A l := by
  obtain ⟨b, rfl⟩ := hc
  exact ⟨fromModel m b, fromModel_naturality m (inclusion A) b⟩

theorem iterated_subdivide_mem_subChains (A : Set X) (k n : ℕ)
    {c : Chain X n} (hc : c ∈ subChains A n) :
    ((subdivide n)^[k]) c ∈ subChains A n := by
  induction k with
  | zero => exact hc
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact fromModel_mem_subChains A (model n) ih

theorem iteratedHomotopy_mem_subChains (A : Set X) (k n : ℕ)
    {c : Chain X n} (hc : c ∈ subChains A n) :
    iteratedHomotopy n k c ∈ subChains A (n + 1) := by
  induction k with
  | zero => rw [iteratedHomotopy_zero]; exact Submodule.zero_mem _
  | succ k ih =>
    rw [iteratedHomotopy_succ]
    exact Submodule.add_mem _
      (fromModel_mem_subChains A (homotopyModel n) (iterated_subdivide_mem_subChains A k n hc)) ih

end FiniteChains.SingularSubdivision

namespace FiniteChains.SingularSubdivision
section
open TopologicalSingular
variable {X : Type u} [TopologicalSpace X] {ι : Type v}
structure SmallRefinementStage (U : ι → Set X) (n : ℕ) where
  smallMap : Chain X n →ₗ[ℤ] Chain X n
  homotopyMap : Chain X n →ₗ[ℤ] Chain X (n + 1)
  small : ∀ c, smallMap c ∈ smallChains U n
  small_support : ∀ σ : Simplex X n,
    smallMap (Finsupp.single σ 1) ∈ subChains (Set.range σ) n
  homotopy_support : ∀ σ : Simplex X n,
    homotopyMap (Finsupp.single σ 1) ∈ subChains (Set.range σ) (n + 1)
  on_boundary : ∀ c : Chain X (n + 1),
    boundary n (homotopyMap (boundary n c)) = boundary n c - smallMap (boundary n c)

theorem all_zero_chains_small (U : ι → Set X) (hcover : ∀ x, ∃ i, x ∈ U i)
    c : c ∈ smallChains U 0 := by
  induction c using Finsupp.induction_linear with
  | single σ r =>
    obtain ⟨i, hi⟩ := hcover (σ (stdSimplex.vertex 0))
    apply single_mem_small U 0 σ r
    refine ⟨i, fun z => ?_⟩
    letI : Subsingleton (Domain 0) := inferInstanceAs (Subsingleton (stdSimplex ℝ (Fin 1)))
    rwa [show z = stdSimplex.vertex 0 from Subsingleton.elim _ _]

  | _ => aesop
def smallRefinementStageZero (U : ι → Set X) (hcover : ∀ x, ∃ i, x ∈ U i) :
    SmallRefinementStage U 0 where
  smallMap := LinearMap.id
  homotopyMap := 0
  small := all_zero_chains_small U hcover
  small_support σ := single_mem_range_subChains σ 1
  homotopy_support _ := Submodule.zero_mem _
  on_boundary _ := by simp

/-- Correct the boundary first, then subdivide. The correction and homotopy stay
inside the image of the original simplex. -/
theorem smallRefinementStep_exists (U : ι → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : ∀ x, ∃ i, x ∈ U i) {n : ℕ} (s : SmallRefinementStage U n)
    (σ : Simplex X (n + 1)) :
    ∃ d, ∃ h,
      d ∈ smallChains U (n + 1) ∧ d ∈ subChains (Set.range σ) (n + 1) ∧
      h ∈ subChains (Set.range σ) (n + 2) ∧
      boundary (n + 1) h = Finsupp.single σ 1 - d - s.homotopyMap (boundary n (Finsupp.single σ 1)) := by
  let c := Finsupp.single σ 1 - s.homotopyMap (boundary n (Finsupp.single σ 1))
  have hc :=
    Submodule.sub_mem _ (single_mem_range_subChains σ 1)
      (carried_linearMap_mem_subChains s.homotopyMap s.homotopy_support _
        (boundary_mem_subChains _ n (single_mem_range_subChains σ 1)))
  have hbc : boundary n c = s.smallMap (boundary n (Finsupp.single σ 1)) := by
    rw [map_sub, s.on_boundary]
    abel
  have hsmallbc : boundary n c ∈ smallChains U n := by
    rw [hbc]
    exact s.small _
  obtain ⟨k, hk⟩ := exists_subdivision_small U hU hcover (n + 1) c
  refine ⟨((subdivide (n + 1))^[k]) c - iteratedHomotopy n k (boundary n c),
    -iteratedHomotopy (n + 1) k c,
    Submodule.sub_mem _ hk (iteratedHomotopy_mem_small U k n hsmallbc),
    Submodule.sub_mem _ (iterated_subdivide_mem_subChains _ k (n + 1) hc)
      (iteratedHomotopy_mem_subChains _ k n (boundary_mem_subChains _ n hc)),
    Submodule.neg_mem _ (iteratedHomotopy_mem_subChains _ k (n + 1) hc), ?_⟩
  have he := eq_sub_of_add_eq (iteratedHomotopy_identity_succ k n c)
  rw [map_neg, he]
  grind
def smallRefinementNextMap (U : ι → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : ∀ x, ∃ i, x ∈ U i) {n : ℕ} (s : SmallRefinementStage U n) :
    Chain X (n + 1) →ₗ[ℤ] Chain X (n + 1) :=
  Finsupp.linearCombination ℤ (fun σ => (smallRefinementStep_exists U hU hcover s σ).choose)

def smallRefinementNextHomotopy (U : ι → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : ∀ x, ∃ i, x ∈ U i) {n : ℕ} (s : SmallRefinementStage U n) :
    Chain X (n + 1) →ₗ[ℤ] Chain X (n + 2) :=
  Finsupp.linearCombination ℤ
    (fun σ => (smallRefinementStep_exists U hU hcover s σ).choose_spec.choose)

theorem smallRefinementNextHomotopy_identity (U : ι → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : ∀ x, ∃ i, x ∈ U i) {n} s
    c :
    boundary (n + 1) (smallRefinementNextHomotopy U hU hcover s c) =
      c - smallRefinementNextMap U hU hcover s c - s.homotopyMap (boundary n c) := by
  have he : (boundary (n + 1)).comp (smallRefinementNextHomotopy U hU hcover s) =
      LinearMap.id - smallRefinementNextMap U hU hcover s -
        s.homotopyMap.comp (boundary n) := by
    apply Finsupp.lhom_ext'
    intro σ
    apply LinearMap.ext_ring
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      smallRefinementNextHomotopy, smallRefinementNextMap,
      Finsupp.lsingle_apply, Finsupp.linearCombination_single, one_smul]
    exact (smallRefinementStep_exists U hU hcover s σ).choose_spec.choose_spec.2.2.2
  exact DFunLike.congr_fun he c

def smallRefinementStageNext (U : ι → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : ∀ x, ∃ i, x ∈ U i) {n : ℕ} (s : SmallRefinementStage U n) :
    SmallRefinementStage U (n + 1) where
  smallMap := smallRefinementNextMap U hU hcover s
  homotopyMap := smallRefinementNextHomotopy U hU hcover s
  small c := by
    induction c using Finsupp.induction_linear with
    | zero => simp only [map_zero, Submodule.zero_mem]
    | add c d hc hd => simpa using Submodule.add_mem _ hc hd
    | single σ r =>
      dsimp only [smallRefinementNextMap]
      rw [Finsupp.linearCombination_single]
      exact Submodule.smul_mem _ r
        (smallRefinementStep_exists U hU hcover s σ).choose_spec.choose_spec.1
  small_support σ := by
    dsimp only [smallRefinementNextMap]
    rw [Finsupp.linearCombination_single, one_smul]
    exact (smallRefinementStep_exists U hU hcover s σ).choose_spec.choose_spec.2.1
  homotopy_support σ := by
    dsimp only [smallRefinementNextHomotopy]
    rw [Finsupp.linearCombination_single, one_smul]
    exact (smallRefinementStep_exists U hU hcover s σ).choose_spec.choose_spec.2.2.1
  on_boundary c := by
    rw [smallRefinementNextHomotopy_identity, boundary_boundary, map_zero, sub_zero]

def smallRefinementStage (U : ι → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : ∀ x, ∃ i, x ∈ U i) : (n : ℕ) → SmallRefinementStage U n
  | 0 => smallRefinementStageZero U hcover
  | n + 1 => smallRefinementStageNext U hU hcover (smallRefinementStage U hU hcover n)

def smallRefinement (U : ι → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : ∀ x, ∃ i, x ∈ U i) (n : ℕ) : Chain X n →ₗ[ℤ] Chain X n :=
  (smallRefinementStage U hU hcover n).smallMap

def smallRefinementHomotopy (U : ι → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : ∀ x, ∃ i, x ∈ U i) (n : ℕ) : Chain X n →ₗ[ℤ] Chain X (n + 1) :=
  (smallRefinementStage U hU hcover n).homotopyMap

theorem smallRefinementHomotopy_identity (U : ι → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : ∀ x, ∃ i, x ∈ U i) n c :
    boundary (n + 1) (smallRefinementHomotopy U hU hcover (n + 1) c) =
      c - smallRefinement U hU hcover (n + 1) c -
        smallRefinementHomotopy U hU hcover n (boundary n c) :=
  smallRefinementNextHomotopy_identity U hU hcover (smallRefinementStage U hU hcover n) c

theorem smallRefinement_boundary (U : ι → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : ∀ x, ∃ i, x ∈ U i) n c :
    boundary n (smallRefinement U hU hcover (n + 1) c) =
      smallRefinement U hU hcover n (boundary n c) := by
  have he := congrArg (boundary n) (smallRefinementHomotopy_identity U hU hcover n c)
  rw [boundary_boundary, map_sub, map_sub, smallRefinementHomotopy,
    (smallRefinementStage U hU hcover n).on_boundary] at he
  change 0 = boundary n c - boundary n (smallRefinement U hU hcover (n + 1) c) -
    (boundary n c - smallRefinement U hU hcover n (boundary n c)) at he
  linear_combination (norm := abel) he

theorem smallRefinement_mem_small (U : ι → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : ∀ x, ∃ i, x ∈ U i) n c :
    smallRefinement U hU hcover n c ∈ smallChains U n :=
  (smallRefinementStage U hU hcover n).small c

/-- Refinement preserves every subspace, even though the subdivision count may
depend on the individual simplex. -/
theorem smallRefinement_support (U : ι → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : ∀ x, ∃ i, x ∈ U i) n A {c}
    (hc : c ∈ subChains A n) : smallRefinement U hU hcover n c ∈ subChains A n :=
  carried_linearMap_mem_subChains _ (smallRefinementStage U hU hcover n).small_support A hc

end

end FiniteChains.SingularSubdivision

namespace Homeomorph
abbrev toContinuousMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : C(X, Y) := ⟨e, e.continuous⟩

end Homeomorph

section
/-! Cellularization of the endpoints of any family of new one-cells in the
literal original CW complex. Each endpoint is moved along an actual path to
an original vertex, with an explicit simultaneous attaching homotopy and finite
zero-cell support. Pending Lean verification. -/

open scoped unitInterval
open Topology

namespace FiniteChains.RelativeAttachment

theorem oneBoundary_finiteSet :
    ({x : Fin 1 → ℝ | ‖x‖ = 1} : Set (Fin 1 → ℝ)).Finite := by
  apply ((Set.finite_singleton (fun _ => (-1 : ℝ))).insert
    (fun _ => (1 : ℝ))).subset
  intro x hx
  have he : x = fun _ => x 0 := by
    funext i
    exact congrArg x (Subsingleton.elim i 0)
  have hx' : |x 0| = 1 := by
    calc
      |x 0| = ‖fun _ => x 0‖ := by rw [pi_norm_const, Real.norm_eq_abs]
      _ = ‖x‖ := congrArg norm he.symm
      _ = 1 := hx
  grind

instance oneBoundary_finite : Finite (UnitBoundary (Fin 1 → ℝ)) :=
  oneBoundary_finiteSet.to_subtype

instance oneBoundary_discrete : DiscreteTopology (UnitBoundary (Fin 1 → ℝ)) := inferInstance

variable {X J : Type} [TopologicalSpace X] [CWComplex (Set.univ : Set X)]

/-- The new one-cell endpoints are chosen among original zero-cells. -/
def vertexBoundaryMap (r : BoundaryFamily J (Fin 1 → ℝ) → X) :
    C(BoundaryFamily J (Fin 1 → ℝ), X) :=
  ⟨fun a => ClassicalCW.vertexPoint (ClassicalCW.pointVertex (r a)), continuous_of_discreteTopology⟩

/-- Arbitrarily many endpoints move simultaneously. Their disjoint domain
is discrete, so the chosen vertex paths give a continuous homotopy. -/
def vertexBoundaryHomotopy (r : C(BoundaryFamily J (Fin 1 → ℝ), X)) :
    ContinuousMap.Homotopy r (vertexBoundaryMap r) := by
  let F : C(BoundaryFamily J (Fin 1 → ℝ), C(I, X)) :=
    ⟨fun a => (ClassicalCW.pointVertexPath (r a)).toContinuousMap,
      continuous_of_discreteTopology⟩
  exact {
    toContinuousMap := F.uncurry.comp ⟨Prod.swap, continuous_swap⟩
    map_zero_left := fun a => (ClassicalCW.pointVertexPath (r a)).source
    map_one_left := fun a => (ClassicalCW.pointVertexPath (r a)).target }

theorem vertexBoundaryMap_finiteLowerBoundary
    (r : BoundaryFamily J (Fin 1 → ℝ) → X) :
    FiniteLowerBoundary 1 (vertexBoundaryMap r) := by
  letI := Fintype.ofFinite (UnitBoundary (Fin 1 → ℝ))
  intro j
  let V :=
    Finset.univ.image (fun a => ClassicalCW.pointVertex (r ⟨j, a⟩))
  let cells : ∀ m, Finset (RelCWComplex.cell (Set.univ : Set X) m)
    | 0 => V
    | _ + 1 => ∅
  refine ⟨cells, ?_⟩
  intro a
  simp only [Set.mem_iUnion]
  refine ⟨0, Nat.zero_lt_one, ClassicalCW.pointVertex (r ⟨j, a⟩), ?_, ?_⟩
  · grind
  · rw [RelCWComplex.closedCell_zero_eq_singleton]
    rfl

end FiniteChains.RelativeAttachment
end

section
/-! A genuine once-around interval parametrization of the square boundary.
Its only repeated point is the pair of interval endpoints, so based loop
homotopies descend to homotopies of attaching-circle maps.
Pending Lean verification. -/

open scoped unitInterval
open Topology


namespace FiniteChains.RelativeAttachment

def squareCorner00 : SquareBoundary := squareSideMap (0, false) 0
def squareCorner01 : SquareBoundary := squareSideMap (0, false) 1
def squareCorner11 : SquareBoundary := squareSideMap (0, true) 1
def squareCorner10 : SquareBoundary := squareSideMap (0, true) 0

def squareTraversalLeft : Path squareCorner00 squareCorner01 where
  toContinuousMap := squareSideMap (0, false)
  source' := rfl
  target' := rfl

def squareTraversalTop : Path squareCorner01 squareCorner11 where
  toContinuousMap := squareSideMap (1, true)
  source' := by apply Subtype.ext; funext i; fin_cases i <;> rfl
  target' := by apply Subtype.ext; funext i; fin_cases i <;> rfl

def squareTraversalRight : Path squareCorner11 squareCorner10 :=
  ({ toContinuousMap := squareSideMap (0, true)
     source' := rfl
     target' := rfl } : Path squareCorner10 squareCorner11).symm

def squareTraversalBottom : Path squareCorner10 squareCorner00 :=
  ({ toContinuousMap := squareSideMap (1, false)
     source' := by apply Subtype.ext; funext i; fin_cases i <;> rfl
     target' := by apply Subtype.ext; funext i; fin_cases i <;> rfl } :
      Path squareCorner00 squareCorner10).symm

/-- The balanced concatenation allocates one quarter of the interval to
each side, in positive once-around order. -/
def squareBoundaryTraversal : Path squareCorner00 squareCorner00 :=
  (squareTraversalLeft.trans squareTraversalTop).trans
    (squareTraversalRight.trans squareTraversalBottom)

theorem squareBoundaryTraversal_surjective : Function.Surjective squareBoundaryTraversal := by
  intro z
  obtain ⟨⟨s, t⟩, rfl⟩ := squareSideQuotient_surjective z
  change squareSideMap s t ∈ Set.range squareBoundaryTraversal
  simp only [squareBoundaryTraversal, Path.trans_range]
  rcases s with ⟨i, b⟩
  fin_cases i <;> cases b
  · tauto
  · simp [squareTraversalRight]
  · simp [squareTraversalBottom]
  · aesop

/-- There is no hidden multiple traversal: only zero and one coincide. -/
theorem squareBoundaryTraversal_fiber {s t}
    (h : squareBoundaryTraversal s = squareBoundaryTraversal t) :
    s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
  have coords (u : I) :
      (((squareBoundaryTraversal u).val 0 : ℝ), ((squareBoundaryTraversal u).val 1 : ℝ)) =
        if (u : ℝ) ≤ 1 / 2 then
          if 2 * (u : ℝ) ≤ 1 / 2 then (0, 4 * (u : ℝ)) else (4 * (u : ℝ) - 1, 1)
        else if 2 * (u : ℝ) - 1 ≤ 1 / 2 then (1, 3 - 4 * (u : ℝ))
        else (4 - 4 * (u : ℝ), 0) := by
    simp only [squareBoundaryTraversal, Path.trans_apply]
    by_cases hu : (u : ℝ) ≤ 1 / 2
    · rw [dif_pos hu, if_pos hu]
      by_cases hv : 2 * (u : ℝ) ≤ 1 / 2
      · rw [dif_pos hv, if_pos hv]
        simp [squareTraversalLeft, squareSideMap, Whitehead.squareEdge, boolEndpoint]
        ring
      · rw [dif_neg hv, if_neg hv]
        simp [squareTraversalTop, squareSideMap, Whitehead.squareEdge, boolEndpoint]
        ring
    · rw [dif_neg hu, if_neg hu]
      by_cases hv : 2 * (u : ℝ) - 1 ≤ 1 / 2
      · rw [dif_pos hv, if_pos hv]
        simp [squareTraversalRight, squareSideMap, Whitehead.squareEdge, boolEndpoint,
          Path.symm_apply, Function.comp_apply, unitInterval.coe_symm_eq]
        ring
      · rw [dif_neg hv, if_neg hv]
        simp [squareTraversalBottom, squareSideMap, Whitehead.squareEdge, boolEndpoint,
          Path.symm_apply, Function.comp_apply, unitInterval.coe_symm_eq]
        ring
  have he := (coords s).symm.trans
    ((congrArg (fun z => ((z.val 0 : ℝ), (z.val 1 : ℝ))) h).trans (coords t))
  have hs₀ := s.property.1
  have hs₁ := s.property.2
  have ht₀ := t.property.1
  have ht₁ := t.property.2
  split_ifs at he <;> simp only [Prod.mk.injEq] at he <;> rcases he with ⟨h₀, h₁⟩ <;>
    first
    | exact Or.inl (Subtype.ext (by linarith))
    | exact Or.inr (Or.inl ⟨Subtype.ext (show (s : ℝ) = 0 by linarith),
        Subtype.ext (show (t : ℝ) = 1 by linarith)⟩)
    | exact Or.inr (Or.inr ⟨Subtype.ext (show (s : ℝ) = 1 by linarith),
        Subtype.ext (show (t : ℝ) = 0 by linarith)⟩)

theorem squareBoundaryTraversal_isQuotientMap : IsQuotientMap squareBoundaryTraversal :=
  squareBoundaryTraversal.continuous.isClosedMap.isQuotientMap
    squareBoundaryTraversal.continuous squareBoundaryTraversal_surjective

variable {X : Type} [TopologicalSpace X]

def squareLoopDesc {x : X} (p : Path x x) : C(SquareBoundary, X) where
  toFun z := p (Function.surjInv squareBoundaryTraversal_surjective z)
  continuous_toFun := by
    apply squareBoundaryTraversal_isQuotientMap.continuous_iff.mpr
    have he : (fun z => p (Function.surjInv squareBoundaryTraversal_surjective z)) ∘
        squareBoundaryTraversal = p := by
      funext t
      change p (Function.surjInv squareBoundaryTraversal_surjective (squareBoundaryTraversal t)) = p t
      have h := Function.surjInv_eq squareBoundaryTraversal_surjective (squareBoundaryTraversal t)
      rcases squareBoundaryTraversal_fiber h with h | ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
      · exact congrArg p h
      · rw [h₀, h₁, p.source, p.target]
      · rw [h₀, h₁, p.source, p.target]
    rw [he]
    exact p.continuous

@[simp] theorem squareLoopDesc_traversal {x : X} (p : Path x x) (t : I) :
    squareLoopDesc p (squareBoundaryTraversal t) = p t := by
  have h := Function.surjInv_eq squareBoundaryTraversal_surjective (squareBoundaryTraversal t)
  rcases squareBoundaryTraversal_fiber h with h | ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
  · exact congrArg p h
  · change p _ = p t
    rw [h₀, h₁, p.source, p.target]
  · change p _ = p t
    rw [h₀, h₁, p.source, p.target]

theorem squareLoopDesc_map (f : C(SquareBoundary, X)) :
    squareLoopDesc (squareBoundaryTraversal.map f.continuous) = f := by
  apply ContinuousMap.ext
  intro z
  obtain ⟨t, rfl⟩ := squareBoundaryTraversal_surjective z
  simp_all

/-- A homotopy of based traversal loops gives a homotopy of the actual
attaching maps; equality of group words is never used as a substitute. -/
def squareLoopDescHomotopy {x : X} {p q : Path x x} (H : p.Homotopy q) :
    (squareLoopDesc p).Homotopy (squareLoopDesc q) := by
  let F : C(I, C(I, X)) := (H.toHomotopy.toContinuousMap.comp
    ⟨Prod.swap, continuous_swap⟩).curry
  let D : C(SquareBoundary, C(I, X)) := {
    toFun z := F (Function.surjInv squareBoundaryTraversal_surjective z)
    continuous_toFun := by
      apply squareBoundaryTraversal_isQuotientMap.continuous_iff.mpr
      have he : (fun z => F (Function.surjInv squareBoundaryTraversal_surjective z)) ∘
          squareBoundaryTraversal = F := by
        funext s
        apply ContinuousMap.ext
        intro τ
        have hs := Function.surjInv_eq squareBoundaryTraversal_surjective (squareBoundaryTraversal s)
        rcases squareBoundaryTraversal_fiber hs with hs | ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
        · exact congrArg (fun z => H (τ, z)) hs
        · change H (τ, _) = H (τ, s)
          rw [h₀, h₁, H.source, H.target]
        · change H (τ, _) = H (τ, s)
          rw [h₀, h₁, H.source, H.target]
      rw [he]
      exact F.continuous }
  exact {
    toContinuousMap := D.uncurry.comp ⟨Prod.swap, continuous_swap⟩
    map_zero_left := fun z => H.apply_zero _
    map_one_left := fun z => H.apply_one _ }

theorem squareLoopDesc_homotopic {x : X} {p q : Path x x} (H : p.Homotopic q) :
    (squareLoopDesc p).Homotopic (squareLoopDesc q) :=
  Nonempty.map squareLoopDescHomotopy H

end FiniteChains.RelativeAttachment
end

namespace FiniteChains.RelativeAttachment
section
variable {A A' P P' D D' : Type u}
  [TopologicalSpace P] [TopologicalSpace P']
  [TopologicalSpace D] [TopologicalSpace D']
  (r : A → P) (i : A → D) (r' : A' → P') (i' : A' → D')
  (eA : A ≃ A') (eP : P ≃ₜ P') (eD : D ≃ₜ D')
  (hr : ∀ a, eP (r a) = r' (eA a))
  (hi : ∀ a, eD (i a) = i' (eA a))
  (hi' : Function.Injective i')
def attachmentDiagramMap : C(Space r i, Space r' i') :=
  desc r i
    ((⟨old r' i', old_continuous r' i'⟩ : C(P', Space r' i')).comp eP.toContinuousMap)
    ((⟨cell r' i', cell_continuous r' i'⟩ : C(D', Space r' i')).comp eD.toContinuousMap)
    (fun a => by
      change old r' i' (eP (r a)) = cell r' i' (eD (i a))
      rw [hr a, hi a, cell_boundary r' i' hi'])

@[simp] theorem attachmentDiagramMap_old p :
    attachmentDiagramMap r i r' i' eA eP eD hr hi hi' (old r i p) =
      old r' i' (eP p) := rfl

@[simp] theorem attachmentDiagramMap_cell d :
    attachmentDiagramMap r i r' i' eA eP eD hr hi hi' (cell r i d) =
      cell r' i' (eD d) := desc_cell ..

include hr in
theorem attachmentDiagram_inverse_old a' :
    eP.symm (r' a') = r (eA.symm a') := by
  apply eP.injective
  simp_all

include hi in
theorem attachmentDiagram_inverse_boundary a' :
    eD.symm (i' a') = i (eA.symm a') := by
  apply eD.injective
  simp_all

def attachmentDiagramHomeomorph (hi₀ : Function.Injective i) : Space r i ≃ₜ Space r' i' where
  toFun := attachmentDiagramMap r i r' i' eA eP eD hr hi hi'
  invFun := attachmentDiagramMap r' i' r i eA.symm eP.symm eD.symm
    (attachmentDiagram_inverse_old r r' eA eP hr)
    (attachmentDiagram_inverse_boundary i i' eA eD hi) hi₀
  left_inv z := by
    obtain ⟨z, rfl⟩ := quotientMap_surjective r i z
    cases z with
    | inl p =>
        change attachmentDiagramMap _ _ _ _ _ _ _ _ _ _
          (attachmentDiagramMap _ _ _ _ _ _ _ _ _ _ (old r i p)) = old r i p
        simp only [attachmentDiagramMap_old, Homeomorph.symm_apply_apply]
    | inr d =>
        change attachmentDiagramMap _ _ _ _ _ _ _ _ _ _
          (attachmentDiagramMap _ _ _ _ _ _ _ _ _ _ (cell r i d)) = cell r i d
        simp only [attachmentDiagramMap_cell, Homeomorph.symm_apply_apply]
  right_inv z := by
    obtain ⟨z, rfl⟩ := quotientMap_surjective r' i' z
    cases z with
    | inl p =>
        change attachmentDiagramMap _ _ _ _ _ _ _ _ _ _
          (attachmentDiagramMap _ _ _ _ _ _ _ _ _ _ (old r' i' p)) = old r' i' p
        simp only [attachmentDiagramMap_old, Homeomorph.apply_symm_apply]
    | inr d =>
        change attachmentDiagramMap _ _ _ _ _ _ _ _ _ _
          (attachmentDiagramMap _ _ _ _ _ _ _ _ _ _ (cell r' i' d)) = cell r' i' d
        simp only [attachmentDiagramMap_cell, Homeomorph.apply_symm_apply]
  continuous_toFun := (attachmentDiagramMap r i r' i' eA eP eD hr hi hi').continuous
  continuous_invFun := (attachmentDiagramMap r' i' r i eA.symm eP.symm eD.symm
    (attachmentDiagram_inverse_old r r' eA eP hr)
    (attachmentDiagram_inverse_boundary i i' eA eD hi) hi₀).continuous

@[simp] theorem attachmentDiagramHomeomorph_old hi₀ p :
    attachmentDiagramHomeomorph r i r' i' eA eP eD hr hi hi' hi₀ (old r i p) =
      old r' i' (eP p) := rfl

@[simp] theorem attachmentDiagramHomeomorph_cell hi₀ d :
    attachmentDiagramHomeomorph r i r' i' eA eP eD hr hi hi' hi₀ (cell r i d) =
      cell r' i' (eD d) := attachmentDiagramMap_cell r i r' i' eA eP eD hr hi hi' d

/-- Change each member of a topological sum by a specified homeomorphism. -/
def sigmaFiberHomeomorph {J : Type u} {X Y : J → Type u}
    [∀ j, TopologicalSpace (X j)] [∀ j, TopologicalSpace (Y j)]
    (e : ∀ j, X j ≃ₜ Y j) : (Σ j, X j) ≃ₜ (Σ j, Y j) where
  toFun z := ⟨z.1, e z.1 z.2⟩
  invFun z := ⟨z.1, (e z.1).symm z.2⟩
  left_inv := by rintro ⟨j, x⟩; simp only [Homeomorph.symm_apply_apply]
  right_inv := by rintro ⟨j, x⟩; simp only [Homeomorph.apply_symm_apply]
  continuous_toFun := continuous_sigma (fun j => continuous_sigmaMk.comp (e j).continuous)
  continuous_invFun := continuous_sigma (fun j => continuous_sigmaMk.comp (e j).symm.continuous)
end

section
open scoped unitInterval Topology
variable {A D X : Type u} [TopologicalSpace A] [TopologicalSpace D] [TopologicalSpace X]
def HasHomotopyExtension (i : A → D) : Prop :=
  ∀ (Z : Type u) [TopologicalSpace Z] (f : C(D, Z)) (H : C(I × A, Z)),
    (∀ a, H (0, a) = f (i a)) →
    ∃ G : C(I × D, Z), (∀ d, G (0, d) = f d) ∧
      ∀ t a, G (t, i a) = H (t, a)

theorem HasHomotopyExtension.homeomorph {A' D' : Type u}
    [TopologicalSpace A'] [TopologicalSpace D'] {i : A → D}
    (h : HasHomotopyExtension i) (e : A ≃ₜ A') (d : D ≃ₜ D')
    (j : A' → D') (hsq : ∀ a, j (e a) = d (i a)) : HasHomotopyExtension j := by
  intro Z _ f H h₀
  let f' := f.comp d.toContinuousMap
  let H' : C(I × A, Z) := H.comp
    ⟨fun ta => (ta.1, e ta.2), continuous_fst.prodMk (e.continuous.comp continuous_snd)⟩
  have h'₀ : ∀ a, H' (0, a) = f' (i a) := by aesop
  obtain ⟨G, hG₀, hGA⟩ := h Z f' H' h'₀
  refine ⟨G.comp ⟨fun td => (td.1, d.symm td.2),
    continuous_fst.prodMk (d.symm.continuous.comp continuous_snd)⟩, ?_, ?_⟩
  · aesop
  · intro t a
    have hs : d.symm (j a) = i (e.symm a) := by
      apply d.injective
      rw [d.apply_symm_apply, ← hsq, e.apply_symm_apply]
    change G (t, d.symm (j a)) = H (t, a)
    rw [hs, hGA]
    exact congrArg (fun b => H (t, b)) (e.apply_symm_apply a)

/-- The boundary of a real normed unit ball has homotopy extension by the
explicit radial cylinder retraction. -/
theorem unitBoundary_hasHomotopyExtension (E : Type u)
    [NormedAddCommGroup E] [NormedSpace ℝ E] :
    HasHomotopyExtension (unitBoundaryInclusion E) := by
  intro Z _ f H h₀
  exact ⟨ballHomotopyExtension f H h₀,
    ballHomotopyExtension_zero f H h₀, ballHomotopyExtension_boundary f H h₀⟩
end

section
open scoped unitInterval Topology
variable {A D P K Z : Type u}
variable [TopologicalSpace A] [TopologicalSpace D] [TopologicalSpace P]
variable [TopologicalSpace K] [TopologicalSpace Z]
def attachmentBaseMap (a : A → P) (i : A → D) (hi : Function.Injective i)
    (e : C(P, K)) : C(Space a i, Space (e ∘ a) i) :=
  desc a i ((⟨old (e ∘ a) i, old_continuous (e ∘ a) i⟩ : C(K, Space (e ∘ a) i)).comp e)
    ⟨cell (e ∘ a) i, cell_continuous (e ∘ a) i⟩
    (fun b => (cell_boundary (e ∘ a) i hi b).symm)


omit [TopologicalSpace A] in
@[simp] theorem attachmentBaseMap_cell (a : A → P) (i : A → D)
    (hi : Function.Injective i) (e : C(P, K)) (d : D) :
    attachmentBaseMap a i hi e (cell a i d) = cell (e ∘ a) i d := by
  unfold attachmentBaseMap
  rw [desc_cell]
  rfl

theorem attachmentBaseMap_comp {Q : Type u} [TopologicalSpace Q]
    (a : A → P) (i : A → D) (hi : Function.Injective i)
    (e : C(P, K)) (g : C(K, Q)) :
    (attachmentBaseMap (e ∘ a) i hi g).comp (attachmentBaseMap a i hi e) =
      attachmentBaseMap a i hi (g.comp e) := by
  apply hom_ext a i
  · aesop
  · intro d
    simp
    exact (attachmentBaseMap_cell a i hi (g.comp e) d).symm

/-- A jointly continuous pasting on the attachment. The target is curried
in the compact time coordinate, so the base need not be locally compact. -/
def attachmentHomotopyPasting (a : A → P) (i : A → D)
    (H : C(I × P, Z)) (G : C(I × D, Z))
    (h : ∀ t b, H (t, a b) = G (t, i b)) : C(I × Space a i, Z) :=
  (desc a i ((H.comp ⟨Prod.swap, continuous_swap⟩).curry)
    ((G.comp ⟨Prod.swap, continuous_swap⟩).curry)
    (fun b => ContinuousMap.ext (fun t => h t b))).uncurry.comp
      ⟨Prod.swap, continuous_swap⟩


@[simp] theorem attachmentHomotopyPasting_cell (a : A → P) (i : A → D)
    (H : C(I × P, Z)) (G : C(I × D, Z))
    (h : ∀ t b, H (t, a b) = G (t, i b)) (t : I) (d : D) :
    attachmentHomotopyPasting a i H G h (t, cell a i d) = G (t, d) := by
  dsimp only [attachmentHomotopyPasting, ContinuousMap.comp_apply,
    ContinuousMap.uncurry_apply, ContinuousMap.coe_mk, Function.uncurry, Prod.swap]
  change desc (Z := C(I, Z)) a i _ _ _ (cell a i d) t = _
  rw [desc_cell]
  rfl
end

section
variable {J K X E : Type u} [TopologicalSpace X]
  [NormedAddCommGroup E]
def sigmaLabelHomeomorph {Y : Type u} [TopologicalSpace Y] (e : J ≃ K) :
    (Σ _ : J, Y) ≃ₜ (Σ _ : K, Y) where
  toFun z := ⟨e z.1, z.2⟩
  invFun z := ⟨e.symm z.1, z.2⟩
  left_inv := by rintro ⟨j, x⟩; simp only [Equiv.symm_apply_apply]
  right_inv := by rintro ⟨j, x⟩; simp only [Equiv.apply_symm_apply]
  continuous_toFun := continuous_sigma (fun j =>
    continuous_sigmaMk (σ := fun _ => Y) (i := e j))
  continuous_invFun := continuous_sigma (fun k =>
    continuous_sigmaMk (σ := fun _ => Y) (i := e.symm k))

def reindexedDiskAttaching (r : C(BoundaryFamily J E, X)) (e : J ≃ K) :
    C(BoundaryFamily K E, X) := r.comp (sigmaLabelHomeomorph e).symm.toContinuousMap

def diskAttachmentReindexHomeomorph (r : C(BoundaryFamily J E, X)) (e : J ≃ K) :
    DiskAttachment r ≃ₜ DiskAttachment (reindexedDiskAttaching r e) :=
  attachmentDiagramHomeomorph r (boundaryFamilyInclusion J E)
    (reindexedDiskAttaching r e) (boundaryFamilyInclusion K E)
    (sigmaLabelHomeomorph (Y := UnitBoundary E) e).toEquiv
    (Homeomorph.refl X) (sigmaLabelHomeomorph (Y := ClosedUnitBall E) e)
    (fun a => by
      change r a = r ((sigmaLabelHomeomorph e).symm (sigmaLabelHomeomorph e a))
      rw [Homeomorph.symm_apply_apply])
    (fun _ => rfl)
    (boundaryFamilyInclusion_isClosedEmbedding K E).injective
    (boundaryFamilyInclusion_isClosedEmbedding J E).injective

@[simp] theorem diskAttachmentReindexHomeomorph_old
    (r : C(BoundaryFamily J E, X)) (e : J ≃ K) (x : X) :
    diskAttachmentReindexHomeomorph r e (old r (boundaryFamilyInclusion J E) x) =
      old (reindexedDiskAttaching r e) (boundaryFamilyInclusion K E) x := rfl

@[simp] theorem diskAttachmentReindexHomeomorph_cell
    (r : C(BoundaryFamily J E, X)) (e : J ≃ K) (d : DiskFamily J E) :
    diskAttachmentReindexHomeomorph r e (cell r (boundaryFamilyInclusion J E) d) =
      cell (reindexedDiskAttaching r e) (boundaryFamilyInclusion K E) ⟨e d.1, d.2⟩ :=
  attachmentDiagramHomeomorph_cell ..
end

section
open scoped unitInterval Topology
variable (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
abbrev FullBallCylinderBoundary :=
  {z : I × ClosedUnitBall E // z.1 = 0 ∨ z.1 = 1 ∨ ‖z.2.val‖ = 1}

def ballCylinderForward (z : ClosedUnitBall (ℝ × E)) : I × ClosedUnitBall E :=
  (⟨(z.val.1 + 1) / 2, by
    have h : |z.val.1| ≤ 1 := by
      simpa using (norm_fst_le z.val).trans z.property
    obtain ⟨hl, hu⟩ := abs_le.mp h
    constructor <;> linarith⟩,
   ⟨z.val.2, (norm_snd_le z.val).trans z.property⟩)

def ballCylinderInverse (z : I × ClosedUnitBall E) : ClosedUnitBall (ℝ × E) :=
  ⟨(2 * (z.1 : ℝ) - 1, z.2.val), by
    rw [Prod.norm_mk, Real.norm_eq_abs]
    apply max_le _ z.2.property
    rw [abs_le]
    have hl := z.1.2.1
    have hu := z.1.2.2
    constructor <;> linarith⟩

/-- The cylinder is literally a ball in the product norm, after rescaling
its interval coordinate from `[-1,1]` to `[0,1]`. -/
def ballCylinderHomeomorph : ClosedUnitBall (ℝ × E) ≃ₜ I × ClosedUnitBall E where
  toFun := ballCylinderForward E
  invFun := ballCylinderInverse E
  left_inv z := by
    apply Subtype.ext
    apply Prod.ext
    · change 2 * ((z.val.1 + 1) / 2) - 1 = z.val.1
      ring
    · rfl
  right_inv z := by
    apply Prod.ext
    · apply Subtype.ext
      change ((2 * (z.1 : ℝ) - 1) + 1) / 2 = (z.1 : ℝ)
      ring
    · rfl
  continuous_toFun := by
    unfold ballCylinderForward
    fun_prop
  continuous_invFun := by
    unfold ballCylinderInverse
    fun_prop

theorem ballCylinderForward_boundary z :
    (ballCylinderHomeomorph E (unitBoundaryInclusion (ℝ × E) z)).1 = 0 ∨
    (ballCylinderHomeomorph E (unitBoundaryInclusion (ℝ × E) z)).1 = 1 ∨
    ‖(ballCylinderHomeomorph E (unitBoundaryInclusion (ℝ × E) z)).2.val‖ = 1 := by
  have he : max |z.val.1| ‖z.val.2‖ = 1 := by aesop
  by_cases hs : ‖z.val.2‖ = 1
  · tauto
  have hf : |z.val.1| = 1 := by grind
  by_cases hz : 0 ≤ z.val.1
  · right
    left
    ext
    change (z.val.1 + 1) / 2 = (1 : ℝ)
    rw [abs_of_nonneg hz] at hf
    linarith
  · left
    ext
    change (z.val.1 + 1) / 2 = (0 : ℝ)
    rw [abs_of_nonpos (le_of_not_ge hz)] at hf
    linarith

theorem ballCylinderInverse_boundary (z : FullBallCylinderBoundary E) :
    ‖((ballCylinderHomeomorph E).symm z.val).val‖ = 1 := by
  apply le_antisymm ((ballCylinderHomeomorph E).symm z.val).property
  change 1 ≤ max ‖2 * (z.val.1 : ℝ) - 1‖ ‖z.val.2.val‖
  rcases z.property with hz | hz | hz
  · simp_all
  · have ht : ‖2 * (z.val.1 : ℝ) - 1‖ = 1 := by norm_num [hz]
    rw [ht]
    exact le_max_left _ _
  · simp_all

/-- The sphere for the product norm is exactly the union of the two ends
and the side boundary of the disk cylinder. -/
def ballCylinderBoundaryHomeomorph : UnitBoundary (ℝ × E) ≃ₜ FullBallCylinderBoundary E where
  toFun z := ⟨ballCylinderHomeomorph E (unitBoundaryInclusion (ℝ × E) z),
    ballCylinderForward_boundary E z⟩
  invFun z := ⟨((ballCylinderHomeomorph E).symm z.val).val,
    ballCylinderInverse_boundary E z⟩
  left_inv z := by
    apply Subtype.ext
    exact congrArg (fun w => w.val)
      ((ballCylinderHomeomorph E).symm_apply_apply
      (unitBoundaryInclusion (ℝ × E) z))
  right_inv z := by
    apply Subtype.ext
    exact (ballCylinderHomeomorph E).apply_symm_apply z.val
  continuous_toFun :=
    ((ballCylinderHomeomorph E).continuous.comp
      (unitBoundaryInclusion (ℝ × E)).continuous).subtype_mk _
  continuous_invFun :=
    (continuous_subtype_val.comp
      ((ballCylinderHomeomorph E).symm.continuous.comp continuous_subtype_val)).subtype_mk _

/-- Relative homotopy extension that also keeps both endpoint disk maps
fixed. This is the geometric input for cancelling a boundary backtrack. -/
theorem fullBallCylinderBoundary_hasHomotopyExtension :
    HasHomotopyExtension (Subtype.val : FullBallCylinderBoundary E → I × ClosedUnitBall E) :=
  (unitBoundary_hasHomotopyExtension (ℝ × E)).homeomorph
    (ballCylinderBoundaryHomeomorph E) (ballCylinderHomeomorph E) Subtype.val
    (fun _ => rfl)
end

section
open scoped unitInterval Topology
variable {D : Type u} [TopologicalSpace D] (S : Set D)
abbrev FullCylinderBoundary :=
  {z : I × D // z.1 = 0 ∨ z.1 = 1 ∨ z.2 ∈ S}

variable {Z : Type v} [TopologicalSpace Z]

def fullCylinderPastingFun (f₀ f₁ : C(D, Z)) (H : C(I × S, Z))
    (z : FullCylinderBoundary S) : Z :=
  if h₀ : z.val.1 = 0 then f₀ z.val.2
  else if h₁ : z.val.1 = 1 then f₁ z.val.2
  else H (z.val.1, ⟨z.val.2, (z.property.resolve_left h₀).resolve_left h₁⟩)

theorem fullCylinderPastingFun_zero (f₀ f₁ : C(D, Z)) (H : C(I × S, Z))
    (z : FullCylinderBoundary S) (hz : z.val.1 = 0) :
    fullCylinderPastingFun S f₀ f₁ H z = f₀ z.val.2 := by
  simp [fullCylinderPastingFun, dif_pos hz]

theorem fullCylinderPastingFun_one (f₀ f₁ : C(D, Z)) (H : C(I × S, Z))
    (z : FullCylinderBoundary S) (hz : z.val.1 = 1) :
    fullCylinderPastingFun S f₀ f₁ H z = f₁ z.val.2 := by simp_all [fullCylinderPastingFun]

theorem fullCylinderPastingFun_side (f₀ f₁ : C(D, Z)) (H : C(I × S, Z))
    (h₀ : ∀ x, H (0, x) = f₀ x.val) (h₁ : ∀ x, H (1, x) = f₁ x.val)
    (z : FullCylinderBoundary S) (hz : z.val.2 ∈ S) :
    fullCylinderPastingFun S f₀ f₁ H z = H (z.val.1, ⟨z.val.2, hz⟩) := by
  by_cases ht₀ : z.val.1 = 0
  · simp_all [fullCylinderPastingFun_zero]
  by_cases ht₁ : z.val.1 = 1
  · simp_all [fullCylinderPastingFun_one]
  simp_all [fullCylinderPastingFun]

/-- Pasting on the full cylinder boundary, with exact formulas on each of
the three closed pieces. -/
def fullCylinderPasting (hS : IsClosed S) (f₀ f₁ : C(D, Z)) (H : C(I × S, Z))
    (h₀ : ∀ x, H (0, x) = f₀ x.val) (h₁ : ∀ x, H (1, x) = f₁ x.val) :
    C(FullCylinderBoundary S, Z) where
  toFun := fullCylinderPastingFun S f₀ f₁ H
  continuous_toFun := by
    let B₀ : Set (FullCylinderBoundary S) := {z | z.val.1 = 0}
    let B₁ : Set (FullCylinderBoundary S) := {z | z.val.1 = 1}
    let C : Set (FullCylinderBoundary S) := {z | z.val.2 ∈ S}
    have hb₀ : IsClosed B₀ := isClosed_eq (by fun_prop) continuous_const
    have hb₁ : IsClosed B₁ := isClosed_eq (by fun_prop) continuous_const
    have hc : IsClosed C := hS.preimage (continuous_snd.comp continuous_subtype_val)
    have hcover : (B₀ ∪ B₁) ∪ C = Set.univ := by
      apply Set.eq_univ_of_forall
      intro z
      rcases z.property with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    have hf₀ : ContinuousOn (fullCylinderPastingFun S f₀ f₁ H) B₀ := by
      apply ((f₀.continuous.comp (continuous_snd.comp continuous_subtype_val)).continuousOn).congr
      exact fun z hz => fullCylinderPastingFun_zero S f₀ f₁ H z hz
    have hf₁ : ContinuousOn (fullCylinderPastingFun S f₀ f₁ H) B₁ := by
      apply ((f₁.continuous.comp (continuous_snd.comp continuous_subtype_val)).continuousOn).congr
      exact fun z hz => fullCylinderPastingFun_one S f₀ f₁ H z hz
    have hh : ContinuousOn (fullCylinderPastingFun S f₀ f₁ H) C := by
      rw [continuousOn_iff_continuous_restrict]
      let k : C(C, I × S) := {
        toFun := fun z => (z.val.val.1, ⟨z.val.val.2, z.property⟩)
        continuous_toFun := by fun_prop }
      have he : C.domRestrict (fullCylinderPastingFun S f₀ f₁ H) = H ∘ k := by
        funext z
        exact fullCylinderPastingFun_side S f₀ f₁ H h₀ h₁ z.val z.property
      rw [he]
      exact H.continuous.comp k.continuous
    rw [← continuousOn_univ, ← hcover]
    exact (hf₀.union_of_isClosed hf₁ hb₀ hb₁).union_of_isClosed hh (hb₀.union hb₁) hc

@[simp] theorem fullCylinderPasting_zero (hS : IsClosed S) (f₀ f₁ : C(D, Z))
    (H : C(I × S, Z)) (h₀ : ∀ x, H (0, x) = f₀ x.val)
    (h₁ : ∀ x, H (1, x) = f₁ x.val) (d : D) :
    fullCylinderPasting S hS f₀ f₁ H h₀ h₁ ⟨(0, d), Or.inl rfl⟩ = f₀ d :=
  fullCylinderPastingFun_zero S f₀ f₁ H _ rfl

@[simp] theorem fullCylinderPasting_one (hS : IsClosed S) (f₀ f₁ : C(D, Z))
    (H : C(I × S, Z)) (h₀ : ∀ x, H (0, x) = f₀ x.val)
    (h₁ : ∀ x, H (1, x) = f₁ x.val) (d : D) :
    fullCylinderPasting S hS f₀ f₁ H h₀ h₁ ⟨(1, d), Or.inr (Or.inl rfl)⟩ = f₁ d :=
  fullCylinderPastingFun_one S f₀ f₁ H _ rfl

@[simp] theorem fullCylinderPasting_side (hS : IsClosed S) (f₀ f₁ : C(D, Z))
    (H : C(I × S, Z)) (h₀ : ∀ x, H (0, x) = f₀ x.val)
    (h₁ : ∀ x, H (1, x) = f₁ x.val) (t : I) (x : S) :
    fullCylinderPasting S hS f₀ f₁ H h₀ h₁
      ⟨(t, x.val), Or.inr (Or.inr x.property)⟩ = H (t, x) :=
  fullCylinderPastingFun_side S f₀ f₁ H h₀ h₁ _ x.property
end

section
open scoped unitInterval Topology
variable {D Z : Type u} [TopologicalSpace D] [TopologicalSpace Z]
theorem homotopyRel_of_boundaryContraction (S : Set D) (hS : IsClosed S)
    (hext : HasHomotopyExtension
      (Subtype.val : FullCylinderBoundary S → I × D))
    {f₀ f₁ : C(D, Z)} (F : f₀.Homotopy f₁)
    (J : C(I × (I × S), Z))
    (hJ₀ : ∀ t a, J (0, (t, a)) = F (t, a.val))
    (hJ₁ : ∀ t a, J (1, (t, a)) = f₀ a.val)
    (hJl : ∀ s a, J (s, (0, a)) = f₀ a.val)
    (hJr : ∀ s a, J (s, (1, a)) = f₁ a.val) :
    f₀.HomotopicRel f₁ S := by
  let P₀ : C(D, C(I, Z)) := {
    toFun := fun d => ContinuousMap.const I (f₀ d)
    continuous_toFun := ContinuousMap.continuous_const'.comp f₀.continuous }
  let P₁ : C(D, C(I, Z)) := {
    toFun := fun d => ContinuousMap.const I (f₁ d)
    continuous_toFun := ContinuousMap.continuous_const'.comp f₁.continuous }
  let PS :=
    (J.comp ⟨fun z => (z.2, z.1), continuous_swap⟩).curry
  have hP₀ : ∀ a, PS (0, a) = P₀ a.val := by aesop
  have hP₁ : ∀ a, PS (1, a) = P₁ a.val := by aesop
  let PB :=
    fullCylinderPasting S hS P₀ P₁ PS hP₀ hP₁
  let HB :=
    PB.uncurry.comp ⟨Prod.swap, continuous_swap⟩
  have hBleft (s : I) (d : D) :
      HB (s, ⟨(0, d), Or.inl rfl⟩) = f₀ d := by
    exact congrArg (fun f => f s)
      (fullCylinderPasting_zero S hS P₀ P₁ PS hP₀ hP₁ d)
  have hBright (s : I) (d : D) :
      HB (s, ⟨(1, d), Or.inr (Or.inl rfl)⟩) = f₁ d := by
    exact congrArg (fun f => f s)
      (fullCylinderPasting_one S hS P₀ P₁ PS hP₀ hP₁ d)
  have hBside (s t : I) (a : S) :
      HB (s, ⟨(t, a.val), Or.inr (Or.inr a.property)⟩) = J (s, (t, a)) := by
    exact congrArg (fun f => f s)
      (fullCylinderPasting_side S hS P₀ P₁ PS hP₀ hP₁ t a)
  have hB₀ : ∀ b, HB (0, b) = F b.val := by
    intro b
    rcases b.property with hb | hb | hb
    · have he : b = ⟨(0, b.val.2), Or.inl rfl⟩ := by
        apply Subtype.ext
        exact Prod.ext hb rfl
      rw [he, hBleft]
      exact (F.apply_zero _).symm
    · have he : b = ⟨(1, b.val.2), Or.inr (Or.inl rfl)⟩ := by
        apply Subtype.ext
        exact Prod.ext hb rfl
      rw [he, hBright]
      exact (F.apply_one _).symm
    · exact (hBside 0 b.val.1 ⟨b.val.2, hb⟩).trans (hJ₀ _ _)
  obtain ⟨G, _, hGB⟩ := hext Z F.toContinuousMap HB hB₀
  refine ⟨{
    toFun := fun td => G (1, td)
    continuous_toFun := G.continuous.comp (continuous_const.prodMk continuous_id)
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }⟩
  all_goals simp_all
end

section
open scoped unitInterval Topology
def backtrackTime (t : I) : I :=
  ⟨min (2 * (t : ℝ)) (2 - 2 * (t : ℝ)),
    ⟨le_min (by linarith [t.2.1]) (by linarith [t.2.2]),
     (le_total (t : ℝ) (1 / 2)).elim (fun h => (min_le_left _ _).trans (by linarith))
       (fun h => (min_le_right _ _).trans (by linarith))⟩⟩

theorem backtrackTime_continuous : Continuous backtrackTime := by unfold backtrackTime; fun_prop

variable {D P : Type u} [TopologicalSpace D] [TopologicalSpace P]

theorem attachingBacktrack_homotopic_id (S : Set D) (hS : IsClosed S)
    (hfull : HasHomotopyExtension (Subtype.val : FullCylinderBoundary S → I × D))
    (a₀ a₁ : C(S, P)) (H : a₀.Homotopy a₁)
    (C : C(Space a₁ Subtype.val, Space a₀ Subtype.val))
    (B : C(Space a₀ Subtype.val, Space a₁ Subtype.val))
    (hCold : ∀ p, C (old a₁ Subtype.val p) = old a₀ Subtype.val p)
    (hBold : ∀ p, B (old a₀ Subtype.val p) = old a₁ Subtype.val p)
    (L₀ : C(I × D, Space a₀ Subtype.val))
    (L₁ : C(I × D, Space a₁ Subtype.val))
    (hL₀zero : ∀ d, L₀ (0, d) = cell a₀ Subtype.val d)
    (hL₁zero : ∀ d, L₁ (0, d) = cell a₁ Subtype.val d)
    (hL₀side : ∀ t a, L₀ (t, a.val) = old a₀ Subtype.val (H (t, a)))
    (hL₁side : ∀ t a, L₁ (t, a.val) = old a₁ Subtype.val (H.symm (t, a)))
    (hCcell : ∀ d, C (cell a₁ Subtype.val d) = L₀ (1, d))
    (hBcell : ∀ d, B (cell a₀ Subtype.val d) = L₁ (1, d)) :
    (C.comp B).Homotopic (ContinuousMap.id (Space a₀ Subtype.val)) := by
  let f₀ : C(D, Space a₀ Subtype.val) := ⟨cell a₀ Subtype.val, cell_continuous _ _⟩
  let fm := C.comp ⟨cell a₁ Subtype.val, cell_continuous _ _⟩
  let f₁ := (C.comp B).comp f₀
  let F : f₀.Homotopy f₁ :=
    ({ toContinuousMap := L₀, map_zero_left := hL₀zero, map_one_left := fun d => (hCcell d).symm } : f₀.Homotopy fm).trans
    ({ toContinuousMap := C.comp L₁, map_zero_left := fun d => congrArg C (hL₁zero d),
       map_one_left := fun d => congrArg C (hBcell d).symm } : fm.Homotopy f₁)
  have hFside (t : I) (a : S) : F (t, a.val) = old a₀ Subtype.val (H (backtrackTime t, a)) := by
    rw [ContinuousMap.Homotopy.trans_apply]; split_ifs with ht
    · change L₀ (_, a.val) = _; rw [hL₀side]
      congr 2; exact Prod.ext (Subtype.ext (min_eq_left (by linarith)).symm) rfl
    · change C (L₁ (_, a.val)) = _; rw [hL₁side, hCold]
      change old a₀ Subtype.val (H (unitInterval.symm _, a)) = _
      congr 2; exact Prod.ext (Subtype.ext (by
        change 1 - (2 * (t : ℝ) - 1) = min (2 * (t : ℝ)) (2 - 2 * (t : ℝ))
        rw [min_eq_right (by linarith)]; ring)) rfl
  let J : C(I × (I × S), Space a₀ Subtype.val) :=
    ⟨fun sta => old a₀ Subtype.val (H (unitInterval.symm sta.1 * backtrackTime sta.2.1, sta.2.2)),
     (old_continuous _ _).comp (H.continuous.comp
       ((Continuous.subtype_mk ((continuous_subtype_val.comp (unitInterval.continuous_symm.comp continuous_fst)).mul
         (continuous_subtype_val.comp (backtrackTime_continuous.comp (continuous_fst.comp continuous_snd)))) _).prodMk
         (continuous_snd.comp continuous_snd)))⟩
  have hcb (a : S) := cell_boundary a₀ Subtype.val Subtype.val_injective a
  have hbt0 : backtrackTime 0 = 0 := Subtype.ext (by norm_num [backtrackTime])
  have hbt1 : backtrackTime 1 = 0 := Subtype.ext (by norm_num [backtrackTime])
  obtain ⟨G⟩ := homotopyRel_of_boundaryContraction S hS hfull F J
    (fun t a => by simpa [J] using (hFside t a).symm)
    (fun t a => by simpa [J, f₀] using (hcb a).symm)
    (fun s a => by simp [J, f₀, hbt0, (hcb a).symm])
    (fun s a => by simp [J, f₁, f₀, hbt1, hcb, hBold, hCold])
  let HOld : C(I × P, Space a₀ Subtype.val) :=
    ⟨fun tp => old a₀ Subtype.val tp.2, (old_continuous _ _).comp continuous_snd⟩
  have hg : ∀ t a, HOld (t, a₀ a) = G (t, a.val) := fun t a => by
    change old a₀ Subtype.val (a₀ a) = G (t, a.val); rw [G.eq_fst t a.property]; exact (hcb a).symm
  refine ⟨ContinuousMap.Homotopy.symm {
    toContinuousMap := attachmentHomotopyPasting a₀ Subtype.val HOld G.toContinuousMap hg
    map_zero_left := fun z => by
      obtain ⟨p | d, rfl⟩ := quotientMap_surjective a₀ Subtype.val z
      · rfl
      · exact (attachmentHomotopyPasting_cell a₀ Subtype.val HOld G.toContinuousMap hg 0 d).trans (G.apply_zero d)
    map_one_left := fun z => by
      obtain ⟨p | d, rfl⟩ := quotientMap_surjective a₀ Subtype.val z
      · exact ((congrArg C (hBold p)).trans (hCold p)).symm
      · exact (attachmentHomotopyPasting_cell a₀ Subtype.val HOld G.toContinuousMap hg 1 d).trans (G.apply_one d) }⟩
end

section
open scoped unitInterval Topology
variable {D P : Type u} [TopologicalSpace D] [TopologicalSpace P]
  (S : Set D) (hext : HasHomotopyExtension (Subtype.val : S → D))
  (a₀ a₁ : C(S, P)) (H : a₀.Homotopy a₁)

include hext in
theorem exists_attachingDiskExtension :
    ∃ L : C(I × D, Space a₀ Subtype.val),
      (∀ d, L (0, d) = cell a₀ Subtype.val d) ∧
      ∀ t a, L (t, a.val) = old a₀ Subtype.val (H (t, a)) :=
  hext (Space a₀ Subtype.val) ⟨cell a₀ Subtype.val, cell_continuous _ _⟩
    ((⟨old a₀ Subtype.val, old_continuous _ _⟩ : C(P, Space a₀ Subtype.val)).comp H.toContinuousMap)
    fun a => by simp [H.apply_zero, cell_boundary]

include a₁ in
def attachingDiskExtension : C(I × D, Space a₀ Subtype.val) :=
  Classical.choose (exists_attachingDiskExtension S hext a₀ a₁ H)

theorem attachingDiskExtension_zero (d : D) :
    attachingDiskExtension S hext a₀ a₁ H (0, d) = cell a₀ Subtype.val d :=
  (Classical.choose_spec (exists_attachingDiskExtension S hext a₀ a₁ H)).1 d

theorem attachingDiskExtension_side (t : I) (a : S) :
    attachingDiskExtension S hext a₀ a₁ H (t, a.val) = old a₀ Subtype.val (H (t, a)) :=
  (Classical.choose_spec (exists_attachingDiskExtension S hext a₀ a₁ H)).2 t a

def attachingBackwardMap : C(Space a₁ Subtype.val, Space a₀ Subtype.val) :=
  desc a₁ Subtype.val ⟨old a₀ Subtype.val, old_continuous _ _⟩
    ((attachingDiskExtension S hext a₀ a₁ H).comp
      ⟨fun d => (1, d), continuous_const.prodMk continuous_id⟩)
    fun a => by
      change old a₀ Subtype.val (a₁ a) = attachingDiskExtension S hext a₀ a₁ H (1, a.val)
      rw [attachingDiskExtension_side, H.apply_one]

@[simp] theorem attachingBackwardMap_old (p : P) :
    attachingBackwardMap S hext a₀ a₁ H (old a₁ Subtype.val p) = old a₀ Subtype.val p := rfl

@[simp] theorem attachingBackwardMap_cell (d : D) :
    attachingBackwardMap S hext a₀ a₁ H (cell a₁ Subtype.val d) =
      attachingDiskExtension S hext a₀ a₁ H (1, d) := by
  unfold attachingBackwardMap; rw [desc_cell]; rfl

omit hext a₀ a₁ H in
def attachingHomotopyEquiv (hS : IsClosed S)
    (hext : HasHomotopyExtension (Subtype.val : S → D))
    (hfull : HasHomotopyExtension (Subtype.val : FullCylinderBoundary S → I × D))
    (a₀ a₁ : C(S, P)) (H : a₀.Homotopy a₁) :
    ContinuousMap.HomotopyEquiv (Space a₀ Subtype.val) (Space a₁ Subtype.val) where
  toFun := attachingBackwardMap S hext a₁ a₀ H.symm
  invFun := attachingBackwardMap S hext a₀ a₁ H
  left_inv := attachingBacktrack_homotopic_id S hS hfull a₀ a₁ H _ _
    (attachingBackwardMap_old S hext a₀ a₁ H)
    (attachingBackwardMap_old S hext a₁ a₀ H.symm)
    (attachingDiskExtension S hext a₀ a₁ H)
    (attachingDiskExtension S hext a₁ a₀ H.symm)
    (attachingDiskExtension_zero S hext a₀ a₁ H)
    (attachingDiskExtension_zero S hext a₁ a₀ H.symm)
    (attachingDiskExtension_side S hext a₀ a₁ H)
    (attachingDiskExtension_side S hext a₁ a₀ H.symm)
    (attachingBackwardMap_cell S hext a₀ a₁ H)
    (attachingBackwardMap_cell S hext a₁ a₀ H.symm)
  right_inv := by
    apply attachingBacktrack_homotopic_id S hS hfull a₁ a₀ H.symm _ _
      (attachingBackwardMap_old S hext a₁ a₀ H.symm)
      (attachingBackwardMap_old S hext a₀ a₁ H)
      (attachingDiskExtension S hext a₁ a₀ H.symm)
      (attachingDiskExtension S hext a₀ a₁ H)
      (attachingDiskExtension_zero S hext a₁ a₀ H.symm)
      (attachingDiskExtension_zero S hext a₀ a₁ H)
      (attachingDiskExtension_side S hext a₁ a₀ H.symm) _
      (attachingBackwardMap_cell S hext a₁ a₀ H.symm)
      (attachingBackwardMap_cell S hext a₀ a₁ H)
    intro t a
    simpa using
      attachingDiskExtension_side S hext a₀ a₁ H t a
end

section
open scoped unitInterval Topology ContinuousMap
variable {D P : Type u} [TopologicalSpace D] [TopologicalSpace P]
  (S : Set D) (a₀ a₁ : C(S, P)) (H : a₀.Homotopy a₁)
  (L₀ : C(I × D, Space a₀ Subtype.val))
  (L₁ : C(I × D, Space a₁ Subtype.val))
  (h₀ : ∀ d, L₀ (0, d) = cell a₀ Subtype.val d)
  (h₁ : ∀ d, L₁ (0, d) = cell a₁ Subtype.val d)
  (hs₀ : ∀ t a, L₀ (t, a.val) = old a₀ Subtype.val (H (t, a)))
  (hs₁ : ∀ t a, L₁ (t, a.val) = old a₁ Subtype.val (H.symm (t, a)))
def chosenAttachingBackward : C(Space a₁ Subtype.val, Space a₀ Subtype.val) :=
  desc a₁ Subtype.val ⟨old a₀ Subtype.val, old_continuous _ _⟩
    (L₀.comp ⟨fun d => (1, d), continuous_const.prodMk continuous_id⟩)
    (fun a => by
      change old a₀ Subtype.val (a₁ a) = L₀ (1, a.val)
      rw [hs₀, H.apply_one])

def chosenAttachingForward : C(Space a₀ Subtype.val, Space a₁ Subtype.val) :=
  desc a₀ Subtype.val ⟨old a₁ Subtype.val, old_continuous _ _⟩
    (L₁.comp ⟨fun d => (1, d), continuous_const.prodMk continuous_id⟩)
    (fun a => by
      change old a₁ Subtype.val (a₀ a) = L₁ (1, a.val)
      rw [hs₁, H.symm.apply_one])

@[simp] theorem chosenAttachingBackward_cell (d : D) :
    chosenAttachingBackward S a₀ a₁ H L₀ hs₀ (cell a₁ Subtype.val d) = L₀ (1, d) := by
  unfold chosenAttachingBackward
  rw [desc_cell]
  rfl

@[simp] theorem chosenAttachingForward_cell (d : D) :
    chosenAttachingForward S a₀ a₁ H L₁ hs₁ (cell a₀ Subtype.val d) = L₁ (1, d) := by
  unfold chosenAttachingForward
  rw [desc_cell]
  rfl

def attachingHomotopyEquivOfExtensions (hS : IsClosed S)
    (hfull : HasHomotopyExtension (Subtype.val : FullCylinderBoundary S → I × D)) :
    Space a₀ Subtype.val ≃ₕ Space a₁ Subtype.val where
  toFun := chosenAttachingForward S a₀ a₁ H L₁ hs₁
  invFun := chosenAttachingBackward S a₀ a₁ H L₀ hs₀
  left_inv := attachingBacktrack_homotopic_id S hS hfull a₀ a₁ H _ _
    (fun _ => rfl) (fun _ => rfl) L₀ L₁ h₀ h₁ hs₀ hs₁
    (chosenAttachingBackward_cell S a₀ a₁ H L₀ hs₀)
    (chosenAttachingForward_cell S a₀ a₁ H L₁ hs₁)
  right_inv := by
    apply attachingBacktrack_homotopic_id S hS hfull a₁ a₀ H.symm _ _
      (fun _ => rfl) (fun _ => rfl) L₁ L₀ h₁ h₀ hs₁ _
      (chosenAttachingForward_cell S a₀ a₁ H L₁ hs₁)
      (chosenAttachingBackward_cell S a₀ a₁ H L₀ hs₀)
    intro t a
    simpa using hs₀ t a
end

section
open scoped unitInterval Topology
variable {D P K : Type u} [TopologicalSpace D] [TopologicalSpace P] [TopologicalSpace K]
def attachmentBaseMapEquivOfHomotopicId (S : Set D) (hS : IsClosed S)
    (hext : HasHomotopyExtension (Subtype.val : S → D))
    (hfull : HasHomotopyExtension (Subtype.val : FullCylinderBoundary S → I × D))
    (a : C(S, P)) (h : C(P, P))
    (H : ContinuousMap.Homotopy (ContinuousMap.id P) h) :
    ContinuousMap.HomotopyEquiv (Space a Subtype.val) (Space (h ∘ a) Subtype.val) := by
  let Hatt : a.Homotopy (h.comp a) := H.compContinuousMap a
  let C := (attachingHomotopyEquiv S hS hext hfull a (h.comp a) Hatt).symm
  let F := attachmentBaseMap a Subtype.val Subtype.val_injective h
  let L := attachingDiskExtension S hext a (h.comp a) Hatt
  let HOld : C(I × P, Space a Subtype.val) :=
    ⟨fun tp => old a Subtype.val (H tp), (old_continuous _ _).comp H.continuous⟩
  have hcompat : ∀ t b, HOld (t, a b) = L (t, b.val) := by
    intro t b
    exact (attachingDiskExtension_side S hext a (h.comp a) Hatt t b).symm
  let T := attachmentHomotopyPasting a Subtype.val HOld L hcompat
  have HT : ContinuousMap.Homotopy (ContinuousMap.id (Space a Subtype.val))
      (C.toFun.comp F) := {
    toContinuousMap := T
    map_zero_left := by
      intro z
      obtain ⟨w, rfl⟩ := quotientMap_surjective a Subtype.val z
      cases w with
      | inl p => exact congrArg (old a Subtype.val) (H.apply_zero p)
      | inr d =>
        exact (attachmentHomotopyPasting_cell a Subtype.val HOld L hcompat 0 d).trans
          (attachingDiskExtension_zero S hext a (h.comp a) Hatt d)
    map_one_left := by
      intro z
      obtain ⟨w, rfl⟩ := quotientMap_surjective a Subtype.val z
      cases w with
      | inl p =>
        change old a Subtype.val (H (1, p)) = old a Subtype.val (h p)
        exact congrArg (old a Subtype.val) (H.apply_one p)
      | inr d =>
        change T (1, cell a Subtype.val d) =
          attachingBackwardMap S hext a (h.comp a) Hatt (F (cell a Subtype.val d))
        rw [attachmentHomotopyPasting_cell, attachmentBaseMap_cell]
        exact (attachingBackwardMap_cell S hext a (h.comp a) Hatt d).symm }
  exact ContinuousMap.HomotopyEquiv.ofHomotopicSection C F ⟨HT.symm⟩


/-- Change of the base by an actual homotopy equivalence induces an actual
homotopy equivalence on the attached spaces. Its forward map is precisely
the universal pushout map extending the original base map and disk maps. -/
def attachmentBaseChangeHomotopyEquiv (S : Set D) (hS : IsClosed S)
    (hext : HasHomotopyExtension (Subtype.val : S → D))
    (hfull : HasHomotopyExtension (Subtype.val : FullCylinderBoundary S → I × D))
    (a : C(S, P)) (e : ContinuousMap.HomotopyEquiv P K) :
    ContinuousMap.HomotopyEquiv (Space a Subtype.val) (Space (e.toFun ∘ a) Subtype.val) := by
  let f := attachmentBaseMap a Subtype.val Subtype.val_injective e.toFun
  let g := attachmentBaseMap (e.toFun ∘ a) Subtype.val Subtype.val_injective e.invFun
  let h := attachmentBaseMap (e.invFun ∘ e.toFun ∘ a) Subtype.val
    Subtype.val_injective e.toFun
  let E := attachmentBaseMapEquivOfHomotopicId S hS hext hfull a
    (e.invFun.comp e.toFun) (Classical.choice e.left_inv).symm
  let D := attachmentBaseMapEquivOfHomotopicId S hS hext hfull (e.toFun.comp a)
    (e.toFun.comp e.invFun) (Classical.choice e.right_inv).symm
  have hE : E.toFun = g.comp f :=
    (attachmentBaseMap_comp a Subtype.val Subtype.val_injective e.toFun e.invFun).symm
  have hD : D.toFun = h.comp g :=
    (attachmentBaseMap_comp (e.toFun ∘ a) Subtype.val
      Subtype.val_injective e.invFun e.toFun).symm
  exact ContinuousMap.HomotopyEquiv.twoOfSixLeft f g h E hE D hD

@[simp] theorem attachmentBaseChangeHomotopyEquiv_toFun (S : Set D) (hS : IsClosed S)
    (hext : HasHomotopyExtension (Subtype.val : S → D))
    (hfull : HasHomotopyExtension (Subtype.val : FullCylinderBoundary S → I × D))
    (a : C(S, P)) (e : ContinuousMap.HomotopyEquiv P K) :
    (attachmentBaseChangeHomotopyEquiv S hS hext hfull a e).toFun =
      attachmentBaseMap a Subtype.val Subtype.val_injective e.toFun := rfl
end

section
open Topology
open scoped unitInterval Topology
variable {A X D : Type u} [TopologicalSpace X] [TopologicalSpace D]
theorem attachmentQuotientMap_isQuotientMap (r : A → X) (i : A → D) :
    IsQuotientMap (quotientMap r i) :=
  ⟨⟨rfl⟩, quotientMap_surjective r i⟩

/-- Injectivity of the attaching map keeps the entire disk embedded,
including its boundary. -/
theorem attachmentCell_injective (r : A → X) (i : A → D) (hr : Function.Injective r) :
    Function.Injective (cell r i) := by
  intro d e h
  by_cases hd : d ∈ Set.range i
  · by_cases he : e ∈ Set.range i
    · simp only [cell, dif_pos hd, dif_pos he] at h
      have ha := hr (Sum.inl.inj h)
      exact (Classical.choose_spec hd).symm.trans ((congrArg i ha).trans (Classical.choose_spec he))
    · simp_all [cell]
  · by_cases he : e ∈ Set.range i
    · simp_all [cell]
    · simp only [cell, dif_neg hd, dif_neg he] at h
      exact congrArg Subtype.val (Sum.inr.inj h)

theorem attachmentCell_mem_old_iff (r : A → X) (i : A → D) d :
    cell r i d ∈ Set.range (old r i) ↔ d ∈ Set.range i := by
  by_cases hd : d ∈ Set.range i
  · simp only [cell, dif_pos hd]
    exact iff_of_true ⟨r (Classical.choose hd), rfl⟩ hd
  · constructor
    · rintro ⟨x, hx⟩
      rw [cell_of_not_mem r i d hd] at hx
      exact (Sum.inl_ne_inr hx).elim
    · tauto

abbrev PointAttachment (x : X) (d : D) :=
  Space (fun _ : PUnit => x) (fun _ : PUnit => d)

def pointOld (x : X) (d : D) : C(X, PointAttachment x d) :=
  ⟨old (fun _ : PUnit => x) (fun _ : PUnit => d), old_continuous _ _⟩

def pointCell (x : X) (d : D) : C(D, PointAttachment x d) :=
  ⟨cell (fun _ : PUnit => x) (fun _ : PUnit => d), cell_continuous _ _⟩

theorem pointCell_injective (x : X) (d : D) : Function.Injective (pointCell x d) :=
  attachmentCell_injective (fun _ => x) (fun _ => d)
    (fun _ _ _ => Subsingleton.elim _ _)

@[simp] theorem pointCell_mark (x : X) (d : D) : pointCell x d d = pointOld x d x :=
  cell_boundary (fun _ => x) (fun _ => d)
    (fun _ _ _ => Subsingleton.elim _ _) PUnit.unit

theorem pointCell_mem_old_iff (x : X) (d c : D) :
    pointCell x d c ∈ Set.range (pointOld x d) ↔ c = d := by
  erw [attachmentCell_mem_old_iff]
  simp_all

def pointProjection (x : X) (d : D) : C(PointAttachment x d, X) :=
  desc (fun _ : PUnit => x) (fun _ : PUnit => d)
    (ContinuousMap.id X) (ContinuousMap.const D x) (fun _ => rfl)


@[simp] theorem pointProjection_cell (x : X) (d c : D) :
    pointProjection x d (pointCell x d c) = x := desc_cell ..

def pointAttachmentContraction (x : X) (d : D)
    (H : (ContinuousMap.const D d).Homotopy (ContinuousMap.id D))
    (hfix : ∀ t, H (t, d) = d) :
    ((pointOld x d).comp (pointProjection x d)).Homotopy (ContinuousMap.id (PointAttachment x d)) := by
  let F : C(I × X, PointAttachment x d) := (pointOld x d).comp ⟨Prod.snd, continuous_snd⟩
  let G : C(I × D, PointAttachment x d) := (pointCell x d).comp H.toContinuousMap
  have hbd : ∀ t (a : PUnit), F (t, x) = G (t, d) := by
    intro t _a
    change pointOld x d x = pointCell x d (H (t, d))
    rw [hfix, pointCell_mark]
  let L := attachmentHomotopyPasting (fun _ : PUnit => x) (fun _ : PUnit => d) F G hbd
  refine { toContinuousMap := L, map_zero_left := ?_, map_one_left := ?_ }
  · intro z
    obtain ⟨z, rfl⟩ := quotientMap_surjective (fun _ : PUnit => x) (fun _ : PUnit => d) z
    cases z with
    | inl y => rfl
    | inr c =>
        change attachmentHomotopyPasting _ _ F G hbd (0, cell _ _ c) =
          pointOld x d (pointProjection x d (pointCell x d c))
        rw [attachmentHomotopyPasting_cell, pointProjection_cell]
        exact (congrArg (pointCell x d) (H.apply_zero c)).trans (pointCell_mark x d)
  · intro z
    obtain ⟨z, rfl⟩ := quotientMap_surjective (fun _ : PUnit => x) (fun _ : PUnit => d) z
    cases z with
    | inl y => rfl
    | inr c =>
        change attachmentHomotopyPasting _ _ F G hbd (1, cell _ _ c) = pointCell x d c
        rw [attachmentHomotopyPasting_cell]
        change pointCell x d (H (1, c)) = pointCell x d c
        exact congrArg (pointCell x d) (H.apply_one c)

def pointAttachmentOldHomotopyEquiv (x : X) (d : D)
    (H : (ContinuousMap.const D d).Homotopy (ContinuousMap.id D))
    (hfix : ∀ t, H (t, d) = d) : ContinuousMap.HomotopyEquiv X (PointAttachment x d) where
  toFun := pointOld x d
  invFun := pointProjection x d
  left_inv := ⟨ContinuousMap.Homotopy.refl (ContinuousMap.id X)⟩
  right_inv := ⟨pointAttachmentContraction x d H hfix⟩

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

def closedBallFromPointHomotopy d :
    (ContinuousMap.const (ClosedUnitBall E) d).Homotopy (ContinuousMap.id (ClosedUnitBall E)) where
  toFun tx := ⟨(1 - (tx.1 : ℝ)) • d.val + (tx.1 : ℝ) • tx.2.val, by
    calc
      ‖(1 - (tx.1 : ℝ)) • d.val + (tx.1 : ℝ) • tx.2.val‖ ≤
          ‖(1 - (tx.1 : ℝ)) • d.val‖ + ‖(tx.1 : ℝ) • tx.2.val‖ := norm_add_le _ _
      _ = (1 - (tx.1 : ℝ)) * ‖d.val‖ + (tx.1 : ℝ) * ‖tx.2.val‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr tx.1.property.2),
          Real.norm_of_nonneg tx.1.property.1]
      _ ≤ (1 - (tx.1 : ℝ)) * 1 + (tx.1 : ℝ) * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left d.property (sub_nonneg.mpr tx.1.property.2))
          (mul_le_mul_of_nonneg_left tx.2.property tx.1.property.1)
      _ = 1 := by ring⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul continuous_const).add
      ((continuous_subtype_val.comp continuous_fst).smul (continuous_subtype_val.comp continuous_snd))
  map_zero_left x := Subtype.ext (by simp)
  map_one_left x := Subtype.ext (by simp)

theorem closedBallFromPointHomotopy_fixed (d : ClosedUnitBall E) (t : I) :
    closedBallFromPointHomotopy d (t, d) = d := by
  ext
  change (1 - (t : ℝ)) • d.val + (t : ℝ) • d.val = d.val
  rw [← add_smul, sub_add_cancel, one_smul]

def pointBallAttachmentHomotopyEquiv (x : X) (d : ClosedUnitBall E) :
    ContinuousMap.HomotopyEquiv X (PointAttachment x d) :=
  pointAttachmentOldHomotopyEquiv x d (closedBallFromPointHomotopy d)
    (closedBallFromPointHomotopy_fixed d)
end

section
open Topology
open scoped Topology
variable {A D P K X : Type u}
  [TopologicalSpace D] [TopologicalSpace P] [TopologicalSpace K] [TopologicalSpace X]
theorem attachmentBaseMap_injective (r : A → P) (i : A → D) (hi : Function.Injective i)
    (e : C(P, K)) (he : Function.Injective e) :
    Function.Injective (attachmentBaseMap r i hi e) := by
  rintro (p | d) (q | u) h
  · exact congrArg Sum.inl (he (Sum.inl.inj h))
  · change Sum.inl (e p) = cell (e ∘ r) i u.val at h
    rw [cell_of_not_mem _ _ _ u.property] at h
    exact (Sum.inl_ne_inr h).elim
  · change cell (e ∘ r) i d.val = Sum.inl (e q) at h
    rw [cell_of_not_mem _ _ _ d.property] at h
    exact (Sum.inr_ne_inl h).elim
  · change cell (e ∘ r) i d.val = cell (e ∘ r) i u.val at h
    rw [cell_of_not_mem _ _ _ d.property, cell_of_not_mem _ _ _ u.property] at h
    exact congrArg Sum.inr (Sum.inr.inj h)

abbrev SingletonAttachment (i : A → D) := Space (fun _ : A => (PUnit.unit : PUnit)) i

def singletonAttachmentPoint (i : A → D) : SingletonAttachment i :=
  old (fun _ : A => (PUnit.unit : PUnit)) i PUnit.unit

def singletonAttachmentInto (x : X) (i : A → D) (hi : Function.Injective i) :
    C(SingletonAttachment i, Space (fun _ : A => x) i) :=
  attachmentBaseMap (fun _ : A => (PUnit.unit : PUnit)) i hi (ContinuousMap.const PUnit x)



@[simp] theorem singletonAttachmentInto_cell (x : X) (i : A → D) (hi : Function.Injective i) (d : D) :
    singletonAttachmentInto x i hi (cell (fun _ => (PUnit.unit : PUnit)) i d) =
      cell (fun _ => x) i d := attachmentBaseMap_cell ..

theorem singletonAttachmentInto_mem_old_iff (x : X) (i : A → D) (hi : Function.Injective i)
    (z : SingletonAttachment i) :
    singletonAttachmentInto x i hi z ∈ Set.range (old (fun _ => x) i) ↔
      z = singletonAttachmentPoint i := by
  rcases z with p | d
  · tauto
  · constructor
    · rintro ⟨y, hy⟩
      change Sum.inl y = cell (fun _ => x) i d.val at hy
      rw [cell_of_not_mem _ _ _ d.property] at hy
      exact (Sum.inl_ne_inr hy).elim
    · tauto

theorem singletonAttachment_piece_isQuotientMap (x : X) (i : A → D) (hi : Function.Injective i) :
    IsQuotientMap (Sum.elim (old (fun _ => x) i) (singletonAttachmentInto x i hi)) := by
  let F : C(X ⊕ D, X ⊕ SingletonAttachment i) :=
    ⟨Sum.elim Sum.inl (fun d => Sum.inr (cell (fun _ => (PUnit.unit : PUnit)) i d)),
      continuous_inl.sumElim (continuous_inr.comp (cell_continuous _ _))⟩
  let Q : C(X ⊕ SingletonAttachment i, Space (fun _ => x) i) :=
    ⟨Sum.elim (old (fun _ => x) i) (singletonAttachmentInto x i hi),
      (old_continuous _ _).sumElim (singletonAttachmentInto x i hi).continuous⟩
  have hf : Q ∘ F = quotientMap (fun _ => x) i := by aesop
  apply IsQuotientMap.of_comp F.continuous Q.continuous
  rw [hf]
  exact attachmentQuotientMap_isQuotientMap _ _

def pointAttachmentBaseChangeHomeomorph (x : X) (i : A → D) (hi : Function.Injective i) :
    PointAttachment x (singletonAttachmentPoint i) ≃ₜ Space (fun _ : A => x) i :=
  attachmentQuotientHomeomorph (fun _ : PUnit => x) (fun _ : PUnit => singletonAttachmentPoint i)
    ⟨old (fun _ : A => x) i, old_continuous _ _⟩ (singletonAttachmentInto x i hi)
    (fun _ => rfl) (old_injective _ _)
    (fun z => by
      change singletonAttachmentInto x i hi z ∈ Set.range (old (fun _ : A => x) i) ↔
        z ∈ Set.range (fun _ : PUnit.{u + 1} => singletonAttachmentPoint i)
      rw [singletonAttachmentInto_mem_old_iff x i hi]
      constructor
      · exact fun hz => ⟨PUnit.unit, hz.symm⟩
      · rintro ⟨a, ha⟩
        exact ha.symm)
    (fun _ _ _ _ h => (fun x i hi => attachmentBaseMap_injective _ _ hi _ (fun _ _ _ => Subsingleton.elim _ _)) x i hi h)
    (singletonAttachment_piece_isQuotientMap x i hi)

@[simp] theorem pointAttachmentBaseChangeHomeomorph_old
    (x : X) (i : A → D) (hi : Function.Injective i) (y : X) :
    pointAttachmentBaseChangeHomeomorph x i hi (pointOld x (singletonAttachmentPoint i) y) =
      old (fun _ => x) i y := attachmentQuotientHomeomorph_old ..

@[simp] theorem pointAttachmentBaseChangeHomeomorph_cell
    (x : X) (i : A → D) (hi : Function.Injective i) (y : SingletonAttachment i) :
    pointAttachmentBaseChangeHomeomorph x i hi (pointCell x (singletonAttachmentPoint i) y) =
      singletonAttachmentInto x i hi y := attachmentQuotientHomeomorph_cell ..

def sigmaSingletonHomeomorph (Y : Type u) [TopologicalSpace Y] :
    (Σ _ : PUnit.{u + 1}, Y) ≃ₜ Y where
  toFun z := z.2
  invFun y := ⟨PUnit.unit, y⟩
  left_inv := by rintro ⟨u, y⟩; cases u; rfl
  right_inv _ := rfl
  continuous_toFun := continuous_sigma (fun _ => continuous_id)
  continuous_invFun := continuous_sigmaMk (σ := fun _ : PUnit.{u + 1} => Y) (i := PUnit.unit)

variable {E : Type u} [NormedAddCommGroup E]

def singletonDiskAttaching (r : C(UnitBoundary E, X)) : C(BoundaryFamily PUnit E, X) :=
  r.comp (sigmaSingletonHomeomorph (UnitBoundary E)).toContinuousMap

def singletonDiskAttachmentHomeomorph (r : C(UnitBoundary E, X)) :
    DiskAttachment (singletonDiskAttaching r) ≃ₜ Space r (unitBoundaryInclusion E) :=
  attachmentDiagramHomeomorph (singletonDiskAttaching r) (boundaryFamilyInclusion PUnit E)
    r (unitBoundaryInclusion E) (sigmaSingletonHomeomorph (UnitBoundary E)).toEquiv
    (Homeomorph.refl X) (sigmaSingletonHomeomorph (ClosedUnitBall E))
    (fun _ => rfl) (fun _ => rfl)
    (fun _ _ h => Subtype.ext (congrArg (fun z : ClosedUnitBall E => z.val) h))
    (boundaryFamilyInclusion_isClosedEmbedding PUnit E).injective

@[simp] theorem singletonDiskAttachmentHomeomorph_old (r : C(UnitBoundary E, X)) (x : X) :
    singletonDiskAttachmentHomeomorph r (old (singletonDiskAttaching r) (boundaryFamilyInclusion PUnit E) x) =
      old r (unitBoundaryInclusion E) x := rfl
end

section
open Topology
open scoped Topology
variable {X C S D : Type u} [TopologicalSpace X] [TopologicalSpace C]
  [TopologicalSpace S] [TopologicalSpace D]
  (x : X) (c : C) (b : S ≃ₜ C) (i : C(S, D)) (hi : Function.Injective i)
def pointFillAttaching : C(S, PointAttachment x c) := (pointCell x c).comp b.toContinuousMap

abbrev FilledPointAttachment := Space (pointFillAttaching x c b) i

def pointFillBase : C(X, FilledPointAttachment x c b i) :=
  (⟨old (pointFillAttaching x c b) i, old_continuous _ _⟩ :
    C(PointAttachment x c, _)).comp (pointOld x c)

def pointFillDisk : C(D, FilledPointAttachment x c b i) :=
  ⟨cell (pointFillAttaching x c b) i, cell_continuous _ _⟩

include hi in
theorem pointFillDisk_boundary a :
    pointFillDisk x c b i (i a) = old (pointFillAttaching x c b) i (pointCell x c (b a)) :=
  cell_boundary _ _ hi a

include hi in
theorem pointFillDisk_circle y :
    pointFillDisk x c b i (i (b.symm y)) = old (pointFillAttaching x c b) i (pointCell x c y) := by simp_all [pointFillDisk_boundary, Homeomorph.apply_symm_apply]

include hi in
theorem pointFillDisk_mark :
    pointFillDisk x c b i (i (b.symm c)) = pointFillBase x c b i x := by
  rw [pointFillDisk_circle x c b i hi, pointCell_mark]
  rfl



include hi in
theorem pointFillDisk_mem_base_iff d :
    pointFillDisk x c b i d ∈ Set.range (pointFillBase x c b i) ↔ d = i (b.symm c) := by
  have hrange : Set.range (pointFillBase x c b i) =
      old (pointFillAttaching x c b) i '' Set.range (pointOld x c) := by
    ext z
    constructor
    · aesop
    · aesop
  rw [hrange]
  change d ∈ cell (pointFillAttaching x c b) i ⁻¹'
    (old (pointFillAttaching x c b) i '' Set.range (pointOld x c)) ↔ _
  rw [cell_preimage_old_image _ _ hi]
  constructor
  · rintro ⟨a, ha, had⟩
    have hac := (pointCell_mem_old_iff x c (b a)).mp ha
    have he := b.injective (hac.trans (b.apply_symm_apply c).symm)
    exact had.symm.trans (congrArg i he)
  · intro hd
    refine ⟨b.symm c, ?_, hd.symm⟩
    apply (pointCell_mem_old_iff x c (b (b.symm c))).mpr
    exact b.apply_symm_apply c

include hi in
theorem pointFill_piece_isQuotientMap :
    IsQuotientMap (Sum.elim (pointFillBase x c b i) (pointFillDisk x c b i)) := by
  apply isQuotientMap_iff_isClosed.mpr
  constructor
  · intro z
    obtain ⟨z, rfl⟩ := quotientMap_surjective (pointFillAttaching x c b) i z
    cases z with
    | inl y =>
        obtain ⟨y, rfl⟩ := quotientMap_surjective (fun _ => x) (fun _ => c) y
        cases y with
        | inl t => tauto
        | inr a => exact ⟨Sum.inr (i (b.symm a)), pointFillDisk_circle x c b i hi a⟩
    | inr d => aesop
  · intro T
    constructor
    · exact fun hT => hT.preimage ((pointFillBase x c b i).continuous.sumElim
        (pointFillDisk x c b i).continuous)
    · intro hT
      have hX := hT.preimage (continuous_inl : Continuous (Sum.inl : X → X ⊕ D))
      have hD := hT.preimage (continuous_inr : Continuous (Sum.inr : D → X ⊕ D))
      apply isClosed_coinduced.mpr
      apply isClosed_sum_iff.mpr
      constructor
      · change IsClosed ((old (pointFillAttaching x c b) i) ⁻¹' T)
        apply isClosed_coinduced.mpr
        apply isClosed_sum_iff.mpr
        constructor
        · exact hX
        · have hc := hD.preimage (i.continuous.comp b.symm.continuous)
          convert hc using 1
          ext y
          exact iff_of_eq (congrArg (fun z => z ∈ T) (pointFillDisk_circle x c b i hi y).symm)
      · exact hD

/-- The two-stage pointed-boundary filling is literally a disk attached
at one point, with exact base and disk formulas. -/
def pointAttachmentFillingHomeomorph :
    PointAttachment x (i (b.symm c)) ≃ₜ FilledPointAttachment x c b i :=
  attachmentQuotientHomeomorph (fun _ : PUnit => x) (fun _ : PUnit => i (b.symm c))
    (pointFillBase x c b i) (pointFillDisk x c b i)
    (fun _ => (pointFillDisk_mark x c b i hi).symm)
    ((fun x c b i => (old_injective _ _).comp (old_injective _ _)) x c b i)
    (fun d => by
      rw [pointFillDisk_mem_base_iff x c b i hi]
      constructor
      · exact fun hd => ⟨PUnit.unit, hd.symm⟩
      · rintro ⟨a, ha⟩
        exact ha.symm)
    (fun _ _ _ _ h => (attachmentCell_injective _ _ ((pointCell_injective x c).comp b.injective)) h)
    (pointFill_piece_isQuotientMap x c b i hi)

@[simp] theorem pointAttachmentFillingHomeomorph_old y :
    pointAttachmentFillingHomeomorph x c b i hi (pointOld x (i (b.symm c)) y) =
      pointFillBase x c b i y := attachmentQuotientHomeomorph_old ..


variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

def pointBoundaryFillingHomotopyEquiv (b : UnitBoundary E ≃ₜ C) :
    ContinuousMap.HomotopyEquiv X
      (FilledPointAttachment x c b (unitBoundaryInclusion E)) :=
  (pointBallAttachmentHomotopyEquiv x (unitBoundaryInclusion E (b.symm c))).trans
    (pointAttachmentFillingHomeomorph x c b (unitBoundaryInclusion E)
      (fun _ _ h => Subtype.ext (congrArg (fun z : ClosedUnitBall E => z.val) h))).toHomotopyEquiv

@[simp] theorem pointBoundaryFillingHomotopyEquiv_old b y :
    pointBoundaryFillingHomotopyEquiv x c b y = pointFillBase x c b (unitBoundaryInclusion E) y :=
  pointAttachmentFillingHomeomorph_old ..
end

section
open scoped unitInterval Topology
variable {J : Type u} {D : J → Type u} [∀ j, TopologicalSpace (D j)]
def sigmaCylinderHomeomorph : (Σ j, I × D j) ≃ₜ I × (Σ j, D j) where
  toFun z := (z.2.1, ⟨z.1, z.2.2⟩)
  invFun z := ⟨z.2.1, (z.1, z.2.2)⟩
  left_inv z := by cases z; rfl
  right_inv z := by cases z with | mk t d => cases d; rfl
  continuous_toFun := continuous_sigma (fun _ =>
    continuous_fst.prodMk (continuous_sigmaMk.comp continuous_snd))
  continuous_invFun := by
    let swapFibres : (Σ j, D j × I) → Σ j, I × D j := fun z => ⟨z.1, (z.2.2, z.2.1)⟩
    have hs : Continuous swapFibres := continuous_sigma (fun _ =>
      continuous_sigmaMk.comp continuous_swap)
    exact hs.comp ((Homeomorph.sigmaProdDistrib (X := D) (Y := I)).continuous.comp continuous_swap)

def SigmaSubspace (S : ∀ j, Set (D j)) : Set (Σ j, D j) := {d | d.2 ∈ S d.1}

theorem sigmaSubspace_isClosed (S : ∀ j, Set (D j)) (hS : ∀ j, IsClosed (S j)) :
    IsClosed (SigmaSubspace S) :=
  isClosed_sigma_iff.mpr hS

theorem sigmaSubspace_hasHomotopyExtension S
    (h : ∀ j, HasHomotopyExtension (Subtype.val : S j → D j)) :
    HasHomotopyExtension (Subtype.val : SigmaSubspace S → Σ j, D j) := by
  intro Z _ f H h₀
  have hex (j : J) : ∃ G : C(I × D j, Z),
      (∀ d, G (0, d) = f ⟨j, d⟩) ∧
      ∀ (t : I) (a : S j), G (t, a.val) = H (t, ⟨⟨j, a.val⟩, a.property⟩) := by
    let k : C(S j, SigmaSubspace S) :=
      ⟨fun a => ⟨⟨j, a.val⟩, a.property⟩,
        (continuous_sigmaMk.comp continuous_subtype_val).subtype_mk _⟩
    exact h j Z (f.comp ⟨Sigma.mk j, continuous_sigmaMk⟩)
      (H.comp ⟨fun ta => (ta.1, k ta.2),
        continuous_fst.prodMk (k.continuous.comp continuous_snd)⟩)
      (fun a => h₀ (k a))
  choose G hG₀ hGA using hex
  let F : C((Σ j, D j), C(I, Z)) := {
    toFun := fun d => ((G d.1).comp ⟨Prod.swap, continuous_swap⟩).curry d.2
    continuous_toFun := continuous_sigma (fun j =>
      ((G j).comp ⟨Prod.swap, continuous_swap⟩).curry.continuous) }
  let L := F.uncurry.comp ⟨Prod.swap, continuous_swap⟩
  refine ⟨L, ?_, ?_⟩
  · tauto
  · aesop

theorem sigmaFullCylinder_hasHomotopyExtension S
    (h : ∀ j, HasHomotopyExtension
      (Subtype.val : FullCylinderBoundary (S j) → I × D j)) :
    HasHomotopyExtension
      (Subtype.val : FullCylinderBoundary (SigmaSubspace S) → I × (Σ j, D j)) := by
  intro Z _ f H h₀
  have hex (j : J) : ∃ G : C(I × (I × D j), Z),
      (∀ td, G (0, td) = f (td.1, ⟨j, td.2⟩)) ∧
      ∀ (s : I) (b : FullCylinderBoundary (S j)),
        G (s, b.val) = H (s, ⟨(b.val.1, ⟨j, b.val.2⟩), b.property⟩) := by
    let k : C(I × D j, I × (Σ j, D j)) :=
      ⟨fun td => (td.1, ⟨j, td.2⟩),
        continuous_fst.prodMk (continuous_sigmaMk.comp continuous_snd)⟩
    let kb : C(FullCylinderBoundary (S j), FullCylinderBoundary (SigmaSubspace S)) :=
      ⟨fun b => ⟨k b.val, b.property⟩, (k.continuous.comp continuous_subtype_val).subtype_mk _⟩
    exact h j Z (f.comp k)
      (H.comp ⟨fun sb => (sb.1, kb sb.2),
        continuous_fst.prodMk (kb.continuous.comp continuous_snd)⟩)
      (fun b => h₀ (kb b))
  choose G hG₀ hGA using hex
  let F : C((Σ j, I × D j), C(I, Z)) := {
    toFun := fun d => ((G d.1).comp ⟨Prod.swap, continuous_swap⟩).curry d.2
    continuous_toFun := continuous_sigma (fun j =>
      ((G j).comp ⟨Prod.swap, continuous_swap⟩).curry.continuous) }
  let L : C(I × (I × (Σ j, D j)), Z) := F.uncurry.comp
    ⟨fun s_td => ((sigmaCylinderHomeomorph (D := D)).symm s_td.2, s_td.1),
      ((sigmaCylinderHomeomorph (D := D)).symm.continuous.comp continuous_snd).prodMk
        continuous_fst⟩
  refine ⟨L, ?_, ?_⟩
  · tauto
  · intro s ⟨⟨t, ⟨j, d⟩⟩, hb⟩
    exact hGA j s ⟨(t, d), hb⟩

variable (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]

def unitBoundarySubspaceHomeomorph :
    UnitBoundary E ≃ₜ {d : ClosedUnitBall E // ‖d.val‖ = 1} where
  toFun d := ⟨unitBoundaryInclusion E d, d.property⟩
  invFun d := ⟨d.val.val, d.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (unitBoundaryInclusion E).continuous.subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _


theorem diskFamilySubspace_hasHomotopyExtension (J : Type u) :
    HasHomotopyExtension
      (Subtype.val : SigmaSubspace (fun _ => {d : ClosedUnitBall E | ‖d.val‖ = 1}) →
        Σ _ : J, ClosedUnitBall E) :=
  sigmaSubspace_hasHomotopyExtension _ (fun _ => ((unitBoundary_hasHomotopyExtension E).homeomorph
                                                   (unitBoundarySubspaceHomeomorph E) (Homeomorph.refl _) Subtype.val (fun _ => rfl)))

theorem diskFamilyFullCylinder_hasHomotopyExtension (J : Type u) :
    HasHomotopyExtension (Subtype.val :
      FullCylinderBoundary (SigmaSubspace (fun _ => {d : ClosedUnitBall E | ‖d.val‖ = 1})) →
        I × (Σ _ : J, ClosedUnitBall E)) :=
  sigmaFullCylinder_hasHomotopyExtension _ (fun _ =>
    fullBallCylinderBoundary_hasHomotopyExtension E)
end

section
open scoped Topology unitInterval
theorem norm_coordinate_bounds {n} (x : Fin n → ℝ)
    (hx : ‖x‖ ≤ 1) i : -1 ≤ x i ∧ x i ≤ 1 := by
  have hi := (Real.norm_eq_abs (x i)) ▸ (norm_le_pi_norm x i).trans hx
  grind

theorem norm_one_coordinate {n} (x : Fin n → ℝ) (hx : ‖x‖ = 1) :
    ∃ i, x i = 1 ∨ x i = -1 := by
  by_contra! h
  have hl := (pi_norm_lt_iff zero_lt_one).mpr (fun i => by
    have hu := (norm_le_pi_norm x i).trans hx.le
    apply lt_of_le_of_ne hu
    intro he
    have hi := (abs_eq zero_le_one).mp
      (by simpa [Real.norm_eq_abs] using he)
    exact hi.elim (h i).1 (h i).2)
  simp_all

def unitBoundarySquareHomeomorph : UnitBoundary (Fin 2 → ℝ) ≃ₜ SquareBoundary where
  toFun x := ⟨fun i => ⟨(x.val i + 1) / 2, by
      have hi := norm_coordinate_bounds x.val x.property.le i
      constructor <;> linarith⟩, by
    obtain ⟨i, hi | hi⟩ := norm_one_coordinate x.val x.property
    · exact ⟨i, Or.inr (Subtype.ext (by simp [hi]))⟩
    · exact ⟨i, Or.inl (Subtype.ext (by simp [hi]))⟩⟩
  invFun x := ⟨fun i => 2 * (x.val i : ℝ) - 1, by
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
      intro i
      rw [Real.norm_eq_abs]
      apply abs_le.mpr
      have hi := (x.val i).property
      constructor <;> linarith [hi.1, hi.2]
    · obtain ⟨i, hi | hi⟩ := x.property
      · have h := norm_le_pi_norm (fun j => 2 * (x.val j : ℝ) - 1) i
        simpa only [hi, Set.Icc.coe_zero, mul_zero, zero_sub, norm_neg, norm_one] using h
      · have h := norm_le_pi_norm (fun j => 2 * (x.val j : ℝ) - 1) i
        norm_num only [hi, Set.Icc.coe_one, mul_one, show (2 : ℝ) - 1 = 1 by norm_num,
          norm_one] at h
        exact h⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    dsimp
    ring
  right_inv x := by
    apply Subtype.ext
    funext i
    apply Subtype.ext
    dsimp
    ring
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    apply Continuous.subtype_mk
    exact (((continuous_apply i).comp continuous_subtype_val).add continuous_const).div_const 2
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    exact (continuous_const.mul
      (continuous_subtype_val.comp ((continuous_apply i).comp continuous_subtype_val))).sub
        continuous_const

def oneBallIntervalHomeomorph : ClosedUnitBall (Fin 1 → ℝ) ≃ₜ I where
  toFun x := ⟨(x.val 0 + 1) / 2, by
    have hi := norm_coordinate_bounds x.val x.property 0
    constructor <;> linarith⟩
  invFun t := ⟨fun _ => 2 * (t : ℝ) - 1, by
    rw [pi_norm_const, Real.norm_eq_abs]
    apply abs_le.mpr
    have ht := t.property
    constructor <;> linarith [ht.1, ht.2]⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    dsimp
    ring
  right_inv t := by
    apply Subtype.ext
    dsimp
    ring
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (((continuous_apply 0).comp continuous_subtype_val).add continuous_const).div_const 2
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuous_pi fun _ =>
      (continuous_const.mul continuous_subtype_val).sub continuous_const

def oneBoundaryPoint (b : Bool) : UnitBoundary (Fin 1 → ℝ) :=
  ⟨fun _ => if b then 1 else -1, by cases b <;> simp [pi_norm_const]⟩

theorem oneBoundary_eq (a : UnitBoundary (Fin 1 → ℝ)) :
    a = oneBoundaryPoint false ∨ a = oneBoundaryPoint true := by
  obtain ⟨i, hi | hi⟩ := norm_one_coordinate a.val a.property
  · apply Or.inr
    apply Subtype.ext
    funext j
    have hj : j = i := Subsingleton.elim _ _
    simpa [hj, oneBoundaryPoint] using hi
  · apply Or.inl
    apply Subtype.ext
    funext j
    have hj : j = i := Subsingleton.elim _ _
    simpa [hj, oneBoundaryPoint] using hi

@[simp] theorem oneBallIntervalHomeomorph_boundary b :
    oneBallIntervalHomeomorph (unitBoundaryInclusion _ (oneBoundaryPoint b)) =
      boolEndpoint b := by
  ext
  cases b <;> norm_num [oneBallIntervalHomeomorph, unitBoundaryInclusion,
    oneBoundaryPoint, boolEndpoint]
end

section
open scoped Topology unitInterval
variable {X : Type} [TopologicalSpace X]
structure IntervalEndpointExtension (f : C(I, X)) {x₀ x₁ : X}
    (p₀ : Path (f 0) x₀) (p₁ : Path (f 1) x₁) where
  map : C(I × I, X)
  zero : ∀ t, map (0, t) = f t
  side_zero : ∀ τ, map (τ, 0) = p₀ τ
  side_one : ∀ τ, map (τ, 1) = p₁ τ

def intervalEndpointExtension (f : C(I, X)) {x₀ x₁ : X}
    (p₀ : Path (f 0) x₀) (p₁ : Path (f 1) x₁) :
    IntervalEndpointExtension f p₀ p₁ := by
  let e := oneBallIntervalHomeomorph
  let P : C(UnitBoundary (Fin 1 → ℝ), C(I, X)) :=
    ⟨fun a => if a.val 0 = -1 then p₀.toContinuousMap else p₁.toContinuousMap,
      continuous_of_discreteTopology⟩
  have hP₀ : P (oneBoundaryPoint false) = p₀.toContinuousMap := by
    simp [P, oneBoundaryPoint]
  have hP₁ : P (oneBoundaryPoint true) = p₁.toContinuousMap := by
    norm_num [P, oneBoundaryPoint]
  let H : C(I × UnitBoundary (Fin 1 → ℝ), X) :=
    P.uncurry.comp ⟨Prod.swap, continuous_swap⟩
  let F := f.comp e.toContinuousMap
  have h₀ : ∀ a, H (0, a) = F (unitBoundaryInclusion _ a) := by
    intro a
    change P a 0 = f (oneBallIntervalHomeomorph (unitBoundaryInclusion _ a))
    rcases oneBoundary_eq a with rfl | rfl
    · rw [hP₀, oneBallIntervalHomeomorph_boundary]
      exact p₀.source
    · rw [hP₁, oneBallIntervalHomeomorph_boundary]
      exact p₁.source
  let G := ballHomotopyExtension F H h₀
  have he (b : Bool) : e.symm (boolEndpoint b) =
      unitBoundaryInclusion _ (oneBoundaryPoint b) := by
    apply e.injective
    rw [e.apply_symm_apply]
    exact (oneBallIntervalHomeomorph_boundary b).symm
  refine {
    map := G.comp ⟨fun z => (z.1, e.symm z.2),
      continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)⟩
    zero := ?_
    side_zero := ?_
    side_one := ?_ }
  · intro t
    change G (0, e.symm t) = f t
    rw [ballHomotopyExtension_zero]
    exact congrArg f (e.apply_symm_apply t)
  · intro τ
    change G (τ, e.symm (boolEndpoint false)) = p₀ τ
    rw [he, ballHomotopyExtension_boundary]
    change P (oneBoundaryPoint false) τ = p₀ τ
    rw [hP₀]
    rfl
  · intro τ
    change G (τ, e.symm (boolEndpoint true)) = p₁ τ
    rw [he, ballHomotopyExtension_boundary]
    change P (oneBoundaryPoint true) τ = p₁ τ
    rw [hP₁]
    rfl
end

end FiniteChains.RelativeAttachment

