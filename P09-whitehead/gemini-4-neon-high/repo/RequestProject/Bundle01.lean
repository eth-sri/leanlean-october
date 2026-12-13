module

public import Mathlib
public import Mathlib.Algebra.Category.ModuleCat.Adjunctions
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.LinearAlgebra.DFinsupp
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.LinearAlgebra.Finsupp.Defs
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.Maps.Basic
public import RequestProject.Bundle00

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v

namespace FiniteChains
section
variable {V : Type u}
structure ASC (V : Type u) where
  /-- The family of faces. -/
  faces : Set (Finset V)
  /-- Faces are closed under passing to subsets. -/
  down_closed : ∀ {s t : Finset V}, s ∈ faces → t ⊆ s → t ∈ faces

namespace ASC

/-- The order complex of a preorder: its faces are the finite chains. -/
def orderComplex (P : Type u) [Preorder P] : ASC P where
  faces := {s : Finset P | IsChain (· ≤ ·) (s : Set P)}
  down_closed := by
    intro s t hs hts
    exact hs.mono (by exact_mod_cast hts)

@[simp] theorem mem_orderComplex {P : Type u} [Preorder P] {s} :
    s ∈ (orderComplex P).faces ↔ IsChain (· ≤ ·) (s : Set P) := Iff.rfl



end ASC
end

namespace ASC


variable {V : Type u} [DecidableEq V]

/-- "The predicate `P` has exactly two witnesses." -/
def ExactlyTwo {α : Sort*} (P : α → Prop) : Prop :=
  ∃ x y, x ≠ y ∧ P x ∧ P y ∧ ∀ z, P z → z = x ∨ z = y

/-- Every edge of `K` lies in exactly two triangles: for every edge `e` there are exactly
two vertices outside `e` spanning a triangle with it. -/
def EdgeInTwoTriangles (K : ASC V) : Prop :=
  ∀ e ∈ K.faces, e.card = 2 → ExactlyTwo (fun v => v ∉ e ∧ insert v e ∈ K.faces)

section Chains

variable {P : Type u} [Preorder P]

theorem isChain_triple {x y z} (hxy : x ≤ y ∨ y ≤ x) (hxz : x ≤ z ∨ z ≤ x)
    (hyz : y ≤ z ∨ z ≤ y) : IsChain (· ≤ ·) ({x, y, z} : Set P) := by
  rintro p (rfl | rfl | rfl) q (rfl | rfl | rfl) hpq <;> first
    | exact absurd rfl hpq
    | exact hxy | exact hxy.symm | exact hxz | exact hxz.symm | exact hyz | exact hyz.symm

theorem le_or_le_of_isChain {s : Set P} (hs : IsChain (· ≤ ·) s) {x y : P} (hx : x ∈ s)
    (hy : y ∈ s) : x ≤ y ∨ y ≤ x := by
  by_cases hxy : x = y
  · simp_all
  · exact hs hx hy hxy

end Chains



/-! ### Every vertex of the subdivision lies in a triangle -/

end ASC

section
open MonoidAlgebra
variable {α : Type*} [DecidableEq α]
abbrev FreeGroupRing (α : Type*) := MonoidAlgebra ℤ (FreeGroup α)

/-- The image of a group element in the group ring. -/
def grp (g : FreeGroup α) : FreeGroupRing α := MonoidAlgebra.of ℤ (FreeGroup α) g

@[simp] theorem grp_one : grp (1 : FreeGroup α) = 1 := map_one _

theorem grp_mul (g h : FreeGroup α) : grp (g * h) = grp g * grp h := map_mul _ _ _

@[simp] theorem grp_mul_grp_inv (g : FreeGroup α) : grp g * grp g⁻¹ = 1 := by
  rw [← grp_mul]; simp

@[simp] theorem grp_inv_mul_grp (g : FreeGroup α) : grp g⁻¹ * grp g = 1 := by
  rw [← grp_mul]; simp

/-- The `2 × 2` matrix attached to a generator in the construction of the `i`-th Fox
derivative: `![![x_k, δ_{ik}], ![0, 1]]`, as a unit of the matrix ring. -/
def foxGen (i : α) (k : α) :
    (Matrix (Fin 2) (Fin 2) (FreeGroupRing α))ˣ where
  val := !![grp (FreeGroup.of k), if i = k then 1 else 0; 0, 1]
  inv := !![grp (FreeGroup.of k)⁻¹, -(grp (FreeGroup.of k)⁻¹ * (if i = k then 1 else 0)); 0, 1]
  val_inv := by
    ext r c
    fin_cases r <;> fin_cases c <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext r c
    fin_cases r <;> fin_cases c <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The homomorphism computing the `i`-th Fox derivative. -/
def foxHom (i : α) :
    FreeGroup α →* (Matrix (Fin 2) (Fin 2) (FreeGroupRing α))ˣ :=
  FreeGroup.lift (foxGen i)

/-- The Fox derivative `∂w/∂x_i` as an element of the integral group ring. -/
def fox (i : α) (w : FreeGroup α) : FreeGroupRing α :=
  ((foxHom i w : Matrix (Fin 2) (Fin 2) (FreeGroupRing α))) 0 1

theorem foxHom_entries (i : α) (w : FreeGroup α) :
    (foxHom i w : Matrix (Fin 2) (Fin 2) (FreeGroupRing α)) 0 0 = grp w ∧
    (foxHom i w : Matrix (Fin 2) (Fin 2) (FreeGroupRing α)) 1 0 = 0 ∧
    (foxHom i w : Matrix (Fin 2) (Fin 2) (FreeGroupRing α)) 1 1 = 1 := by
  induction w using FreeGroup.induction_on with
  | one => simp [foxHom]
  | of k => simp [foxHom, foxGen, FreeGroup.lift_apply_of]
  | inv_of k _ =>
      have : foxHom i (FreeGroup.of k)⁻¹ = (foxGen i k)⁻¹ := by
        simp [foxHom, FreeGroup.lift_apply_of]
      rw [this]
      simp [foxGen, Units.inv_mk]
  | mul u v hu hv =>
      refine ⟨?_, ?_, ?_⟩ <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, hu.1, hu.2.1, hu.2.2, hv.1, hv.2.1,
          hv.2.2, grp_mul]

@[simp] theorem fox_one i : fox i (1 : FreeGroup α) = 0 := by
  simp [fox, foxHom]

/-- `∂x_k/∂x_i = δ_{ik}`. -/
@[simp] theorem fox_of (i k : α) : fox i (FreeGroup.of k) = if i = k then 1 else 0 := by simp [fox, foxHom, foxGen]

/-- The product rule `∂(uv)/∂x_i = ∂u/∂x_i + u · ∂v/∂x_i`. -/
theorem fox_mul (i : α) (u v : FreeGroup α) :
    fox i (u * v) = fox i u + grp u * fox i v := by
  obtain ⟨h00, h10, h11⟩ := foxHom_entries i u
  have : fox i (u * v)
      = (foxHom i u : Matrix (Fin 2) (Fin 2) (FreeGroupRing α)) 0 0 * fox i v +
        (foxHom i u : Matrix (Fin 2) (Fin 2) (FreeGroupRing α)) 0 1 *
        (foxHom i v : Matrix (Fin 2) (Fin 2) (FreeGroupRing α)) 1 1 := by
    simp [fox, Matrix.mul_apply, Fin.sum_univ_two]
  rw [this, h00, (foxHom_entries i v).2.2, mul_one, add_comm]
  rfl

theorem fox_inv (i : α) (u : FreeGroup α) :
    fox i u⁻¹ = -(grp u⁻¹ * fox i u) := by
  have h : (0 : FreeGroupRing α) = fox i u + grp u * fox i u⁻¹ := by
    rw [← fox_mul i u u⁻¹]; simp
  have h' := eq_neg_of_add_eq_zero_right h.symm
  calc fox i u⁻¹ = grp u⁻¹ * (grp u * fox i u⁻¹) := by
        rw [← mul_assoc, grp_inv_mul_grp, one_mul]
    _ = -(grp u⁻¹ * fox i u) := by rw [h', mul_neg]

/-- The augmentation `ℤ[F] → ℤ`. -/
def aug : FreeGroupRing α →+* ℤ :=
  (MonoidAlgebra.lift ℤ ℤ (FreeGroup α) 1).toRingHom

@[simp] theorem aug_grp (g : FreeGroup α) : aug (grp g) = 1 := by
  simp [aug, grp]

/-- Exponent sum of the generator `i` in a word, as a group homomorphism. -/
def expSum (i : α) : FreeGroup α →* Multiplicative ℤ :=
  FreeGroup.lift fun k => Multiplicative.ofAdd (if i = k then (1 : ℤ) else 0)

@[simp] theorem expSum_of (i k : α) :
    Multiplicative.toAdd (expSum i (FreeGroup.of k)) = if i = k then (1 : ℤ) else 0 := by
  simp [expSum, FreeGroup.lift_apply_of]

/-- Augmenting the Fox derivative gives the exponent sum: this is the passage from the
Fox boundary of Remark 1 to the exponent-sum matrix `M` of (3.1). -/
theorem aug_fox (i : α) (w : FreeGroup α) :
    aug (fox i w) = Multiplicative.toAdd (expSum i w) := by
  induction w using FreeGroup.induction_on with
  | one => simp
  | of k => simp
  | inv_of k h =>
      rw [fox_inv, map_neg, map_mul, aug_grp, one_mul, h, map_inv]
      simp
  | mul u v hu hv => simp_all [fox_mul, map_mul]
def foxLin (i : α) : FreeGroupRing α →ₗ[ℤ] FreeGroupRing α :=
  (Finsupp.linearCombination ℤ (fun g => fox i g)).comp
    (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap

@[simp] theorem foxLin_single (i : α) (g : FreeGroup α) (n : ℤ) :
    foxLin i (single g n) = n • fox i g :=
  by
    exact Finsupp.linearCombination_single ℤ n g

theorem grp_eq_single g : (grp g : FreeGroupRing α) = single g 1 := rfl

@[simp] theorem foxLin_grp (i : α) (g : FreeGroup α) : foxLin i (grp g) = fox i g := by
  rw [grp_eq_single, foxLin_single, one_smul]

theorem single_eq_smul_grp g n :
    (single g n : FreeGroupRing α) = n • grp g := by
  rw [grp_eq_single, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]

@[simp] theorem aug_single (g : FreeGroup α) (n : ℤ) :
    aug (single g n : FreeGroupRing α) = n := by simp [single_eq_smul_grp, aug_grp]

/-- The Leibniz rule for the linear extension of the Fox derivative. -/
theorem foxLin_mul (i : α) (a b : FreeGroupRing α) :
    foxLin i (a * b) = aug b • foxLin i a + a * foxLin i b := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a₁ a₂ h₁ h₂ =>
      rw [add_mul, map_add, h₁, h₂, map_add, smul_add, add_mul]
      abel
  | single g n =>
      induction b using MonoidAlgebra.induction_linear with
      | zero => simp
      | add b₁ b₂ h₁ h₂ =>
          rw [mul_add, map_add, h₁, h₂, map_add, map_add, add_smul, mul_add]
          abel
      | single h m =>
          rw [MonoidAlgebra.single_mul_single, foxLin_single, foxLin_single, foxLin_single,
            aug_single, fox_mul, single_eq_smul_grp g n, smul_mul_assoc, smul_smul]
          simp [smul_add, zsmul_eq_mul, Int.cast_mul, mul_assoc]
          rw [← mul_assoc (m : FreeGroupRing α), (Int.cast_commute m (grp g)).eq, mul_assoc]
          congr 1
          rw [← mul_assoc, ← mul_assoc, ← Int.cast_mul, ← Int.cast_mul, mul_comm n m]

end

section
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
def freeRingMap (f : α → β) : FreeGroupRing α →+* FreeGroupRing β :=
  MonoidAlgebra.mapDomainRingHom ℤ (FreeGroup.map f)

@[simp] theorem freeRingMap_grp (f : α → β) w :
    freeRingMap f (grp w) = grp (FreeGroup.map f w) := by
  exact MonoidAlgebra.mapDomain_single


/-- **Naturality of the Fox derivative.**  For an injective map of generating sets the
derivative of the image word with respect to the image generator is the image of the
derivative. -/
theorem fox_map (f : α → β) (hf : Function.Injective f) (i : α) (w : FreeGroup α) :
    fox (f i) (FreeGroup.map f w) = freeRingMap f (fox i w) := by
  induction w using FreeGroup.induction_on with
  | one => simp
  | of k => aesop
  | inv_of k ih => grind [fox_inv, freeRingMap_grp]
  | mul u v hu hv => simp_all [map_mul, fox_mul, map_add]

/-- The derivative of an old word with respect to a new generator vanishes. -/
theorem fox_map_of_not_mem_range (f : α → β) {b : β} (hb : ∀ i, b ≠ f i) (w : FreeGroup α) :
    fox b (FreeGroup.map f w) = 0 := by
  induction w using FreeGroup.induction_on with
  | one => simp
  | of k => simp [hb k]
  | inv_of k ih => simp_all [map_inv, fox_inv, mul_zero]
  | mul u v hu hv => simp_all [map_mul, fox_mul, mul_zero]
end

section
variable {α : Type*} [DecidableEq α]
def foxWordLetter (p : α × Bool) : FreeGroup α :=
  if p.2 then FreeGroup.of p.1 else (FreeGroup.of p.1)⁻¹

/-- The signed contribution of an oriented generator edge to its Fox coordinate. -/
def foxWordIncidence (i : α) (p : α × Bool) : FreeGroupRing α :=
  if i = p.1 then (if p.2 then 1 else -grp (FreeGroup.of p.1)⁻¹) else 0

theorem fox_mk_single_letter (p : α × Bool) :
    FreeGroup.mk [p] = foxWordLetter p := by
  obtain ⟨a, b⟩ := p
  cases b
  · rfl
  · rfl

theorem fox_letter_incidence (i : α) (p : α × Bool) :
    fox i (foxWordLetter p) = foxWordIncidence i p := by
  obtain ⟨a, b⟩ := p
  cases b <;> by_cases h : i = a <;>
    simp [foxWordLetter, foxWordIncidence, fox_inv, h]

/-- The actual signed edge sum of a word path, starting at the translate `g`.
Negative letters contribute at the terminal generator coordinate. -/
def foxWordPathBoundary (i : α) (g : FreeGroup α) :
    List (α × Bool) → FreeGroupRing α
  | [] => 0
  | p :: l => grp g * foxWordIncidence i p +
      foxWordPathBoundary i (g * foxWordLetter p) l

/-- The signed edge sum equals the translated Fox derivative of the actual word. -/
theorem foxWordPathBoundary_eq (i : α) (g : FreeGroup α) (l : List (α × Bool)) :
    foxWordPathBoundary i g l = grp g * fox i (FreeGroup.mk l) := by
  induction l generalizing g with
  | nil => simp [foxWordPathBoundary, ← FreeGroup.one_eq_mk]
  | cons p l ih =>
    have hm : FreeGroup.mk (p :: l) = foxWordLetter p * FreeGroup.mk l := by
      rw [← fox_mk_single_letter, FreeGroup.mul_mk]
      rfl
    rw [foxWordPathBoundary, ih, hm, fox_mul, fox_letter_incidence, grp_mul,
      mul_add, mul_assoc]

/-- At the identity vertex, the word edge sum is exactly the Fox boundary entry. -/
theorem foxWordPathBoundary_one (i : α) (l : List (α × Bool)) :
    foxWordPathBoundary i 1 l = fox i (FreeGroup.mk l) := by
  rw [foxWordPathBoundary_eq, grp_one, one_mul]
theorem foxWordPathBoundary_prefix_sum (i : α) (g : FreeGroup α)
    (l : List (α × Bool)) :
    foxWordPathBoundary i g l =
      ∑ k : Fin l.length, grp (g * FreeGroup.mk (l.take k.val)) *
        foxWordIncidence i l[k.val] := by
  induction l generalizing g with
  | nil => simp [foxWordPathBoundary]
  | cons p l ih =>
    rw [foxWordPathBoundary, ih]
    simp only [List.length_cons]
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.take_zero, ← FreeGroup.one_eq_mk, mul_one,
      List.getElem_cons_zero, Fin.val_succ, List.take_succ_cons, List.getElem_cons_succ]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    have hm : FreeGroup.mk (p :: l.take k.val) =
        foxWordLetter p * FreeGroup.mk (l.take k.val) := by
      rw [← fox_mk_single_letter, FreeGroup.mul_mk]
      rfl
    rw [hm, mul_assoc]

/-- The actual Fox derivative is the finite signed-prefix sum at the identity. -/
theorem fox_mk_prefix_sum (i : α) (l : List (α × Bool)) :
    fox i (FreeGroup.mk l) =
      ∑ k : Fin l.length, grp (FreeGroup.mk (l.take k.val)) *
        foxWordIncidence i l[k.val] := by
  rw [← foxWordPathBoundary_one]
  simpa [one_mul] using foxWordPathBoundary_prefix_sum i 1 l

end

section
open CategoryTheory CategoryTheory.Limits
def freeIntegerCoproductIso (ι : Type) :
    (ModuleCat.free ℤ).obj ι ≅
      (sigmaConst.obj (ModuleCat.of ℤ ℤ)).obj ι :=
  by
  classical
  exact (finsuppLequivDFinsupp ℤ).toModuleIso ≪≫
    (ModuleCat.coprodIsoDirectSum (fun _ => ModuleCat.of ℤ ℤ)).symm

/-- Each actual coproduct injection corresponds to the actual finitely supported generator. -/
theorem freeIntegerCoproductIso_inv_ι (ι : Type) (i : ι) (n : ℤ) :
    (freeIntegerCoproductIso ι).inv (Sigma.ι (fun _ => ModuleCat.of ℤ ℤ) i n) =
      Finsupp.single i n := by
  classical
  change (finsuppLequivDFinsupp ℤ).symm
    ((ModuleCat.coprodIsoDirectSum (fun _ => ModuleCat.of ℤ ℤ)).hom
      (Sigma.ι (fun _ => ModuleCat.of ℤ ℤ) i n)) = _
  have h := congrArg (fun k => k n)
    (ModuleCat.ι_coprodIsoDirectSum_hom (fun _ => ModuleCat.of ℤ ℤ) i)
  change (ModuleCat.coprodIsoDirectSum (fun _ => ModuleCat.of ℤ ℤ)).hom
    (Sigma.ι (fun _ => ModuleCat.of ℤ ℤ) i n) =
      DirectSum.lof ℤ ι (fun _ => ℤ) i n at h
  rw [h]
  exact DFinsupp.toFinsupp_single i n

/-- The inverse coefficient comparison is natural under arbitrary maps of index sets. -/
theorem freeIntegerCoproductIso_inv_natural {ι κ : Type} f :
    (sigmaConst.obj (ModuleCat.of ℤ ℤ)).map (TypeCat.ofHom f) ≫ (freeIntegerCoproductIso κ).inv =
      (freeIntegerCoproductIso ι).inv ≫ (ModuleCat.free ℤ).map (TypeCat.ofHom f) := by
  apply Sigma.hom_ext
  intro i
  apply ModuleCat.hom_ext
  ext
  simp [ModuleCat.free, sigmaConst]
  erw [freeIntegerCoproductIso_inv_ι, freeIntegerCoproductIso_inv_ι,
    Finsupp.mapDomain_single]

/-- The coefficient comparison is a genuine natural isomorphism of functors. -/
def freeIntegerCoproductNatIso :
    ModuleCat.free ℤ ≅ sigmaConst.obj (ModuleCat.of ℤ ℤ) :=
  NatIso.ofComponents freeIntegerCoproductIso (by
    intro ι κ f
    apply (cancel_mono (freeIntegerCoproductIso κ).inv).mp
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [show f = TypeCat.ofHom f.hom from rfl, freeIntegerCoproductIso_inv_natural, ← Category.assoc,
      Iso.hom_inv_id, Category.id_comp])

open CategoryTheory
def freeSingularChainComplexIso (X : TopCat.{0}) :
    AlgebraicTopology.AlternatingFaceMapComplex.obj (TopCat.toSSet.obj X ⋙ ModuleCat.free ℤ) ≅
      ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ ℤ)).obj X :=
  (AlgebraicTopology.alternatingFaceMapComplex (ModuleCat.{0} ℤ)).mapIso
    (CategoryTheory.Functor.isoWhiskerLeft (TopCat.toSSet.obj X) freeIntegerCoproductNatIso)

/-- Categorical homology of the free singular chains is genuine integral singular homology. -/
def freeSingularHomologyIso (X : TopCat.{0}) n :
    (AlgebraicTopology.AlternatingFaceMapComplex.obj
      (TopCat.toSSet.obj X ⋙ ModuleCat.free ℤ)).homology n ≅
        (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
          (ModuleCat.of ℤ ℤ)).obj X) :=
  (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) n).mapIso
    (freeSingularChainComplexIso X)

/-- The coefficient identification commutes with every actual continuous map. -/
theorem freeSingularChainComplexIso_natural {X Y : TopCat.{0}} f :
    AlgebraicTopology.AlternatingFaceMapComplex.map
        (Functor.whiskerRight (TopCat.toSSet.map f) (ModuleCat.free ℤ)) ≫
      (freeSingularChainComplexIso Y).hom =
    (freeSingularChainComplexIso X).hom ≫
      (((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ ℤ)).map f) := by
  change (AlgebraicTopology.alternatingFaceMapComplex (ModuleCat.{0} ℤ)).map _ ≫
      (AlgebraicTopology.alternatingFaceMapComplex (ModuleCat.{0} ℤ)).map _ =
    (AlgebraicTopology.alternatingFaceMapComplex (ModuleCat.{0} ℤ)).map _ ≫
      (AlgebraicTopology.alternatingFaceMapComplex (ModuleCat.{0} ℤ)).map _
  rw [← Functor.map_comp, ← Functor.map_comp]
  congr 1
  apply NatTrans.ext
  funext i
  simp_all

/-- Naturality of the identification with integral singular homology in every degree. -/
theorem freeSingularHomologyIso_natural {X Y : TopCat.{0}} f n :
    (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) n).map
      (AlgebraicTopology.AlternatingFaceMapComplex.map
        (Functor.whiskerRight (TopCat.toSSet.map f) (ModuleCat.free ℤ))) ≫
      (freeSingularHomologyIso Y n).hom =
    (freeSingularHomologyIso X n).hom ≫
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
        (ModuleCat.of ℤ ℤ)).map f) := by
  change (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) n).map _ ≫
      (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) n).map _ =
    (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) n).map _ ≫
      (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) n).map _
  rw [← Functor.map_comp, ← Functor.map_comp, freeSingularChainComplexIso_natural]

variable {G : Type u} {I : Type v}
def groupCellChainEquiv :
    (G × I →₀ ℤ) ≃ₗ[ℤ] (I →₀ MonoidAlgebra ℤ G) :=
  ((Finsupp.domLCongr (R := ℤ) (M := ℤ) (Equiv.prodComm G I)).trans
    (Finsupp.curryLinearEquiv ℤ)).trans
    (Finsupp.mapRange.linearEquiv (MonoidAlgebra.coeffLinearEquiv (S := ℤ) (M := G) ℤ).symm)

/-- Actual individual incidences keep their group coefficient and cell label under reindexing. -/
theorem groupCellChainEquiv_single (g : G) (i : I) (n : ℤ) :
    groupCellChainEquiv (Finsupp.single (g, i) n) =
      Finsupp.single i (MonoidAlgebra.single g n) := by
  simp only [groupCellChainEquiv, LinearEquiv.trans_apply, Finsupp.domLCongr_single,
    Finsupp.mapRange.linearEquiv_apply]
  simp_all
end

section
open MonoidAlgebra
variable (k : Type*) [CommRing k] {Q : Type*} [Group Q] (H : Subgroup Q)
abbrev RightCosets : Type _ := Quotient (QuotientGroup.rightRel H)

/-- The inclusion of group algebras `k[H] → k[Q]`. -/
def groupRingIncl : MonoidAlgebra k H →+* MonoidAlgebra k Q :=
  MonoidAlgebra.mapDomainRingHom k H.subtype

/-- `k[Q]` as a left module over `k[H]`. -/
instance moduleGroupRing :
    Module (MonoidAlgebra k H) (MonoidAlgebra k Q) := (groupRingIncl k H).toModule

variable {k H}

theorem groupRingIncl_apply_mem x q hq :
    (groupRingIncl k H x).coeff q = x.coeff (⟨q, hq⟩ : H) :=
  Finsupp.mapDomain_apply_of_injective Subtype.val_injective x.coeff (⟨q, hq⟩ : H)

theorem groupRingIncl_apply_notMem x q (hq : q ∉ H) :
    (groupRingIncl k H x).coeff q = 0 := by
  refine Finsupp.mapDomain_notin_range x.coeff q ?_
  simp_all

theorem smul_def' x y :
    x • y = groupRingIncl k H x * y := rfl

theorem groupRingIncl_single h a :
    groupRingIncl k H (single h a) = single (h : Q) a :=
  MonoidAlgebra.mapDomain_single

variable (k H)

/-- The chosen representative of a right coset. -/
def cosetRep (c : RightCosets H) : Q := c.out

variable {k H}

theorem mul_cosetRep_inv_mem q :
    q * (cosetRep H (Quotient.mk (QuotientGroup.rightRel H) q))⁻¹ ∈ H := by
  have h : (Quotient.mk (QuotientGroup.rightRel H) q) =
      Quotient.mk (QuotientGroup.rightRel H)
        (cosetRep H (Quotient.mk (QuotientGroup.rightRel H) q)) :=
    (Quotient.out_eq _).symm
  have := Quotient.exact h.symm
  exact QuotientGroup.rightRel_apply.mp this

theorem mk_eq_iff {q r} :
    Quotient.mk (QuotientGroup.rightRel H) q = Quotient.mk (QuotientGroup.rightRel H) r ↔
      r * q⁻¹ ∈ H := by
  rw [Quotient.eq]
  exact QuotientGroup.rightRel_apply

/-- The `k[H]`-linear map `(H \ Q →₀ k[H]) → k[Q]` sending the `c`-th basis vector to the
chosen representative of the coset `c`. -/
def cosetCombination :
    (RightCosets H →₀ MonoidAlgebra k H) →ₗ[MonoidAlgebra k H] MonoidAlgebra k Q :=
  Finsupp.linearCombination (MonoidAlgebra k H) fun c => single (cosetRep H c) (1 : k)

/-- The coefficients of `cosetCombination`: the `q`-th coefficient only sees the coset of
`q`, at the position `q · (rep of its coset)⁻¹` of `H`. -/
theorem cosetCombination_apply (F : RightCosets H →₀ MonoidAlgebra k H) q :
    (cosetCombination F).coeff q =
      (F (Quotient.mk (QuotientGroup.rightRel H) q)).coeff
        ⟨q * (cosetRep H (Quotient.mk (QuotientGroup.rightRel H) q))⁻¹,
          mul_cosetRep_inv_mem q⟩ := by
  classical
  rw [cosetCombination, Finsupp.linearCombination_apply, Finsupp.sum]
  have hterm : ∀ c ∈ F.support,
      (F c • single (cosetRep H c) (1 : k) : MonoidAlgebra k Q).coeff q =
        if Quotient.mk (QuotientGroup.rightRel H) q = c then
          (F (Quotient.mk (QuotientGroup.rightRel H) q)).coeff
            ⟨q * (cosetRep H (Quotient.mk (QuotientGroup.rightRel H) q))⁻¹,
              mul_cosetRep_inv_mem q⟩
        else 0 := by
    intro c _
    rw [smul_def', MonoidAlgebra.coeff_mul_single_apply, mul_one]
    by_cases hc : Quotient.mk (QuotientGroup.rightRel H) q = c
    · subst hc
      rw [if_pos rfl]
      exact groupRingIncl_apply_mem _ _ (mul_cosetRep_inv_mem q)
    · rw [if_neg hc]
      refine groupRingIncl_apply_notMem _ _ ?_
      intro hmem
      apply hc
      have : Quotient.mk (QuotientGroup.rightRel H) q =
          Quotient.mk (QuotientGroup.rightRel H) (cosetRep H c) := by
        rw [mk_eq_iff]
        simpa using (Subgroup.inv_mem _ hmem)
      rw [this]
      exact Quotient.out_eq c
  have hsum : (∑ c ∈ F.support, F c • single (cosetRep H c) (1 : k) : MonoidAlgebra k Q).coeff q
      = ∑ c ∈ F.support, (F c • single (cosetRep H c) (1 : k) : MonoidAlgebra k Q).coeff q := by
    simp [MonoidAlgebra.coeff_sum]
  rw [hsum, Finset.sum_congr rfl hterm, Finset.sum_ite_eq F.support]
  simp_all

/-- The inverse bijection `Q ≃ (H \ Q) × H`. -/
def cosetEquiv : Q ≃ (RightCosets H × H) where
  toFun q := (Quotient.mk (QuotientGroup.rightRel H) q,
    ⟨q * (cosetRep H (Quotient.mk (QuotientGroup.rightRel H) q))⁻¹, mul_cosetRep_inv_mem q⟩)
  invFun p := (p.2 : Q) * cosetRep H p.1
  left_inv q := by simp
  right_inv p := by
    obtain ⟨c, h, hh⟩ := p
    have hmk : Quotient.mk (QuotientGroup.rightRel H) ((h : Q) * cosetRep H c) = c := by
      have : Quotient.mk (QuotientGroup.rightRel H) ((h : Q) * cosetRep H c) =
          Quotient.mk (QuotientGroup.rightRel H) (cosetRep H c) := by
        rw [mk_eq_iff]
        simpa using Subgroup.inv_mem _ hh
      rw [this]; exact Quotient.out_eq c
    ext
    · exact hmk
    · simp [hmk]

/-- `cosetCombination` is bijective: `k[Q]` is free over `k[H]` on coset representatives. -/
theorem cosetCombination_bijective :
    Function.Bijective (cosetCombination (k := k) (H := H)) := by
  constructor
  · intro F G hFG
    ext c h
    have h1 := congrArg (fun f => f.coeff ((h : Q) * cosetRep H c)) hFG
    simp only [cosetCombination_apply] at h1
    have hmk : Quotient.mk (QuotientGroup.rightRel H) ((h : Q) * cosetRep H c) = c :=
      congrArg Prod.fst ((cosetEquiv (H := H)).right_inv (c, h))
    simp only [hmk] at h1
    have heq : (⟨(h : Q) * cosetRep H c * (cosetRep H c)⁻¹,
        show (h : Q) * cosetRep H c * (cosetRep H c)⁻¹ ∈ H by
          simpa [hmk] using mul_cosetRep_inv_mem ((h : Q) * cosetRep H c)⟩ : H) = h := by
      ext; simp
    simp at h1
    exact h1
  · intro f
    refine MonoidAlgebra.induction f ⟨0, map_zero _⟩ ?_
    rintro q a g - - ⟨G, hG⟩
    refine ⟨Finsupp.single (Quotient.mk (QuotientGroup.rightRel H) q)
      (single ⟨q * (cosetRep H (Quotient.mk (QuotientGroup.rightRel H) q))⁻¹,
        mul_cosetRep_inv_mem q⟩ a) + G, ?_⟩
    rw [map_add, hG, cosetCombination, Finsupp.linearCombination_single, smul_def',
      groupRingIncl_single, MonoidAlgebra.single_mul_single]
    simp

/-- The basis of `k[Q]` over `k[H]` given by coset representatives. -/
def cosetBasis :
    Module.Basis (RightCosets H) (MonoidAlgebra k H) (MonoidAlgebra k Q) :=
  Module.Basis.ofRepr
    (LinearEquiv.ofBijective (cosetCombination (k := k) (H := H))
      cosetCombination_bijective).symm
end

section
open MonoidAlgebra
variable (k : Type*) [CommRing k] {Q : Type*} [Group Q] (H : Subgroup Q)
def augH [IsMulCommutative H] : MonoidAlgebra k H →+* k :=
  (MonoidAlgebra.lift k k H (1 : H →* k)).toRingHom

/-- The reduction map of group rings `k[Q] → k[Q/H]`. -/
def quotRingHom [H.Normal] : MonoidAlgebra k Q →+* MonoidAlgebra k (Q ⧸ H) :=
  MonoidAlgebra.mapDomainRingHom k (QuotientGroup.mk' H)

variable {k H}

@[simp] theorem augH_single [IsMulCommutative H] h a :
    augH k H (single h a) = a := by
  simp [augH]

@[simp] theorem quotRingHom_single [H.Normal] q a :
    quotRingHom k H (single q a) = single (q : Q ⧸ H) a :=
  MonoidAlgebra.mapDomain_single

variable (H) in
/-- For a normal subgroup the right cosets are the elements of the quotient group. -/
def cosetQuotEquiv [H.Normal] : RightCosets H ≃ Q ⧸ H where
  toFun := Quotient.map' id (by
    intro a b h
    rw [QuotientGroup.rightRel_apply] at h
    rw [QuotientGroup.leftRel_apply]
    have := (Subgroup.Normal.conj_mem (by infer_instance) _ h a⁻¹)
    have e : a⁻¹ * (b * a⁻¹) * a⁻¹⁻¹ = a⁻¹ * b := by group
    rwa [e] at this)
  invFun := Quotient.map' id (by
    intro a b h
    rw [QuotientGroup.leftRel_apply] at h
    rw [QuotientGroup.rightRel_apply]
    have := (Subgroup.Normal.conj_mem (by infer_instance) _ h a)
    have e : a * (a⁻¹ * b) * a⁻¹ = b * a⁻¹ := by group
    rwa [e] at this)
  left_inv := by rintro ⟨q⟩; rfl
  right_inv := by rintro ⟨q⟩; rfl

@[simp] theorem cosetQuotEquiv_mk [H.Normal] q :
    cosetQuotEquiv H (Quotient.mk (QuotientGroup.rightRel H) q) = (q : Q ⧸ H) := rfl

/-- The coordinates of an element of `k[Q]` in the `k[H]`-basis of coset representatives. -/
theorem cosetBasis_repr_cosetCombination [IsMulCommutative H]
    F :
    (cosetBasis (k := k) (H := H)).repr (cosetCombination F) = F := by
  simp [cosetBasis, cosetCombination]

theorem cosetCombination_single_single [IsMulCommutative H] q a :
    cosetCombination (Finsupp.single (Quotient.mk (QuotientGroup.rightRel H) q)
      (single (⟨q * (cosetRep H (Quotient.mk (QuotientGroup.rightRel H) q))⁻¹,
        mul_cosetRep_inv_mem q⟩ : H) a)) = (single q a : MonoidAlgebra k Q) := by
  rw [cosetCombination, Finsupp.linearCombination_single, smul_def', groupRingIncl_single,
    MonoidAlgebra.single_mul_single]
  simp

theorem cosetBasis_repr_single [IsMulCommutative H] q a :
    (cosetBasis (k := k) (H := H)).repr (single q a) =
      Finsupp.single (Quotient.mk (QuotientGroup.rightRel H) q)
        (single (⟨q * (cosetRep H (Quotient.mk (QuotientGroup.rightRel H) q))⁻¹,
          mul_cosetRep_inv_mem q⟩ : H) a) := by
  rw [← cosetCombination_single_single (k := k) (H := H) q a, cosetBasis_repr_cosetCombination]

/-- The key compatibility, on the generators `single q a` of `k[Q]`. -/
theorem augH_cosetBasis_repr_single [H.Normal] [IsMulCommutative H] q a
    c :
    augH k H ((cosetBasis (k := k) (H := H)).repr (single q a) c) =
      (quotRingHom k H (single q a)).coeff (cosetQuotEquiv H c) := by
  classical
  rw [cosetBasis_repr_single (k := k) (H := H) q a, quotRingHom_single (k := k) (H := H) q a]
  by_cases hc : c = Quotient.mk (QuotientGroup.rightRel H) q
  · simp_all
  · rw [Finsupp.single_apply, if_neg (fun h => hc h.symm), map_zero, MonoidAlgebra.coeff_single, Finsupp.single_apply,
      if_neg]
    intro h
    exact hc ((cosetQuotEquiv H).injective (by rw [cosetQuotEquiv_mk, h]))

/-- **The key compatibility.**  Reducing an element of `k[Q]` to `k[Q/H]` amounts to
applying the augmentation `k[H] → k` to each of its coordinates in the basis of coset
representatives. -/
theorem augH_cosetBasis_repr [H.Normal] [IsMulCommutative H] x
    c :
    augH k H ((cosetBasis (k := k) (H := H)).repr x c) = (quotRingHom k H x).coeff (cosetQuotEquiv H c) := by
  -- both sides are additive in `x`, so it suffices to treat `x = single q a`
  set L :=
    (augH k H).toAddMonoidHom.comp
      ((Finsupp.applyAddHom c).comp
        ((cosetBasis (k := k) (H := H)).repr.toLinearMap.toAddMonoidHom)) with hL
  set M :=
    (Finsupp.applyAddHom (cosetQuotEquiv H c)).comp
      ((MonoidAlgebra.coeffAddEquiv).toAddMonoidHom.comp (quotRingHom k H).toAddMonoidHom) with hM
  have hLM : L = M := by
    refine MonoidAlgebra.addMonoidHom_ext ?_
    intro q a
    simp only [hL, hM, AddMonoidHom.coe_comp, Function.comp_apply,
      LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_coe, Finsupp.applyAddHom_apply,
      RingHom.toAddMonoidHom_eq_coe]
    exact augH_cosetBasis_repr_single q a c
  have := congrArg (fun g => g x) hLM
  simpa [hL, hM] using this

variable (k H)

/-- A vector of elements of `k[Q]`, written in the `k[H]`-basis of coset representatives:
this exhibits `k[Q]^{(ι)}` as a free `k[H]`-module on `ι × (H \ Q)`. -/
def vecCoords (ι : Type*) [IsMulCommutative H] :
    (ι →₀ MonoidAlgebra k Q) ≃ₗ[MonoidAlgebra k H]
      ((ι × RightCosets H) →₀ MonoidAlgebra k H) :=
  (Finsupp.mapRange.linearEquiv (cosetBasis (k := k) (H := H)).repr).trans
    (Finsupp.curryLinearEquiv (MonoidAlgebra k H)).symm

/-- A vector of elements of `k[Q/H]`, written in the `k`-basis `Q/H`, indexed through the
bijection between `Q/H` and the right cosets. -/
def redCoords (ι : Type*) [H.Normal] :
    (ι →₀ MonoidAlgebra k (Q ⧸ H)) ≃ₗ[k] ((ι × RightCosets H) →₀ k) :=
  (Finsupp.mapRange.linearEquiv
      ((MonoidAlgebra.coeffLinearEquiv k).trans
        (Finsupp.domLCongr (R := k) (cosetQuotEquiv H).symm) :
        MonoidAlgebra k (Q ⧸ H) ≃ₗ[k] (RightCosets H →₀ k))).trans
    (Finsupp.curryLinearEquiv k).symm

variable {k H}

@[simp] theorem vecCoords_apply [IsMulCommutative H] {ι : Type*} u
    i c :
    vecCoords k H ι u (i, c) = (cosetBasis (k := k) (H := H)).repr (u i) c := rfl

@[simp] theorem redCoords_apply [H.Normal] {ι : Type*} w
    i c :
    redCoords k H ι w (i, c) = (w i).coeff (cosetQuotEquiv H c) := rfl

/-- **The commuting square.**  Reducing a vector over `k[Q]` to `k[Q/H]` is the same as
applying the augmentation `k[H] → k` to all its coordinates in the basis of coset
representatives. -/
theorem mapRange_augH_vecCoords [H.Normal] [IsMulCommutative H] {ι : Type*}
    u :
    Finsupp.mapRange (augH k H) (map_zero _) (vecCoords k H ι u) =
      redCoords k H ι (Finsupp.mapRange (quotRingHom k H) (map_zero _) u) := by
  ext ⟨i, c⟩
  by_cases hi : u i = 0
  · simp [hi]
  · simp [augH_cosetBasis_repr]
end

section
theorem not_isOfFinOrder_of_map {M N : Type*} [Monoid M] [Monoid N] (f : M →* N) {x}
    (h : ¬ IsOfFinOrder (f x)) : ¬ IsOfFinOrder x := by
  intro hx
  obtain ⟨n, hn, hxn⟩ := isOfFinOrder_iff_pow_eq_one.1 hx
  exact h (isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, by rw [← map_pow, hxn, map_one]⟩)

/-- A generator of `ℤ` has infinite order. -/
theorem not_isOfFinOrder_ofAdd_one : ¬ IsOfFinOrder (Multiplicative.ofAdd (1 : ℤ)) := by simp [isOfFinOrder_iff_pow_eq_one]

section FreeProduct

variable {G : Type*} [Group G]

/-- The retraction of `G * ℤ` onto `ℤ` that kills `G`. -/
def killBase : Monoid.Coprod G (Multiplicative ℤ) →* Multiplicative ℤ :=
  Monoid.Coprod.lift 1 (MonoidHom.id _)

@[simp] theorem killBase_inl g :
    killBase (Monoid.Coprod.inl g : Monoid.Coprod G (Multiplicative ℤ)) = 1 := by
  simp [killBase]

@[simp] theorem killBase_inr n :
    killBase (Monoid.Coprod.inr n : Monoid.Coprod G (Multiplicative ℤ)) = n := by
  simp [killBase]

/-- The adjoined free generator `b` of `G * ℤ`. -/
def freeGen : Monoid.Coprod G (Multiplicative ℤ) :=
  Monoid.Coprod.inr (Multiplicative.ofAdd (1 : ℤ))

/-- **`b` has infinite order in `G * ℤ`.** -/
theorem not_isOfFinOrder_freeGen : ¬ IsOfFinOrder (freeGen (G := G)) := by
  refine not_isOfFinOrder_of_map killBase ?_
  rw [freeGen, killBase_inr]
  exact not_isOfFinOrder_ofAdd_one

/-- **`z·b` has infinite order in `G * ℤ`**, for every `z` in the old group: kill the old
group, and what is left is a generator of `ℤ`. -/
theorem not_isOfFinOrder_mul_freeGen z :
    ¬ IsOfFinOrder (Monoid.Coprod.inl z * freeGen : Monoid.Coprod G (Multiplicative ℤ)) := by
  refine not_isOfFinOrder_of_map killBase ?_
  rw [map_mul, killBase_inl, freeGen, killBase_inr, one_mul]
  exact not_isOfFinOrder_ofAdd_one

end FreeProduct

section HNN

variable {G : Type*} [Group G]

/-- An element of infinite order generates an infinite cyclic subgroup. -/
def zpowersEquivInt {x : G} (hx : ¬ IsOfFinOrder x) :
    Multiplicative ℤ ≃* Subgroup.zpowers x := by
  refine MulEquiv.ofBijective ((zpowersHom G x).codRestrict (Subgroup.zpowers x)
    (fun n => Subgroup.zpow_mem_zpowers x _)) ⟨?_, ?_⟩
  · intro a b hab
    have hval : x ^ (Multiplicative.toAdd a) = x ^ (Multiplicative.toAdd b) :=
      congrArg Subtype.val hab
    exact Multiplicative.toAdd.injective (injective_zpow_iff_not_isOfFinOrder.2 hx hval)
  · rintro ⟨g, n, rfl⟩
    exact ⟨Multiplicative.ofAdd n, rfl⟩

/-- Two infinite cyclic subgroups are isomorphic. -/
def zpowersEquivZpowers {x y : G} (hx : ¬ IsOfFinOrder x) (hy : ¬ IsOfFinOrder y) :
    Subgroup.zpowers x ≃* Subgroup.zpowers y :=
  (zpowersEquivInt hx).symm.trans (zpowersEquivInt hy)

/-- The form in which the paper uses it: an HNN extension identifying two infinite cyclic
subgroups contains the old group. -/
theorem hnn_infiniteCyclic_of_injective {x y} hx
    hy :
    Function.Injective (HNNExtension.of :
      G →* HNNExtension G (Subgroup.zpowers x) (Subgroup.zpowers y)
        (zpowersEquivZpowers hx hy)) :=
  HNNExtension.of_injective _

/-- **Rule 1 of Section 3.4.**  Adjoin a free generator `b` to `G`, and then a stable letter
conjugating `b` to `z·b`.  The associated subgroups are infinite cyclic, and the old group
`G` still embeds in the result. -/
theorem rule_one_embedding z :
    Function.Injective
      ((HNNExtension.of : Monoid.Coprod G (Multiplicative ℤ) →*
          HNNExtension (Monoid.Coprod G (Multiplicative ℤ))
            (Subgroup.zpowers (freeGen (G := G)))
            (Subgroup.zpowers (Monoid.Coprod.inl z * freeGen))
            (zpowersEquivZpowers not_isOfFinOrder_freeGen
              (not_isOfFinOrder_mul_freeGen z))).comp
        (Monoid.Coprod.inl : G →* Monoid.Coprod G (Multiplicative ℤ))) := by simp [MonoidHom.coe_comp, hnn_infiniteCyclic_of_injective, Monoid.Coprod.inl_injective]

end HNN
end

section
open Finset
inductive CubeCoord
  | free : CubeCoord
  | pos : CubeCoord
  | neg : CubeCoord
  deriving DecidableEq

namespace CubeCoord

/-- The sign of a fixed coordinate; free coordinates get the value `0`. -/
def sgn : CubeCoord → ℤ
  | .free => 0
  | .pos => 1
  | .neg => -1

end CubeCoord

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A cube of the moment-angle complex: an assignment of a state to each coordinate. -/
abbrev Cube (V : Type) := V → CubeCoord

/-- The set of free coordinates of a cube; its cardinality is the dimension of the cube. -/
def freeSet (f : Cube V) : Finset V := univ.filter fun v => f v = CubeCoord.free

@[simp] theorem mem_freeSet {f : Cube V} {v : V} : v ∈ freeSet f ↔ f v = CubeCoord.free := by
  simp [freeSet]

/-- The cubical chain attached to a simplicial chain `o`: the cube with free set `σ` and
signs `ε` off `σ` gets the coefficient `o(σ)·∏_{h ∉ σ} ε_h`. -/
def cubeChain (o : Finset V → ℤ) : Cube V → ℤ := fun f =>
  o (freeSet f) * ∏ h ∈ univ \ freeSet f, (f h).sgn

section Incidence

open scoped Classical

/-- The cubes of `C(L)` having `g` as a codimension one face: those obtained from `g` by
making one further coordinate free. -/
def cofaces (L : ASC V) (g : Cube V) : Finset (Cube V) :=
  ((univ.filter fun j => g j ≠ CubeCoord.free).filter
      fun j => insert j (freeSet g) ∈ L.faces).image
    fun j => Function.update g j CubeCoord.free

theorem mem_cofaces {L : ASC V} {g f : Cube V} :
    f ∈ cofaces L g ↔ ∃ j, g j ≠ CubeCoord.free ∧ insert j (freeSet g) ∈ L.faces ∧
      f = Function.update g j CubeCoord.free := by
  simp [cofaces, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  tauto

/-- **Counting the cubes above a given face.** -/
theorem card_cofaces (L : ASC V) (g : Cube V) :
    (cofaces L g).card
      = ((univ.filter fun j => j ∉ freeSet g).filter
          fun j => insert j (freeSet g) ∈ L.faces).card := by
  rw [cofaces, Finset.card_image_of_injOn]
  · congr 1; ext j; simp
  · intro j hj k hk hjk
    simp at hj hk
    by_contra hne
    have hval := congrFun hjk j
    simp [Function.update_apply, if_neg hne] at hval
    exact hj.1 hval.symm

end Incidence

theorem freeSet_update_free (g : Cube V) (j : V) :
    freeSet (Function.update g j CubeCoord.free) = insert j (freeSet g) := by
  ext i; by_cases hij : i = j <;> simp [hij]

variable [LinearOrder V]

/-! ### The cubical boundary and the fundamental cycle -/

/-- The incidence number of the cube obtained from `g` by freeing the coordinate `j`
(which must be fixed in `g`) with its face `g`: the sign `(-1)^k·δ`, where `k` is the
position of `j` among the free coordinates of the bigger cube and `δ` is the sign at which
the coordinate `j` is fixed. -/
def incid (g : Cube V) (j : V) : ℤ :=
  (-1) ^ ((freeSet g).filter (fun i => i < j)).card * (g j).sgn

/-- The cubical boundary operator, written on coefficient functions: the coefficient of the
cube `g` in `∂c`. -/
def bdry (c : Cube V → ℤ) : Cube V → ℤ := fun g =>
  ∑ j ∈ univ.filter (fun j => g j ≠ CubeCoord.free),
    incid g j * c (Function.update g j CubeCoord.free)

/-- The simplicial boundary of a chain of `n`-simplices, written on coefficient functions:
the coefficient of the face `τ` in `∂o`. -/
def simpBdry (o : Finset V → ℤ) : Finset V → ℤ := fun τ =>
  ∑ j ∈ univ.filter (fun j => j ∉ τ),
    (-1) ^ (τ.filter (fun i => i < j)).card * o (insert j τ)

/-- **The signed cubical chains of the moment-angle complex form a chain map**:
`∂(c_o) = c_{∂o}`.  This is the computation "every square meets exactly two three-cubes …
the two incidences at each square cancel" of Lemma 3.2, in the form valid in every degree
and for an arbitrary coefficient function. -/
theorem bdry_cubeChain (o : Finset V → ℤ) :
    bdry (cubeChain o) = cubeChain (simpBdry o) := by
  funext g
  have hindex : (univ.filter fun j => g j ≠ CubeCoord.free)
      = univ.filter fun j => j ∉ freeSet g := by
    ext j; simp
  rw [bdry, hindex, cubeChain, simpBdry, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro j hj
  have hjτ : j ∉ freeSet g := by simpa using hj
  -- the free set of the bigger cube
  have hfree : freeSet (Function.update g j CubeCoord.free) = insert j (freeSet g) := by
    ext i
    by_cases hij : i = j <;> simp [hij]
  -- the sign product over the complement of the bigger cube
  have hprodeq : ∏ h ∈ univ \ insert j (freeSet g),
      (Function.update g j CubeCoord.free h).sgn
      = ∏ h ∈ univ \ insert j (freeSet g), (g h).sgn := by
    refine Finset.prod_congr rfl ?_
    intro h hh
    have hhj : h ≠ j := by simp_all
    simp [hhj]
  -- split off the `j`-th factor
  have hsplit : ∏ h ∈ univ \ freeSet g, (g h).sgn
      = (g j).sgn * ∏ h ∈ univ \ insert j (freeSet g), (g h).sgn := by
    have hmem : j ∈ univ \ freeSet g := by simp [hjτ]
    rw [← Finset.prod_erase_mul _ _ hmem, mul_comm]
    congr 2
    ext i
    by_cases hij : i = j <;> simp [hij, hjτ]
  rw [cubeChain, hfree, hprodeq, incid, hsplit]
  ring

/-- **A simplicial cycle gives a cubical cycle.**  For a triangulated closed oriented
surface `L` with orientation coefficients `o` the hypothesis says that `Σ_σ o(σ)·σ` is a
cycle; the conclusion is that the corresponding signed sum of top-dimensional cubes of
`C(L)` is a cycle, which is the chain used in the proof of Lemma 3.2. -/
theorem cubeChain_cycle {o : Finset V → ℤ} (ho : simpBdry o = 0) :
    bdry (cubeChain o) = 0 := by
  rw [bdry_cubeChain, ho]
  funext f
  simp [cubeChain]
end

namespace Nerve


open FreeAbelianGroup

variable {P Q : Type u}

/-- The augmented simplicial chains on the nerve: the free abelian group on finite lists.  A
list of length `k+1` is a `k`-simplex, and the empty list is the generator of the augmentation
degree. -/
abbrev Ch (P : Type u) : Type u := FreeAbelianGroup (List P)

/-- Two additive maps out of the chains agree as soon as they agree on lists. -/
theorem hom_ext {A : Type*} [AddCommGroup A] {F G : Ch P →+ A}
    (h : ∀ l, F (of l) = G (of l)) : F = G := by
  ext x
  exact h x

theorem ext_apply {A : Type*} [AddCommGroup A] {F G : Ch P →+ A}
    (h : ∀ l, F (of l) = G (of l)) x : F x = G x := by
  rw [hom_ext h]

/-! ### The basic operators -/

/-- Prepending a fixed element to every list. -/
def consMap (a : P) : Ch P →+ Ch P := lift fun l => of (a :: l)

@[simp] theorem consMap_of (a : P) (l : List P) : consMap a (of l) = of (a :: l) :=
  lift_apply_of _ _

/-- Prepending a fixed list to every list. -/
def consList (pre : List P) : Ch P →+ Ch P := lift fun l => of (pre ++ l)

@[simp] theorem consList_of (pre l : List P) : consList pre (of l) = of (pre ++ l) :=
  lift_apply_of _ _

@[simp] theorem consList_nil x : consList ([] : List P) x = x := by
  refine ext_apply (F := consList ([] : List P)) (G := AddMonoidHom.id _) ?_ x
  intro l; simp

theorem consList_consMap (pre : List P) (a : P) (x : Ch P) :
    consList pre (consMap a x) = consList (pre ++ [a]) x := by
  refine ext_apply (F := (consList pre).comp (consMap a)) (G := consList (pre ++ [a])) ?_ x
  intro l; simp

/-- The boundary, on a basis element. -/
def bdryOn : List P → Ch P
  | [] => 0
  | a :: t => of t - consMap a (bdryOn t)

/-- The boundary map of the augmented chain complex of the nerve. -/
def bdry : Ch P →+ Ch P := lift bdryOn

@[simp] theorem bdry_of (l : List P) : bdry (of l) = bdryOn l := lift_apply_of _ _

@[simp] theorem bdryOn_nil : bdryOn ([] : List P) = 0 := rfl

theorem bdryOn_cons (a : P) (t : List P) : bdryOn (a :: t) = of t - consMap a (bdryOn t) := rfl

/-- The boundary of a chain prefixed by one element. -/
theorem bdry_consMap (a : P) (x : Ch P) : bdry (consMap a x) = x - consMap a (bdry x) := by
  refine ext_apply (F := bdry.comp (consMap a))
    (G := (AddMonoidHom.id _) - (consMap a).comp bdry) ?_ x
  intro l
  simp [bdryOn_cons]

/-- `∂ ∘ ∂ = 0`: the chains of the nerve form a complex. -/
theorem bdry_bdry (x : Ch P) : bdry (bdry x) = 0 := by
  refine ext_apply (F := bdry.comp bdry) (G := 0) ?_ x
  intro l
  simp
  induction l with
  | nil => simp
  | cons a t ih => simp_all [bdryOn_cons, map_sub, bdry_of, bdry_consMap]

/-- Pushing chains forward along a map of posets. -/
def cmap (f : P → Q) : Ch P →+ Ch Q := lift fun l => of (l.map f)

@[simp] theorem cmap_of (f : P → Q) l : cmap f (of l) = of (l.map f) :=
  lift_apply_of _ _

@[simp] theorem cmap_id (x : Ch P) : cmap id x = x := by
  refine ext_apply (F := cmap id) (G := AddMonoidHom.id _) ?_ x
  intro l; simp

theorem cmap_consMap (f : P → Q) a x :
    cmap f (consMap a x) = consMap (f a) (cmap f x) := by
  refine ext_apply (F := (cmap f).comp (consMap a))
    (G := (consMap (f a)).comp (cmap f)) ?_ x
  intro l; simp

/-- Pushforward is a chain map. -/
theorem cmap_bdry (f : P → Q) (x : Ch P) : cmap f (bdry x) = bdry (cmap f x) := by
  refine ext_apply (F := (cmap f).comp bdry) (G := bdry.comp (cmap f)) ?_ x
  intro l
  simp
  induction l with
  | nil => simp
  | cons a t ih => simp_all [List.map_cons, bdryOn_cons, map_sub, cmap_consMap, cmap_of]

/-! ### The prism operator -/

/-- The prism operator `P_{f,g}[σ₀,…,σ_k] = Σ_i (-1)^i [f σ₀,…,f σ_i, g σ_i,…,g σ_k]`, on a
basis element, in its recursive form. -/
def prismOn (f g : P → P) : List P → Ch P
  | [] => 0
  | a :: t => of (f a :: (a :: t).map g) - consMap (f a) (prismOn f g t)

/-- The prism operator of a pair of order maps. -/
def prism (f g : P → P) : Ch P →+ Ch P := lift (prismOn f g)

@[simp] theorem prism_of (f g : P → P) l : prism f g (of l) = prismOn f g l :=
  lift_apply_of _ _

theorem prismOn_cons (f g : P → P) (a : P) (t : List P) :
    prismOn f g (a :: t) = of (f a :: (a :: t).map g) - consMap (f a) (prismOn f g t) := rfl

/-- The prism operator on a chain prefixed by one element. -/
theorem prism_consMap (f g : P → P) a x :
    prism f g (consMap a x) =
      consMap (f a) (consMap (g a) (cmap g x)) - consMap (f a) (prism f g x) := by
  refine ext_apply (F := (prism f g).comp (consMap a))
    (G := ((consMap (f a)).comp ((consMap (g a)).comp (cmap g))) -
      (consMap (f a)).comp (prism f g)) ?_ x
  intro l
  simp [prismOn_cons]

/-- **The prism identity**: `∂ P_{f,g} + P_{f,g} ∂ = g_* - f_*`.  No hypothesis on `f` and `g`
is needed; monotonicity and `f ≤ g` enter only through the fact that the operator preserves the
increasing chains (`FiniteChains.Nerve.prism_mem_inc`). -/
theorem bdry_prism_add_prism_bdry (f g : P → P) (x : Ch P) :
    bdry (prism f g x) + prism f g (bdry x) = cmap g x - cmap f x := by
  refine ext_apply (F := bdry.comp (prism f g) + (prism f g).comp bdry) (G := cmap g - cmap f) (fun l => ?_) x
  simp only [AddMonoidHom.add_apply, AddMonoidHom.sub_apply, AddMonoidHom.coe_comp, Function.comp_apply]
  induction l with
  | nil => simp [prismOn]
  | cons a t ih =>
      change bdry (prism f g (consMap a (of t))) + prism f g (bdry (consMap a (of t))) =
        cmap g (consMap a (of t)) - cmap f (consMap a (of t))
      have h3 : consMap (f a) (bdry (prism f g (of t))) + consMap (f a) (prism f g (bdry (of t))) =
          consMap (f a) (cmap g (of t)) - consMap (f a) (cmap f (of t)) := by rw [← map_add, ih, map_sub]
      rw [prism_consMap, map_sub, bdry_consMap, bdry_consMap, bdry_consMap, map_sub,
        bdry_consMap, map_sub, prism_consMap, cmap_bdry, cmap_consMap, cmap_consMap]
      linear_combination (norm := abel) h3

/-! ### Increasing chains -/

variable [Preorder P]

/-- The simplicial chains of the order complex: the subgroup generated by the weakly increasing
lists (the nondegenerate ones are the simplices of the order complex, the degenerate ones are
the extra basis elements of the unnormalised complex of the nerve). -/
def Inc (P : Type u) [Preorder P] : AddSubgroup (Ch P) :=
  AddSubgroup.closure {x : Ch P | ∃ l : List P, List.IsChain (· ≤ ·) l ∧ x = of l}

theorem of_mem_inc {l : List P} (hl : List.IsChain (· ≤ ·) l) : of l ∈ Inc P :=
  AddSubgroup.subset_closure ⟨l, hl, rfl⟩

/-- Removing an element from an increasing list leaves an increasing list. -/
theorem isChain_append_of_isChain_append_cons {pre t : List P} {a : P}
    (h : List.IsChain (· ≤ ·) (pre ++ a :: t)) : List.IsChain (· ≤ ·) (pre ++ t) := by grind

/-- The boundary of an increasing list, with any increasing prefix adjoined, is an increasing
chain. -/
theorem consList_bdryOn_mem_inc :
    ∀ l pre, List.IsChain (· ≤ ·) (pre ++ l) → consList pre (bdryOn l) ∈ Inc P := by
  intro l
  induction l with
  | nil => intro pre _; simp
  | cons a t ih =>
      intro pre hpre
      rw [bdryOn_cons, map_sub, consList_of, consList_consMap]
      refine AddSubgroup.sub_mem _ ?_ ?_
      · exact of_mem_inc (isChain_append_of_isChain_append_cons hpre)
      · simp_all

theorem bdryOn_mem_inc {l} (hl : List.IsChain (· ≤ ·) l) : bdryOn l ∈ Inc P := by
  have := consList_bdryOn_mem_inc l [] (by simpa using hl)
  simpa using this

/-- The boundary preserves the increasing chains. -/
theorem bdry_mem_inc {x} (hx : x ∈ Inc P) : bdry x ∈ Inc P := by
  refine AddSubgroup.closure_induction (p := fun y _ => bdry y ∈ Inc P) ?_ ?_ ?_ ?_ hx
  · rintro y ⟨l, hl, rfl⟩
    simpa using bdryOn_mem_inc hl
  · simp
  · intro y z _ _ hy hz
    simpa using AddSubgroup.add_mem _ hy hz
  · simp_all

/-- Pushing forward along a monotone map preserves the increasing chains. -/
theorem cmap_mem_inc {f : P → P} (hf : Monotone f) {x : Ch P} (hx : x ∈ Inc P) :
    cmap f x ∈ Inc P := by
  refine AddSubgroup.closure_induction (p := fun y _ => cmap f y ∈ Inc P) ?_ ?_ ?_ ?_ hx
  · rintro y ⟨l, hl, rfl⟩
    rw [cmap_of]
    exact of_mem_inc (List.isChain_map_of_isChain f (fun _ _ h => hf h) hl)
  · simp
  · aesop
  · simp_all

/-- The prism of an increasing list, with any increasing prefix adjoined, is an increasing
chain.  This is where `f ≤ g` is used. -/
theorem consList_prismOn_mem_inc {f g} (hg : Monotone g)
    (hfg : ∀ p, f p ≤ g p) :
    ∀ l pre, List.IsChain (· ≤ ·) l → List.IsChain (· ≤ ·) (pre ++ l.map f) →
      consList pre (prismOn f g l) ∈ Inc P := by
  intro l
  induction l with
  | nil => simp [prismOn]
  | cons a t ih =>
      intro pre hl hpre
      rw [prismOn_cons, map_sub, consList_of, consList_consMap]
      refine AddSubgroup.sub_mem _ ?_ ?_
      · refine of_mem_inc ?_
        rw [List.isChain_append] at hpre ⊢
        obtain ⟨hp, hmf, hlast⟩ := hpre
        refine ⟨hp, ?_, ?_⟩
        · rw [List.isChain_cons]
          refine ⟨?_, List.isChain_map_of_isChain g (fun _ _ h => hg h) hl⟩
          intro y hy
          have hya : y = g a := by simpa [eq_comm] using hy
          rw [hya]
          exact hfg a
        · simp_all
      · grind

/-- The prism operator preserves the increasing chains. -/
theorem prism_mem_inc {f g : P → P} (hf : Monotone f) (hg : Monotone g) (hfg : ∀ p, f p ≤ g p)
    {x : Ch P} (hx : x ∈ Inc P) : prism f g x ∈ Inc P := by
  refine AddSubgroup.closure_induction (p := fun y _ => prism f g y ∈ Inc P) ?_ ?_ ?_ ?_ hx
  · rintro y ⟨l, hl, rfl⟩
    rw [prism_of]
    have := consList_prismOn_mem_inc hg hfg l [] hl (by
      simpa using List.isChain_map_of_isChain f (fun _ _ h => hf h) hl)
    simpa using this
  · simp
  · aesop
  · simp_all

/-! ### The contraction -/

variable (ρ : P → P) (d : P)

/-- The contracting homotopy of the source text: `P_{ρ,id} - P_{ρ,c_d}`, corrected by the cone
on `d` which kills the constant map. -/
def contraction : Ch P →+ Ch P :=
  prism ρ id - prism ρ (fun _ => d) + (consMap d).comp (cmap (fun _ => d))

/-- **The augmented chain complex of the nerve is contractible.**  The identity is the boundary
of the explicit homotopy. -/
theorem bdry_contraction_add_contraction_bdry (x : Ch P) :
    bdry (contraction ρ d x) + contraction ρ d (bdry x) = x := by
  have t1 : bdry (prism ρ id x) + prism ρ id (bdry x) = x - cmap ρ x := by simp [bdry_prism_add_prism_bdry]
  have t2 : bdry (prism ρ (fun _ => d) x) + prism ρ (fun _ => d) (bdry x) =
      cmap (fun _ => d) x - cmap ρ x := bdry_prism_add_prism_bdry _ _ x
  have t3 : bdry (consMap d (cmap (fun _ => d) x)) + consMap d (cmap (fun _ => d) (bdry x)) =
      cmap (fun _ => d) x := by
    rw [bdry_consMap, cmap_bdry]
    abel
  simp [contraction, AddMonoidHom.add_apply, AddMonoidHom.sub_apply, AddMonoidHom.coe_comp,
    Function.comp_apply, map_add, map_sub]
  grind

/-- The head of a constant list is the constant. -/
theorem eq_of_mem_head?_map_const {l : List P} {y : P}
    (hy : y ∈ (l.map (fun _ => d)).head?) : y = d := by grind

/-- Constant lists are increasing. -/
theorem isChain_map_const (l : List P) : List.IsChain (· ≤ ·) (l.map (fun _ => d)) := by
  induction l with
  | nil => simp
  | cons a t ih =>
      rw [List.map_cons, List.isChain_cons]
      refine ⟨?_, ih⟩
      intro y hy
      rw [eq_of_mem_head?_map_const d hy]

theorem cone_const_mem_inc (x : Ch P) : consMap d (cmap (fun _ => d) x) ∈ Inc P := by
  refine FreeAbelianGroup.induction_on x (by simp) (fun l => ?_) (fun l hl => by
    simpa using AddSubgroup.neg_mem _ hl) (fun u v hu hv => by
    simpa using AddSubgroup.add_mem _ hu hv)
  rw [cmap_of, consMap_of]
  refine of_mem_inc ?_
  rw [List.isChain_cons]
  refine ⟨?_, isChain_map_const d l⟩
  grind

/-- The contraction preserves the increasing chains. -/
theorem contraction_mem_inc (hρ : Monotone ρ) (hρle : ∀ p, ρ p ≤ p)
    (hρd : ∀ p, ρ p ≤ d) {x} (hx : x ∈ Inc P) : contraction ρ d x ∈ Inc P := by
  have h1 := prism_mem_inc hρ monotone_id hρle hx
  have h2 :=
    prism_mem_inc hρ (monotone_const) hρd hx
  have h3 := cone_const_mem_inc d x
  simp [contraction, AddMonoidHom.add_apply, AddMonoidHom.sub_apply, AddMonoidHom.coe_comp,
    Function.comp_apply]
  exact AddSubgroup.add_mem _ (AddSubgroup.sub_mem _ h1 h2) h3

/-- **Acyclicity of the order complex**: if `ρ` is monotone with `ρ ≤ id` and `ρ ≤ c_d`, then
every increasing cycle — in every degree, including the augmentation degree — is the boundary of
an increasing chain. -/
theorem exists_bdry_eq_of_cycle (hρ : Monotone ρ) (hρle : ∀ p, ρ p ≤ p)
    (hρd : ∀ p, ρ p ≤ d) {x : Ch P} (hx : x ∈ Inc P) (hcyc : bdry x = 0) :
    ∃ y ∈ Inc P, bdry y = x := by
  refine ⟨contraction ρ d x, contraction_mem_inc ρ d hρ hρle hρd hx, ?_⟩
  have := bdry_contraction_add_contraction_bdry ρ d x
  simp_all

end Nerve

namespace Nerve


open FreeAbelianGroup

/-! ### The support criterion -/

section Support

variable {X : Type u}

/-- **Membership in the subgroup generated by a set of basis elements, read off the support.** -/
theorem mem_closure_image_of_iff (S : Set X) (x : FreeAbelianGroup X) :
    x ∈ AddSubgroup.closure (FreeAbelianGroup.of '' S) ↔ ∀ y ∈ x.support, y ∈ S := by
  classical
  constructor
  · intro hx
    refine AddSubgroup.closure_induction (p := fun z _ => ∀ y ∈ z.support, y ∈ S) ?_ ?_ ?_ ?_ hx
    · grind [support_of]
    · simp
    · intro u v _ _ hu hv y hy
      rcases Finset.mem_union.1 (support_add u v hy) with h | h
      exacts [hu y h, hv y h]
    · simp_all
  · intro h
    have key : ∀ f, (∀ y ∈ f.support, y ∈ S) →
        (equivFinsupp X).symm f ∈ AddSubgroup.closure (FreeAbelianGroup.of '' S) := by
      intro f
      induction f using Finsupp.induction with
      | zero => intro _; simp
      | @single_add a b f ha hb ih =>
          intro hsup
          have hsupport :=
            Finsupp.support_single_add ha hb
          aesop
    have hx : x = (equivFinsupp X).symm ((equivFinsupp X) x) := by simp
    rw [hx]
    exact key _ h

end Support

/-! ### Chains supported on a subposet -/

variable {P Q : Type u} [Preorder P]

/-- The admissible increasing lists with all vertices in `A`. -/
def IncLists (A : P → Prop) : Set (List P) :=
  {l : List P | List.IsChain (· ≤ ·) l ∧ ∀ a ∈ l, A a}

/-- **The chains supported on the subposet `A`**: the subgroup `C_*(A)` of `ℤ[List P]` generated
by the increasing lists whose vertices all satisfy `A`. -/
def IncOn (A : P → Prop) : AddSubgroup (Ch P) :=
  AddSubgroup.closure (FreeAbelianGroup.of '' IncLists A)

/-- **The support criterion for `C_*(A)`.** -/
theorem mem_incOn_iff {A : P → Prop} (x : Ch P) :
    x ∈ IncOn A ↔ ∀ l ∈ x.support, List.IsChain (· ≤ ·) l ∧ ∀ a ∈ l, A a :=
  mem_closure_image_of_iff _ x

theorem of_mem_incOn {A : P → Prop} {l : List P} (hl : List.IsChain (· ≤ ·) l)
    (hA : ∀ a ∈ l, A a) : FreeAbelianGroup.of l ∈ IncOn A :=
  AddSubgroup.subset_closure ⟨l, ⟨hl, hA⟩, rfl⟩

/-- The support criterion for the full complex of increasing chains. -/
theorem mem_inc_iff (x : Ch P) :
    x ∈ Inc P ↔ ∀ l ∈ x.support, List.IsChain (· ≤ ·) l := by
  have hset : {x : Ch P | ∃ l, List.IsChain (· ≤ ·) l ∧ x = FreeAbelianGroup.of l} =
      FreeAbelianGroup.of '' {l : List P | List.IsChain (· ≤ ·) l} := by
    ext y
    constructor <;> grind
  rw [Inc, hset]
  exact mem_closure_image_of_iff _ x

theorem incOn_le_inc (A : P → Prop) : IncOn A ≤ Inc P := by
  intro x hx
  rw [mem_inc_iff]
  intro l hl
  simp_all [mem_incOn_iff]

theorem incOn_mono {A B : P → Prop} (h : ∀ p, A p → B p) : IncOn A ≤ IncOn B := by
  intro x hx
  rw [mem_incOn_iff] at hx ⊢
  grind


/-- **`C_*(A) ∩ C_*(B) = C_*(A ∩ B)`.** -/
theorem incOn_inf (A B : P → Prop) :
    IncOn A ⊓ IncOn B = IncOn (fun p => A p ∧ B p) := by
  ext x
  simp [AddSubgroup.mem_inf, mem_incOn_iff]
  grind

/-! ### The boundary preserves `C_*(A)` -/

theorem consList_bdryOn_mem_incOn (A : P → Prop) :
    ∀ l pre, List.IsChain (· ≤ ·) (pre ++ l) → (∀ a ∈ pre ++ l, A a) →
      consList pre (bdryOn l) ∈ IncOn A := by
  intro l
  induction l with
  | nil => intro pre _ _; simp
  | cons a t ih =>
      intro pre hchain hall
      rw [bdryOn_cons, map_sub, consList_of, consList_consMap]
      refine AddSubgroup.sub_mem _ ?_ ?_
      · refine of_mem_incOn (isChain_append_of_isChain_append_cons hchain) ?_
        intro b hb
        rcases List.mem_append.1 hb with h | h
        · simp_all
        · simp_all
      · grind

theorem bdryOn_mem_incOn {A : P → Prop} {l} (hl : List.IsChain (· ≤ ·) l)
    (hA : ∀ a ∈ l, A a) : bdryOn l ∈ IncOn A := by
  have := consList_bdryOn_mem_incOn A l [] (by simpa using hl) (by simpa using hA)
  simpa using this

/-- The boundary preserves the chains supported on a subposet. -/
theorem bdry_mem_incOn {A : P → Prop} {x} (hx : x ∈ IncOn A) : bdry x ∈ IncOn A := by
  refine AddSubgroup.closure_induction (p := fun y _ => bdry y ∈ IncOn A) ?_ ?_ ?_ ?_ hx
  · rintro y ⟨l, ⟨hl, hA⟩, rfl⟩
    simpa using bdryOn_mem_incOn hl hA
  · simp
  · aesop
  · simp_all

/-! ### Unmixedness and the splitting of chains of a union -/

/-- Every increasing list with vertices in the union lies entirely in one of the two pieces.
This is where "unmixedness" of the covering is used: any two vertices of an increasing list are
comparable, so a vertex outside `A` forces every vertex into `B`. -/
theorem forall_mem_or_of_unmixed {A B U : P → Prop}
    (hmix : ∀ a b : P, a ≤ b → U a → U b → (A a ∧ A b) ∨ (B a ∧ B b))
    {l} (hl : List.IsChain (· ≤ ·) l) (hlU : ∀ a ∈ l, U a) :
    (∀ a ∈ l, A a) ∨ (∀ a ∈ l, B a) := by
  by_cases hA : ∀ a ∈ l, A a
  · exact Or.inl hA
  · refine Or.inr ?_
    push Not at hA
    obtain ⟨c₀, hc₀l, hc₀⟩ := hA
    have hpair : ∀ x ∈ l, ∀ y ∈ l, x ≤ y ∨ y ≤ x := by
      have hpw : l.Pairwise (fun x y : P => x ≤ y ∨ y ≤ x) :=
        (List.IsChain.pairwise hl).imp (fun h => Or.inl h)
      intro x hx y hy
      by_cases hxy : x = y
      · simp_all
      · letI : Std.Symm (fun x y : P => x ≤ y ∨ y ≤ x) := ⟨fun _ _ h => h.symm⟩
        exact hpw.forall hx hy hxy
    intro c hc
    rcases hpair c₀ hc₀l c hc with h | h
    · grind
    · grind

/-- **Splitting a chain of the union.**  The decomposition is defined on the basis: a list goes
into `a` if all its vertices lie in `A`, and into `b` otherwise. -/
theorem exists_split_of_unmixed {A B U : P → Prop}
    (hmix : ∀ a b, a ≤ b → U a → U b → (A a ∧ A b) ∨ (B a ∧ B b))
    {z} (hz : z ∈ IncOn U) :
    ∃ a ∈ IncOn A, ∃ b ∈ IncOn B, z = a + b := by
  refine AddSubgroup.closure_induction
    (p := fun y _ => ∃ a ∈ IncOn A, ∃ b ∈ IncOn B, y = a + b) ?_ ?_ ?_ ?_ hz
  · rintro y ⟨l, ⟨hl, hlU⟩, rfl⟩
    rcases forall_mem_or_of_unmixed hmix hl hlU with h | h
    · exact ⟨FreeAbelianGroup.of l, of_mem_incOn hl h, 0, AddSubgroup.zero_mem _, by simp⟩
    · exact ⟨0, AddSubgroup.zero_mem _, FreeAbelianGroup.of l, of_mem_incOn hl h, by simp⟩
  · exact ⟨0, AddSubgroup.zero_mem _, 0, AddSubgroup.zero_mem _, by simp⟩
  · rintro y z _ _ ⟨a, ha, b, hb, rfl⟩ ⟨a', ha', b', hb', rfl⟩
    exact ⟨a + a', AddSubgroup.add_mem _ ha ha', b + b', AddSubgroup.add_mem _ hb hb', by abel⟩
  · rintro y _ ⟨a, ha, b, hb, rfl⟩
    exact ⟨-a, AddSubgroup.neg_mem _ ha, -b, AddSubgroup.neg_mem _ hb, by abel⟩

/-! ### The gluing computation -/

/-- Acyclicity of the part of the complex supported on `A`: every cycle supported on `A` is the
boundary of a chain supported on `A`. -/
def AcyclicIn (A : P → Prop) : Prop :=
  ∀ x ∈ IncOn A, bdry x = 0 → ∃ y ∈ IncOn A, bdry y = x

theorem acyclicIn_congr {A B : P → Prop} (h : ∀ p, A p ↔ B p) (hA : AcyclicIn A) :
    AcyclicIn B := by
  have hAB := (fun h => le_antisymm (incOn_mono fun p hp => (h p).1 hp) (incOn_mono fun p hp => (h p).2 hp)) h
  intro x hx hcyc
  obtain ⟨y, hy, hdy⟩ := hA x (by rw [hAB]; exact hx) hcyc
  grind

/-- **The chain-level gluing step.**  If the two pieces and their intersection have vanishing
homology (in all degrees, in the augmented complex), so does their union. -/
theorem acyclicIn_union_of_unmixed {A B U : P → Prop}
    (hU : ∀ p, U p ↔ (A p ∨ B p))
    (hmix : ∀ a b, a ≤ b → U a → U b → (A a ∧ A b) ∨ (B a ∧ B b))
    (hA : AcyclicIn A) (hB : AcyclicIn B) (hJ : AcyclicIn (fun p => A p ∧ B p)) :
    AcyclicIn U := by
  intro z hz hcyc
  obtain ⟨a, ha, b, hb, rfl⟩ := exists_split_of_unmixed hmix hz
  -- `t = ∂a = -∂b` is a cycle supported on the intersection
  have hda := bdry_mem_incOn ha
  have hdb := bdry_mem_incOn hb
  have hsum : bdry a + bdry b = 0 := by rw [← map_add]; exact hcyc
  have hdaB : bdry a ∈ IncOn B := by
    have : bdry a = -bdry b := by linear_combination (norm := abel) hsum
    rw [this]
    exact AddSubgroup.neg_mem _ hdb
  have htJ : bdry a ∈ IncOn (fun p => A p ∧ B p) := by
    rw [← incOn_inf]
    exact ⟨hda, hdaB⟩
  obtain ⟨u, hu, hdu⟩ := hJ (bdry a) htJ (by simp [bdry_bdry])
  have huA := (incOn_mono (fun p hp => hp.1)) hu
  have huB := (incOn_mono (fun p hp => hp.2)) hu
  -- `a - u` and `b + u` are cycles of the two pieces
  obtain ⟨p, hp, hdp⟩ := hA (a - u) (AddSubgroup.sub_mem _ ha huA) (by
    rw [map_sub, hdu, sub_self])
  obtain ⟨q, hq, hdq⟩ := hB (b + u) (AddSubgroup.add_mem _ hb huB) (by
    rw [map_add, hdu]
    linear_combination (norm := abel) hsum)
  refine ⟨p + q, AddSubgroup.add_mem _ ?_ ?_, ?_⟩
  · exact incOn_mono (fun r hr => (hU r).2 (Or.inl hr)) hp
  · exact incOn_mono (fun r hr => (hU r).2 (Or.inr hr)) hq
  · simp_all

/-! ### Transfer between a subposet and the chains supported on it -/

section Transfer

variable (A : P → Prop)

theorem cmap_val_mem_incOn {x} (hx : x ∈ Inc {p : P // A p}) :
    cmap (Subtype.val) x ∈ IncOn A := by
  refine AddSubgroup.closure_induction (p := fun y _ => cmap (Subtype.val) y ∈ IncOn A)
    ?_ ?_ ?_ ?_ hx
  · rintro y ⟨l, hl, rfl⟩
    rw [cmap_of]
    refine of_mem_incOn ?_ ?_
    · exact List.isChain_map_of_isChain (Subtype.val : {p : P // A p} → P) (fun _ _ h => h) hl
    · simp_all
  · simp
  · intro y z _ _ hy hz
    simpa using AddSubgroup.add_mem _ hy hz
  · simp_all

theorem exists_preimage_of_mem_incOn {x : Ch P} (hx : x ∈ IncOn A) :
    ∃ x' ∈ Inc {p : P // A p}, cmap (Subtype.val) x' = x := by
  refine AddSubgroup.closure_induction
    (p := fun y _ => ∃ y' ∈ Inc {p : P // A p}, cmap (Subtype.val) y' = y) ?_ ?_ ?_ ?_ hx
  · rintro y ⟨l, ⟨hl, hA⟩, rfl⟩
    refine ⟨FreeAbelianGroup.of (l.attachWith A hA), of_mem_inc ?_, ?_⟩
    · have hmap : (l.attachWith A hA).map Subtype.val = l := by
        simp
      have : List.IsChain (· ≤ ·) ((l.attachWith A hA).map (Subtype.val : {p // A p} → P)) := by simp_all
      exact List.isChain_of_isChain_map (f := (Subtype.val : {p // A p} → P))
        (fun _ _ h => h) this
    · simp_all
  · aesop
  · rintro y z _ _ ⟨y', hy', rfl⟩ ⟨z', hz', rfl⟩
    exact ⟨y' + z', AddSubgroup.add_mem _ hy' hz', by simp⟩
  · rintro y _ ⟨y', hy', rfl⟩
    exact ⟨-y', AddSubgroup.neg_mem _ hy', by simp⟩

/-- The pushforward along the inclusion of a nonempty subposet is injective: it has the
retraction induced by any retraction of the inclusion of types. -/
theorem cmap_val_injective (hne : ∃ p, A p) :
    Function.Injective (cmap (Subtype.val : {p : P // A p} → P)) := by
  classical
  obtain ⟨p₀, hp₀⟩ := hne
  set r : P → {p : P // A p} := fun p => if h : A p then ⟨p, h⟩ else ⟨p₀, hp₀⟩ with hr
  have hcomp : ∀ q, r q.1 = q := by simp_all
  intro x y hxy
  have h : ∀ z, cmap r (cmap (Subtype.val) z) = z := by
    intro z
    refine ext_apply (F := (cmap r).comp (cmap (Subtype.val : {p : P // A p} → P)))
      (G := AddMonoidHom.id _) ?_ z
    intro l
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, cmap_of, List.map_map,
      AddMonoidHom.id_apply]
    congr 1
    have : (fun q => r q.1) = id := by grind
    simp [Function.comp_def, this]
  grind

/-- **Transfer of acyclicity from the subposet to the chains supported on it.** -/
theorem acyclicIn_of_subtype (hne : ∃ p, A p)
    (hsub : ∀ x ∈ Inc {p : P // A p}, bdry x = 0 →
      ∃ y ∈ Inc {p : P // A p}, bdry y = x) :
    AcyclicIn A := by
  intro x hx hcyc
  obtain ⟨x', hx', rfl⟩ := exists_preimage_of_mem_incOn A hx
  have hcyc' : bdry x' = 0 := by
    refine cmap_val_injective A hne ?_
    rw [cmap_bdry, hcyc, map_zero]
  obtain ⟨y', hy', hdy'⟩ := hsub x' hx' hcyc'
  exact ⟨cmap (Subtype.val) y', cmap_val_mem_incOn A hy', by rw [← cmap_bdry, hdy']⟩

end Transfer

end Nerve

namespace Comb



variable {X Sg : Type u} [Preorder X] [Preorder Sg]

/-- The poset underlying the mapping cylinder of a monotone map `a : Σ →o X`. -/
def CylP (_a : Sg →o X) : Type u := X ⊕ Sg

namespace CylP

variable (a : Sg →o X)

/-- The order of the mapping cylinder: the two ends keep their own orders, and an element of the
outer end lies below the elements of `X` above its image. -/
protected def le : CylP a → CylP a → Prop
  | Sum.inl x, Sum.inl y => x ≤ y
  | Sum.inl _, Sum.inr _ => False
  | Sum.inr s, Sum.inl y => a s ≤ y
  | Sum.inr s, Sum.inr t => s ≤ t

instance : Preorder (CylP a) where
  le := CylP.le a
  le_refl p := by
    cases p with
    | inl x => exact le_refl x
    | inr s => exact le_refl s
  le_trans p q r hpq hqr := by
    cases p with
    | inl x =>
        cases q with
        | inl y =>
            cases r with
            | inl z => exact le_trans hpq hqr
            | inr t => exact hqr.elim
        | inr t => exact hpq.elim
    | inr s =>
        cases q with
        | inl y =>
            cases r with
            | inl z => exact le_trans hpq hqr
            | inr t => exact hqr.elim
        | inr t =>
            cases r with
            | inl z => exact le_trans (a.monotone hpq) hqr
            | inr u => exact le_trans hpq hqr

end CylP

variable (a : Sg →o X)

/-- The inclusion of the base. -/
def cylIn (x : X) : CylP a := Sum.inl x

/-- The inclusion of the **outer end**. -/
def cylOuter (s : Sg) : CylP a := Sum.inr s

/-- The retraction of the cylinder onto its base. -/
def cylRetr : CylP a → X := Sum.elim id a



theorem cylIn_injective : Function.Injective (cylIn a) := fun _ _ h => Sum.inl_injective h

theorem cylIn_monotone : Monotone (cylIn a) := fun _ _ h => h

theorem cylRetr_monotone : Monotone (cylRetr a) := by
  intro p q hpq
  cases p with
  | inl x =>
      cases q with
      | inl y => exact hpq
      | inr t => exact hpq.elim
  | inr s =>
      cases q with
      | inl y => exact hpq
      | inr t => exact a.monotone hpq

/-- The composite `ι ∘ r`, the "collapse the cylinder onto its base" map. -/
def cylCollapse : CylP a → CylP a := fun p => cylIn a (cylRetr a p)

theorem cylCollapse_monotone : Monotone (cylCollapse a) :=
  (cylIn_monotone a).comp (cylRetr_monotone a)

/-- The identity lies below the collapse: this is what makes the prism operator a chain
homotopy between them. -/
theorem le_cylIn_cylRetr p : p ≤ cylCollapse a p := by
  cases p with
  | inl x => exact le_refl x
  | inr s => exact le_refl (a s)

/-! ### The chain homotopy -/

end Comb

namespace Nerve


variable {P : Type u} [Preorder P] {Q : Type u} [Preorder Q]

/-! ### Pushforward along a monotone map -/

theorem cmap_comp (f : P → Q) {R : Type u} (g : Q → R) (x : Ch P) :
    cmap g (cmap f x) = cmap (g ∘ f) x := by
  refine ext_apply (F := (cmap g).comp (cmap f)) (G := cmap (g ∘ f)) ?_ x
  simp_all

/-- The image of an increasing chain under a monotone map all of whose values satisfy `B` is
supported on `B`. -/
theorem cmap_mem_incOn_of_maps {f} (hf : Monotone f) {B : Q → Prop}
    (hB : ∀ p, B (f p)) {x} (hx : x ∈ Inc P) : cmap f x ∈ IncOn B := by
  refine AddSubgroup.closure_induction (p := fun y _ => cmap f y ∈ IncOn B) ?_ ?_ ?_ ?_ hx
  · rintro y ⟨l, hl, rfl⟩
    rw [cmap_of]
    refine of_mem_incOn (List.isChain_map_of_isChain f (fun _ _ h => hf h) hl) ?_
    intro a ha
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha
    exact hB b
  · simp
  · aesop
  · simp_all

/-- Pushforward along a monotone map of (possibly different) posets preserves increasing
chains. -/
theorem cmap_mem_inc_of_monotone {f : P → Q} (hf : Monotone f) {x : Ch P} (hx : x ∈ Inc P) :
    cmap f x ∈ Inc Q :=
  incOn_le_inc _
    (cmap_mem_incOn_of_maps (B := fun _ => True) hf (fun _ => trivial) hx)

/-- Acyclicity is transported along an order isomorphism of posets. -/
theorem exists_bdry_eq_of_cycle_of_orderIso (e : P ≃o Q)
    (h : ∀ x ∈ Inc Q, bdry x = 0 → ∃ y ∈ Inc Q, bdry y = x) :
    ∀ x ∈ Inc P, bdry x = 0 → ∃ y ∈ Inc P, bdry y = x := by
  intro x hx hcyc
  have hx' := cmap_mem_inc_of_monotone (f := (e : P → Q)) e.monotone hx
  have hcyc' : bdry (cmap e x) = 0 := by rw [← cmap_bdry, hcyc, map_zero]
  obtain ⟨y, hy, hdy⟩ := h _ hx' hcyc'
  refine ⟨cmap e.symm y,
    cmap_mem_inc_of_monotone (f := (e.symm : Q → P)) e.symm.monotone hy, ?_⟩
  rw [← cmap_bdry, hdy, cmap_comp]
  have hcomp : ((e.symm : Q → P) ∘ (e : P → Q)) = id := by aesop
  rw [hcomp, cmap_id]

/-! ### Relative acyclicity -/

/-- **Acyclicity of `U` relative to `B`**: every increasing cycle supported on `U` differs, by
the boundary of an increasing chain supported on `U`, from an increasing cycle supported on
`B`. -/
def AcyclicRelIn (U B : P → Prop) : Prop :=
  ∀ z ∈ IncOn U, bdry z = 0 →
    ∃ c ∈ IncOn B, ∃ y ∈ IncOn U, bdry c = 0 ∧ z = c + bdry y

/-- An acyclic piece is relatively acyclic over any subcomplex. -/
theorem acyclicRelIn_of_acyclicIn {U B : P → Prop} (hU : AcyclicIn U) : AcyclicRelIn U B := by
  intro z hz hcyc
  obtain ⟨y, hy, hdy⟩ := hU z hz hcyc
  exact ⟨0, AddSubgroup.zero_mem _, y, hy, by simp, by rw [hdy, zero_add]⟩

/-- **A piece that retracts onto part of `Base`, below the identity, is acyclic relative to
`Base`.**  This is the prism homotopy between the identity and the retraction: every cycle of
the piece is its own image under the retraction plus a boundary, and that image is a cycle
supported on `Base`.  It is exactly the situation of a modified chamber, which retracts onto its
copy of the base poset. -/
theorem acyclicRelIn_of_retraction {U Base : P → Prop} (hne : ∃ p, U p)
    (ρ : {p : P // U p} → {p : P // U p}) (hmono : Monotone ρ) (hρle : ∀ q, ρ q ≤ q)
    (hbase : ∀ q, Base (ρ q).1) :
    AcyclicRelIn U Base := by
  intro z hz hcyc
  obtain ⟨z', hz', rfl⟩ := exists_preimage_of_mem_incOn U hz
  have hcyc' : bdry z' = 0 := by
    refine cmap_val_injective U hne ?_
    rw [cmap_bdry, hcyc, map_zero]
  have hid :=
    bdry_prism_add_prism_bdry ρ id z'
  rw [hcyc', map_zero, add_zero, cmap_id] at hid
  have hyInc :=
    prism_mem_inc hmono monotone_id hρle hz'
  have hcInc := cmap_mem_inc hmono hz'
  refine ⟨cmap Subtype.val (cmap ρ z'), ?_, cmap Subtype.val (prism ρ id z'),
    cmap_val_mem_incOn U hyInc, ?_, ?_⟩
  · rw [cmap_comp]
    exact cmap_mem_incOn_of_maps
      (f := (Subtype.val : {p : P // U p} → P) ∘ ρ) (fun _ _ h => hmono h)
      (fun q => hbase q) hz'
  · rw [← cmap_bdry, ← cmap_bdry, hcyc', map_zero, map_zero]
  · have h : z' = cmap ρ z' + bdry (prism ρ id z') := by
      rw [hid]
      abel
    rw [← cmap_bdry, ← map_add, ← h]

end Nerve

namespace ASC


variable {P : Type u} [PartialOrder P]

/-- **The local conditions of a two-dimensional closed cell structure**, read on its face
poset: a rank function which is strictly monotone and at most two, exactly two vertices on
every edge, exactly two faces through every edge, and exactly two edges of a face through a
vertex of that face. -/
structure SurfaceRank (P : Type u) [PartialOrder P] where
  /-- The dimension of a cell. -/
  rk : P → ℕ
  /-- The rank increases strictly along the face order. -/
  rk_lt_of_lt : ∀ {x y : P}, x < y → rk x < rk y
  /-- The cell structure is two-dimensional. -/
  rk_le_two : ∀ x : P, rk x ≤ 2
  /-- Every edge has exactly two endpoints. -/
  two_vertices : ∀ e : P, rk e = 1 → ExactlyTwo (fun v : P => v < e)
  /-- Every edge lies in exactly two faces. -/
  two_faces : ∀ e : P, rk e = 1 → ExactlyTwo (fun f : P => e < f)
  /-- Every vertex of a face lies in exactly two edges of that face. -/
  two_edges : ∀ v f : P, rk v = 0 → rk f = 2 → v < f →
    ExactlyTwo (fun e : P => v < e ∧ e < f)
  /-- Every cell is a face of a two-dimensional cell. -/
  exists_face : ∀ x : P, ∃ f : P, rk f = 2 ∧ x ≤ f
  /-- Every two-dimensional cell has a vertex. -/
  exists_vertex : ∀ f : P, rk f = 2 → ∃ v : P, rk v = 0 ∧ v < f

namespace SurfaceRank

variable (S : SurfaceRank P)

theorem rk_eq_of_le_of_rk_le {x y} (S : SurfaceRank P) (h : x ≤ y) (hxy : S.rk y ≤ S.rk x) :
    x = y := by
  rcases h.lt_or_eq with hlt | rfl
  · exact absurd (S.rk_lt_of_lt hlt) (by omega)
  · rfl

/-- A cell of rank two is maximal. -/
theorem not_lt_of_rk_two {f x} (S : SurfaceRank P) (hf : S.rk f = 2) : ¬ f < x :=
  fun h => absurd (S.rk_lt_of_lt h) (by have := S.rk_le_two x; omega)

end SurfaceRank

/-! ### Transfer of `ExactlyTwo` along an equivalence of predicates -/

theorem ExactlyTwo.congr {α : Sort*} {P Q : α → Prop} (h : ExactlyTwo P)
    (hPQ : ∀ x, P x ↔ Q x) : ExactlyTwo Q := by
  obtain ⟨x, y, hxy, hx, hy, huniq⟩ := h
  exact ⟨x, y, hxy, (hPQ x).1 hx, (hPQ y).1 hy, fun z hz => huniq z ((hPQ z).2 hz)⟩

/-! ### The order complex of a surface poset -/

section OrderComplex

variable [DecidableEq P]

theorem isChain_pair_iff {x y} :
    IsChain (· ≤ ·) (({x, y} : Finset P) : Set P) ↔ (x ≤ y ∨ y ≤ x) := by
  constructor
  · intro h
    by_cases hxy : x = y
    · simp_all
    · aesop
  · intro h
    rintro a ha b hb hab
    simp [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · exact h
    · exact h.symm
    · exact absurd rfl hab

theorem mem_orderComplex_triple {x y z} (hxy : x ≤ y) :
    insert z ({x, y} : Finset P) ∈ (orderComplex P).faces ↔
      ((z ≤ x ∨ x ≤ z) ∧ (z ≤ y ∨ y ≤ z)) := by
  rw [mem_orderComplex]
  constructor
  · intro h
    rw [show ((insert z ({x, y} : Finset P) : Finset P) : Set P) = {z, x, y} by simp] at h
    have hz : z ∈ ({z, x, y} : Set P) := by simp
    have hx : x ∈ ({z, x, y} : Set P) := by simp
    have hy : y ∈ ({z, x, y} : Set P) := by simp
    exact ⟨le_or_le_of_isChain h hz hx, le_or_le_of_isChain h hz hy⟩
  · simp_all [isChain_triple]

namespace SurfaceRank

/-- The neighbours of an edge of the order complex, described by the ranks of its two cells. -/
theorem neighbours_iff (_S : SurfaceRank P) {x y z} (hxy : x < y) :
    (z ∉ ({x, y} : Finset P) ∧ insert z ({x, y} : Finset P) ∈ (orderComplex P).faces) ↔
      (z ≠ x ∧ z ≠ y ∧ (z ≤ x ∨ x ≤ z) ∧ (z ≤ y ∨ y ≤ z)) := by
  rw [mem_orderComplex_triple hxy.le]
  simp
  tauto

theorem neighbours_zero_one (S : SurfaceRank P) {x y z} (hxy : x < y) (hx : S.rk x = 0)
    (hy : S.rk y = 1) :
    (z ∉ ({x, y} : Finset P) ∧ insert z ({x, y} : Finset P) ∈ (orderComplex P).faces) ↔
      y < z := by
  rw [neighbours_iff S hxy]
  constructor
  · rintro ⟨hzx, hzy, hcx, hcy⟩
    have hxz : x < z := by
      rcases hcx with h | h
      · exact absurd h (fun hh => hzx (S.rk_eq_of_le_of_rk_le hh (by omega)))
      · grind [lt_of_le_of_ne]
    rcases hcy with h | h
    · -- `z < y` would force `rk z = 0`, contradicting `x < z`
      have hzlt := lt_of_le_of_ne h hzy
      have h1 := S.rk_lt_of_lt hxz
      have h2 := S.rk_lt_of_lt hzlt
      omega
    · grind [lt_of_le_of_ne]
  · grind

theorem neighbours_one_two (S : SurfaceRank P) {x y z} (hxy : x < y) (hx : S.rk x = 1)
    (hy : S.rk y = 2) :
    (z ∉ ({x, y} : Finset P) ∧ insert z ({x, y} : Finset P) ∈ (orderComplex P).faces) ↔
      z < x := by
  rw [neighbours_iff S hxy]
  constructor
  · rintro ⟨hzx, hzy, hcx, hcy⟩
    rcases hcx with h | h
    · exact lt_of_le_of_ne h hzx
    · -- `x < z` forces `rk z = 2`, and then `z` and `y` are two comparable maximal cells
      have hxz := lt_of_le_of_ne h (Ne.symm hzx)
      have hrz : S.rk z = 2 := by
        have := S.rk_lt_of_lt hxz
        have := S.rk_le_two z
        omega
      rcases hcy with h' | h'
      · exact absurd (S.rk_eq_of_le_of_rk_le h' (by omega)) hzy
      · exact absurd (S.rk_eq_of_le_of_rk_le h' (by omega)) (Ne.symm hzy)
  · grind

theorem neighbours_zero_two (S : SurfaceRank P) {x y z} (hxy : x < y) (hx : S.rk x = 0)
    (hy : S.rk y = 2) :
    (z ∉ ({x, y} : Finset P) ∧ insert z ({x, y} : Finset P) ∈ (orderComplex P).faces) ↔
      (x < z ∧ z < y) := by
  rw [neighbours_iff S hxy]
  constructor
  · rintro ⟨hzx, hzy, hcx, hcy⟩
    have hxz : x < z := by
      rcases hcx with h | h
      · exact absurd h (fun hh => hzx (S.rk_eq_of_le_of_rk_le hh (by omega)))
      · grind [lt_of_le_of_ne]
    refine ⟨hxz, ?_⟩
    rcases hcy with h | h
    · exact lt_of_le_of_ne h hzy
    · exact absurd (lt_of_le_of_ne h (Ne.symm hzy)) (S.not_lt_of_rk_two hy)
  · grind

/-- The rank of the smaller cell of an edge of the order complex is `0` or `1`, and the possible
pairs of ranks are `(0,1)`, `(1,2)` and `(0,2)`. -/
theorem rk_cases (S : SurfaceRank P) {x y} (hxy : x < y) :
    (S.rk x = 0 ∧ S.rk y = 1) ∨ (S.rk x = 1 ∧ S.rk y = 2) ∨ (S.rk x = 0 ∧ S.rk y = 2) := by
  have h1 := S.rk_lt_of_lt hxy
  have h2 := S.rk_le_two y
  omega

/-- **Every edge of the order complex lies in exactly two triangles.** -/
theorem edgeInTwoTriangles (S : SurfaceRank P) : EdgeInTwoTriangles (orderComplex P) := by
  have key : ∀ x y, x < y →
      ExactlyTwo (fun z => z ∉ ({x, y} : Finset P) ∧
        insert z ({x, y} : Finset P) ∈ (orderComplex P).faces) := by
    intro x y hxy
    rcases S.rk_cases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact (S.two_faces y hy).congr (fun z => (S.neighbours_zero_one hxy hx hy).symm)
    · exact (S.two_vertices x hx).congr (fun z => (S.neighbours_one_two hxy hx hy).symm)
    · exact (S.two_edges x y hx hy hxy).congr (fun z => (S.neighbours_zero_two hxy hx hy).symm)
  intro s hs hcard
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 hcard
  have hcomp := isChain_pair_iff.1 hs
  rcases hcomp with h | h
  · simp_all [lt_of_le_of_ne]
  · have hpair := Finset.pair_comm x y
    rw [hpair]
    exact key y x (lt_of_le_of_ne h (Ne.symm hxy))

/-- The order complex of a two-dimensional cell poset is two-dimensional. -/
theorem chain_card_le_three (S : SurfaceRank P) {s}
    (hs : s ∈ (orderComplex P).faces) : s.card ≤ 3 := by
  have hinj : Set.InjOn S.rk (s : Set P) := by
    intro a ha b hb hab
    rcases le_or_le_of_isChain hs ha hb with h | h
    · exact S.rk_eq_of_le_of_rk_le h (le_of_eq hab.symm)
    · exact (S.rk_eq_of_le_of_rk_le h (le_of_eq hab)).symm
  have hsub : s.image S.rk ⊆ ({0, 1, 2} : Finset ℕ) := by
    intro n hn
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hn
    have := S.rk_le_two a
    interval_cases h : S.rk a <;> simp
  have hcard :=
    Finset.card_image_of_injOn (by intro a ha b hb hab; exact hinj ha hb hab)
  calc s.card = (s.image S.rk).card := hcard.symm
    _ ≤ ({0, 1, 2} : Finset ℕ).card := Finset.card_le_card hsub
    _ = 3 := by decide

/-- **Every cell is a vertex of a triangle of the order complex.** -/
theorem vertexInTriangle (S : SurfaceRank P) x :
    ∃ s ∈ (orderComplex P).faces, s.card = 3 ∧ x ∈ s := by
  -- a two-cell above `x`, a vertex of it and an edge between them
  obtain ⟨f, hf, hxf⟩ := S.exists_face x
  obtain ⟨v, hv, hvf⟩ := S.exists_vertex f hf
  obtain ⟨e, -, -, ⟨hve, hef⟩, -, -⟩ := S.two_edges v f hv hf hvf
  have hchain : ({v, e, f} : Finset P) ∈ (orderComplex P).faces := by
    rw [mem_orderComplex]
    have :=
      isChain_triple (Or.inl hve.le) (Or.inl (hve.trans hef).le) (Or.inl hef.le)
    simpa [Finset.coe_insert] using this
  have hcard : ({v, e, f} : Finset P).card = 3 := by grind
  -- `x` is a face of `f`; it is `f` itself, or a vertex or an edge of `f`
  rcases eq_or_lt_of_le hxf with rfl | hlt
  · grind
  · have hrx : S.rk x = 0 ∨ S.rk x = 1 := by
      have := S.rk_lt_of_lt hlt
      omega
    rcases hrx with hrx | hrx
    · -- `x` is a vertex of `f`
      obtain ⟨e', -, -, ⟨hxe, he'f⟩, -, -⟩ := S.two_edges x f hrx hf hlt
      refine ⟨{x, e', f}, ?_, ?_, by simp⟩
      · simp_all [mem_orderComplex, Finset.coe_insert, isChain_triple, hxe.le, hxe.trans, he'f.le]
      · grind
    · -- `x` is an edge of `f`
      obtain ⟨w, -, -, hwx, -, -⟩ := S.two_vertices x hrx
      refine ⟨{w, x, f}, ?_, ?_, by simp⟩
      · rw [mem_orderComplex]
        have :=
          isChain_triple (Or.inl hwx.le) (Or.inl (hwx.trans hlt).le) (Or.inl hlt.le)
        simpa [Finset.coe_insert] using this
      · grind

end SurfaceRank

end OrderComplex

structure ClosedSurfacePoset (P : Type u) [PartialOrder P] where
  toSurfaceRank : SurfaceRank P

end ASC

theorem exists_stage_satisfying_all {ι : Type*} [DecidableEq ι] {m : ℕ}
    (S : Finset ι) (hcard : S.card ≤ m) (P : ℕ → ι → Prop)
    (hlater : ∀ r, ∀ v, ¬ P r v → ∀ s, r < s → s ≤ m → P s v) :
    ∃ r ≤ m, ∀ v ∈ S, P r v := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀⟩
  · aesop
  -- The stages at which some requirement from `S` fails.
  set bad :=
    (Finset.range (m + 1)).filter (fun r => ∃ v ∈ S, ¬ P r v) with hbad
  -- Each requirement fails at most once, so `bad` injects into `S`.
  have hbadcard : bad.card ≤ S.card := by
    have hmem : ∀ r ∈ bad, ∃ v ∈ S, ¬ P r v := by simp_all
    choose w hwS hwP using hmem
    refine Finset.card_le_card_of_injOn (fun r => if h : r ∈ bad then w r h else v₀)
      ?_ ?_
    · intro r hr
      simp at hr
      simp [dif_pos hr]
      exact hwS r hr
    · intro r hr s hs hrs
      simp at hr hs
      simp [dif_pos hr, dif_pos hs] at hrs
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · grind
      · grind
  -- There are `m + 1` stages but at most `m` bad ones.
  have hsub : bad ⊆ Finset.range (m + 1) := Finset.filter_subset _ _
  have : bad ≠ Finset.range (m + 1) := by grind
  simp_all

section
variable {R S : Type*} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
def reduceVec (ε : R →+* S) {κ : Type*} (v : κ →₀ R) : κ →₀ S :=
  Finsupp.mapRange ε ε.map_zero v


theorem reduceVec_smul (ε : R →+* S) {κ : Type*} a (v : κ →₀ R) :
    reduceVec ε (a • v) = ε a • reduceVec ε v := by
  ext k; simp [reduceVec]

theorem reduceVec_sub (ε : R →+* S) {κ : Type*} (v w : κ →₀ R) :
    reduceVec ε (v - w) = reduceVec ε v - reduceVec ε w := by
  ext k; simp [reduceVec]

/-- **Independence is detected after reduction.**  If a finite family of vectors in a free
module over a commutative domain `R` becomes linearly independent after coefficientwise
reduction along `ε : R →+* S` to a commutative domain `S`, then the family was already
linearly independent over `R`. -/
theorem eq_zero_of_reduction_indep {κ ι : Type*} (ε : R →+* S)
    T (v : ι → (κ →₀ R))
    (hred : ∀ d : ι → S, (∑ j ∈ T, d j • reduceVec ε (v j)) = 0 → ∀ j ∈ T, d j = 0)
    (c : ι → R) (hc : (∑ j ∈ T, c j • v j) = 0) : ∀ j ∈ T, c j = 0 := by
  classical
  induction T using Finset.strongInduction generalizing v c with
  | _ T ih =>
    intro j₀ hj₀
    set T' := T.erase j₀
    have hv₀ : ∃ k : κ, ε (v j₀ k) ≠ 0 := by
      by_contra hall; push_neg at hall
      have hz : reduceVec ε (v j₀) = 0 := by ext k; simpa [reduceVec] using hall k
      have := hred (fun j => if j = j₀ then (1 : S) else 0)
        (Finset.sum_eq_zero fun j _ => by by_cases hj : j = j₀ <;> simp [hj, hz]) j₀ hj₀
      simp at this
    obtain ⟨k, hk⟩ := hv₀
    set a : R := v j₀ k
    have ha0 : a ≠ 0 := fun h => hk (by rw [h, map_zero])
    set w := fun j => a • v j - (v j k) • v j₀
    have hred' : ∀ d : ι → S, (∑ j ∈ T', d j • reduceVec ε (w j)) = 0 → ∀ j ∈ T', d j = 0 := by
      intro d hd j hj
      set e := fun j => if j = j₀ then -(∑ j ∈ T', d j * ε (v j k)) else d j * ε a
      have hsplit : (∑ j ∈ T, e j • reduceVec ε (v j)) = 0 := by
        have hcalc : (∑ j ∈ T', d j • reduceVec ε (w j)) =
            (∑ j ∈ T', (d j * ε a) • reduceVec ε (v j)) - (∑ j ∈ T', d j * ε (v j k)) • reduceVec ε (v j₀) := by
          rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ => by simp [w, reduceVec_sub, reduceVec_smul, smul_sub, smul_smul]
        have h3 : (∑ j ∈ T.erase j₀, e j • reduceVec ε (v j)) =
            ∑ j ∈ T', (d j * ε a) • reduceVec ε (v j) :=
          Finset.sum_congr rfl fun j hj' => by simp [e, Finset.ne_of_mem_erase hj']
        rw [← Finset.add_sum_erase T (fun j => e j • reduceVec ε (v j)) hj₀,
          show e j₀ = -(∑ j ∈ T', d j * ε (v j k)) by simp [e], h3,
          neg_smul, ← sub_eq_neg_add, ← hcalc, hd]
      have := hred e hsplit j (Finset.mem_of_mem_erase hj)
      simp only [e, Finset.ne_of_mem_erase hj, if_false] at this
      exact (mul_eq_zero.mp this).resolve_right hk
    have hsplit : c j₀ • v j₀ + ∑ j ∈ T', c j • v j = 0 := by
      rwa [Finset.add_sum_erase T (fun j => c j • v j) hj₀]
    have hsum1 : (∑ j ∈ T', c j • v j) = (-c j₀) • v j₀ := by
      rw [neg_smul, eq_neg_iff_add_eq_zero, add_comm]; exact hsplit
    have hcw : (∑ j ∈ T', c j • w j) = 0 := by
      have hcoord : (∑ j ∈ T', c j * (v j k)) = -(c j₀ * a) := by
        simpa [Finset.sum_apply', a] using congrArg (fun x : κ →₀ R => x k) hsum1
      have hcalc : (∑ j ∈ T', c j • w j) = a • (∑ j ∈ T', c j • v j) - (∑ j ∈ T', c j * (v j k)) • v j₀ := by
        rw [Finset.smul_sum, Finset.sum_smul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by simp [w, smul_sub, smul_smul, mul_comm (c j) a]
      rw [hcalc, hsum1, hcoord, smul_smul, neg_smul, sub_neg_eq_add, ← add_smul,
        show a * -c j₀ + c j₀ * a = 0 by ring, zero_smul]
    have hzero' := ih T' (Finset.erase_ssubset hj₀) w hred' c hcw
    rw [Finset.sum_eq_zero fun j hj => by rw [hzero' j hj, zero_smul], add_zero] at hsplit
    have := congrArg (fun x : κ →₀ R => x k) hsplit
    simp only [Finsupp.smul_apply, Finsupp.coe_zero, Pi.zero_apply, smul_eq_mul] at this
    exact (mul_eq_zero.mp this).resolve_right ha0

/-- The reduction along `ε : R →+* S` of an `R`-linear map between free modules. -/
def reduceMap (ε : R →+* S) {ι κ : Type*}
    (f : (ι →₀ R) →ₗ[R] (κ →₀ R)) : (ι →₀ S) →ₗ[S] (κ →₀ S) :=
  Finsupp.lsum S fun i =>
    LinearMap.toSpanSingleton S (κ →₀ S) (reduceVec ε (f (Finsupp.single i 1)))

@[simp] theorem reduceMap_single (ε : R →+* S) {ι κ : Type*}
    (f : (ι →₀ R) →ₗ[R] (κ →₀ R)) i s :
    reduceMap ε f (Finsupp.single i s) = s • reduceVec ε (f (Finsupp.single i 1)) := by
  simp [reduceMap, LinearMap.toSpanSingleton_apply]

/-- **Lemma 2.1, module-theoretic core.**  Reduction along a ring homomorphism between
commutative domains detects injectivity of maps between free modules of arbitrary rank. -/
theorem injective_of_reduceMap_injective (ε : R →+* S) {ι κ : Type*}
    (f : (ι →₀ R) →ₗ[R] (κ →₀ R)) (h : Function.Injective (reduceMap ε f)) :
    Function.Injective f := by
  classical
  rw [injective_iff_map_eq_zero]
  intro u hu
  set v := fun i => f (Finsupp.single i 1)
  have hred : ∀ d : ι → S, (∑ j ∈ u.support, d j • reduceVec ε (v j)) = 0 → ∀ j ∈ u.support, d j = 0 := by
    intro d hd j hj
    have hzero : (∑ j ∈ u.support, Finsupp.single j (d j)) = 0 := h (by simpa [v] using hd)
    simpa [Finset.sum_apply', Finsupp.single_apply, Finset.sum_ite_eq' u.support j, hj] using
      congrArg (fun x : ι →₀ S => x j) hzero
  have hc : (∑ j ∈ u.support, u j • v j) = 0 := by
    rw [← hu]; conv_rhs => rw [← Finsupp.sum_single u, Finsupp.sum, map_sum]
    exact Finset.sum_congr rfl fun j _ => by simp [v, ← LinearMap.map_smul]
  have hzero := eq_zero_of_reduction_indep ε u.support v hred u hc
  grind
end

section
open Topology
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : X → Y) (g : X → Z) (hf : IsQuotientMap f) (hg : IsQuotientMap g)
    (hfg : ∀ a b, f a = f b ↔ g a = g b)
def sameFiberForward (y : Y) : Z := g (hf.surjective y).choose

include hfg in
theorem sameFiberForward_apply x :
    sameFiberForward f g hf (f x) = g x :=
  (hfg _ _).mp (hf.surjective (f x)).choose_spec

def quotientSameFibersHomeomorph : Y ≃ₜ Z where
  toFun := sameFiberForward f g hf
  invFun := sameFiberForward g f hg
  left_inv y := by
    obtain ⟨x, rfl⟩ := hf.surjective y
    rw [sameFiberForward_apply f g hf hfg]
    exact sameFiberForward_apply g f hg (fun a b => (hfg a b).symm) x
  right_inv z := by
    obtain ⟨x, rfl⟩ := hg.surjective z
    rw [sameFiberForward_apply g f hg (fun a b => (hfg a b).symm)]
    exact sameFiberForward_apply f g hf hfg x
  continuous_toFun := by
    apply hf.continuous_iff.mpr
    have he : sameFiberForward f g hf ∘ f = g :=
      funext (sameFiberForward_apply f g hf hfg)
    rw [he]
    exact hg.continuous
  continuous_invFun := by
    apply hg.continuous_iff.mpr
    have he : sameFiberForward g f hg ∘ g = f :=
      funext (sameFiberForward_apply g f hg (fun a b => (hfg a b).symm))
    rw [he]
    exact hf.continuous

@[simp] theorem quotientSameFibersHomeomorph_apply x :
    quotientSameFibersHomeomorph f g hf hg hfg (f x) = g x :=
  sameFiberForward_apply f g hf hfg x
end

namespace RACG


variable {V : Type u}

/-- Swapping two adjacent commuting letters of a word. -/
inductive Swap (Cm : V → V → Prop) : List V → List V → Prop
  /-- Swap the first two letters. -/
  | head {a b : V} (h : Cm a b) (q : List V) : Swap Cm (a :: b :: q) (b :: a :: q)
  /-- Swap further along the word. -/
  | cons (x : V) {l l' : List V} : Swap Cm l l' → Swap Cm (x :: l) (x :: l')

/-- Equality of traces: words modulo commutation of adjacent commuting letters. -/
def CEq (Cm : V → V → Prop) : List V → List V → Prop := Relation.ReflTransGen (Swap Cm)

variable {Cm : V → V → Prop}

theorem Swap.symm' (hs : ∀ {a b}, Cm a b → Cm b a) {l l'} (h : Swap Cm l l') :
    Swap Cm l' l := by
  induction h with
  | head h q => tauto
  | cons x _ ih => exact Swap.cons x ih

theorem Swap.length_eq {l l'} (h : Swap Cm l l') : l.length = l'.length := by
  induction h with
  | head h q => simp
  | cons x _ ih => simp [ih]

theorem CEq.refl l : CEq Cm l l := Relation.ReflTransGen.refl

theorem CEq.trans {l l' l'' : List V} (h : CEq Cm l l') (h' : CEq Cm l' l'') : CEq Cm l l'' :=
  Relation.ReflTransGen.trans h h'

theorem CEq.of_swap {l l'} (h : Swap Cm l l') : CEq Cm l l' :=
  Relation.ReflTransGen.single h

theorem CEq.symm (hs : ∀ {a b}, Cm a b → Cm b a) {l l' : List V} (h : CEq Cm l l') :
    CEq Cm l' l := by
  induction h with
  | refl => exact CEq.refl _
  | tail _ hstep ih => exact CEq.trans (CEq.of_swap (hstep.symm' hs)) ih

theorem CEq.length_eq {l l'} (h : CEq Cm l l') : l.length = l'.length := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact ih.trans hstep.length_eq

theorem CEq.cons (x : V) {l l' : List V} (h : CEq Cm l l') : CEq Cm (x :: l) (x :: l') := by
  induction h with
  | refl => exact CEq.refl _
  | tail _ hstep ih => exact ih.tail (Swap.cons x hstep)

/-- `canStart Cm s l` : the letter `s` occurs in `l`, and all letters before its first
occurrence commute with `s`; equivalently `s` can be moved to the front of `l`. -/
def canStart (Cm : V → V → Prop) (s : V) : List V → Prop
  | [] => False
  | a :: t => a = s ∨ (Cm s a ∧ canStart Cm s t)

@[simp] theorem canStart_nil s : ¬ canStart Cm s ([] : List V) := id

@[simp] theorem canStart_cons {s a} {t} :
    canStart Cm s (a :: t) ↔ a = s ∨ (Cm s a ∧ canStart Cm s t) := Iff.rfl

/-- Delete the occurrence of `s` that `canStart` refers to. -/
def popStart [DecidableEq V] (s : V) : List V → List V
  | [] => []
  | a :: t => if a = s then t else a :: popStart s t


@[simp] theorem popStart_cons [DecidableEq V] (s a : V) (t : List V) :
    popStart s (a :: t) = if a = s then t else a :: popStart s t := rfl

/-- A word is **reduced** when no letter can be moved to the front to meet an equal letter. -/
def IsRed (Cm : V → V → Prop) : List V → Prop
  | [] => True
  | a :: t => IsRed Cm t ∧ ¬ canStart Cm a t

@[simp] theorem isRed_nil : IsRed Cm ([] : List V) := trivial

@[simp] theorem isRed_cons {a} {t} :
    IsRed Cm (a :: t) ↔ IsRed Cm t ∧ ¬ canStart Cm a t := Iff.rfl

section Basic

variable (hirr : ∀ a : V, ¬ Cm a a) (hsymm : ∀ {a b : V}, Cm a b → Cm b a)
include hirr hsymm

omit hirr in
/-- `canStart` only depends on the trace. -/
theorem canStart_swap {s} {l l'} (h : Swap Cm l l') :
    canStart Cm s l ↔ canStart Cm s l' := by
  induction h with
  | @head a b hab q => aesop
  | cons x _ ih => simp_all

omit hirr in
theorem canStart_ceq {s} {l l'} (h : CEq Cm l l') :
    canStart Cm s l ↔ canStart Cm s l' := by
  induction h with
  | refl => exact Iff.rfl
  | tail _ hstep ih => grind [canStart_swap]

/-- Reducedness only depends on the trace. -/
theorem isRed_swap {l l'} (h : Swap Cm l l') : IsRed Cm l ↔ IsRed Cm l' := by
  induction h with
  | @head a b hab q => aesop
  | @cons x l₀ l₀' hstep ih => grind [isRed_cons, canStart_swap]

theorem isRed_ceq {l l'} (h : CEq Cm l l') : IsRed Cm l ↔ IsRed Cm l' := by
  induction h with
  | refl => exact Iff.rfl
  | tail _ hstep ih => grind [isRed_swap]

variable [DecidableEq V]

omit hirr in
/-- If `s` can be moved to the front, the trace is `s` followed by the rest. -/
theorem ceq_popStart {s : V} {l : List V} (h : canStart Cm s l) :
    CEq Cm l (s :: popStart s l) := by
  induction l with
  | nil => tauto
  | cons a t ih =>
      by_cases hat : a = s
      · simp_all [popStart_cons, CEq.refl]
      · rcases h with h | ⟨hsa, ht⟩
        · exact absurd h hat
        · have h1 : CEq Cm (a :: t) (a :: s :: popStart s t) := CEq.cons a (ih ht)
          have h2 : Swap Cm (a :: s :: popStart s t) (s :: a :: popStart s t) :=
            Swap.head (hsymm hsa) _
          have h3 : CEq Cm (a :: t) (s :: a :: popStart s t) := h1.trans (CEq.of_swap h2)
          simpa [hat] using h3

omit hirr in
theorem length_popStart {s} {l} (h : canStart Cm s l) :
    (popStart s l).length + 1 = l.length := by
  have := (ceq_popStart hsymm h).length_eq
  simp_all

omit hsymm in
/-- `popStart` respects traces. -/
theorem popStart_swap {s : V} {l l' : List V} (h : Swap Cm l l') :
    CEq Cm (popStart s l) (popStart s l') := by
  induction h with
  | @head a b hab q =>
      have hne : a ≠ b := by rintro rfl; exact hirr _ hab
      by_cases hs : a = s
      · subst hs
        have hbs : b ≠ a := fun h => hne h.symm
        simp [popStart_cons, if_neg hbs]
        exact CEq.refl _
      · by_cases hbs : b = s
        · simp_all [popStart_cons, CEq.refl]
        · simp_all [popStart_cons, CEq.of_swap, Swap.head]
  | @cons x l₀ l₀' hstep ih =>
      by_cases hx : x = s
      · simp_all [CEq.of_swap]
      · simp_all [CEq.cons]

omit hsymm in
theorem popStart_ceq {s} {l l'} (h : CEq Cm l l') :
    CEq Cm (popStart s l) (popStart s l') := by
  induction h with
  | refl => exact CEq.refl _
  | tail _ hstep ih => exact ih.trans (popStart_swap hirr hstep)

omit hsymm in
/-- Traces are left cancellable. -/
theorem cancel_head {s} {l l'} (h : CEq Cm (s :: l) (s :: l')) : CEq Cm l l' := by
  simpa using popStart_ceq (s := s) hirr h

/-- Deleting the front letter of a reduced word leaves a reduced word. -/
theorem isRed_popStart {s} {l} (hl : IsRed Cm l) (h : canStart Cm s l) :
    IsRed Cm (popStart s l) :=
  ((isRed_ceq hirr hsymm (ceq_popStart hsymm h)).1 hl).1

/-- After deleting the front occurrence of `s` from a reduced word, `s` can no longer be moved
to the front. -/
theorem not_canStart_popStart {s} {l} (hl : IsRed Cm l) (h : canStart Cm s l) :
    ¬ canStart Cm s (popStart s l) :=
  ((isRed_ceq hirr hsymm (ceq_popStart hsymm h)).1 hl).2

omit hirr in
/-- **The right-angled descent lemma.**  Two distinct letters that can both be moved to the front
of a word commute, and the second one can still be moved to the front after deleting the
first. -/
theorem canStart_two {s r} (hsr : s ≠ r) {l}
    (hs : canStart Cm s l) (hr : canStart Cm r l) :
    Cm s r ∧ canStart Cm r (popStart s l) := by
  induction l with
  | nil => tauto
  | cons a t ih => aesop

end Basic

end RACG

namespace RACG


/-- A **commutation graph**: a symmetric irreflexive relation on the alphabet `V`.  Two letters
related by `rel` are the generators of a `(s t)² = 1` relation of the right-angled Coxeter
group. -/
structure CommRel (V : Type u) where
  /-- The commutation relation. -/
  rel : V → V → Prop
  /-- It is symmetric. -/
  rel_symm : ∀ {a b : V}, rel a b → rel b a
  /-- No letter commutes with itself (letters are distinct generators). -/
  rel_irrefl : ∀ a : V, ¬ rel a a

variable {V : Type u} [DecidableEq V] (A : CommRel V)

/-- Reduced words, with trace equality. -/
def redSetoid : Setoid {l : List V // IsRed A.rel l} where
  r a b := CEq A.rel a.1 b.1
  iseqv :=
    ⟨fun _ => CEq.refl _, fun h => CEq.symm A.rel_symm h, fun h h' => h.trans h'⟩

/-- The set of **reduced traces**: reduced words modulo commutation.  This is the vertex set of
the Cayley graph of the right-angled Coxeter group. -/
def Tr : Type u := Quotient (redSetoid A)

/-- The trace of a reduced word. -/
def mkTr (l : List V) (h : IsRed A.rel l) : Tr A := Quotient.mk (redSetoid A) ⟨l, h⟩

theorem mkTr_eq_iff {l m} hl hm :
    mkTr A l hl = mkTr A m hm ↔ CEq A.rel l m :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

/-- The empty trace: the identity element. -/
def oneTr : Tr A := mkTr A [] trivial

/-- The length of a reduced trace. -/
def trLen : Tr A → ℕ :=
  Quotient.lift (fun l => l.1.length)
    (fun _ _ h => CEq.length_eq h)

@[simp] theorem trLen_mkTr l h : trLen A (mkTr A l h) = l.length :=
  rfl


open Classical in
/-- The elementary move on reduced words: delete the letter `s` from the front if it can be
moved there, otherwise prepend it. -/
def actRep (s : V) (l : {l : List V // IsRed A.rel l}) :
    {l : List V // IsRed A.rel l} :=
  if h : canStart A.rel s l.1 then
    ⟨popStart s l.1, isRed_popStart A.rel_irrefl A.rel_symm l.2 h⟩
  else ⟨s :: l.1, ⟨l.2, h⟩⟩

theorem actRep_of_canStart {s} {l}
    (h : canStart A.rel s l.1) : (actRep A s l).1 = popStart s l.1 := by
  simp [actRep, h]

theorem actRep_of_not_canStart {s} {l}
    (h : ¬ canStart A.rel s l.1) : (actRep A s l).1 = s :: l.1 := by
  simp [actRep, h]

theorem actRep_respects {s} {a b} (h : CEq A.rel a.1 b.1) :
    CEq A.rel (actRep A s a).1 (actRep A s b).1 := by
  by_cases ha : canStart A.rel s a.1
  · have hb := (canStart_ceq A.rel_symm h).1 ha
    rw [actRep_of_canStart A ha, actRep_of_canStart A hb]
    exact popStart_ceq A.rel_irrefl h
  · have hb := fun hb => ha ((canStart_ceq A.rel_symm h).2 hb)
    rw [actRep_of_not_canStart A ha, actRep_of_not_canStart A hb]
    exact CEq.cons s h

/-- The elementary move on reduced traces. -/
def act (s : V) : Tr A → Tr A :=
  Quotient.map (actRep A s) (fun _ _ h => actRep_respects A h)


theorem act_involutive s : Function.Involutive (act A s) := by
  intro t
  induction t using Quotient.inductionOn with
  | _ l =>
      by_cases h : canStart A.rel s l.1
      · have h1 := actRep_of_canStart A h
        have h2 : ¬ canStart A.rel s (actRep A s l).1 := by
          rw [h1]; exact not_canStart_popStart A.rel_irrefl A.rel_symm l.2 h
        have h3 : (actRep A s (actRep A s l)).1 = s :: popStart s l.1 := by
          rw [actRep_of_not_canStart A h2, h1]
        refine Quotient.sound ?_
        show CEq A.rel (actRep A s (actRep A s l)).1 l.1
        rw [h3]
        exact CEq.symm A.rel_symm (ceq_popStart A.rel_symm h)
      · have h1 := actRep_of_not_canStart A h
        have h2 : canStart A.rel s (actRep A s l).1 := by rw [h1]; exact Or.inl rfl
        have h3 : (actRep A s (actRep A s l)).1 = l.1 := by
          rw [actRep_of_canStart A h2, h1]; simp
        refine Quotient.sound ?_
        show CEq A.rel (actRep A s (actRep A s l)).1 l.1
        rw [h3]
        exact CEq.refl _

/-- The elementary move as a permutation of the set of reduced traces. -/
def actPerm (s : V) : Equiv.Perm (Tr A) := (act_involutive A s).toPerm _

@[simp] theorem actPerm_apply s t : actPerm A s t = act A s t := rfl

theorem actPerm_inv s : (actPerm A s)⁻¹ = actPerm A s :=
  inv_eq_of_mul_eq_one_left (by ext t; simpa using act_involutive A s t)

theorem act_mkTr_of_canStart {s} {l} hl
    h :
    act A s (mkTr A l hl) = mkTr A (popStart s l) (isRed_popStart A.rel_irrefl A.rel_symm hl h) :=
  Quotient.sound (by
    show CEq A.rel (actRep A s ⟨l, hl⟩).1 (popStart s l)
    rw [actRep_of_canStart A h]
    exact CEq.refl _)

theorem act_mkTr_of_not_canStart {s} {l} hl
    h :
    act A s (mkTr A l hl) = mkTr A (s :: l) ⟨hl, h⟩ :=
  Quotient.sound (by
    show CEq A.rel (actRep A s ⟨l, hl⟩).1 (s :: l)
    rw [actRep_of_not_canStart A h]
    exact CEq.refl _)

/-- Commuting letters give commuting moves. -/
theorem act_comm {s r} (h : A.rel s r) t :
    act A s (act A r t) = act A r (act A s t) := by
  have hrs := A.rel_symm h
  have hsr : s ≠ r := fun e => A.rel_irrefl s (e ▸ h)
  have one : ∀ {x y : V} {l : List V} (hl : IsRed A.rel l), A.rel x y →
      canStart A.rel x l → ¬ canStart A.rel y l →
      act A x (act A y (mkTr A l hl)) = act A y (act A x (mkTr A l hl)) := fun {x y l} hl hxy hx hy => by
    have hxyne : x ≠ y := fun e => A.rel_irrefl x (e ▸ hxy)
    have hy' : ¬ canStart A.rel y (popStart x l) := fun hc =>
      hy ((canStart_ceq A.rel_symm (ceq_popStart A.rel_symm hx)).2 (Or.inr ⟨A.rel_symm hxy, hc⟩))
    have hx' : canStart A.rel x (y :: l) := Or.inr ⟨hxy, hx⟩
    rw [act_mkTr_of_not_canStart A hl hy, act_mkTr_of_canStart A _ hx',
      act_mkTr_of_canStart A hl hx, act_mkTr_of_not_canStart A _ hy']
    exact (mkTr_eq_iff A _ _).2 (by simp [popStart, Ne.symm hxyne, CEq.refl])
  induction t using Quotient.inductionOn with | _ lp =>
  obtain ⟨l, hl⟩ := lp
  show act A s (act A r (mkTr A l hl)) = act A r (act A s (mkTr A l hl))
  by_cases hs : canStart A.rel s l <;> by_cases hr : canStart A.rel r l
  · obtain ⟨-, hrs'⟩ := canStart_two A.rel_symm hsr hs hr
    obtain ⟨-, hsr'⟩ := canStart_two A.rel_symm (Ne.symm hsr) hr hs
    rw [act_mkTr_of_canStart A hl hr, act_mkTr_of_canStart A _ hsr',
      act_mkTr_of_canStart A hl hs, act_mkTr_of_canStart A _ hrs']
    exact (mkTr_eq_iff A _ _).2 (CEq.symm A.rel_symm (cancel_head A.rel_irrefl (cancel_head A.rel_irrefl
      ((CEq.symm A.rel_symm (((ceq_popStart A.rel_symm hs).trans (CEq.cons s (ceq_popStart A.rel_symm hrs'))).trans
        (CEq.of_swap (Swap.head h _)))).trans ((ceq_popStart A.rel_symm hr).trans (CEq.cons r (ceq_popStart A.rel_symm hsr')))))))
  · exact one hl h hs hr
  · exact (one hl hrs hr hs).symm
  · have hno : ∀ {x y}, x ≠ y → ¬ canStart A.rel x l → ¬ canStart A.rel x (y :: l) := fun hne hx h => by
      rcases h with rfl | ⟨-, hc⟩; exact hne rfl; exact hx hc
    rw [act_mkTr_of_not_canStart A hl hr, act_mkTr_of_not_canStart A _ (hno hsr hs),
      act_mkTr_of_not_canStart A hl hs, act_mkTr_of_not_canStart A _ (hno hsr.symm hr)]
    exact (mkTr_eq_iff A _ _).2 (CEq.of_swap (Swap.head h l))

theorem actPerm_mul_comm {s r} (h : A.rel s r) :
    actPerm A s * actPerm A r = actPerm A r * actPerm A s := by
  ext t
  simpa using act_comm A h t

theorem actPerm_mul_self s : actPerm A s * actPerm A s = 1 := by
  ext t
  simpa using act_involutive A s t

/-- The permutation of reduced traces determined by a word. -/
def wordPerm (l : List V) : Equiv.Perm (Tr A) := (l.map (actPerm A)).prod



@[simp] theorem wordPerm_cons s l :
    wordPerm A (s :: l) = actPerm A s * wordPerm A l := by
  simp [wordPerm]

theorem wordPerm_append l m :
    wordPerm A (l ++ m) = wordPerm A l * wordPerm A m := by
  induction l with
  | nil => simp [wordPerm]
  | cons a t ih => simp [ih, mul_assoc]

theorem wordPerm_reverse l : wordPerm A l.reverse = (wordPerm A l)⁻¹ := by
  induction l with
  | nil => simp [wordPerm]
  | cons a t ih =>
      simp_all [List.reverse_cons, mul_inv_rev, actPerm_inv, wordPerm]

theorem wordPerm_swap {l m} (h : Swap A.rel l m) : wordPerm A l = wordPerm A m := by
  induction h with
  | @head a b hab q =>
      simp [wordPerm_cons, ← mul_assoc]
      rw [actPerm_mul_comm A hab]
  | cons x _ ih => simp [wordPerm_cons, ih]

/-- Words with the same trace act in the same way. -/
theorem wordPerm_ceq {l m} (h : CEq A.rel l m) : wordPerm A l = wordPerm A m := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact ih.trans (wordPerm_swap A hstep)

/-- Deleting a cancelling pair does not change the action. -/
theorem wordPerm_cancel s l :
    wordPerm A (s :: s :: l) = wordPerm A l := by
  simp [wordPerm_cons, ← mul_assoc, actPerm_mul_self, one_mul]

/-- A reduced word acts on the empty trace by producing its own trace. -/
theorem wordPerm_apply_one : ∀ {l : List V} (h : IsRed A.rel l),
    wordPerm A l (oneTr A) = mkTr A l h
  | [], _ => rfl
  | a :: t, h => by
      have ht : IsRed A.rel t := h.1
      have hna := h.2
      have : wordPerm A (a :: t) (oneTr A) = act A a (wordPerm A t (oneTr A)) := by simp_all
      rw [this, wordPerm_apply_one ht, act_mkTr_of_not_canStart A ht hna]

/-- A word that is not reduced can be shortened without changing its action. -/
theorem exists_shorter_of_not_isRed :
    ∀ {l}, ¬ IsRed A.rel l →
      ∃ m, m.length < l.length ∧ wordPerm A m = wordPerm A l
  | [], h => absurd isRed_nil h
  | a :: t, h => by
      by_cases hc : canStart A.rel a t
      · refine ⟨popStart a t, ?_, ?_⟩
        · have := length_popStart A.rel_symm (Cm := A.rel) (s := a) hc
          simp
          omega
        · have h1 :=
            wordPerm_ceq A (ceq_popStart A.rel_symm hc)
          calc wordPerm A (popStart a t)
              = wordPerm A (a :: a :: popStart a t) := (wordPerm_cancel A a _).symm
            _ = actPerm A a * wordPerm A (a :: popStart a t) := by rw [wordPerm_cons]
            _ = actPerm A a * wordPerm A t := by rw [h1]
            _ = wordPerm A (a :: t) := (wordPerm_cons A a t).symm
      · have ht := fun ht => h ⟨ht, hc⟩
        obtain ⟨m, hm, hm'⟩ := exists_shorter_of_not_isRed ht
        exact ⟨a :: m, by simpa using hm, by simp [wordPerm_cons, hm']⟩

/-- Every word can be shortened to a reduced word acting in the same way. -/
theorem exists_isRed_word l :
    ∃ m, IsRed A.rel m ∧ m.length ≤ l.length ∧ wordPerm A m = wordPerm A l := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
      subst hn
      by_cases hred : IsRed A.rel l
      · exact ⟨l, hred, le_rfl, rfl⟩
      · obtain ⟨m, hlt, hperm⟩ := exists_shorter_of_not_isRed A hred
        obtain ⟨m', hm', hlen, hperm'⟩ := ih m.length hlt m rfl
        exact ⟨m', hm', by omega, by rw [hperm', hperm]⟩

/-- The length of an element of the right-angled Coxeter group: the length of its reduced
trace. -/
def len (w : Equiv.Perm (Tr A)) : ℕ := trLen A (w (oneTr A))


/-- The trace length changes by one under an elementary move. -/
theorem trLen_act s t :
    trLen A (act A s t) + 1 = trLen A t ∨ trLen A (act A s t) = trLen A t + 1 := by
  induction t using Quotient.inductionOn with
  | _ lp =>
      obtain ⟨l, hl⟩ := lp
      by_cases hc : canStart A.rel s l
      · left
        rw [show (Quotient.mk (redSetoid A) ⟨l, hl⟩ : Tr A) = mkTr A l hl from rfl,
          act_mkTr_of_canStart A hl hc]
        simpa using length_popStart A.rel_symm hc
      · right
        rw [show (Quotient.mk (redSetoid A) ⟨l, hl⟩ : Tr A) = mkTr A l hl from rfl,
          act_mkTr_of_not_canStart A hl hc]
        simp

theorem len_le_length l : len A (wordPerm A l) ≤ l.length := by
  induction l with
  | nil => simp [len, wordPerm, trLen, oneTr, mkTr]
  | cons a t ih =>
      have h1 : wordPerm A (a :: t) (oneTr A) = act A a (wordPerm A t (oneTr A)) := by simp_all
      have h2 := trLen_act A a (wordPerm A t (oneTr A))
      grind [len, List.length_cons]

end RACG

namespace RACG


variable {V : Type u} [DecidableEq V] (A : CommRel V)

/-- The group of the right-angled Coxeter system, realised as permutations of the reduced
traces. -/
def CayGroup : Subgroup (Equiv.Perm (Tr A)) := Subgroup.closure (Set.range (actPerm A))

/-- A generator, as an element of the group. -/
def gen (s : V) : CayGroup A :=
  ⟨actPerm A s, Subgroup.subset_closure ⟨s, rfl⟩⟩

/-- The word length of an element of the group. -/
def clen (x : CayGroup A) : ℕ := len A (x : Equiv.Perm (Tr A))

/-- The element of the group determined by a word. -/
def cword (l : List V) : CayGroup A :=
  ⟨wordPerm A l, by
    induction l with
    | nil => simp [wordPerm]
    | cons a t ih =>
        rw [wordPerm_cons]
        exact Subgroup.mul_mem _ (Subgroup.subset_closure ⟨a, rfl⟩) ih⟩

@[simp] theorem cword_val l : ((cword A l : CayGroup A) : Equiv.Perm (Tr A))
    = wordPerm A l := rfl

@[simp] theorem cword_cons s l : cword A (s :: l) = gen A s * cword A l :=
  Subtype.ext (by simp [gen])

@[simp] theorem cword_nil : cword A [] = 1 := Subtype.ext (by simp [wordPerm])

theorem cword_ceq {l m} (h : CEq A.rel l m) : cword A l = cword A m :=
  Subtype.ext (by simpa using wordPerm_ceq A h)

theorem gen_mul_gen s : gen A s * gen A s = 1 :=
  Subtype.ext (by simpa [gen] using actPerm_mul_self A s)

theorem cword_apply_one {l} hl :
    ((cword A l : CayGroup A) : Equiv.Perm (Tr A)) (oneTr A) = mkTr A l hl :=
  wordPerm_apply_one A hl

theorem exists_cword x : ∃ l, IsRed A.rel l ∧ cword A l = x := by
  obtain ⟨p, hp⟩ : ∃ l, wordPerm A l = (x : Equiv.Perm (Tr A)) := by
    refine Subgroup.closure_induction (p := fun g _ => ∃ l, wordPerm A l = g)
      ?_ ?_ ?_ ?_ x.2
    · rintro g ⟨s, rfl⟩
      exact ⟨[s], by simp [wordPerm]⟩
    · tauto
    · rintro g h - - ⟨l, rfl⟩ ⟨m, rfl⟩
      exact ⟨l ++ m, by rw [wordPerm_append]⟩
    · rintro g - ⟨l, rfl⟩
      exact ⟨l.reverse, by rw [wordPerm_reverse]⟩
  obtain ⟨m, hm, -, hmp⟩ := exists_isRed_word A p
  aesop

theorem clen_cword {l} (hl : IsRed A.rel l) : clen A (cword A l) = l.length := by
  show trLen A (((cword A l : CayGroup A) : Equiv.Perm (Tr A)) (oneTr A)) = l.length
  rw [cword_apply_one A hl, trLen_mkTr]

theorem clen_eq_zero_iff {x} : clen A x = 0 ↔ x = 1 := by
  constructor
  · intro h
    obtain ⟨l, hl, rfl⟩ := exists_cword A x
    rw [clen_cword A hl] at h
    have := List.eq_nil_of_length_eq_zero h
    simp [this]
  · rintro rfl; rfl

@[simp] theorem clen_one : clen A (1 : CayGroup A) = 0 := (clen_eq_zero_iff A).2 rfl

theorem clen_le_of_cword {l} {x} (h : cword A l = x) :
    clen A x ≤ l.length := by
  rw [← h]
  exact len_le_length A l

theorem clen_inv x : clen A x⁻¹ = clen A x := by
  have key : ∀ y, clen A y⁻¹ ≤ clen A y := by
    intro y
    obtain ⟨l, hl, rfl⟩ := exists_cword A y
    have h1 : cword A l.reverse = (cword A l)⁻¹ :=
      Subtype.ext (by simpa using wordPerm_reverse A l)
    have := clen_le_of_cword A h1
    simpa [clen_cword A hl] using this
  grind [inv_inv]

/-- `s` is a left descent of `x`: multiplying by `s` on the left shortens `x`. -/
def IsDesc (x : CayGroup A) (s : V) : Prop := clen A (gen A s * x) < clen A x

/-- Descents are visible on any reduced word: `s` shortens `x` exactly when it can be moved to
the front of a reduced word for `x`. -/
theorem isDesc_iff_canStart {x} {l} (hl : IsRed A.rel l)
    (hx : cword A l = x) s : IsDesc A x s ↔ canStart A.rel s l := by
  subst hx
  by_cases hc : canStart A.rel s l
  · have hpop : gen A s * cword A l = cword A (popStart s l) := by
      have h1 :=
        cword_ceq A (ceq_popStart A.rel_symm hc)
      rw [h1, cword_cons, ← mul_assoc, gen_mul_gen, one_mul]
    have hred := isRed_popStart A.rel_irrefl A.rel_symm hl hc
    have hlen := length_popStart A.rel_symm hc
    simp only [IsDesc, hpop, clen_cword A hred, clen_cword A hl, hc, iff_true]
    omega
  · have hred : IsRed A.rel (s :: l) := ⟨hl, hc⟩
    have hcons := (cword_cons A s l).symm
    simp only [IsDesc, hcons, clen_cword A hred, clen_cword A hl, hc, iff_false,
      List.length_cons, not_lt]
    omega

theorem clen_gen_mul x s :
    clen A (gen A s * x) + 1 = clen A x ∨ clen A (gen A s * x) = clen A x + 1 := by
  obtain ⟨l, hl, rfl⟩ := exists_cword A x
  by_cases hc : canStart A.rel s l
  · left
    have hpop : gen A s * cword A l = cword A (popStart s l) := by
      have h1 :=
        cword_ceq A (ceq_popStart A.rel_symm hc)
      rw [h1, cword_cons, ← mul_assoc, gen_mul_gen, one_mul]
    have hred := isRed_popStart A.rel_irrefl A.rel_symm hl hc
    rw [hpop, clen_cword A hred, clen_cword A hl]
    exact length_popStart A.rel_symm hc
  · right
    have hred : IsRed A.rel (s :: l) := ⟨hl, hc⟩
    rw [← cword_cons, clen_cword A hred, clen_cword A hl]
    simp

theorem clen_gen_mul_of_not_desc {x} {s} (h : ¬ IsDesc A x s) :
    clen A (gen A s * x) = clen A x + 1 := by
  have hlt : ¬ clen A (gen A s * x) < clen A x := h
  rcases clen_gen_mul A x s with h' | h'
  · omega
  · exact h'

theorem gen_mul_gen_mul x s : gen A s * (gen A s * x) = x := by
  rw [← mul_assoc, gen_mul_gen, one_mul]

theorem exists_desc {x} (hx : x ≠ 1) : ∃ s, IsDesc A x s := by
  obtain ⟨l, hl, rfl⟩ := exists_cword A x
  match l, hl with
  | [], _ => tauto
  | a :: t, hl =>
      exact ⟨a, (isDesc_iff_canStart A hl rfl a).2 (Or.inl rfl)⟩

/-- **The right-angled descent lemma.**  Two distinct left descents of an element commute, and
the second one is still a descent after the first has been removed. -/
theorem desc_two {x} {s r} (hsr : s ≠ r) (hs : IsDesc A x s)
    (hr : IsDesc A x r) : A.rel s r ∧ IsDesc A (gen A s * x) r := by
  obtain ⟨l, hl, rfl⟩ := exists_cword A x
  have hcs := (isDesc_iff_canStart A hl rfl s).1 hs
  have hcr := (isDesc_iff_canStart A hl rfl r).1 hr
  obtain ⟨hrel, hpopr⟩ := canStart_two A.rel_symm hsr hcs hcr
  refine ⟨hrel, ?_⟩
  have hpop : gen A s * cword A l = cword A (popStart s l) := by
    have h1 :=
      cword_ceq A (ceq_popStart A.rel_symm hcs)
    rw [h1, cword_cons, ← mul_assoc, gen_mul_gen, one_mul]
  have hred := isRed_popStart A.rel_irrefl A.rel_symm hl hcs
  rw [hpop]
  exact (isDesc_iff_canStart A hred rfl r).2 hpopr

/-- The left descents of an element pairwise commute. -/
theorem desc_rel {x} {s r} (hsr : s ≠ r) (hs : IsDesc A x s)
    (hr : IsDesc A x r) : A.rel s r := (desc_two A hsr hs hr).1

/-- A descent of a commuting letter survives prefixing. -/
theorem desc_gen_mul_of_rel {x} {s r} (hrel : A.rel s r) (hs : IsDesc A x s) :
    IsDesc A (gen A r * x) s := by
  have hrs : s ≠ r := by rintro rfl; exact A.rel_irrefl s hrel
  obtain ⟨l, hl, rfl⟩ := exists_cword A x
  have hcs := (isDesc_iff_canStart A hl rfl s).1 hs
  by_cases hcr : canStart A.rel r l
  · obtain ⟨-, hpops⟩ := canStart_two A.rel_symm (Ne.symm hrs) hcr hcs
    have hpop : gen A r * cword A l = cword A (popStart r l) := by
      have h1 :=
        cword_ceq A (ceq_popStart A.rel_symm hcr)
      rw [h1, cword_cons, ← mul_assoc, gen_mul_gen, one_mul]
    have hred := isRed_popStart A.rel_irrefl A.rel_symm hl hcr
    rw [hpop]
    exact (isDesc_iff_canStart A hred rfl s).2 hpops
  · have hred : IsRed A.rel (r :: l) := ⟨hl, hcr⟩
    rw [← cword_cons]
    exact (isDesc_iff_canStart A hred rfl s).2 (Or.inr ⟨hrel, hcs⟩)

end RACG

namespace RACG


variable {V : Type u} [DecidableEq V] (A : CommRel V)

theorem gen_inv s : (gen A s)⁻¹ = gen A s :=
  inv_eq_of_mul_eq_one_left (gen_mul_gen A s)

end RACG

namespace RACG


variable {V : Type u} [DecidableEq V] (A : CommRel V)

/-! ### Right descents -/

/-- `s` is a **right descent** of `x`: multiplying by `s` on the right shortens `x`.  This is
the set `D(w) = {s : ℓ(ws) < ℓ(w)}` of the chamber argument. -/
def IsRDesc (x : CayGroup A) (s : V) : Prop := clen A (x * gen A s) < clen A x

theorem clen_mul_gen x s :
    clen A (x * gen A s) = clen A (gen A s * x⁻¹) := by
  have h : (x * gen A s)⁻¹ = gen A s * x⁻¹ := by aesop
  grind [clen_inv]

/-- Right descents of `x` are the left descents of `x⁻¹`. -/
theorem isRDesc_iff_isDesc x s : IsRDesc A x s ↔ IsDesc A x⁻¹ s := by
  unfold IsRDesc IsDesc
  rw [clen_mul_gen A x s, clen_inv A x]

/-- **The descent set is a simplex of `L`**: two distinct right descents commute. -/
theorem rdesc_rel {x} {s r} (hsr : s ≠ r) (hs : IsRDesc A x s)
    (hr : IsRDesc A x r) : A.rel s r :=
  desc_rel A hsr ((isRDesc_iff_isDesc A x s).1 hs) ((isRDesc_iff_isDesc A x r).1 hr)

/-- **The descent set is nonempty** for `x ≠ 1`. -/
theorem exists_rdesc {x} (hx : x ≠ 1) : ∃ s, IsRDesc A x s := by simp_all [exists_desc, isRDesc_iff_isDesc]

/-! ### Simplices of `L` and their special subgroups -/

/-- A set of generators spanning a simplex of the flag complex `L`: its elements pairwise
commute. -/
def Commuting (T : Set V) : Prop := ∀ ⦃s⦄, s ∈ T → ∀ ⦃r⦄, r ∈ T → s ≠ r → A.rel s r

/-- The special subgroup `W_T`, generated by the generators indexed by `T`. -/
def specialSub (T : Set V) : Subgroup (CayGroup A) :=
  Subgroup.closure (gen A '' T)

theorem gen_mem_specialSub {T} {s} (hs : s ∈ T) : gen A s ∈ specialSub A T :=
  Subgroup.subset_closure ⟨s, hs, rfl⟩

/-- Two commuting generators commute in the group. -/
theorem gen_comm {s r} (h : A.rel s r) : gen A s * gen A r = gen A r * gen A s := by
  have h1 : gen A s * gen A r = cword A [s, r] := by simp
  have h2 : gen A r * gen A s = cword A [r, s] := by simp
  grind [cword_ceq, CEq.of_swap, Swap.head]

theorem cword_mem_specialSub {T} {l} (hl : ∀ a ∈ l, a ∈ T) :
    cword A l ∈ specialSub A T := by
  induction l with
  | nil => simp
  | cons a t ih => simp_all [cword_cons, Subgroup.mul_mem, gen_mem_specialSub]

/-- Every element of `W_T` is the product of a list of generators from `T`. -/
theorem exists_cword_of_mem_specialSub {T} {u} (hu : u ∈ specialSub A T) :
    ∃ l, (∀ a ∈ l, a ∈ T) ∧ cword A l = u := by
  refine Subgroup.closure_induction (p := fun v _ => ∃ l, (∀ a ∈ l, a ∈ T) ∧
    cword A l = v) ?_ ?_ ?_ ?_ hu
  · rintro v ⟨s, hs, rfl⟩
    exact ⟨[s], by simpa using hs, by simp⟩
  · exact ⟨[], by simp, by simp⟩
  · rintro v w _ _ ⟨l, hl, rfl⟩ ⟨m, hm, rfl⟩
    refine ⟨l ++ m, ?_, ?_⟩
    · grind
    · exact Subtype.ext (by simpa using wordPerm_append A l m)
  · rintro v _ ⟨l, hl, rfl⟩
    refine ⟨l.reverse, ?_, ?_⟩
    · intro a ha; exact hl a (List.mem_reverse.1 ha)
    · exact Subtype.ext (by simpa using wordPerm_reverse A l)

/-- Cancelling a generator inside a duplicate-free word of pairwise commuting letters. -/
theorem gen_mul_cword_erase {T} (hT : Commuting A T) {s} (hs : s ∈ T) :
    ∀ l, (∀ a ∈ l, a ∈ T) → l.Nodup → s ∈ l →
      gen A s * cword A l = cword A (l.erase s) := by
  intro l
  induction l with
  | nil => simp
  | cons a t ih =>
      intro hl hnd hmem
      by_cases hat : a = s
      · grind [cword_cons, mul_assoc, gen_mul_gen]
      · have hst : s ∈ t := by
          rcases List.mem_cons.1 hmem with h | h
          · exact absurd h.symm hat
          · exact h
        have hrel := hT hs (hl a (by simp)) (fun h => hat h.symm)
        have iht := ih (fun b hb => hl b (by simp [hb])) hnd.of_cons hst
        calc gen A s * cword A (a :: t)
            = (gen A s * gen A a) * cword A t := by rw [cword_cons, mul_assoc]
          _ = gen A a * (gen A s * cword A t) := by rw [gen_comm A hrel, mul_assoc]
          _ = gen A a * cword A (t.erase s) := by rw [iht]
          _ = cword A (a :: t.erase s) := (cword_cons A _ _).symm
          _ = cword A ((a :: t).erase s) := by rw [List.erase_cons_tail (by simpa using hat)]

/-- **Normal form in `W_T ≅ (ℤ/2)^T`**: every element of the special subgroup of a simplex is
the product of a duplicate-free list of its generators. -/
theorem exists_nodup_cword {T} (hT : Commuting A T) {u}
    (hu : u ∈ specialSub A T) :
    ∃ l, (∀ a ∈ l, a ∈ T) ∧ l.Nodup ∧ cword A l = u := by
  obtain ⟨l, hl, rfl⟩ := exists_cword_of_mem_specialSub A hu
  clear hu
  induction l with
  | nil => tauto
  | cons a t ih =>
      obtain ⟨m, hm, hnd, hmt⟩ := ih fun b hb => hl b (by simp [hb])
      have ha := hl a (by simp)
      by_cases hmem : a ∈ m
      · refine ⟨m.erase a, fun b hb => hm b (List.mem_of_mem_erase hb), hnd.erase a, ?_⟩
        rw [← gen_mul_cword_erase A hT ha m hm hnd hmem, hmt, cword_cons]
      · refine ⟨a :: m, ?_, by simpa using ⟨hmem, hnd⟩, by rw [cword_cons, hmt, cword_cons]⟩
        intro b hb
        rcases List.mem_cons.1 hb with h | h
        · exact h ▸ ha
        · exact hm b h

/-! ### Elements without descents in a simplex -/

/-- If no generator of the simplex `T` shortens `x` from the left, then no generator of `T`
missing from a word over `T` shortens the product from the left either. -/
theorem not_isDesc_cword_mul {T} (hT : Commuting A T) {x}
    (hx : ∀ s ∈ T, ¬ IsDesc A x s) {s} (hs : s ∈ T) :
    ∀ l, (∀ a ∈ l, a ∈ T) → s ∉ l → ¬ IsDesc A (cword A l * x) s := by
  intro l
  induction l with
  | nil => tauto
  | cons a t ih =>
      intro hl hsl
      have hat : a ≠ s := fun h => hsl (by simp [h])
      have hrel := hT hs (hl a (by simp)) (fun h => hat h.symm)
      have iht := ih (fun b hb => hl b (by simp [hb])) (fun h => hsl (by simp [h]))
      intro hcon
      grind [cword_cons, mul_assoc, gen_mul_gen_mul, desc_gen_mul_of_rel]

/-- **Lengths add**: if no generator of `T` shortens `x` from the left, then the length of
`u * x` is the sum of the lengths, for `u ∈ W_T` written as a duplicate-free word. -/
theorem clen_cword_mul {T} (hT : Commuting A T) {x}
    (hx : ∀ s ∈ T, ¬ IsDesc A x s) :
    ∀ l, (∀ a ∈ l, a ∈ T) → l.Nodup →
      clen A (cword A l * x) = l.length + clen A x := by
  intro l
  induction l with
  | nil => intro _ _; simp
  | cons a t ih =>
      intro hl hnd
      have iht := ih (fun b hb => hl b (by simp [hb])) hnd.of_cons
      have hnot :=
        not_isDesc_cword_mul A hT hx (hl a (by simp)) t
          (fun b hb => hl b (by simp [hb])) (by simpa using (List.nodup_cons.1 hnd).1)
      have hstep := clen_gen_mul_of_not_desc A hnot
      rw [cword_cons, mul_assoc, hstep, iht]
      simp [Nat.add_right_comm]

theorem clen_lt_of_mem_specialSub_left {T} (hT : Commuting A T) {x}
    (hx : ∀ s ∈ T, ¬ IsDesc A x s) {u} (hu : u ∈ specialSub A T) (hu1 : u ≠ 1) :
    clen A x < clen A (u * x) := by
  obtain ⟨l, hl, hnd, rfl⟩ := exists_nodup_cword A hT hu
  have hlen : l ≠ [] := by aesop
  have hsum := clen_cword_mul A hT hx l hl hnd
  simp_all [List.length_pos_iff]

/-- The right-handed form: if no generator of the simplex `T` shortens `x` from the right, then
every nontrivial `u ∈ W_T` lengthens `x` on the right. -/
theorem clen_lt_of_mem_specialSub {T} (hT : Commuting A T) {x}
    (hx : ∀ s ∈ T, ¬ IsRDesc A x s) {u} (hu : u ∈ specialSub A T) (hu1 : u ≠ 1) :
    clen A x < clen A (x * u) := by
  have hx' := fun s hs hcon =>
    hx s hs ((isRDesc_iff_isDesc A x s).2 hcon)
  have hu' := Subgroup.inv_mem _ hu
  have hu1' := inv_ne_one.2 hu1
  have h := clen_lt_of_mem_specialSub_left A hT hx' hu' hu1'
  have heq : clen A (u⁻¹ * x⁻¹) = clen A (x * u) := by
    rw [← clen_inv A (x * u), mul_inv_rev]
  simp_all [clen_inv]

/-! ### The chamber intersection formula -/


/-- Conversely, a descent `s ∈ T ∩ D(x)` produces the strictly shorter element `x s` of the
coset `x W_T`. -/
theorem earlier_of_rdesc {T} {x} {s} (hs : s ∈ T)
    (h : IsRDesc A x s) :
    x⁻¹ * (x * gen A s) ∈ specialSub A T ∧ x * gen A s ≠ x ∧
      clen A (x * gen A s) < clen A x := by
  have hlt : clen A (x * gen A s) < clen A x := h
  refine ⟨by simpa using gen_mem_specialSub A hs, ?_, hlt⟩
  grind

/-- **The chamber intersection formula.**  For a simplex `T` of `L`, the chamber `F_x` meets an
earlier chamber (one of length at most `ℓ(x)`, and different from `F_x`) in a point of mirror
type `T` exactly when `T` meets the descent set `D(x) = {s : ℓ(xs) < ℓ(x)}`. -/
theorem exists_rdesc_iff_exists_earlier {T} (hT : Commuting A T) x :
    (∃ y, x⁻¹ * y ∈ specialSub A T ∧ y ≠ x ∧ clen A y ≤ clen A x) ↔
      ∃ s ∈ T, IsRDesc A x s := by
  constructor
  · rintro ⟨y, hy, hne, hle⟩
    exact (fun A hT hy hne hle => by grind [mul_inv_cancel_left, inv_mul_eq_one, clen_lt_of_mem_specialSub]) A hT hy hne hle
  · rintro ⟨s, hs, hsd⟩
    obtain ⟨h1, h2, h3⟩ := earlier_of_rdesc A hs hsd
    exact ⟨x * gen A s, h1, h2, le_of_lt h3⟩

/-! ### The shortest element of a coset -/

/-- **`x` is the shortest element of `x W_T` exactly when `T ∩ D(x) = ∅`.** -/
theorem shortest_iff_no_rdesc {T} (hT : Commuting A T) x :
    (∀ y, x⁻¹ * y ∈ specialSub A T → clen A x ≤ clen A y) ↔
      ∀ s ∈ T, ¬ IsRDesc A x s := by
  constructor
  · intro h s hs hsd
    obtain ⟨h1, -, h3⟩ := earlier_of_rdesc A hs hsd
    exact absurd (h _ h1) (by omega)
  · intro h y hy
    by_cases hxy : y = x
    · simp [hxy]
    · grind [mul_inv_cancel_left, inv_mul_eq_one, clen_lt_of_mem_specialSub]

/-- Membership in the coset `x W_T` only depends on the coset. -/
theorem mem_coset_congr {T} {x y} (hxy : x⁻¹ * y ∈ specialSub A T)
    z : y⁻¹ * z ∈ specialSub A T ↔ x⁻¹ * z ∈ specialSub A T := by
  constructor
  · intro h
    have hz : x⁻¹ * z = (x⁻¹ * y) * (y⁻¹ * z) := by group
    rw [hz]
    exact Subgroup.mul_mem _ hxy h
  · intro h
    have hz : y⁻¹ * z = (x⁻¹ * y)⁻¹ * (x⁻¹ * z) := by group
    rw [hz]
    exact Subgroup.mul_mem _ (Subgroup.inv_mem _ hxy) h

/-- **Uniqueness of the shortest element of a coset.**  Every coset `x W_T` of the special
subgroup of a simplex contains exactly one element with no right descent in `T`. -/
theorem existsUnique_shortest_coset {T} (hT : Commuting A T) x :
    ∃! y : CayGroup A, x⁻¹ * y ∈ specialSub A T ∧ ∀ s ∈ T, ¬ IsRDesc A y s := by
  classical
  have hne : ∃ n, ∃ y, x⁻¹ * y ∈ specialSub A T ∧ clen A y = n :=
    ⟨clen A x, x, by rw [inv_mul_cancel]; exact Subgroup.one_mem _, rfl⟩
  obtain ⟨y, hyc, hymin⟩ :
      ∃ y, x⁻¹ * y ∈ specialSub A T ∧
        ∀ z, x⁻¹ * z ∈ specialSub A T → clen A y ≤ clen A z := by
    obtain ⟨y, hy, hylen⟩ := Nat.find_spec hne
    refine ⟨y, hy, fun z hz => ?_⟩
    have hfind : Nat.find hne ≤ clen A z := Nat.find_le ⟨z, hz, rfl⟩
    omega
  have hyd :=
    (shortest_iff_no_rdesc A hT y).1
      (fun z hz => hymin z ((mem_coset_congr A hyc z).1 hz))
  refine ⟨y, ⟨hyc, hyd⟩, ?_⟩
  rintro z ⟨hzc, hzd⟩
  have hyz := (mem_coset_congr A hyc z).2 hzc
  have hzy : z⁻¹ * y ∈ specialSub A T := by
    have := Subgroup.inv_mem _ hyz
    rwa [mul_inv_rev, inv_inv] at this
  by_contra hne'
  have h1 := fun hc => hne' (inv_mul_eq_one.1 hc).symm
  have h2 := fun hc => hne' (inv_mul_eq_one.1 hc)
  have hlt1 := clen_lt_of_mem_specialSub A hT hyd hyz h1
  have hlt2 := clen_lt_of_mem_specialSub A hT hzd hzy h2
  rw [mul_inv_cancel_left] at hlt1 hlt2
  omega

end RACG

namespace Mirror


variable {V : Type u} [DecidableEq V]

variable {L : Finset V → Prop} {D : Finset V}


/-! ### The descent set of an element of a right-angled Coxeter group -/

section RACG

open RACG

variable [Fintype V] (A : CommRel V)

/-- The descent set `D(x) = {s : ℓ(xs) < ℓ(x)}` as a finite set of generators. -/
def rdescFinset (x : CayGroup A) : Finset V := by
  classical
  exact Finset.univ.filter fun s => IsRDesc A x s

theorem mem_rdescFinset {x} {s} :
    s ∈ rdescFinset A x ↔ IsRDesc A x s := by
  simp [rdescFinset]

/-- The simplices of `L`: the cliques of the commutation graph. -/
def IsSimplex (σ : Finset V) : Prop := ∀ s ∈ σ, ∀ r ∈ σ, s ≠ r → A.rel s r

omit [Fintype V] in
theorem isSimplex_subset {σ τ : Finset V} (hστ : σ ⊆ τ) (hτ : IsSimplex A τ) :
    IsSimplex A σ := fun s hs r hr hsr => hτ s (hστ hs) r (hστ hr) hsr

/-- **The descent set is a simplex of `L`**, in the form needed by the chamber argument. -/
theorem isSimplex_rdescFinset x : IsSimplex A (rdescFinset A x) := by
  intro s hs r hr hsr
  grind [rdesc_rel, mem_rdescFinset]

/-- **The descent set is nonempty** for `x ≠ 1`. -/
theorem rdescFinset_nonempty {x} (hx : x ≠ 1) : (rdescFinset A x).Nonempty := by
  obtain ⟨s, hs⟩ := exists_rdesc A hx
  exact ⟨s, (mem_rdescFinset A).2 hs⟩

end RACG

end Mirror

namespace Comb


/-! ### The order complex of a preorder -/

section OrderComplex

variable (P : Type u) [Preorder P]

/-- Oriented edges of the order complex: comparable ordered pairs. -/
def OrdEdge : Type u := {p : P × P // p.1 ≤ p.2}

/-- Two-cells of the order complex: chains `a ≤ b ≤ c`. -/
def OrdTri : Type u := {t : P × P × P // t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2}

/-- The two-skeleton of the order complex of a preorder: vertices are elements, edges are
comparable pairs, and every chain `a ≤ b ≤ c` carries a triangle attached along
`[a,b][b,c][a,c]⁻¹`. -/
def orderCx : Complex2.{u} where
  V := P
  E := OrdEdge P
  F := OrdTri P
  src e := e.1.1
  tgt e := e.1.2
  base t := t.1.1
  att t :=
    [((⟨(t.1.1, t.1.2.1), t.2.1⟩ : OrdEdge P), true),
     ((⟨(t.1.2.1, t.1.2.2), t.2.2⟩ : OrdEdge P), true),
     ((⟨(t.1.1, t.1.2.2), le_trans t.2.1 t.2.2⟩ : OrdEdge P), false)]
  att_isLoop := fun _ => ⟨rfl, rfl, rfl, rfl⟩

variable {P}

/-- The edge `a → b` attached to `a ≤ b`. -/
def ordPos {a b : P} (h : a ≤ b) : (orderCx P).E × Bool := ((⟨(a, b), h⟩ : OrdEdge P), true)

/-- The edge `a ≤ b` traversed backwards, from `b` to `a`. -/
def ordNeg {a b : P} (h : a ≤ b) : (orderCx P).E × Bool := ((⟨(a, b), h⟩ : OrdEdge P), false)



theorem isPath_ordPos {a b} (h : a ≤ b) :
    IsPath (orderCx P).src (orderCx P).tgt [ordPos h] a b := ⟨rfl, rfl⟩

theorem isPath_ordNeg {a b} (h : a ≤ b) :
    IsPath (orderCx P).src (orderCx P).tgt [ordNeg h] b a := ⟨rfl, rfl⟩

theorem isPath_nil' (a : P) :
    IsPath (orderCx P).src (orderCx P).tgt ([] : List ((orderCx P).E × Bool)) a a := rfl

/-- Backtrack cancellation for an edge traversed forwards and then backwards. -/
theorem htpy_ordPos_ordNeg {a b : P} (h : a ≤ b) :
    Htpy (orderCx P) a a [ordPos h, ordNeg h] [] := by
  have := htpy_append_revPath (X := orderCx P) (isPath_single (X := orderCx P) (ordPos h))
  tauto

/-- Backtrack cancellation for an edge traversed backwards and then forwards. -/
theorem htpy_ordNeg_ordPos {a b : P} (h : a ≤ b) :
    Htpy (orderCx P) b b [ordNeg h, ordPos h] [] := by
  have := htpy_append_revPath (X := orderCx P) (isPath_single (X := orderCx P) (ordNeg h))
  tauto

/-- **The triangular relation**: `[a,b][b,c] ≃ [a,c]` for a chain `a ≤ b ≤ c`. -/
theorem htpy_orderCx_tri {a b c : P} (hab : a ≤ b) (hbc : b ≤ c) :
    Htpy (orderCx P) a c [ordPos hab, ordPos hbc] [ordPos (hab.trans hbc)] := by
  have hac := hab.trans hbc
  have hp : IsPath (orderCx P).src (orderCx P).tgt [ordPos hab, ordPos hbc] a c :=
    ⟨rfl, rfl, rfl⟩
  have hq : IsPath (orderCx P).src (orderCx P).tgt ([] : List ((orderCx P).E × Bool)) c c := rfl
  have h1 :=
    Htpy.append_congr hp hq (Htpy.refl _) (htpy_ordNeg_ordPos hac).symm
  have hfull : IsPath (orderCx P).src (orderCx P).tgt
      [ordPos hab, ordPos hbc, ordNeg hac, ordPos hac] a c := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have h2 : Htpy (orderCx P) a c [ordPos hab, ordPos hbc, ordNeg hac, ordPos hac]
      [ordPos hac] := by
    refine Htpy.of_step ⟨hfull, isPath_ordPos hac, Or.inr ?_⟩
    exact ⟨[], [ordPos hac], (⟨(a, b, c), hab, hbc⟩ : OrdTri P), rfl, rfl⟩
  simpa using h1.trans h2

end OrderComplex

/-! ### The explicit contraction of edge paths -/

section Contraction

variable {P : Type u} [Preorder P]

/-- The path `p_σ = [σ,ρσ]⁻¹[ρσ,d]` of the text: from `σ` down to `ρσ` and up to `d`. -/
def ordPth (d : P) (rho : P → P) (hle : ∀ x, rho x ≤ x) (htop : ∀ x, rho x ≤ d) (x : P) :
    List ((orderCx P).E × Bool) := [ordNeg (hle x), ordPos (htop x)]

theorem isPath_ordPth d rho hle htop
    x :
    IsPath (orderCx P).src (orderCx P).tgt (ordPth d rho hle htop x) x d := ⟨rfl, rfl, rfl⟩

/-- **The key identity** `[σ,τ] p_τ ≃ p_σ` for `σ ≤ τ`, obtained from the three triangular
relations for the chains `ρσ ≤ σ ≤ τ`, `ρσ ≤ ρτ ≤ τ` and `ρσ ≤ ρτ ≤ d`. -/
theorem htpy_ordPos_ordPth (d : P) (rho : P → P) (hle : ∀ x, rho x ≤ x)
    (htop : ∀ x, rho x ≤ d) (hmono : ∀ {x y}, x ≤ y → rho x ≤ rho y) {a b : P}
    (hab : a ≤ b) :
    Htpy (orderCx P) a d (ordPos hab :: ordPth d rho hle htop b) (ordPth d rho hle htop a) := by
  have hrs := hmono hab
  have pb2 : IsPath (orderCx P).src (orderCx P).tgt [ordNeg (hle b), ordPos (htop b)] b d := ⟨rfl, rfl, rfl⟩
  have s1 := Htpy.append_congr (isPath_ordNeg (hle a)) (isPath_ordPos (htop a)) (Htpy.refl _) (htpy_orderCx_tri hrs (htop b)).symm
  have s2 := (htpy_ordPos_ordNeg (hle b)).symm.congr_append (c := a) (d := d)
    (show IsPath (orderCx P).src (orderCx P).tgt [ordNeg (hle a), ordPos hrs] a (rho b) from ⟨rfl, rfl, rfl⟩) (isPath_ordPos (htop b))
  have s3 := (htpy_orderCx_tri hrs (hle b)).congr_append (c := a) (d := d) (isPath_ordNeg (hle a)) pb2
  have s4 := (htpy_orderCx_tri (hle a) hab).symm.congr_append (c := a) (d := d) (isPath_ordNeg (hle a)) pb2
  have s5 := (htpy_ordNeg_ordPos (hle a)).congr_append (c := a) (d := d) (isPath_nil' a)
    (show IsPath (orderCx P).src (orderCx P).tgt [ordPos hab, ordNeg (hle b), ordPos (htop b)] a d from ⟨rfl, rfl, rfl, rfl⟩)
  exact (by simp [ordPth] at s1 s2 s3 s4 s5 ⊢; exact (((s1.trans s2).trans s3).trans s4).trans s5 :
    Htpy (orderCx P) a d (ordPth d rho hle htop a) (ordPos hab :: ordPth d rho hle htop b)).symm

/-- The reversed form of the key identity: `[σ,τ]⁻¹ p_σ ≃ p_τ`. -/
theorem htpy_ordNeg_ordPth (d : P) (rho : P → P) (hle : ∀ x, rho x ≤ x)
    (htop : ∀ x, rho x ≤ d) (hmono : ∀ {x y}, x ≤ y → rho x ≤ rho y) {a b : P}
    (hab : a ≤ b) :
    Htpy (orderCx P) b d (ordNeg hab :: ordPth d rho hle htop a) (ordPth d rho hle htop b) := by
  have h1 := Htpy.append_congr (isPath_ordNeg hab) (isPath_ordPth d rho hle htop a) (Htpy.refl _)
    (htpy_ordPos_ordPth d rho hle htop hmono hab).symm
  have h2 := (htpy_ordNeg_ordPos hab).congr_append (c := b) (d := d) (isPath_nil' b) (isPath_ordPth d rho hle htop b)
  simp at h1 h2 ⊢; exact h1.trans h2

/-- **Every edge path is the standard one**: for a path `p` from `σ` to `τ` one has
`p · p_τ ≃ p_σ`; in particular every path `σ → τ` is homotopic to `p_σ p_τ⁻¹`. -/
theorem htpy_path_ordPth d (rho : P → P) (hle : ∀ x, rho x ≤ x)
    (htop : ∀ x, rho x ≤ d) (hmono : ∀ {x y}, x ≤ y → rho x ≤ rho y) :
    ∀ (p : List ((orderCx P).E × Bool)) {x y : P},
      IsPath (orderCx P).src (orderCx P).tgt p x y →
      Htpy (orderCx P) x d (p ++ ordPth d rho hle htop y) (ordPth d rho hle htop x) := by
  intro p; induction p with
  | nil => simp [Htpy.refl]
  | cons eb p ih =>
      rintro x y ⟨hx, hrest⟩; rcases eb with ⟨⟨⟨a, b⟩, hab⟩, _ | _⟩
      · change x = b at hx; subst hx
        have h1 := Htpy.append_congr (isPath_ordNeg hab)
          (isPath_append_iff.mpr ⟨y, hrest, isPath_ordPth d rho hle htop y⟩) (Htpy.refl _) (ih hrest)
        simpa [ordNeg] using h1.trans (htpy_ordNeg_ordPth d rho hle htop hmono hab)
      · change x = a at hx; subst hx
        have h1 := Htpy.append_congr (isPath_ordPos hab)
          (isPath_append_iff.mpr ⟨y, hrest, isPath_ordPth d rho hle htop y⟩) (Htpy.refl _) (ih hrest)
        simpa [ordPos] using h1.trans (htpy_ordPos_ordPth d rho hle htop hmono hab)

/-- **Simple connectivity of the order complex** of a preorder carrying an order map
`ρ ≤ id` with `ρ ≤ c_d`.  This is proved with edges and triangular relations alone; it is not
inferred from acyclicity of the chain complex. -/
theorem simplyConnected_orderCx (d : P) (rho : P → P) (hle : ∀ x, rho x ≤ x)
    (htop : ∀ x, rho x ≤ d) (hmono : ∀ {x y}, x ≤ y → rho x ≤ rho y) :
    SimplyConnected (orderCx P) := by
  intro a p hp
  have hq := isPath_ordPth d rho hle htop a
  have h3 := htpy_append_revPath hq
  have h1 : Htpy (orderCx P) a a p ((p ++ ordPth d rho hle htop a) ++ revPath (ordPth d rho hle htop a)) := by
    simpa [List.append_assoc] using (Htpy.append_congr hp (isPath_append_iff.mpr ⟨d, hq, isPath_revPath hq⟩) (Htpy.refl _) h3).symm
  exact (h1.trans (Htpy.append_congr (isPath_append_iff.mpr ⟨a, hp, hq⟩) (isPath_revPath hq)
    (htpy_path_ordPth d rho hle htop hmono p hp) (Htpy.refl _))).trans h3

/-- The order complex of a preorder with such a contraction is connected. -/
theorem isConnected_orderCx (d : P) (rho : P → P) (hle : ∀ x, rho x ≤ x)
    (htop : ∀ x, rho x ≤ d) : IsConnected (orderCx P) := fun a b =>
  ⟨ordPth d rho hle htop a ++ revPath (ordPth d rho hle htop b),
    isPath_append_iff.mpr ⟨d, isPath_ordPth d rho hle htop a, isPath_revPath (isPath_ordPth d rho hle htop b)⟩⟩

end Contraction
end Comb

namespace Davis

open RACG Mirror


variable {V : Type u} [DecidableEq V]

/-! ### The poset of spherical cosets -/

/-- **A spherical coset** of the right-angled Coxeter group: a simplex `T` of `L` together with
a coset of `W_T`, represented by its unique shortest element. -/
def Sph (A : CommRel V) : Type u :=
  {p : CayGroup A × Finset V // IsSimplex A p.2 ∧ ∀ s ∈ p.2, ¬ IsRDesc A p.1 s}

variable {A : CommRel V}

/-- The shortest element of the coset. -/
def Sph.rep (p : Sph A) : CayGroup A := p.1.1

/-- The simplex of `L` carried by the coset: its mirror type. -/
def Sph.spx (p : Sph A) : Finset V := p.1.2

theorem Sph.isSimplex (p : Sph A) : IsSimplex A p.spx := p.2.1

theorem Sph.no_rdesc (p : Sph A) : ∀ s ∈ p.spx, ¬ IsRDesc A p.rep s := p.2.2

theorem Sph.ext' {p q : Sph A} (hr : p.rep = q.rep) (hs : p.spx = q.spx) : p = q := by
  obtain ⟨⟨a, s⟩, hp⟩ := p
  obtain ⟨⟨b, t⟩, hq⟩ := q
  aesop

/-- A simplex of `L` is a commuting set of generators. -/
theorem commuting_of_isSimplex {σ : Finset V} (h : IsSimplex A σ) : Commuting A (σ : Set V) :=
  fun _ hs _ hr hne => h _ (Finset.mem_coe.1 hs) _ (Finset.mem_coe.1 hr) hne

theorem specialSub_mono {S T} (h : S ⊆ T) : specialSub A S ≤ specialSub A T :=
  Subgroup.closure_mono (Set.image_mono h)

/-- **The order of the Davis poset**: inclusion of cosets. -/
instance : PartialOrder (Sph A) where
  le p q := p.spx ⊆ q.spx ∧ p.rep⁻¹ * q.rep ∈ specialSub A (q.spx : Set V)
  le_refl p := ⟨Finset.Subset.refl _, by rw [inv_mul_cancel]; exact Subgroup.one_mem _⟩
  le_trans p q r hpq hqr := by
    refine ⟨hpq.1.trans hqr.1, ?_⟩
    have h1 : p.rep⁻¹ * q.rep ∈ specialSub A (r.spx : Set V) :=
      specialSub_mono (by exact_mod_cast hqr.1) hpq.2
    have h2 : p.rep⁻¹ * r.rep = (p.rep⁻¹ * q.rep) * (q.rep⁻¹ * r.rep) := by group
    rw [h2]
    exact Subgroup.mul_mem _ h1 hqr.2
  le_antisymm p q hpq hqp := by
    have hspx : p.spx = q.spx := Finset.Subset.antisymm hpq.1 hqp.1
    have hT : Commuting A (p.spx : Set V) := commuting_of_isSimplex p.isSimplex
    have huniq := existsUnique_shortest_coset A hT p.rep
    have hp : p.rep⁻¹ * p.rep ∈ specialSub A (p.spx : Set V) ∧
        ∀ s ∈ (p.spx : Set V), ¬ IsRDesc A p.rep s := by
      refine ⟨by rw [inv_mul_cancel]; exact Subgroup.one_mem _, ?_⟩
      intro s hs
      exact p.no_rdesc s (Finset.mem_coe.1 hs)
    have hq : p.rep⁻¹ * q.rep ∈ specialSub A (p.spx : Set V) ∧
        ∀ s ∈ (p.spx : Set V), ¬ IsRDesc A q.rep s := by
      refine ⟨by rw [hspx]; exact hpq.2, ?_⟩
      intro s hs
      exact q.no_rdesc s (hspx ▸ Finset.mem_coe.1 hs)
    have h1 := huniq.unique hp hq
    exact Sph.ext' h1 hspx

/-! ### Chambers -/

/-- The coset `p` contains the group element `x`: the corresponding cell of the Davis complex
lies in the chamber `F_x`. -/
def InChamber (x : CayGroup A) (p : Sph A) : Prop :=
  p.rep⁻¹ * x ∈ specialSub A (p.spx : Set V)

/-- **The chamber `F_x`** as a subposet of the Davis poset. -/
def Chamber (A : CommRel V) (x : CayGroup A) : Type u := {p : Sph A // InChamber x p}

instance (x : CayGroup A) : PartialOrder (Chamber A x) := Subtype.partialOrder _

@[simp] theorem Chamber.le_def {x : CayGroup A} (p q : Chamber A x) :
    p ≤ q ↔ p.1 ≤ q.1 := Iff.rfl

/-- Inside one chamber the order is just inclusion of simplices. -/
theorem le_of_inChamber {x : CayGroup A} {p q : Sph A} (hp : InChamber x p) (hq : InChamber x q)
    (h : p.spx ⊆ q.spx) : p ≤ q := by
  refine ⟨h, ?_⟩
  have h1 :=
    specialSub_mono (by exact_mod_cast h) hp
  have h2 : x⁻¹ * q.rep ∈ specialSub A (q.spx : Set V) := by
    have := Subgroup.inv_mem _ hq
    rwa [mul_inv_rev, inv_inv] at this
  have h3 : p.rep⁻¹ * q.rep = (p.rep⁻¹ * x) * (x⁻¹ * q.rep) := by group
  rw [h3]
  exact Subgroup.mul_mem _ h1 h2

/-- The unique cell of the chamber `F_x` with a given mirror type. -/
def chamberPt (x : CayGroup A) {σ : Finset V} (hσ : IsSimplex A σ) : Sph A :=
  ⟨((existsUnique_shortest_coset A (commuting_of_isSimplex hσ) x).choose, σ),
    hσ, fun s hs => (existsUnique_shortest_coset A (commuting_of_isSimplex hσ) x).choose_spec.1.2
      s (Finset.mem_coe.2 hs)⟩

@[simp] theorem chamberPt_spx x {σ : Finset V} (hσ : IsSimplex A σ) :
    (chamberPt x hσ).spx = σ := rfl

theorem chamberPt_inChamber x {σ : Finset V} (hσ : IsSimplex A σ) :
    InChamber x (chamberPt x hσ) := by
  have h := (existsUnique_shortest_coset A (commuting_of_isSimplex hσ) x).choose_spec.1.1
  have := Subgroup.inv_mem _ h
  tauto


/-! ### The chamber is a cone -/

theorem isSimplex_empty : IsSimplex A (∅ : Finset V) := by tauto

/-- The apex of the chamber `F_x`: the cell `x W_∅ = {x}`. -/
def chamberApex (x : CayGroup A) : Chamber A x :=
  ⟨chamberPt x (isSimplex_empty (A := A)), chamberPt_inChamber x _⟩

theorem chamberApex_le {x : CayGroup A} (p : Chamber A x) : chamberApex x ≤ p :=
  le_of_inChamber (chamberApex x).2 p.2 (Finset.empty_subset _)

/-- **The chamber is simply connected**: its order complex is a cone on the apex. -/
theorem chamber_simplyConnected (x : CayGroup A) :
    Comb.SimplyConnected (Comb.orderCx (Chamber A x)) :=
  Comb.simplyConnected_orderCx (chamberApex x) (fun _ => chamberApex x)
    (fun p => chamberApex_le p) (fun _ => le_refl _) (fun _ => le_refl _)

/-- The chamber is connected. -/
theorem chamber_isConnected (x : CayGroup A) :
    Comb.IsConnected (Comb.orderCx (Chamber A x)) :=
  Comb.isConnected_orderCx (chamberApex x) (fun _ => chamberApex x)
    (fun p => chamberApex_le p) (fun _ => le_refl _)

/-- **The chamber is acyclic in all degrees**: every increasing cycle of its simplicial chain
complex, in every degree including the augmentation degree, is a boundary. -/
theorem chamber_exists_bdry_eq_of_cycle (x : CayGroup A) {c : Nerve.Ch (Chamber A x)}
    (hc : c ∈ Nerve.Inc (Chamber A x)) (hcyc : Nerve.bdry c = 0) :
    ∃ y ∈ Nerve.Inc (Chamber A x), Nerve.bdry y = c :=
  Nerve.exists_bdry_eq_of_cycle (fun _ => chamberApex x) (chamberApex x)
    (fun _ _ _ => le_refl _) (fun p => chamberApex_le p) (fun _ => le_refl _) hc hcyc

/-! ### The intersection with the earlier chambers -/

section Inter

variable [Fintype V]

/-- **The chamber intersection formula for the actual subcomplexes.**  A cell of the chamber
`F_x` lies in some strictly earlier chamber (`y ≠ x`, `ℓ(y) ≤ ℓ(x)`) exactly when its mirror
type meets the descent set `D(x)`; that is,
`F_x ∩ ⋃_{earlier} F_y = ⋃_{s ∈ D(x)} (F_s)_x`. -/
theorem mem_earlier_chamber_iff {x} {p} (hp : InChamber x p) :
    (∃ y, y ≠ x ∧ RACG.clen A y ≤ RACG.clen A x ∧ InChamber y p) ↔
      (p.spx ∩ rdescFinset A x).Nonempty := by
  have hT := commuting_of_isSimplex p.isSimplex
  have hkey := exists_rdesc_iff_exists_earlier A hT x
  constructor
  · rintro ⟨y, hne, hlen, hy⟩
    have hxy : x⁻¹ * y ∈ specialSub A (p.spx : Set V) := by
      have h1 : x⁻¹ * p.rep ∈ specialSub A (p.spx : Set V) := by
        have := Subgroup.inv_mem _ hp
        rwa [mul_inv_rev, inv_inv] at this
      have h2 : x⁻¹ * y = (x⁻¹ * p.rep) * (p.rep⁻¹ * y) := by group
      rw [h2]
      exact Subgroup.mul_mem _ h1 hy
    obtain ⟨s, hs, hsd⟩ := hkey.1 ⟨y, hxy, hne, hlen⟩
    exact ⟨s, Finset.mem_inter.2 ⟨Finset.mem_coe.1 hs, (mem_rdescFinset A).2 hsd⟩⟩
  · rintro ⟨s, hs⟩
    obtain ⟨hsσ, hsd⟩ := Finset.mem_inter.1 hs
    obtain ⟨y, hxy, hne, hlen⟩ := hkey.2 ⟨s, Finset.mem_coe.2 hsσ, (mem_rdescFinset A).1 hsd⟩
    refine ⟨y, hne, hlen, ?_⟩
    have h1 : p.rep⁻¹ * y = (p.rep⁻¹ * x) * (x⁻¹ * y) := by group
    rw [InChamber, h1]
    exact Subgroup.mul_mem _ hp hxy

/-- **The attaching subcomplex of the chamber `F_x`**: the part of `F_x` contained in the union
of the earlier chambers, by `FiniteChains.Davis.mem_earlier_chamber_iff`. -/
def ChamberInter (A : CommRel V) (x : CayGroup A) : Type u :=
  {p : Sph A // InChamber x p ∧ (p.spx ∩ rdescFinset A x).Nonempty}

instance (x : CayGroup A) : PartialOrder (ChamberInter A x) := Subtype.partialOrder _

variable {x : CayGroup A}

/-- The descent set itself is a cell of the attaching subcomplex: the top vertex `D(x)`. -/
def interTop (hx : x ≠ 1) : ChamberInter A x :=
  ⟨chamberPt x (isSimplex_rdescFinset A x), chamberPt_inChamber x _, by
    simp only [chamberPt_spx, Finset.inter_self]
    exact rdescFinset_nonempty A hx⟩

theorem interTop_spx (hx : x ≠ 1) : (interTop hx).1.spx = rdescFinset A x := rfl

/-- The contraction `ρ(σ) = σ ∩ D(x)` of the text, inside the model. -/
def interRho (p : ChamberInter A x) : ChamberInter A x :=
  let hsubset : p.1.spx ∩ rdescFinset A x ⊆ p.1.spx := Finset.inter_subset_left
  let hsimplex := isSimplex_subset A hsubset p.1.isSimplex
  ⟨chamberPt x hsimplex,
    chamberPt_inChamber x hsimplex, by
      have hspx : (chamberPt x hsimplex).spx = p.1.spx ∩ rdescFinset A x :=
        chamberPt_spx x hsimplex
      rw [hspx]
      rw [Finset.inter_assoc, Finset.inter_self]
      exact p.2.2⟩

theorem interRho_spx (p : ChamberInter A x) :
    (interRho p).1.spx = p.1.spx ∩ rdescFinset A x := rfl

theorem interRho_le (p : ChamberInter A x) : interRho p ≤ p := by
  refine le_of_inChamber (interRho p).2.1 p.2.1 ?_
  rw [interRho_spx]
  simp_all

theorem interRho_le_top (hx : x ≠ 1) (p : ChamberInter A x) : interRho p ≤ interTop hx := by
  refine le_of_inChamber (interRho p).2.1 (interTop hx).2.1 ?_
  rw [interRho_spx, interTop_spx]
  simp_all

theorem interRho_mono {p q : ChamberInter A x} (h : p ≤ q) : interRho p ≤ interRho q := by
  have h1 := h.1
  refine le_of_inChamber (interRho p).2.1 (interRho q).2.1 ?_
  rw [interRho_spx, interRho_spx]
  grind

/-- **The attaching subcomplex of a chamber is simply connected**, proved inside the model by
the path contraction of `RequestProject/MirrorSimplyConnected.lean`. -/
theorem chamberInter_simplyConnected (hx : x ≠ 1) :
    Comb.SimplyConnected (Comb.orderCx (ChamberInter A x)) :=
  Comb.simplyConnected_orderCx (interTop hx) interRho interRho_le (interRho_le_top hx)
    (fun h => interRho_mono h)

/-- The attaching subcomplex is connected. -/
theorem chamberInter_isConnected (hx : x ≠ 1) :
    Comb.IsConnected (Comb.orderCx (ChamberInter A x)) :=
  Comb.isConnected_orderCx (interTop hx) interRho interRho_le (interRho_le_top hx)

/-- **The attaching subcomplex is acyclic in all degrees.** -/
theorem chamberInter_exists_bdry_eq_of_cycle (hx : x ≠ 1)
    {c : Nerve.Ch (ChamberInter A x)} (hc : c ∈ Nerve.Inc (ChamberInter A x))
    (hcyc : Nerve.bdry c = 0) :
    ∃ y ∈ Nerve.Inc (ChamberInter A x), Nerve.bdry y = c :=
  Nerve.exists_bdry_eq_of_cycle interRho (interTop hx) (fun _ _ h => interRho_mono h)
    interRho_le (interRho_le_top hx) hc hcyc

end Inter

end Davis

end FiniteChains

