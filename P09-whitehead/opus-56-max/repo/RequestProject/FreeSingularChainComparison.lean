module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Adjunctions
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.LinearAlgebra.DFinsupp

@[expose] public noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace FiniteChains
open CategoryTheory CategoryTheory.Limits
/-- The actual free integral module agrees with the categorical coproduct of copies of ℤ. -/
def freeIntegerCoproductIso (ι : Type) :
    (ModuleCat.free ℤ).obj ι ≅
      (sigmaConst.obj (ModuleCat.of ℤ ℤ)).obj ι :=
  by
  classical
  exact (finsuppLequivDFinsupp ℤ).toModuleIso ≪≫
    (ModuleCat.coprodIsoDirectSum (fun _ : ι => ModuleCat.of ℤ ℤ)).symm

/-- Each actual coproduct injection corresponds to the actual finitely supported generator. -/
theorem freeIntegerCoproductIso_inv_ι (ι : Type) (i : ι) (n : ℤ) :
    (freeIntegerCoproductIso ι).inv (Sigma.ι (fun _ : ι => ModuleCat.of ℤ ℤ) i n) =
      Finsupp.single i n := by
  classical
  change (finsuppLequivDFinsupp ℤ).symm
    ((ModuleCat.coprodIsoDirectSum (fun _ : ι => ModuleCat.of ℤ ℤ)).hom
      (Sigma.ι (fun _ : ι => ModuleCat.of ℤ ℤ) i n)) = _
  have h := congrArg (fun k : ModuleCat.of ℤ ℤ ⟶
      ModuleCat.of ℤ (Π₀ _ : ι, ℤ) => k n)
    (ModuleCat.ι_coprodIsoDirectSum_hom (fun _ : ι => ModuleCat.of ℤ ℤ) i)
  change (ModuleCat.coprodIsoDirectSum (fun _ : ι => ModuleCat.of ℤ ℤ)).hom
    (Sigma.ι (fun _ : ι => ModuleCat.of ℤ ℤ) i n) =
      DirectSum.lof ℤ ι (fun _ : ι => ℤ) i n at h
  aesop

/-- The inverse coefficient comparison is natural under arbitrary maps of index sets. -/
theorem freeIntegerCoproductIso_inv_natural {ι κ : Type} (f : ι → κ) :
    (sigmaConst.obj (ModuleCat.of ℤ ℤ)).map (TypeCat.ofHom f) ≫ (freeIntegerCoproductIso κ).inv =
      (freeIntegerCoproductIso ι).inv ≫ (ModuleCat.free ℤ).map (TypeCat.ofHom f) := by
  apply Sigma.hom_ext
  intro i
  apply ModuleCat.hom_ext
  ext
  simp 
  change (freeIntegerCoproductIso κ).inv
      _ =
    Finsupp.mapDomain f ((freeIntegerCoproductIso ι).inv
      _)
  rw [freeIntegerCoproductIso_inv_ι, freeIntegerCoproductIso_inv_ι,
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

end FiniteChains
namespace FiniteChains
open CategoryTheory
/-- Free integral chains on the actual singular simplicial set are naturally
isomorphic to the actual Mathlib singular chain complex with integral coefficients. -/
def freeSingularChainComplexIso (X : TopCat) :
    AlgebraicTopology.AlternatingFaceMapComplex.obj (TopCat.toSSet.obj X ⋙ ModuleCat.free ℤ) ≅
      ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat ℤ)).obj
        (ModuleCat.of ℤ ℤ)).obj X :=
  (AlgebraicTopology.alternatingFaceMapComplex (ModuleCat ℤ)).mapIso
    (CategoryTheory.Functor.isoWhiskerLeft (TopCat.toSSet.obj X) freeIntegerCoproductNatIso)

/-- Categorical homology of the free singular chains is genuine integral singular homology. -/
def freeSingularHomologyIso (X : TopCat) (n : ℕ) :
    (AlgebraicTopology.AlternatingFaceMapComplex.obj
      (TopCat.toSSet.obj X ⋙ ModuleCat.free ℤ)).homology n ≅
        (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) n).obj
          (ModuleCat.of ℤ ℤ)).obj X) :=
  (HomologicalComplex.homologyFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) n).mapIso
    (freeSingularChainComplexIso X)

/-- The coefficient identification commutes with every actual continuous map. -/
theorem freeSingularChainComplexIso_natural {X Y : TopCat} (f : X ⟶ Y) :
    AlgebraicTopology.AlternatingFaceMapComplex.map
        (Functor.whiskerRight (TopCat.toSSet.map f) (ModuleCat.free ℤ)) ≫
      (freeSingularChainComplexIso Y).hom =
    (freeSingularChainComplexIso X).hom ≫
      (((AlgebraicTopology.singularChainComplexFunctor (ModuleCat ℤ)).obj
        (ModuleCat.of ℤ ℤ)).map f) := by
  change _ ≫
      (AlgebraicTopology.alternatingFaceMapComplex _).map _ =
    _ ≫
      _
  aesop

/-- Naturality of the identification with integral singular homology in every degree. -/
theorem freeSingularHomologyIso_natural {X Y : TopCat} (f : X ⟶ Y) (n : ℕ) :
    (HomologicalComplex.homologyFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) n).map
      (AlgebraicTopology.AlternatingFaceMapComplex.map
        (Functor.whiskerRight (TopCat.toSSet.map f) (ModuleCat.free ℤ))) ≫
      (freeSingularHomologyIso Y n).hom =
    (freeSingularHomologyIso X n).hom ≫
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) n).obj
        (ModuleCat.of ℤ ℤ)).map f) := by
  change _ ≫
      (HomologicalComplex.homologyFunctor _ _ n).map _ =
    (HomologicalComplex.homologyFunctor _ _ n).map _ ≫
      (HomologicalComplex.homologyFunctor _ _ n).map _
  grind [freeSingularChainComplexIso_natural]

end FiniteChains
