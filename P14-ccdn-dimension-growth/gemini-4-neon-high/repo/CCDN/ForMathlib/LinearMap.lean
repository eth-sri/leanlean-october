/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Dimensions of images of linear maps

## Main results

* `LinearMap.finrank_map_add_finrank_inf_ker`: rank–nullity for the restriction of a linear map
  to a finite-dimensional subspace `V`: `finrank (V.map φ) + finrank (V ⊓ ker φ) = finrank V`.
* `LinearMap.finrank_span_range_le`: extending the scalars of the span of the image of a
  `K`-linear map `g : V → A` to a field `L` cannot increase its dimension beyond `finrank K V`.
* `LinearMap.finrank_span_range_le_of_ker_le`: the same bound by the rank of any linear map whose
  kernel is contained in the kernel of `g`.
-/

@[expose] public section

namespace LinearMap

variable {K M W : Type*} [DivisionRing K] [AddCommGroup M] [Module K M] [AddCommGroup W]
  [Module K W]

/-- Rank–nullity for the restriction of a linear map to a finite-dimensional subspace. -/
theorem finrank_map_add_finrank_inf_ker (φ : M →ₗ[K] W) (V : Submodule K M)
    [FiniteDimensional K V] :
    Module.finrank K (V.map φ) + Module.finrank K ↥(V ⊓ ker φ) = Module.finrank K V := by
  have h := (φ.domRestrict V).finrank_range_add_finrank_ker
  rwa [range_domRestrict, ker_domRestrict, ← Submodule.finrank_map_subtype_eq V,
    Submodule.map_comap_subtype] at h

/-- A factorization through a K-linear image bounds the dimension after
extending the span to L. -/
theorem finrank_span_range_le_of_ker_le {K L V W A : Type*} [Field K] [Field L]
    [Algebra K L] [AddCommGroup V] [Module K V] [Module.Finite K V]
    [AddCommGroup W] [Module K W]
    [AddCommGroup A] [Module K A] [Module L A] [IsScalarTower K L A]
    (f : V →ₗ[K] W) (g : V →ₗ[K] A) (h : f.ker ≤ g.ker) :
    Module.finrank L (Submodule.span L (Set.range g)) ≤ Module.finrank K f.range := by
  classical
  let g' := f.ker.liftQ g h
  have he : Set.range g' = Set.range g := by
    rw [← LinearMap.coe_range, ← LinearMap.coe_range]
    exact congrArg (fun S : Submodule K A => (S : Set A)) (Submodule.range_liftQ _ _ _)
  let b := Module.finBasis K (V ⧸ f.ker)
  let U := Submodule.span L (Set.range fun i => g' (b i))
  have hU : Submodule.span L (Set.range g') = U :=
    le_antisymm (Submodule.span_le.mpr <| by
      rintro _ ⟨v, rfl⟩
      rw [← b.sum_repr v, map_sum]
      exact U.sum_mem fun i _ => by
        rw [map_smul, ← algebraMap_smul L (b.repr v i)]
        exact U.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩))
      (Submodule.span_mono <| by rintro _ ⟨i, rfl⟩; exact ⟨b i, rfl⟩)
  rw [← he, hU, ← f.quotKerEquivRange.finrank_eq]
  have hle : Module.finrank L U ≤ Fintype.card (Fin (Module.finrank K (V ⧸ f.ker))) :=
    finrank_range_le_card (R := L) fun i => g' (b i)
  simpa only [Fintype.card_fin] using hle

end LinearMap
