/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.RingTheory.Localization.FractionRing
import CCDN.Height.PrimitivePairReconstruction

/-! Field generation by a parameter tuple and one primitive coordinate. -/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

theorem primitive_parameter_tuple_adjoin_top
    {K F : Type*} [Field K] [Field F] [Algebra K F] {m : ℕ}
    (u : Fin m → F) (v : F)
    (hprim : IntermediateField.adjoin (IntermediateField.adjoin K (Set.range u)) {v} = ⊤) :
    IntermediateField.adjoin K (Set.range (Fin.cases v u : Fin (m + 1) → F)) = ⊤ := by
  let R := IntermediateField.adjoin K (Set.range u)
  let L := IntermediateField.adjoin K (Set.range (Fin.cases v u : Fin (m + 1) → F))
  have hRL : R ≤ L := IntermediateField.adjoin_le_iff.mpr fun _ ⟨i, hi⟩ => hi ▸ IntermediateField.subset_adjoin K _ ⟨i.succ, rfl⟩
  have hsub : (IntermediateField.adjoin R {v} : Set F) ⊆ L :=
    (IntermediateField.adjoin_subset_adjoin_iff R (F' := K)).mpr
      ⟨fun _ ⟨r, hr⟩ => hr ▸ hRL r.2, fun _ hx => (Set.mem_singleton_iff.mp hx) ▸ IntermediateField.subset_adjoin K _ ⟨0, rfl⟩⟩
  exact top_unique fun x _ => hsub (by rw [hprim]; trivial)

theorem isFractionRing_of_generating_tuple
    {K A F σ : Type*} [Field K] [CommRing A] [Field F] [Algebra K A] [Algebra K F]
    (φ : A →ₐ[K] F) (hφ : Function.Injective φ) (a : σ → A)
    (ha : IntermediateField.adjoin K (Set.range fun i => φ (a i)) = ⊤) :
    let : Algebra A F := φ.toRingHom.toAlgebra
    IsFractionRing A F := by
  let : Algebra A F := φ.toRingHom.toAlgebra
  let : FaithfulSMul A F := (faithfulSMul_iff_algebraMap_injective A F).mpr hφ
  apply IsFractionRing.of_field
  intro x
  obtain ⟨p, q, _, he⟩ := adjoin_top_polynomial_fraction (fun i => φ (a i)) ha x
  exact ⟨aeval a p, aeval a q, by change x = φ (aeval a p) / φ (aeval a q); simpa only [comp_aeval_apply] using he⟩

end
end CCDN
