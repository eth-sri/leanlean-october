/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
import CCDN.Noether.FormalBranchFaithful
import CCDN.Noether.PowerSeriesBaseChange
import Mathlib.Algebra.Ring.Hom.InjSurj
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

@[expose] public section
namespace CCDN
noncomputable section
open scoped TensorProduct

theorem isDomain_tensor_plane_quotient_of_smooth_point
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (f : MvPolynomial (Fin 2) K) (hf : Irreducible f) (z : Fin 2 → K) (j : Fin 2)
    (hz : MvPolynomial.eval z f = 0) (hj : MvPolynomial.eval z (MvPolynomial.pderiv j f) ≠ 0) :
    IsDomain (L ⊗[K] (MvPolynomial (Fin 2) K ⧸ Ideal.span {f})) := by
  obtain ⟨ψ, _, _, hψ⟩ := exists_faithful_formal_plane_branch f hf z j hz hj
  let A := MvPolynomial (Fin 2) K ⧸ Ideal.span {f}
  let φ : A →ₐ[K] PowerSeries K := Ideal.Quotient.liftₐ (Ideal.span {f}) ψ fun a ha => (hψ a).mpr (Ideal.mem_span_singleton.mp ha)
  have hφ : Function.Injective φ := by
    apply RingHom.lift_injective_of_ker_le_ideal
    exact fun a ha => Ideal.mem_span_singleton.mpr ((hψ a).mp ha)
  let Φ := AlgHom.liftEquiv K L A (PowerSeries L) ((PowerSeries.mapAlgHom (Algebra.ofId K L)).comp φ)
  refine Function.Injective.isDomain Φ ?_
  let b := Module.Free.chooseBasis K A
  change Function.Injective (((PowerSeries.mapAlgHom (Algebra.ofId K L)).comp φ).toLinearMap.liftBaseChange L)
  rw [LinearMap.liftBaseChange_injective_iff _ b]
  exact powerSeries_linearIndependent_map_of_linearIndependent (φ ∘ b)
    (b.linearIndependent.map' φ.toLinearMap (LinearMap.ker_eq_bot.mpr hφ))

end
end CCDN
