/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Hilbert.LinearProjectionFiltration
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs

/-! Structures for Noether normalizations and birational projections. -/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

variable {K F σ τ : Type*} [Field K] [Field F] [Algebra K F]
variable (I : Ideal (MvPolynomial τ K))
variable [Algebra (MvPolynomial τ K ⧸ I) F] [IsScalarTower K (MvPolynomial τ K ⧸ I) F]
variable (a : σ → MvPolynomial τ K)

structure IsNoetherNormalization : Prop where
  integral : (projectionCoordinateMap I a).IsIntegral
  injective : Function.Injective (projectionCoordinateMap I a)

structure IsBirationalProjection [I.IsPrime] (f : MvPolynomial σ K) : Prop where
  birational : IntermediateField.adjoin K (Set.range fun i =>
    algebraMap (MvPolynomial τ K ⧸ I) (FractionRing (MvPolynomial τ K ⧸ I)) ((Ideal.Quotient.mk I) (a i))) = ⊤
  irreducible : Irreducible f
  ker_eq : RingHom.ker (projectionCoordinateMap I a) = Ideal.span {f}
  integral : (projectionCoordinateMap I a).IsIntegral

lemma IsBirationalProjection.aeval_mem {I : Ideal (MvPolynomial τ K)} [I.IsPrime]
    {a : σ → MvPolynomial τ K} {f : MvPolynomial σ K} (h : IsBirationalProjection I a f) :
    aeval a f ∈ I :=
  Ideal.Quotient.eq_zero_iff_mem.mp (show f ∈ RingHom.ker (projectionCoordinateMap I a) from
    h.ker_eq ▸ Ideal.mem_span_singleton_self f)

end
end CCDN
