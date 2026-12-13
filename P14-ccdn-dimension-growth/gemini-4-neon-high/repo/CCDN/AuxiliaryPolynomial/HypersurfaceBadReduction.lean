/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

def HypersurfaceBadReduction {σ : Type*} (f : MvPolynomial σ ℤ) (p : ℕ) : Prop :=
  ∃ hp : p.Prime, let _ : Fact p.Prime := ⟨hp⟩
    (MvPolynomial.map (Int.castRingHom (AlgebraicClosure (ZMod p))) f).totalDegree ≠ f.totalDegree ∨
      ¬Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure (ZMod p))) f)

lemma not_hypersurfaceBadReduction_iff {σ : Type*} (f : MvPolynomial σ ℤ) (p : ℕ)
    [Fact p.Prime] :
    ¬HypersurfaceBadReduction f p ↔
      (map (Int.castRingHom (AlgebraicClosure (ZMod p))) f).totalDegree = f.totalDegree ∧
        Irreducible (map (Int.castRingHom (AlgebraicClosure (ZMod p))) f) :=
  ⟨fun h => ⟨by by_contra hn; exact h ⟨Fact.out, Or.inl hn⟩, by by_contra hn; exact h ⟨Fact.out, Or.inr hn⟩⟩,
    fun ⟨hdeg, hir⟩ ⟨_, hbad⟩ => hbad.elim (· hdeg) (· hir)⟩

end
end CCDN
