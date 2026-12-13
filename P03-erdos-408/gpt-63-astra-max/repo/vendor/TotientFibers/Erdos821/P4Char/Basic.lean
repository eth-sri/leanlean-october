module

public import Erdos821.Blueprint.Analytic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Bounds
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

@[expose] public noncomputable section

namespace Erdos821.P4Char
open Blueprint.Analytic
attribute [local instance] Classical.propDecidable

/-- Finite character facts used by the cell-kernel supremum, reproduction,
and frame estimates. CharacterIndex uses levels 1 through Q, never zero.
Route for count: Fintype.card of DirichletCharacter at level r is totient r;
each level has at most Q characters. Route for norm: character values are
zero on nonunits and roots of unity on units. -/
def PrimitiveCharacterTask : Prop :=
  (∀ Q : ℕ, (primitiveCharacters Q).card ≤ Q ^ 2) ∧
  (∀ (Q : ℕ) (χ : CharacterIndex Q) (n : ℕ), ‖charValue χ n‖ ≤ 1)

/-- Each positive level contributes at most `m` Dirichlet characters. -/
lemma card_dirichlet_le (m : ℕ) (hm : 0 < m) :
    Fintype.card (DirichletCharacter ℂ m) ≤ m := by
  have : NeZero m := ⟨ne_of_gt hm⟩
  have : NeZero ((Monoid.exponent (ZMod m)ˣ : ℕ) : ℂ) :=
    ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
  rw [show Fintype.card (DirichletCharacter ℂ m) = m.totient by
    rw [← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ m]
  exact Nat.totient_le m

/-- Count part: the primitive characters at levels `1..Q` number at most `Q ^ 2`. -/
theorem count_part : ∀ Q : ℕ, (primitiveCharacters Q).card ≤ Q ^ 2 := by
  intro Q
  have huniv : Fintype.card (CharacterIndex Q) ≤ ∑ _r : Fin Q, Q := by
    show Fintype.card ((r : Fin Q) × DirichletCharacter ℂ (r.val + 1)) ≤ _
    rw [Fintype.card_sigma]
    apply Finset.sum_le_sum
    intro r _
    exact le_trans (card_dirichlet_le _ <| Nat.succ_pos _) <| Nat.succ_le_of_lt r.is_lt
  have hsum : ∑ _r : Fin Q, Q = Q ^ 2 := by
    simp [Finset.sum_const, Finset.card_univ, pow_two]
  exact Finset.card_le_univ _ |>.trans <| huniv.trans hsum.le

/-- Norm part: every character value has norm at most one. -/
theorem norm_part :
    ∀ (Q : ℕ) (χ : CharacterIndex Q) (n : ℕ), ‖charValue χ n‖ ≤ 1 := by
  intro Q χ n
  exact DirichletCharacter.norm_le_one _ _

theorem PrimitiveCharacterTask_proof : PrimitiveCharacterTask :=
  ⟨count_part, norm_part⟩

end Erdos821.P4Char
