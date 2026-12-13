module

public import Mathlib.NumberTheory.DiophantineApproximation.Basic
public import Erdos821.P4Char.Basic
public import Erdos821.P4Rat.RationalFourier

@[expose] public section

namespace Erdos821.S34Core

theorem scaled_dirichlet_approximation (α Z S : ℝ)
    (hZ : 0 < Z) (hS : 0 < S) (hZS : 1 ≤ Z / S) :
    ∃ (u : ℤ) (r : ℕ) (β : ℝ),
      1 ≤ r ∧ Nat.Coprime u.natAbs r ∧ (r : ℝ) ≤ Z / S ∧
      α = (u : ℝ) / r + β ∧ |β| ≤ (r : ℝ) ^ (-2 : ℤ) ∧ |β| * Z ≤ 2 * S / r := by
  let N := ⌊Z / S⌋₊
  have hN : 0 < N := by
    have hn : 1 ≤ N := Nat.le_floor <| by simpa using hZS
    omega
  obtain ⟨q, hq, hqr⟩ := Real.exists_rat_abs_sub_le_and_den_le α hN
  have hr : 0 < (q.den : ℝ) := by exact_mod_cast Rat.pos q
  have hNle : (q.den : ℝ) ≤ (N : ℝ) := by exact_mod_cast hqr
  have hNnext : Z / S < (N : ℝ) + 1 := Nat.lt_floor_add_one _
  have hcast : (q : ℝ) = (q.num : ℝ) / q.den := Rat.cast_def q
  refine ⟨q.num, q.den, α - q, by exact_mod_cast Rat.pos q,
    q.reduced, hNle.trans <| Nat.floor_le <| by positivity, ?_, ?_, ?_⟩
  · rw [← hcast]
    ring
  · calc
      _ ≤ 1 / (q.den : ℝ) ^ 2 := le_trans hq <| by
        apply one_div_le_one_div_of_le <| sq_pos_of_pos hr
        nlinarith
      _ = _ := by simp
  · have hmul := div_lt_iff₀ hS |>.mp hNnext |>.le
    calc
      _ ≤ Z / (((N : ℝ) + 1) * q.den) := le_of_le_of_eq (mul_le_mul_of_nonneg_right hq hZ.le) <| by ring
      _ ≤ S / q.den := by
        apply div_le_iff₀ (by positivity) |>.mpr
        field_simp
        nlinarith
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ hr.le
        linarith

open Blueprint.Analytic

/-- Finite character facts used by the cell-kernel supremum, reproduction,
and frame estimates. CharacterIndex uses levels 1 through Q, never zero.
Route for count: Fintype.card of DirichletCharacter at level r is totient r;
each level has at most Q characters. Route for norm: character values are
zero on nonunits and roots of unity on units. -/
def PrimitiveCharacterTask : Prop :=
  (∀ Q : ℕ, (primitiveCharacters Q).card ≤ Q ^ 2) ∧
  (∀ (Q : ℕ) (χ : CharacterIndex Q) (n : ℕ), ‖charValue χ n‖ ≤ 1)

open scoped Classical

/-- §3 rational Fourier expansion, on the group of reduced residue classes.
Suggested proof: coefficient = normalized character transform of the unit
phase; reconstruct by DirichletCharacter.sum_char_inv_mul_char_eq, and use
OAI.LargePrimeGaps.character_transform_bound for the L1 estimate. -/
def RationalFourierTask : Prop :=
  ∀ (r : ℕ) (u : ℤ), 1 ≤ r →
    ∃ c : DirichletCharacter ℂ r → ℂ,
      (∑ ψ, ‖c ψ‖) ≤ Real.sqrt (r.totient : ℝ) ∧
      ∀ n : ℕ, Nat.Coprime n r →
        e ((u : ℝ) * n / r) = ∑ ψ, c ψ * ψ (n : ZMod r)

/-- Every character mod r is represented by its primitive inducing character
in the packet of conductors at most Q, at all integers coprime to r. -/
def PrimitiveInductionTask : Prop :=
  ∀ (Q r : ℕ), 1 ≤ r → r ≤ Q → ∀ ψ : DirichletCharacter ℂ r,
    ∃ χ ∈ primitiveCharacters Q, ∀ n : ℕ, Nat.Coprime n r →
      charValue χ n = ψ (n : ZMod r)

end Erdos821.S34Core

section
open scoped Classical

namespace Erdos821.S34Core

theorem primitiveCharacterTask_proof : PrimitiveCharacterTask :=
  Erdos821.P4Char.PrimitiveCharacterTask_proof

end Erdos821.S34Core

namespace Erdos821.Blueprint.Analytic

theorem cell_kernel_sup_proof : Erdos821.Blueprint.Analytic.cell_kernel_sup_statement := by
  intro G k Q h ξ hξ D X
  have hcount := Erdos821.S34Core.primitiveCharacterTask_proof.1 Q
  have hchar := Erdos821.S34Core.primitiveCharacterTask_proof.2
  unfold cellKernel
  split_ifs with hc
  · have hν := hξ.trans_le hc.2
    have hs : ‖∑ χ ∈ primitiveCharacters Q, star (charValue χ D) * charValue χ X‖ ≤ (Q : ℝ) ^ 2 := by
      calc
        _ ≤ ∑ _ ∈ primitiveCharacters Q, (1 : ℝ) :=
          le_trans (norm_sum_le _ _) <| by
          apply Finset.sum_le_sum
          intro χ _
          rw [norm_mul, norm_star]
          simpa using mul_le_mul (hchar Q χ D) (hchar Q χ X)
            (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
        _ = (primitiveCharacters Q |>.card : ℝ) := by simp
      exact_mod_cast hcount
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hν]
    exact le_trans
      (mul_le_mul_of_nonneg_left hs <| inv_nonneg.mpr hν.le)
      <| le_of_le_of_eq
        (mul_le_mul_of_nonneg_right
        (by simpa using one_div_le_one_div_of_le hξ hc.2) <| sq_nonneg _)
        <| by ring
  · simp only [norm_zero]
    positivity

end Erdos821.Blueprint.Analytic

end

namespace Erdos821.S34Core

theorem rationalFourierTask_proof : RationalFourierTask :=
  Erdos821.P4Rat.RationalFourierTask_proof

theorem primitiveInductionTask_proof : PrimitiveInductionTask :=
  Erdos821.P4Rat.PrimitiveInductionTask_proof

end Erdos821.S34Core
