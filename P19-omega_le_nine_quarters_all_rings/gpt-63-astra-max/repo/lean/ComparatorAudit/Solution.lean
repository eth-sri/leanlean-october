module

public import OAI.LinearAlgebra.MatrixMultiplication.AllRings

public section

/-! Proofs for a separately compiled frozen challenge. Never import Challenge here.
The sixth statement uses literal integer coefficient identities, not project
rank definitions or equality restricted to a finite set of field inputs. -/

namespace ComparatorChecks

universe u
variable (R : Type u) [Ring R]
open OAI.MatrixMultiplication AuxiliarySeparation

alias omega_bound := omega_le_nine_quarters_all_rings
alias epsilon_cost := matrix_multiplication_cost_le_nine_quarters_all_rings

theorem admissible_bddBelow [Nontrivial R] :
    BddBelow {τ : ℝ | Arithmetic.AdmissibleExponent R τ} :=
  ⟨2, fun _ h => Arithmetic.admissibleExponent_two_le h⟩

theorem admissible_nonempty :
    Set.Nonempty {τ : ℝ | Arithmetic.AdmissibleExponent R τ} :=
  ⟨_, admissibleExponent_nine_quarters_all_rings R⟩

theorem omega_lower [Nontrivial R] :
    (2 : ℝ) ≤ Arithmetic.omega R :=
  le_csInf (admissible_nonempty R) fun _ h => Arithmetic.admissibleExponent_two_le h

theorem exact_coefficients (ε : ℝ) (hε : 0 < ε) :
    ∃ n r : ℕ, 2 ≤ n ∧ (r : ℝ) ≤ (n : ℝ) ^ ((9 : ℝ) / 4 + ε) ∧
      ∃ a b c : Fin r → (Fin n × Fin n) → ℤ,
        ∀ x y z : Fin n × Fin n,
          (if x.2 = y.1 ∧ y.2 = z.1 ∧ z.2 = x.1 then 1 else 0 : ℤ) =
            ∑ i, a i x * b i y * c i z := by
  obtain ⟨n, r, hn, hr, h⟩ := block (Integral.exactRankExponent_int_le_nine_quarters.trans_lt
    (lt_add_of_pos_right _ hε))
  exact ⟨n, r, hn, hr.le, h⟩

end ComparatorChecks
