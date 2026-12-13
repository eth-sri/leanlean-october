module

public import OAI.LinearAlgebra.MatrixMultiplication.Arithmetic.Growth
public import OAI.LinearAlgebra.MatrixMultiplication.AuxiliarySeparation.Polynomial.Inequalities
public import OAI.LinearAlgebra.MatrixMultiplication.AuxiliarySeparation.Spectrum.Obstruction

public section

@[expose] section

namespace ComparatorChecks

open scoped BigOperators
universe u
open OAI.MatrixMultiplication AuxiliarySeparation Real

private theorem exactRankExponent_le_nine_quarters : exactRankExponent ≤ (9 : ℝ) / 4 := by
  refine rpow_exponent_le_of_nat_bound (C := 2) fun d hd => ?_
  by_cases hd2 : 2 ≤ d
  · have hx : 0 < (d : ℝ) ^ exactRankExponent := rpow_pos_of_pos (by positivity) _
    have hc : 1 ≤ ⌈(d : ℝ) ^ exactRankExponent⌉₊ := Nat.one_le_ceil_iff.mpr hx
    set k := ⌈(d : ℝ) ^ exactRankExponent⌉₊ - 1
    have hk1 : (d : ℝ) ^ exactRankExponent - 1 ≤ k := by
      rw [Nat.cast_sub hc, Nat.cast_one]; linarith [Nat.le_ceil ((d : ℝ) ^ exactRankExponent)]
    obtain ⟨χ, hχ⟩ := exists_detecting_character hd2 ((Nat.ceil_eq_iff (by omega)).1 rfl).1
    rw [χ.value_matrixMultiplication (by omega)] at hχ
    have hbd : (d : ℝ) ^ (χ.pX + χ.pY + χ.pZ) ≤ (d : ℝ) ^ ((9 : ℝ) / 4) :=
      rpow_le_rpow_of_exponent_le (by exact_mod_cast hd) χ.exponent_sum_le_nine_quarters
    linarith [hχ.trans hbd, one_le_rpow (by exact_mod_cast hd : (1 : ℝ) ≤ d) (by norm_num : (0 : ℝ) ≤ 9 / 4)]
  · obtain rfl : d = 1 := by omega
    norm_num

theorem exact_coefficients (ε : ℝ) (hε : 0 < ε) :
    ∃ n r : ℕ, 2 ≤ n ∧ (r : ℝ) ≤ (n : ℝ) ^ ((9 : ℝ) / 4 + ε) ∧
      ∃ (a : Fin r → (Fin n × Fin n) → ℤ)
        (b : Fin r → (Fin n × Fin n) → ℤ)
        (c : Fin r → (Fin n × Fin n) → ℤ),
        ∀ x y z : Fin n × Fin n,
          (if x.2 = y.1 ∧ y.2 = z.1 ∧ z.2 = x.1 then 1 else 0 : ℤ) =
            ∑ i, a i x * b i y * c i z := by
  obtain ⟨n, r, hn, ⟨a, b, c, h⟩, hr⟩ := exists_rankAtMost_of_exponent_slack hε
  exact ⟨n, r, hn, hr.trans <| rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega))
    (by linarith [exactRankExponent_le_nine_quarters]), a, b, c, fun x y z =>
      congrFun (congrFun (congrFun h x) y) z⟩

theorem epsilon_cost (R : Type u) [Ring R] (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      ∃ P : Arithmetic.MatrixAlgorithm R n n n,
        P.Correct ∧ (P.cost : ℝ) ≤ C * (n : ℝ) ^ ((9 : ℝ) / 4 + ε) :=
  Arithmetic.admissibleExponent_of_int_rank_bounds (by norm_num) (fun _ hδ => by
    obtain ⟨n, r, hn, hr, a, b, c, h⟩ := exact_coefficients _ hδ
    exact ⟨n, r, hn, ⟨a, b, c, by funext x y z; exact h x y z⟩, hr⟩) ε hε

theorem admissible_bddBelow (R : Type u) [Ring R] [Nontrivial R] :
    BddBelow {τ : ℝ | Arithmetic.AdmissibleExponent R τ} :=
  ⟨2, fun _ => Arithmetic.admissibleExponent_two_le⟩

theorem omega_bound (R : Type u) [Ring R] :
    Arithmetic.omega R ≤ (9 : ℝ) / 4 := by
  cases subsingleton_or_nontrivial R
  · have huniv : {τ : ℝ | Arithmetic.AdmissibleExponent R τ} = Set.univ := Set.eq_univ_of_forall fun _ _ _ =>
      ⟨1, zero_lt_one, fun n _ => ⟨⟨1, .step .nil (.constant 0), fun _ _ => 0⟩, fun _ _ => Subsingleton.elim _ _,
        by simpa [Arithmetic.MatrixAlgorithm.cost, Arithmetic.Program.cost, Arithmetic.Gate.cost] using rpow_nonneg (Nat.cast_nonneg n) _⟩⟩
    rw [Arithmetic.omega, huniv, sInf_univ]; norm_num
  · exact csInf_le (admissible_bddBelow R) (epsilon_cost R)

theorem admissible_nonempty (R : Type u) [Ring R] :
    Set.Nonempty {τ : ℝ | Arithmetic.AdmissibleExponent R τ} :=
  ⟨(9 : ℝ) / 4, epsilon_cost R⟩

theorem omega_lower (R : Type u) [Ring R] [Nontrivial R] :
    (2 : ℝ) ≤ Arithmetic.omega R :=
  le_csInf (admissible_nonempty R) fun _ => Arithmetic.admissibleExponent_two_le

end ComparatorChecks
