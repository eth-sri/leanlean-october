module

public import OAI.NumberTheory.DirichletL.CubicSieve.DualCoefficients

public section

namespace OAI.SevenEighths.CubicSieve

open ActualEisensteinCubic ConcretePrimeRowBridge

open scoped Classical SchwartzMap

noncomputable section

local notation "O" => ActualEisensteinCubic.O

theorem cubic_dual_shell_bound (W) (A) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
        (ε : ℝ) (hε : 0 < ε) (M K N : ℝ) (_hM : 0 < M) (_hK : 0 < K) (_hN : 0 < N)
        (rows : m → O) (cols : n → Ideal O)
        (_hr : Function.Injective rows) (_hc : Function.Injective cols)
        (_hrows : ∀ i, K / 2 ≤ Ideal.absNorm (Ideal.span {rows i}) ∧
          Ideal.absNorm (Ideal.span {rows i}) ≤ K)
        (hcols : ∀ j, Admissible (cols j) ∧ N / 2 ≤ Ideal.absNorm (cols j) ∧
          Ideal.absNorm (cols j) ≤ N) (a : n → ℂ),
        (1 + M * K / N ^ 2) ^ A *
          ∑ i, ‖cubicDualRow cols (fun j => (hcols j).1) a W M (rows i)‖ ≤
          C * (elementSieveNorm K N *
            (IdealCoprimeSieveOperator.supportConstant ε hε * N ^ ε) *
              (2 / N * ∑ j, ‖a j‖ ^ 2)) := by
  obtain ⟨C, hC, hb⟩ := cubic_frequency_shell_bound W A
  refine ⟨C, hC, ?_⟩
  intro m n _ _ _ _ ε hε M K N hM hK hN rows cols hr hc hrows hcols a
  have he := cubicDualCoefficient_energy cols (fun j => (hcols j).1) a N hN
    (fun j => (hcols j).2.1)
  simpa only [cubicDualRow_eq_gram] using hb ε hε M K N hM hK hN rows cols hr hc hrows hcols
        (cubicDualCoefficient cols (fun j => (hcols j).1) a)
        (cubicDualCoefficient cols (fun j => (hcols j).1) a)
        (2 / N * ∑ j, ‖a j‖ ^ 2) (by positivity) he he
