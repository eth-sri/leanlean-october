module

public import OAI.NumberTheory.DirichletL.CubicSieve.DualShell

@[expose] public noncomputable section

namespace OAI.SevenEighths.CubicSieve
open scoped Classical SchwartzMap
open ActualEisensteinCubic EisensteinSchwartzPoisson

@[simp] lemma cubicRow_one (z : Eis) : cubicRow 1 z = 1 := by
  simp only [cubicRow, CubicJacobiGlobal.idealSymbol_one, map_one]

theorem cubicDualRow_zero_bound {n : Type*} [Fintype n] [DecidableEq n]
    (cols : n → EisIdeal) (hc : ∀ j, Admissible <| cols j)
    (hinj : Function.Injective cols) (a : n → ℂ) (W : 𝒮ℂ) (M N : ℝ)
    (hN : 0 < N) (hcols : ∀ j, N/2 ≤ 𝒩 (cols j)) :
    ‖cubicDualRow cols hc a W M 0‖ ≤
      ((2/N) * ∑ j, ‖a j‖^2) * ‖paperRadialFourier W 0‖ := by
  by_cases hu : ∃ j, cols j = 1
  · obtain ⟨j₀, hj₀⟩ := hu
    have ho (j : n) (hj : j ≠ j₀) : cols j ≠ 1 := fun he => hj <| hinj <| he.trans hj₀.symm
    have he : cubicDualRow cols hc a W M 0 =
        (star (cubicDualCoefficient cols hc a j₀) * cubicDualCoefficient cols hc a j₀) *
          paperRadialFourier W 0 := by
      rw [cubicDualRow_eq_gram, Finset.sum_eq_single j₀]
      · rw [Finset.sum_eq_single j₀]
        · simp only [hj₀, cubicRow_one, one_mul, Ideal.span_singleton_zero,
            Ideal.absNorm_bot, Nat.cast_zero, mul_zero, zero_div, ite_eq_left isCoprime_one_left]
        · intro k hk hkj
          rw [cubicRow_zero_of_ne_one _ (hc k) <| ho k hkj]
          simp
        · simp
      · intro j hj hjj
        rw [cubicRow_zero_of_ne_one _ (hc j) <| ho j hjj]
        simp
      · simp
    rw [he, norm_mul, norm_mul, norm_star, ← pow_two]
    apply mul_le_mul_of_nonneg_right _ <| norm_nonneg _
    exact (Finset.single_le_sum (fun j hj => sq_nonneg ‖cubicDualCoefficient cols hc a j‖)
      (Finset.mem_univ j₀)).trans <| cubicDualCoefficient_energy cols hc a N hN hcols
  · rw [cubicDualRow_zero cols hc (fun j hj => hu ⟨j,hj⟩) a W M, norm_zero]
    positivity

end OAI.SevenEighths.CubicSieve
