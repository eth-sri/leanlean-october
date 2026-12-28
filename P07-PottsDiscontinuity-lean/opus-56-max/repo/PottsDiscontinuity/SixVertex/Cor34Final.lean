module

public import Mathlib
public import PottsDiscontinuity.SixVertex.Cor34FinalAnalytic
public import PottsDiscontinuity.SixVertex.Cor34FinalFamily

/-! # Corollary 3.4: identify the Theorem 2.3 family with the Perron root -/

@[expose] public section

open Filter Topology Set
open PottsDiscontinuity.PerronFrobenius

namespace PottsDiscontinuity.SixVertex

private theorem cor34_final_even_extension_eq_source {n : ℕ}
    {d d₁ : ℝ} {p : ℝ → Fin n → ℝ}
    (hd₁ : d₁ < -1) (hd : d < d₁) :
    (((-2 * d : ℝ) ^ n) *
        cor34_normalizedRegularEigenvalue (1 / d) (p d)) =
      BetheAnsatz.eigenvalueRegular (Real.sqrt (2 - 2 * d)) (p d) := by
  have hrecip2 : 2 / (1 / d) = 2 * d := by
    simp
  have hscale := cor34_final_normalizedRegularEigenvalue_scale
     (one_div_neg.mpr (by linarith)) (p d)
  rw [hrecip2] at hscale
  let s : ℂ := (-2 * d : ℝ)
  let q : ℂ := (-(1 / d) / 2 : ℝ)
  have hsq : s * q = 1 := by
    dsimp [s, q]
    exact_mod_cast (by
        grind)
  calc
    _ = s ^ n * cor34_normalizedRegularEigenvalue _ _ := rfl
    _ = s ^ n * (q ^ n *
          BetheAnsatz.eigenvalueRegular (Real.sqrt (2 - 2 * d)) (p d)) := by
      grind
    _ = (s * q) ^ n *
          BetheAnsatz.eigenvalueRegular _ _ := by
      ring
    _ = _ := by simp_all

/-- Even-parity Corollary 3.4 for the analytic Theorem 2.3 family. -/
theorem cor34_final_even_all_parameters {N n r : ℕ}
    {d₀ d₁ : ℝ} {p P : ℝ → Fin n → ℝ}
    (hd₀ : d₀ < -1) (hd₀₁ : d₀ < d₁) (hd₁ : d₁ < -1)
    (hpAnalytic : AnalyticOnNhd ℝ p (Iio d₁))
    (hp : ∀ d ≤ d₀, p d ∈ Bethe.S_n n)
    (hBE : ∀ d ≤ d₀, Bethe.DiscreteBetheEquation d N n (p d))
    (hformula : ∀ d ≤ d₀, p d = P (1 / d))
    (hPanalytic : AnalyticAt ℝ P 0)
    (hP0 : P 0 = Bethe.discreteBaseSolution N n)
    (hNpos : 0 < N) (hbound : 2 * n ≤ N) (hnpos : 0 < n)
    (hn : Even n) (hN : N = 2 * (n + r)) (hr : 0 ≤ r) :
    ∀ d ≤ d₀,
      (pfRoot (transferBlock N (Real.sqrt (2 - 2 * d)) n)) =
        BetheAnsatz.eigenvalueRegular (Real.sqrt (2 - 2 * d)) (p d) := by
  obtain ⟨d₂, hd₀d₂, hd₂d₁, hregular⟩ :=
    cor34_final_even_exists_regular_cutoff hd₀₁ hpAnalytic hp hn
  let G : ℝ → ℂ := fun d => ((-2 * d : ℝ) ^ n) *
    cor34_normalizedRegularEigenvalue (1 / d) (p d)
  let g : ℝ → ℝ := fun d => (G d).re
  let f : ℝ → ℝ := fun d => pfRoot (transferBlock N (Real.sqrt (2 - 2 * d)) n)
  have hinv : Tendsto (fun d  => 1 / d) atBot (𝓝[<] (0 : ℝ)) := by
    grind [tendsto_inv_atBot_nhdsLT_zero]
  obtain ⟨b, hb⟩ := Filter.eventually_atBot.mp (hinv.eventually (cor34_final_even_family_eventually_physical_pfRoot
      hd₀ hp hBE hformula hPanalytic hP0 hNpos hbound hnpos hn hN hr))
  let dTail := min d₀ b
  have hEqV : EqOn f g (Iio dTail) := by
    intro d hd
    have hraw := hb d (le_of_lt (by grind))
    rw [← hformula d (by grind)] at hraw
    have hGsource := cor34_final_even_extension_eq_source
       (p := p) hd₁ (hd.trans (by grind))
    have hrawRe :
        (BetheAnsatz.eigenvalueRegular (Real.sqrt (2 - 2 * d)) (p d)).re = f d := by
      simpa  using congrArg Complex.re hraw
    grind
  intro d hd
  have hd₂'  := hd.trans_lt hd₀d₂
  have hidenD := (cor34_identity_theorem_extension (by
      intro d hd
      exact cor34_analyticAt_pfRoot_transferBlock (by omega)
        (by grind)) (by
      intro d hd
      exact (Complex.reCLM.analyticAt _).comp (((cor34_final_analyticAt_ofReal (by fun_prop)).pow n).mul (by grind [cor34_final_analyticAt_normalizedRegular]))) isPreconnected_Iio isOpen_Iio
      nonempty_Iio (by
      grind) hEqV) hd₂'
  have hGsource := cor34_final_even_extension_eq_source
     (p := p) hd₁ (hd₂'.trans hd₂d₁)
  grind [Real.lt_sqrt, Bethe.ratio_eigenvalueRegular, Complex.ofReal]

end PottsDiscontinuity.SixVertex
