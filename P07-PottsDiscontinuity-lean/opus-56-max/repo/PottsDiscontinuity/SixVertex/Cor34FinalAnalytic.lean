module

public import Mathlib
public import PottsDiscontinuity.BetheAnsatz.Scattering
public import PottsDiscontinuity.SixVertex.Cor34Analytic
public import PottsDiscontinuity.SixVertex.Cor34BetheEigenvalue
public import PottsDiscontinuity.SixVertex.Cor34FinalEquations

/-! # Corollary 3.4: analytic Bethe branches near the endpoint -/

@[expose] public section

open Filter Topology Set

namespace PottsDiscontinuity.SixVertex

private theorem cor34_final_analyticAt_coordinate {n : ℕ}
    {p : ℝ → Fin n → ℝ} {d d₁ : ℝ}
    (hp : AnalyticOnNhd ℝ p (Iio d₁)) (hd : d < d₁) (j : Fin n) :
    AnalyticAt ℝ (fun t => p t j) d := by
  have hev : AnalyticAt ℝ (fun v  => v j) (p d) := by
    convert (ContinuousLinearMap.proj (R := ℝ) j).analyticAt (p d) using 1
    rfl
  exact hev.comp (hp d hd)

theorem cor34_final_analyticAt_ofReal {f : ℝ → ℝ} {d : ℝ}
    (hf : AnalyticAt ℝ f d) : AnalyticAt ℝ (fun t => (f t : ℂ)) d := by
  have hcast  :=
    Complex.ofRealCLM.analyticAt (f d)
  change AnalyticAt ℝ (Complex.ofRealCLM ∘ f) d
  fun_prop

/-- The branch has no zero roots and stays in the principal momentum interval on a slightly
larger interval than the physical range, when the root count is even. -/
theorem cor34_final_even_exists_regular_cutoff {n : ℕ}
    {d₀ d₁ : ℝ} {p : ℝ → Fin n → ℝ}
    (hd₀ : d₀ < d₁) (hpAnalytic : AnalyticOnNhd ℝ p (Iio d₁))
    (hp : ∀ d ≤ d₀, p d ∈ Bethe.S_n n) (hn : Even n) :
    ∃ d₂, d₀ < d₂ ∧ d₂ < d₁ ∧
      ∀ d < d₂, ∀ j, p d j ∈ Ioo (-Real.pi) Real.pi ∧ p d j ≠ 0 := by
  have hp₀  := hp d₀ le_rfl
  have hcoordinate (j : Fin n) :
      ∀ᶠ d in 𝓝 d₀, p d j ∈ Ioo (-Real.pi) Real.pi ∧ p d j ≠ 0 := by
    have hcont  :=
      (continuous_apply j).continuousAt.comp (hpAnalytic d₀ hd₀).continuousAt
    exact (hcont.eventually (isOpen_Ioo.mem_nhds (hp₀.1 j))).and (hcont.eventually_ne ((fun j => cor34_even_S_n_roots_nonzero hp₀ hn j) j))
  have hnear  :=
    Filter.eventually_all.2 hcoordinate
  change {d | ∀ j, p d j ∈ Ioo _ Real.pi ∧ p d j ≠ 0} ∈ 𝓝 d₀ at hnear
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnear
  let d₂ := min ((d₀ + d₁) / 2) (d₀ + δ / 2)
  refine ⟨d₂, by
      grind, by grind, ?_⟩
  intro d hd j
  by_cases hphysical : d ≤ d₀
  · have hS := hp d hphysical
    exact ⟨hS.1 j, cor34_even_S_n_roots_nonzero hS hn j⟩
  exact hball (Metric.mem_ball.mpr (by
      grind [Real.dist_eq])) j

/-- The normalized regular Bethe eigenvalue is analytic wherever all momenta avoid zero and
remain in the principal interval. -/
theorem cor34_final_analyticAt_normalizedRegular {n : ℕ}
    {d d₁ : ℝ} {p : ℝ → Fin n → ℝ}
    (hd₁ : d₁ < -1) (hpAnalytic : AnalyticOnNhd ℝ p (Iio d₁)) (hd : d < d₁)
    (hrange : ∀ j, p d j ∈ Ioo (-Real.pi) Real.pi)
    (hnonzero : ∀ j, p d j ≠ 0) :
    AnalyticAt ℝ (fun t => cor34_normalizedRegularEigenvalue (1 / t) (p t)) d := by
  have hepsR : AnalyticAt ℝ (fun t  => 1 / t) d :=
    analyticAt_const.div analyticAt_id
      (by grind)
  have hhalfR : AnalyticAt ℝ (fun t  => -(1 / t) / 2) d := by
    fun_prop
  have hhalfC  :=
    cor34_final_analyticAt_ofReal hhalfR
  have hcoefR : AnalyticAt ℝ (fun t  => 1 - 1 / t) d :=
    analyticAt_const.sub hepsR
  have hcoefC  :=
    cor34_final_analyticAt_ofReal hcoefR
  have hZ (j : Fin n) :
      AnalyticAt ℝ (fun t  => BetheAnsatz.z (p t j)) d := by
    have hpjC  :=
      cor34_final_analyticAt_ofReal (cor34_final_analyticAt_coordinate hpAnalytic hd j)
    exact analyticAt_cexp.restrictScalars.comp (by
        fun_prop)
  have hden (j : Fin n) :
      AnalyticAt ℝ (fun t  => 1 - BetheAnsatz.z (p t j)) d :=
    by fun_prop
  have hdenne (j : Fin n) : 1 - BetheAnsatz.z (p d j) ≠ 0 := by
    grind [BetheAnsatz.z_ne_one]
  have hL (j : Fin n) :
      AnalyticAt ℝ (fun t  => cor34_normalizedL (1 / t) (p t j)) d := by
    convert (hhalfC.add (hcoefC.mul ((hZ j).div (hden j) (hdenne j)))) using 1
    ext t
    simp [cor34_normalizedL, div_eq_mul_inv]
    ring
  have hM (j : Fin n) :
      AnalyticAt ℝ (fun t  => cor34_normalizedM (1 / t) (p t j)) d := by
    have hcalc := hhalfC.sub (hcoefC.div (hden j) (hdenne j))
    assumption
  convert (Finset.univ.analyticAt_fun_prod fun j _ => hL j).add (Finset.univ.analyticAt_fun_prod fun j _ => hM j) using 1
  rfl

end PottsDiscontinuity.SixVertex
