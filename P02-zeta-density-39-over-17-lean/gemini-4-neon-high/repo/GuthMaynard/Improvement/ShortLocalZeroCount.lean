module
public import MathCollab.Density.LocalZeroCount

@[expose] public section
open Complex Filter Set MeasureTheory MathCollab.Density
open scoped Topology BigOperators
open MathCollab.Density.ZetaGrowth
set_option autoImplicit false
noncomputable section
namespace GuthMaynard.Improvement

theorem short_zeta_unit_bin_sum_le_jensen (σ T : ℝ) (z : ℤ)
    (hσLower : 1 / 2 ≤ σ) (hT : 8 ≤ T) :
    ((∑ ρ ∈ (zetaZeroFinset σ T (2*T)).filter
        (fun ρ => (z : ℝ) ≤ ρ.im ∧ ρ.im < (z : ℝ) + 1),
        zetaMultiplicity ρ : ℕ) : ℝ) ≤
      Real.log ((100 * T ^ (3 : ℝ)) / (0.6 : ℝ)) /
        Real.log ((7/4 : ℝ) / (13/8 : ℝ)) :=
  zeta_unit_bin_sum_le_jensen_of (by norm_num) (by norm_num) (by norm_num) σ T z hσLower hT

theorem half_zeta_local_multiplicity_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ σ T : ℝ, 1/2 ≤ σ → 2 ≤ T → ∀ k : ℤ,
      (∑ ρ ∈ (zetaZeroFinset σ T (2*T)).filter (fun ρ => ordinateBin ρ = k),
        (zetaMultiplicity ρ : ℝ)) ≤ C*Real.log (2*T) :=
  zeta_local_multiplicity_bound_of (r := 13/8) (by norm_num) (by norm_num) (by norm_num)

theorem short_zeta_local_multiplicity_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ σ T : ℝ, 9/13 ≤ σ → 2 ≤ T → ∀ k : ℤ,
      (∑ ρ ∈ (zetaZeroFinset σ T (2*T)).filter (fun ρ => ordinateBin ρ = k),
        (zetaMultiplicity ρ : ℝ)) ≤ C*Real.log (2*T) := by
  obtain ⟨C, hC, h⟩ := half_zeta_local_multiplicity_bound
  exact ⟨C, hC, fun σ T hσ hT k => h σ T (by linarith) hT k⟩

theorem short_zeta_separated_representatives :
    ∃ C : ℝ, 0 < C ∧ ∀ σ T : ℝ, 9/13 ≤ σ → 2 ≤ T →
      ∃ R : Finset ℂ, R ⊆ zetaZeroFinset σ T (2*T) ∧
        (R.image Complex.im).card = R.card ∧ oneSeparated (R.image Complex.im) ∧
        (zetaSlabCount σ T (2*T) : ℝ) ≤ C*Real.log (2*T)*(R.card : ℝ) := by
  obtain ⟨C, hC, hlocal⟩ := short_zeta_local_multiplicity_bound
  refine ⟨2*C, by positivity, fun σ T hσ hT => ?_⟩
  have hB : 0 ≤ C*Real.log (2*T) := mul_nonneg hC.le (Real.log_nonneg (by linarith))
  obtain ⟨R, hR, hcard, hsep, hcount⟩ :=
    zetaSlab_separated_representatives σ T (2*T) hB (hlocal σ T hσ hT)
  exact ⟨R, hR, hcard, hsep, hcount.trans_eq (by ring)⟩

end GuthMaynard.Improvement
