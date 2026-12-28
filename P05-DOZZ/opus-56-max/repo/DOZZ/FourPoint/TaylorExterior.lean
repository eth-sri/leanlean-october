module

public import DOZZ.FourPoint.RetainedAnnuliGeometry
public import DOZZ.FourPoint.Reflected.IndependentRegroup
public import DOZZ.FourPoint.TaylorKernelMass
public import DOZZ.FourPoint.TwoRootedDomination
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.FourPoint.GammaHalfMoment
public import DOZZ.Statements.Complex.RealUpperTail

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace DOZZ.Proofs

/-- Restrict the absolute first-root mass to one spatial region. -/
def gammaHalfRootMajorantOn {Ω : Type*}
    (M : Ω → Measure ℂ) (γ α₁ α₂ α₃ : ℝ) (ω : Ω) (z : ℂ) (B : Set ℂ) : ℝ≥0∞ :=
  ∫⁻ x in B, ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x / ‖x - z‖) ∂M ω

/-- The source `I(B,z)` for an arbitrary Borel region. -/
def gammaHalfTwoRootedMajorantOn {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (M : Ω → Measure ℂ) (γ α₁ α₂ α₃ p : ℝ) (z : ℂ) (B : Set ℂ) : ℝ≥0∞ :=
  ∫⁻ ω, (gammaHalfRootMajorantOn M γ α₁ α₂ α₃ ω z B) ^ 2 *
    (coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃) ^ (-p - 2) ∂P

/-- Source exterior contribution is O(1), with a constant before z and no hidden full-mass
finiteness assumption. Zero and infinite masses are handled by the scalar interpolation lemma. -/
theorem twoRooted_exterior_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} (hX : IsEquatorGFF P X) {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) {M : Ω → Measure ℂ} (hM : IsGMCOf P X γ M) (α₁ α₂ α₃ : ℝ) {p : ℝ} (hp : 0 ≤ p) :
    ∃ C , 0 < C ∧ ∀ z , ‖z‖ ≤ 1 / 4 →
      gammaHalfTwoRootedMajorantOn P M γ α₁ α₂ α₃ p z (Metric.ball 0 (1 / 2))ᶜ ≤
        ENNReal.ofReal C := by
  obtain ⟨Cb, hCb, hbound⟩ := coulomb_inverse_moment_uniform_roots γ α₃ hX hγ hγ2 hM ![-γ / 2, α₁, α₂] hp
  refine ⟨16 * Cb, by positivity, ?_⟩
  intro z hz
  exact ((lintegral_mono_ae (by
 filter_upwards [gammaHalfMass_eq_coulombMass_ae γ α₁ α₂ α₃ z hX hγ hγ2 hM]
   with ω hmass
 have hnum : gammaHalfRootMajorantOn M γ α₁ α₂ α₃ ω z (Metric.ball 0 (1 / 2))ᶜ ≤ ENNReal.ofReal 4 * ∫⁻ x, ENNReal.ofReal (gammaHalfKernel ..) ∂M ω := (LE.le.trans (by
                                                                                                                                                               apply setLIntegral_mono' measurableSet_ball.compl
                                                                                                                                                               intro x hx
                                                                                                                                                               have hxnorm : 1 / 2 ≤ ‖x‖ := by
                                                                                                                                                                 simp_all
                                                                                                                                                               have hdist : 1 / 4 ≤ ‖x - z‖ := by
                                                                                                                                                                 grind [norm_sub_norm_le]
                                                                                                                                                               have hdistpos : 0 < ‖_‖ := lt_of_lt_of_le (by norm_num) hdist
                                                                                                                                                               have hk := gammaHalfKernel_nonneg γ α₁ α₂ α₃ z x
                                                                                                                                                               rw [← ENNReal.ofReal_mul (by positivity)]
                                                                                                                                                               apply ENNReal.ofReal_le_ofReal
                                                                                                                                                               apply (div_le_iff₀ hdistpos).mpr
                                                                                                                                                               nlinarith) (setLIntegral_le_lintegral ..)).trans_eq (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)
 rw [hmass] at hnum
 simpa only [show (4 : ℝ) ^ (2 : ℕ) = 16 by norm_num] using
   square_inverse_mass_bound hp (by norm_num) hnum)).trans ((lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).trans_le (mul_le_mul' le_rfl (hbound _ (by
 intro i
 fin_cases i
 · change ‖z‖ ≤ 1
   linarith
 · norm_num
 norm_num))))).trans_eq (ENNReal.ofReal_mul (by positivity)).symm

end DOZZ.Proofs
