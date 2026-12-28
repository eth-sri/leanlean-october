module

public import DOZZ.FourPoint.Reflected.InverseIncrementIntegrable
public import DOZZ.GMC.SharpMoments.SeibergPieces
public import DOZZ.GMC.SharpMoments.SeibergWeight
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Statements.FourPoint.GammaHalfMoment
public import DOZZ.Statements.Complex.RealUpperTail

public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace DOZZ.Proofs

/-- The four-factor real Coulomb weight identity on positive bases. -/
theorem four_weight_eq {n a b c e₀ e₁ e₂ e₃ : ℝ} (hn : 0 < n) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (n / a) ^ e₀ * (n / b) ^ e₁ * (n / c) ^ e₂ * n ^ e₃ =
      n ^ (e₀ + e₁ + e₂ + e₃) / (a ^ e₀ * b ^ e₁ * c ^ e₂) := by
  grind [Real.div_rpow, Real.rpow_add]

variable (γ α₁ α₂ α₃ : ℝ) (z : ℂ)

/-- The Coulomb weight is exactly K away from its finite roots, for every charge sign. -/
theorem gammaHalfKernel_coulombWeight {x : ℂ} (hxz : x ≠ z) (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    coulombWeight γ ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃ x =
      ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x) := by
  have hn : 0 < normPlus x := by unfold normPlus; positivity
  have ha  := norm_pos_iff.mpr (sub_ne_zero.mpr hxz)
  have hb : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hc  := norm_pos_iff.mpr (sub_ne_zero.mpr hx1)
  unfold coulombWeight
  simp only [Fin.prod_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Fin.prod_univ_zero, mul_one, sub_zero]
  change   _  ^ (γ * _) *
      ( _  ^ (γ * α₁) *
       _  ^ (γ * α₂))  *
       ENNReal.ofReal _  ^ (γ * α₃) = _
  rw [← mul_assoc, ENNReal.ofReal_rpow_of_pos (div_pos hn ha), ENNReal.ofReal_rpow_of_pos (div_pos hn hb),
    ENNReal.ofReal_rpow_of_pos (div_pos hn hc), ENNReal.ofReal_rpow_of_pos hn,
    ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [four_weight_eq hn ha hb hc, show γ * (-γ / 2) + γ * α₁ + γ * α₂ + γ * α₃ =
      γ * (α₁ + α₂ + α₃ - γ / 2) by ring, show γ * (-γ / 2) = -(γ ^ 2 / 2) by ring, Real.rpow_neg ha.le]
  unfold gammaHalfKernel
  field_simp

/-- The prescribed root values are harmless exactly when the measure has no atom there. -/
theorem gammaHalfMass_eq_coulombMass {μ : Measure ℂ} (hz : μ {z} = 0) (h0 : μ {0} = 0) (h1 : μ {1} = 0) :
     ∫⁻ x, ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x) ∂μ  =
      coulombMass γ μ ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃ := by
  have hnz : ∀ᵐ x ∂μ, x ≠ z := by apply ae_iff.mpr; simpa using hz
  have hn0 : ∀ᵐ x ∂μ, x ≠ 0 := by apply ae_iff.mpr; simpa using h0
  have hn1 : ∀ᵐ x ∂μ, x ≠ 1 := by apply ae_iff.mpr; simpa using h1
  apply lintegral_congr_ae
  filter_upwards [hnz, hn0, hn1] with x hxz hx0 hx1
  exact (gammaHalfKernel_coulombWeight γ α₁ α₂ α₃ z hxz hx0 hx1).symm

/-- The identity holds for every supplied GMC, at every deterministic Taylor parameter. -/
theorem gammaHalfMass_eq_coulombMass_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} (hX : IsEquatorGFF P X) (hγ : 0 < γ) (hγ2 : γ < 2) {M : Ω → Measure ℂ} (hM : IsGMCOf P X γ M) :
    ∀ᵐ ω ∂P,  ∫⁻ x, ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x) ∂M ω  =
      coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃ := by
  filter_upwards [gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM z,
    gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM 0,
    gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM 1] with ω hz h0 h1
  apply gammaHalfMass_eq_coulombMass <;> assumption

end DOZZ.Proofs
