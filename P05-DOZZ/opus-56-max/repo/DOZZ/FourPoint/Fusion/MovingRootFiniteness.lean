module

public import DOZZ.FourPoint.Reflected.InverseIncrementIntegrable
import DOZZ.GMC.SharpMoments.SeibergMoment
import DOZZ.GMC.Construction.RootedMeasureKernel
import DOZZ.FourPoint.TaylorKernelMass
public import DOZZ.GMC.SharpMoments.SeibergPieces
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Statements.FourPoint.GammaHalfMoment
public import DOZZ.Statements.FourPoint.DualCrossingL
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.Statements.GMC.GmcRootedMeasure

public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} (hX : IsEquatorGFF P X)
  {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) {M : Ω → Measure ℂ} (hM : IsGMCOf P X γ M)

include hX hγ hγ2 hM

/-- Subcritical Coulomb insertions have almost surely finite mass. -/
theorem fusion_coulombMass_finite_ae {N : ℕ} (α : Fin N → ℝ) (z : Fin N → ℂ) (hz : Function.Injective z) {αinf : ℝ} (hα : ∀ j, α j < Q γ) (hαinf : αinf < Q γ) :
    ∀ᵐ ω ∂P, coulombMass γ (M ω) α z αinf < ⊤ := by
  have hj j : 0 < 2 / γ * (_ - _) := mul_pos (by positivity) (sub_pos.mpr (hα j))
  have e1 : ∀ᶠ t in nhdsWithin _ (Set.Ioi 0), t ∈ Set.Ioo 0 (4 / γ ^ 2) :=
    Ioo_mem_nhdsGT (by positivity)
  have e2 : ∀ᶠ t in nhdsWithin _ (Set.Ioi 0), t ∈ Set.Ioo 0 (2 / γ * (_ - αinf)) :=
    Ioo_mem_nhdsGT (mul_pos (by positivity) (sub_pos.mpr hαinf))
  obtain ⟨t, ht⟩ := (e1.and (e2.and (eventually_all.mpr fun j => Ioo_mem_nhdsGT (hj j)))).exists
  filter_upwards [ae_lt_top' ((gmc_coulombMass_aemeasurable hX hγ hγ2 hM z α αinf).pow_const t) (coulombMass_moment_lt_top_of_pos hX hγ hγ2 hM z hz α αinf ht.1.1 ht.1.2 (fun j => (ht.2.2 j).2) ht.2.1.2).ne] with ω hω
  by_contra h
  simp_all

/-- The real limiting rooted kernel is integrable almost surely, as required by exterior DCT. -/
theorem fusion_limitingRootedKernel_finite_ae {α₁ α₂ α₃ : ℝ} (hα₁ : α₁ < 2 / γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) :
    ∀ᵐ ω ∂P, (∫⁻ x, ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ 0 x *
      Real.exp (γ ^ 2 * gffKernel 0 x)) ∂M ω) < ⊤ := by
  have hd : Measurable  fun x : ℂ => ENNReal.ofReal (Real.exp (γ ^ 2 * gffKernel 0 x))  :=
    ENNReal.measurable_ofReal.comp
       (measurable_const.mul (measurable_pointRootPotential.comp
        (measurable_const.prodMk measurable_id))).exp 
  have hk : Measurable  fun x : ℂ => ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ 0 x)  :=
    ENNReal.measurable_ofReal.comp ((fusion_measurable_gammaHalfKernel γ α₁ α₂ α₃).comp
      (f := fun x : ℂ => ((0 : ℂ), x)) (measurable_const.prodMk measurable_id))
  filter_upwards [(show ∀ᵐ ω ∂P, gammaHalfRootedMass γ α₁ α₂ α₃ M ω < ⊤ by
      filter_upwards [fusion_gammaHalfRootedMass_eq_ae γ hγ hX hγ2 hM α₁ α₂ α₃,
        fusion_coulombMass_finite_ae hX hγ hγ2 hM ![α₁ + γ / 2, α₂] ![0, 1] (by simp) (by
          intro j
          fin_cases j
          · change α₁ + _ < _
            unfold Q
            linarith
          assumption) hα₃] with ω he hf
      grind),
    gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM 0,
    gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM 1] with ω hf h0 h1
  have hr0 : gmcRootedMeasure γ 0 _ _ = 0 := withDensity_absolutelyContinuous _ _ h0
  rw [gammaHalfRootedMass,
    Eq.symm (DOZZ.Proofs.gammaHalfMass_eq_coulombMass γ α₁ α₂ α₃ 0 hr0 hr0 (withDensity_absolutelyContinuous _ _ h1)),
    gmcRootedMeasure, lintegral_withDensity_eq_lintegral_mul _ hd hk] at hf
  rw [show  ∫⁻ x, ENNReal.ofReal _ ∂M ω  =
      ∫⁻ x,  ENNReal.ofReal (Real.exp (γ ^ 2 * gffKernel 0 x)) *
        ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ 0 x)  ∂M ω by
      apply lintegral_congr
      intro x
      rw [mul_comm, ENNReal.ofReal_mul (Real.exp_nonneg _)]]
  assumption

end DOZZ.Proofs
