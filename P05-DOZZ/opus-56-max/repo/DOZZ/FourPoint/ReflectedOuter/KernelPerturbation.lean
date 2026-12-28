module

public import DOZZ.FourPoint.Fusion.RootOnlySmallBall
public import DOZZ.FourPoint.Reflected.LateralCutoffCovariance
public import DOZZ.FourPoint.Fusion.RootOnlyMass
public import DOZZ.FourPoint.Fusion.ExteriorExpectation
public import DOZZ.FourPoint.Fusion.RootedCoulombComplex
import DOZZ.FourPoint.TaylorKernelMass
public import DOZZ.FourPoint.Reflected.OuterMassLimit
public import DOZZ.FourPoint.Reflected.InverseIncrementIntegrable
public import DOZZ.GMC.SharpMoments.SeibergPieces
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Statements.FourPoint.GammaHalfMoment
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.FourPoint.Reflected.OuterKernelLimit
import Mathlib.Tactic
public import DOZZ.FourPoint.Reflected.MassFiniteness
public import DOZZ.FourPoint.ReflectedOuter.ZeroMass
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue
public import DOZZ.GMC.SharpMoments.SeibergWeight

@[expose] public noncomputable section

section

open MeasureTheory ProbabilityTheory Filter Topology

open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {γ χ α₁ α₂ α₃ : ℝ}

/-- The base factor restricted to the disk of radius `r` around `z₀`. -/
def bpzNearWeight (γ χ α₁ α₂ α₃ : ℝ) (z₀ : ℂ) (r : ℝ) (x : ℂ) : ℝ :=
  if ‖x - z₀‖ < r then bpzBaseWeight γ χ α₁ α₂ α₃ x else 0

theorem measurable_bpzNearWeight (z₀ : ℂ) (r : ℝ) :
    Measurable (bpzNearWeight γ χ α₁ α₂ α₃ z₀ r) := Measurable.ite (by measurability) measurable_bpzBaseWeight measurable_const

end DOZZ.Proofs

end

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {Ω : Type*} (γ : ℝ) [MeasurableSpace Ω] (α₁ α₂ : ℝ) {P : Measure Ω} (ξ α₃ : ℝ)
  (hγ : γ ≠ 0) {μ : Measure ℂ} (z : ℂ) (h0 : μ {0} = 0) {x : ℂ} (hx : 0 < ‖x‖) (h1 : μ {1} = 0)

/-- Expectations converge if the integrands are uniformly `L¹`-approximated by integrands whose
expectations converge. -/
theorem bpz_tendsto_integral_of_approx {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℕ → Ω → E} {F₀ : Ω → E} (h : ∀ η , 0 < η → ∃ (G : ℕ → Ω → E) (G₀ : Ω → E),
      Tendsto (fun n => ∫ ω, G n ω ∂P) atTop (𝓝 (∫ ω, G₀ ω ∂P)) ∧
      (∀ᶠ n in atTop, Integrable (F n) P ∧ Integrable (G n) P ∧
        ∫ ω, ‖F n ω - G n ω‖ ∂P ≤ η) ∧
      Integrable F₀ P ∧ Integrable G₀ P ∧ ∫ ω, ‖F₀ ω - G₀ ω‖ ∂P ≤ η) :
    Tendsto (fun n => ∫ ω, F n ω ∂P) atTop (𝓝 (∫ ω, F₀ ω ∂P)) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨G, G₀, hG, hev, hF₀, hG₀, h₀⟩ := h (δ / 4) (by positivity)
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hG) (δ / 4) (by positivity)
  obtain ⟨N₂, hN₂⟩ := hev.exists_forall_of_atTop
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  obtain ⟨hFn, hGn, hn₂⟩ := hN₂ n (le_trans (by simp) hn)
  have h1 := hN₁ n (le_trans (by simp) hn)
  rw [dist_eq_norm] at h1 ⊢
  have e1 : ‖∫ ω, F n ω ∂P - ∫ ω, G n ω ∂P‖ ≤ δ / 4 := by
    rw [← integral_sub hFn hGn]
    exact (norm_integral_le_integral_norm _).trans hn₂
  have e2 : ‖∫ ω, G₀ ω ∂P - ∫ ω, F₀ ω ∂P‖ ≤ δ / 4 := by
    rw [← integral_sub hG₀ hF₀, ← norm_neg, ← integral_neg]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq_of_le ?_ h₀)
    simp
  calc ‖∫ ω, F n ω ∂P - ∫ ω, F₀ ω ∂P‖ ≤ ‖∫ ω, F n ω ∂P - ∫ ω, G n ω ∂P‖ + ‖∫ ω, G n ω ∂P - ∫ ω, G₀ ω ∂P‖ +
          ‖∫ ω, G₀ ω ∂P - ∫ ω, F₀ ω ∂P‖ := Eq.trans_le (by simp) norm_add₃_le
    _ < δ / 4 + δ / 4 + δ / 4 + δ / 4 := by linarith
    _ = δ := by ring

/-- The full pure spatial expectation is the sum of its local and exterior expectations.
The integrability needed for this signed split follows from rooting and the mass bound. -/
theorem fusion_pureSpatial_expectation_split {X : Ω → Distr} (hX : IsEquatorGFF P X) (hγ : 0 < γ) (hγ2 : γ < 2) {M : Ω → Measure ℂ} (hM : IsGMCOf P X γ M) (hβ : γ ^ 2 / 2 < γ * α₁) (hα₁ : α₁ < 2 / γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) {p : ℝ} (hp : 0 ≤ p) (hz : z ≠ 0) (hz4 : ‖z‖ ≤ 1 / 4) :
    let I := fun ω => ((coulombMass γ (M ω) ![-γ / 2, α₁, α₂] ![z, 0, 1] α₃ ^ (-p - 1)).toReal : ℂ)
    let f := fun x : ℂ => (gammaHalfKernel γ α₁ α₂ α₃ z x : ℂ) / (x - z) ^ 2
    (∫ ω, I ω * (∫ x, f x ∂M ω) ∂P) =
      (∫ ω, I ω * (∫ x in Metric.ball (0 : ℂ) (1 / 2), f x ∂M ω) ∂P) +
      (∫ ω, I ω * (∫ x in (Metric.ball (0 : ℂ) (1 / 2))ᶜ, f x ∂M ω) ∂P) := by
  intro I f
  let B := Metric.ball (0 : ℂ) (1 / 2)
  have hm := fusion_gammaHalfMass_pos_finite_ae γ hX α₁ hγ α₂ hγ2 α₃ hM hα₁ hα₂ hα₃ hz hz4
  obtain ⟨hfLocal, hiLocal, _, _⟩ := fusion_rooted_coulomb_complex_integral (f := B.indicator f) hX hγ hγ2 hM (by
      intro j
      fin_cases j
      · change ‖z‖ ≤ 1; linarith
      · simp
      · simp) (-p - 1) (by linarith) (hm.mono fun _ h => h.2.lt_top) (((Complex.measurable_ofReal.comp
                              ((fusion_measurable_gammaHalfKernel γ α₁ α₂ α₃).comp
                                (measurable_const.prodMk measurable_id))).div ((measurable_id.sub_const z).pow_const 2)).indicator Metric.isOpen_ball.measurableSet) (fusion_localSecondKernel_integrable α₁ α₂ α₃ z (by positivity) hβ (by
                                                                                                                                                              have h := (lt_div_iff₀ hγ).mp hα₁
                                                                                                                                                              nlinarith) hz)
  obtain ⟨C, _, hb⟩ := fusion_exteriorR1_expectation_bound hX hγ hγ2 hM hα₁ hα₂ hα₃ hp
  exact (integral_congr_ae (by
      filter_upwards [hfLocal, hm,
        gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM z,
        gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM 0,
        gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM 1] with ω hωL hω hωz hω0 hω1
      rw [← integral_add_compl  Metric.isOpen_ball.measurableSet  (by
          simpa using  ((integrable_indicator_iff Metric.isOpen_ball.measurableSet).mp hωL).union (fusion_exteriorSecondKernel_integrable (μ := M ω) γ α₁ α₂ α₃ hz4 (by
                         rw [← Eq.symm (DOZZ.Proofs.gammaHalfMass_eq_coulombMass γ α₁ α₂ α₃ z hωz hω0 hω1)]
                         exact hω.2.lt_top)) ), mul_add])).trans (integral_add (by simpa only [integral_indicator (show MeasurableSet B from Metric.isOpen_ball.measurableSet)] using hiLocal) (hb z hz hz4).1)

/-- The source dual kernel, including its prescribed totalized root values. -/
def dualFusionKernel (γ α₁ α₂ α₃ : ℝ) (z x : ℂ) : ℝ :=
  ‖x - z‖ ^ (2 : ℝ) * normPlus x ^ (γ * (α₁ + α₂ + α₃ - 2 / γ)) /
    (‖x‖ ^ (γ * α₁) * ‖x - 1‖ ^ (γ * α₂))

include hγ

/-- Scaling the charges identifies the dual kernel with the deterministic parameter-2 kernel. -/
theorem dual_kernel_eq_scaled_half :
    dualFusionKernel γ α₁ α₂ α₃ z x =
      gammaHalfKernel 2 (γ * α₁ / 2) (γ * α₂ / 2) (γ * α₃ / 2) z x := by
  unfold dualFusionKernel gammaHalfKernel
  field_simp

/-- The dual kernel is the literal unsoftened BPZ density including its prescribed root values. -/
theorem dual_kernel_eq_bpzWeight :
    dualFusionKernel γ α₁ α₂ α₃ z x = bpzSoftWeight γ (2 / γ) α₁ α₂ α₃ 0 z x := by
  unfold dualFusionKernel bpzSoftWeight bpzBaseWeight
  grind [Real.rpow_one, Real.rpow_two, Real.rpow_neg, Complex.normSq_eq_norm_sq]

include h0 h1 in
/-- The actual dual kernel mass is the supplied Coulomb mass, with root values removed by atomlessness. -/
theorem dual_kernel_integral_eq_coulombMass (hz : μ {z} = 0) :
     ∫⁻ x, ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x) ∂μ  =
      coulombMass γ μ ![-2 / γ, α₁, α₂] ![z, 0, 1] α₃ := by
  simp only [dual_kernel_eq_bpzWeight γ α₁ α₂ α₃ hγ]
  simpa only [neg_div] using (coulombMass_eq_lintegral_bpzSoftWeight  
       μ z hz h0 h1).symm

omit hγ

/-- Measurability of the literal dual density, including its root values. -/
theorem dual_kernel_measurable :
    Measurable  fun x => dualFusionKernel γ α₁ α₂ α₃ z x  := by
  unfold dualFusionKernel normPlus
  fun_prop

include hγ h0 in
/-- Dominated removal of the retained cutoff for the actual dual kernel. -/
theorem dual_outer_kernel_integral_tendsto (hξ : 0 < ξ) (hξ₁ : ξ < 1) (hfin :  ∫⁻ x, ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ 0 x) ∂μ  ≠ ⊤) :
    Tendsto (fun z  => ∫⁻ x in {x  | ‖z‖ ^ (1 - ξ) ≤ ‖x‖},
      ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x) ∂μ)
      (nhdsWithin 0 {z  | z ≠ 0})
      (nhds (∫⁻ x, ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ 0 x) ∂μ)) := by
  simp only [dual_kernel_eq_scaled_half γ α₁ α₂ α₃ hγ] at hfin ⊢
  apply reflected_outer_kernel_integral_tendsto <;> assumption

/-- The actual dual Coulomb mass restricted outside the moving fusion disk. -/
def dualOuterMass (γ α₁ α₂ α₃ : ℝ) (μ : Measure ℂ) (z : ℂ) (ξ : ℝ) : ℝ≥0∞ :=
  coulombMass γ (μ.restrict {x : ℂ | ‖z‖ ^ (1 - ξ) ≤ ‖x‖})
    ![-2 / γ, α₁, α₂] ![z, 0, 1] α₃

include hγ h0 h1

/-- The zero-kernel integral is the literal rho with effective charge `α₁-γ/2`. -/
theorem dual_zero_kernel_integral_eq_rho :
     ∫⁻ x, ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ 0 x) ∂μ  =
      rho γ μ (α₁ - 2 / γ) α₂ α₃ := by
  have ha0 : ∀ᵐ x ∂μ, x ≠ 0 := by
    rw [ae_iff]; simp_all
  have ha1 : ∀ᵐ x ∂μ, x ≠ 1 := by
    rw [ae_iff]; simp_all
  apply lintegral_congr_ae
  filter_upwards [ha0, ha1] with x hx0 hx1
  exact congrArg ENNReal.ofReal (by
      have hprod := Real.rpow_add (norm_pos_iff.mpr hx0) 2 (γ * (α₁ - 2 / γ))
      rw [show 2 + γ * (α₁ - 2 / γ) = γ * α₁ by grind] at hprod
      unfold dualFusionKernel
      rw [sub_zero, hprod,
        show α₁ + α₂ + α₃ - 2 / γ =  α₁ - 2 / γ  + α₂ + α₃ by ring]
      field_simp)

/-- The moving root is absent from the retained region, so no atom assumption at `z` is needed. -/
theorem dual_outerMass_eq_kernel_integral (hz : ‖z‖ < ‖z‖ ^ (1 - ξ)) :
    dualOuterMass γ α₁ α₂ α₃ μ z ξ =
      ∫⁻ x in {x  | ‖z‖ ^ (1 - ξ) ≤ ‖x‖},
        ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x) ∂μ := (dual_kernel_integral_eq_coulombMass γ α₁ α₂ α₃ hγ z (by
                                                             apply le_zero_iff.mp
                                                             rw [Measure.restrict_apply (measurableSet_singleton 0)]
                                                             exact (measure_mono inter_subset_left).trans_eq h0) (by
                                                             apply le_zero_iff.mp
                                                             rw [Measure.restrict_apply (measurableSet_singleton 1)]
                                                             exact (measure_mono inter_subset_left).trans_eq h1) (by simp_all)).symm

omit hγ h0 h1

/-- Powers between zero and two are uniformly Lipschitz on the interval `[1/2,2]`. -/
theorem reflected_rpow_near_one (b t : ℝ) (hb : 0 ≤ b) (hb₂ : b ≤ 2)
    (ht : 1 / 2 ≤ t) (ht₂ : t ≤ 2) : |t ^ b - 1| ≤ 4 * |t - 1| := by
  have hd : ∀ s ∈ Icc (1 / 2) 2,
      HasDerivAt (fun y  => y ^ b) (b * s ^ (b - 1)) s := by
    grind [Real.hasDerivAt_rpow_const]
  have hh : ∀ s ∈ Icc (1 / 2 : ℝ) 2, ‖deriv (fun y : ℝ => y ^ b) s‖ ≤ 4 := by
    intro s hs
    have hsp : 0 < s := by grind
    have he : |b - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hpow : s ^ (b - 1) ≤ 2 := by
      have hbound := coulombWeight_rpow_le (L := 2) (by norm_num)
        (by grind) hs.2 (b - 1)
      exact hbound.trans (by simpa using Real.rpow_le_rpow_of_exponent_le (by linarith) he)
    rw [(hd s hs).deriv, Real.norm_eq_abs, abs_mul, abs_of_nonneg hb,
      abs_of_pos (by positivity)]
    nlinarith only [hb, hb₂, hpow]
  have hm := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun s hs => (hd s hs).differentiableAt) hh (convex_Icc ..)
    (show (1 : ℝ) ∈ Icc _ 2 by norm_num)  ⟨ht, ht₂⟩ 
  simp_all

include hx

/-- The perturbed kernel factors through the ratio of its two distances. -/
theorem reflected_kernel_distance_ratio :
    gammaHalfKernel γ α₁ α₂ α₃ z x =
      (‖x - z‖ / ‖x‖) ^ (γ ^ 2 / 2) * gammaHalfKernel γ α₁ α₂ α₃ 0 x := by
  have hn : ‖x‖ ^ (γ ^ 2 / 2) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
  unfold gammaHalfKernel
  grind [sub_zero, Real.div_rpow]

/-- On a separated retained region, moving the root gives a relative first-order error. -/
theorem reflected_kernel_relative_difference (hγ : 0 < γ) (hγ₂ : γ < 2) (hz : ‖z‖ ≤ ‖x‖ / 2) :
    |gammaHalfKernel γ α₁ α₂ α₃ z x - gammaHalfKernel γ α₁ α₂ α₃ 0 x| ≤
       4 * (‖z‖ / ‖x‖)  * gammaHalfKernel γ α₁ α₂ α₃ 0 x := by
  let b  := γ ^ 2 / 2
  let t  := ‖x - z‖ / ‖x‖
  have hK : 0 ≤ gammaHalfKernel γ α₁ α₂ α₃ 0 x := by unfold gammaHalfKernel normPlus; positivity
  rw [reflected_kernel_distance_ratio γ α₁ α₂ α₃ z hx, show t ^ b * gammaHalfKernel .. - gammaHalfKernel .. =
      (t ^ b - 1) * gammaHalfKernel .. by ring, abs_mul, abs_of_nonneg hK]
  exact mul_le_mul_of_nonneg_right
    ((reflected_rpow_near_one b t (by positivity) (by dsimp only [b]; nlinarith only [hγ, hγ₂]) (by
      apply (le_div_iff₀ hx).mpr
      grind [norm_sub_norm_le]) (by
      apply (div_le_iff₀ hx).mpr
      grind [norm_sub_le])).trans (mul_le_mul_of_nonneg_left (by
      have hn := abs_norm_sub_norm_le (x - z) x
      rw [sub_sub_cancel_left, norm_neg] at hn
      rw [div_sub_one hx.ne', abs_div, abs_of_pos hx]
      gcongr) (by norm_num))) hK

end DOZZ.Proofs
