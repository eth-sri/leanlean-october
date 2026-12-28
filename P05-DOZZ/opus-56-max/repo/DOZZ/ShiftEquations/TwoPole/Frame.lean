module

public import DOZZ.ShiftEquations.PoleSubtracted.CutoffIdentity
public import DOZZ.ShiftEquations.Strip.CoulombBounds
public import DOZZ.ShiftEquations.PoleSubtracted.Masses
public import DOZZ.Statements.Complex.RealUpperTail
import DOZZ.GMC.SharpMoments.WeightedLocalRange
import DOZZ.GMC.SharpMoments.WeightedLocalSufficiency
public import DOZZ.Statements.ShiftEquations.TwoPoleWindow
public import DOZZ.ShiftEquations.PoleSubtracted.MassBounds
public import DOZZ.ShiftEquations.PoleSubtracted.MomentBounds
public import DOZZ.ShiftEquations.Strip.Representative
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.ShiftEquations.Strip.OriginLimit
import DOZZ.GMC.SharpMoments.CutoffConvergence
import DOZZ.Correlations.Symmetry.SymmetricExtended
public import DOZZ.GMC.SharpMoments.SeibergPieces
public import DOZZ.GMC.SharpMoments.SeibergWeight

@[expose] public noncomputable section

section

open MeasureTheory Filter Topology Set Metric

open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω]

theorem cutoffIntegrand_succ_sub (Xc : Ω → ℂ → ℝ → ℝ) (M : Ω → Measure ℂ) (γ η : ℝ)
    (m n : ℕ) (z : ℂ) (ω : Ω) :
    cutoffIntegrand Xc M γ η m (n + 1) z ω - cutoffIntegrand Xc M γ η m n z ω =
      Complex.exp (z *  Xc ω 0 m  - m * z ^ 2 / 2) *
        ( baseMassReal M γ η (n + 1) ω  ^ (1 - z / γ) -
           baseMassReal M γ η n ω  ^ (1 - z / γ)) := by
  unfold cutoffIntegrand
  ring

/-- The increment functional `(T_{0,n+1} - T_{0,n})(T_{0,n+1}^s + T_{0,n}^s)` in real form. -/
def incrementFunctional (γ η s : ℝ) (n : ℕ) (μ : Measure ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (((cutoffTiltedMass γ η 0 (n + 1) μ).toReal -
      (cutoffTiltedMass γ η 0 n μ).toReal) *
    ((cutoffTiltedMass γ η 0 (n + 1) μ).toReal ^ s + (cutoffTiltedMass γ η 0 n μ).toReal ^ s))

end DOZZ.Proofs

end

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {Ω : Type*} {N : ℕ} [MeasurableSpace Ω] {P : Measure Ω} (μ : Measure ℂ) (γ : ℝ)
  {X : Ω → Distr} {φ : ℕ → Ω → ℝ} (hX : IsEquatorGFF P X) {α : Fin N → ℝ} {f : Ω → ℝ} (hγ : 0 < γ)
  {z₀ : ℂ} {e a : ℝ} (hγ2 : γ < 2) (hint : ∀ n, Integrable (φ n) P) {M : Ω → Measure ℂ}
  {z : Fin N → ℂ} (hM : IsGMCOf P X γ M) {η : ℝ}
  (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => φ n ω) atTop (𝓝 (f ω))) (αinf : ℝ) {x : ℝ}
  (hE : Tendsto (fun n => ∫ ω, φ n ω ∂P) atTop (𝓝 e))

include hint hlim hE

/-- If integrable `φ_n` increase a.e. to `f` and `∫ φ_n → e`, then `f` is integrable with
integral `e`. -/
theorem integrable_integral_eq_of_monotone (hmono : ∀ᵐ ω ∂P, Monotone fun n => φ n ω) :
    Integrable f P ∧ ∫ ω, f ω ∂P = e := by
  set ψ : ℕ → Ω → ℝ := fun n ω => φ n ω - φ 0 ω with hψ
  have hψint n : Integrable (ψ n) P := (hint n).sub (hint 0)
  have hglim : ∀ᵐ ω ∂P, Tendsto (fun n => ψ n ω) atTop (𝓝 (f ω - φ 0 ω)) := by
    filter_upwards [hlim] with ω hω
    exact hω.sub_const _
  have hgmeas  :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hψint n).aestronglyMeasurable) hglim
  have hgnn : 0 ≤ᵐ[P] fun ω => f ω - φ 0 ω := by
    filter_upwards [hglim, hmono] with ω hω hm
    exact ge_of_tendsto' hω fun n => sub_nonneg.2 (hm (Nat.zero_le n))
  have hmct : Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal (ψ n ω) ∂P) atTop
      (𝓝 (∫⁻ ω, ENNReal.ofReal (f ω - φ 0 ω) ∂P)) := by
    refine lintegral_tendsto_of_tendsto_of_monotone
      (fun n => ENNReal.measurable_ofReal.comp_aemeasurable (by fun_prop)) ?_ ?_
    · filter_upwards [hmono] with ω hω
      exact fun i j hij => ENNReal.ofReal_le_ofReal (sub_le_sub_right (hω hij) _)
    · filter_upwards [hglim] with ω hω
      exact (ENNReal.continuous_ofReal.tendsto _).comp hω
  have hval : ∀ n, ∫⁻ ω, _ ∂P =
      ENNReal.ofReal (_ - _) := fun n => by
    rw [← ofReal_integral_eq_lintegral_ofReal (hψint n) ((fun n => by
                            filter_upwards [hmono] with ω hω
                            exact sub_nonneg.2 (hω (Nat.zero_le n)) : ∀ n, 0 ≤ᵐ[P] ψ n) n),
      integral_sub (hint n) (hint 0)]
  have heq := tendsto_nhds_unique hmct (by
      simp_rw [hval]
      exact (ENNReal.continuous_ofReal.tendsto _).comp (hE.sub_const _))
  have hgint : Integrable _ P :=
    ⟨hgmeas, (hasFiniteIntegral_iff_ofReal hgnn).2 (by simp_all)⟩
  have hfint : Integrable f P := by
    refine (hgint.add (hint 0)).congr (Eventually.of_forall fun ω => ?_)
    simp
  refine ⟨hfint, ?_⟩
  have hg : ∫ ω, (f ω - φ 0 ω) ∂P = e - ∫ ω, φ 0 ω ∂P := by
    rw [integral_eq_lintegral_of_nonneg_ae hgnn hgmeas, heq, ENNReal.toReal_ofReal (by
        refine sub_nonneg.2 (ge_of_tendsto' hE fun n => ?_)
        exact integral_mono_ae (hint 0) (hint n) (by
          filter_upwards [hmono] with ω hω
          exact hω (Nat.zero_le n)))]
  grind [integral_sub]

/-- The antitone version. -/
theorem integrable_integral_eq_of_antitone (hanti : ∀ᵐ ω ∂P, Antitone fun n => φ n ω) :
    Integrable f P ∧ ∫ ω, f ω ∂P = e := by
  have h := integrable_integral_eq_of_monotone (φ := fun n ω => -φ ..) (f := fun ω => -f ω) (e := -e) (fun n => (hint n).neg) (by simp_all) (by grind [integral_neg, hE.neg]) (by filter_upwards [hanti] with ω hω; exact fun i j hij => neg_le_neg (hω hij))
  refine ⟨by simpa using h.1.neg, ?_⟩
  grind [integral_neg]

omit hint hlim hE

include hX hγ hγ2 hM in
/-- The total mass at a charge `a < Q` is almost surely finite. -/
theorem ae_totalMass_lt_top_of_lt {δ : ℝ} (hW : TwoPoleWindow γ η δ) (ha : a < Q γ) :
    ∀ᵐ ω ∂P, poleTotalMass γ a (2 / γ + η) (2 / γ - η) (M ω) < ⊤ := by
  have hη := (window_eta_pos hW).le
  set p : ℝ := min (4 / γ ^ 2) (2 / γ * (Q γ - a)) / 2 with hp
  have hp0 : 0 < p := by
    positivity
  have hplt : p < min (4 / γ ^ 2) (2 / γ * (Q γ - a)) := by
    linarith
  have hmom := (equatorGFF_GMC_weighted_local_moment_range hX hγ hγ2 hM ha hp0 0 1 one_pos).2 hplt
  have hmeas : AEMeasurable (fun ω => _ ^ p) P :=
    (gmc_weighted_mass_aemeasurable hX hγ hγ2 hM a 0 1).pow_const _
  have hwfin : ∀ᵐ ω ∂P, weightedGmcBallMass γ (M ω) a 0 1 < ⊤ := by
    have hint  := hmom.ne
    filter_upwards [ae_lt_top' hmeas hint] with ω hω
    rw [lt_top_iff_ne_top]
    intro htop
    simp_all
  filter_upwards [hwfin, ae_totalMass_lt_top hX hγ hγ2 hM hη (by linarith [window_eta_lt_quarter hW])] with ω h1 h2
  exact (show poleTotalMass .. ≤ weightedGmcBallMass .. + poleTotalMass .. by
      rw [poleTotalMass_eq, poleTotalMass_eq,
        ← lintegral_add_compl _ (Metric.isOpen_ball  ).measurableSet]
      refine add_le_add ?_ ?_
      · refine setLIntegral_mono' Metric.isOpen_ball.measurableSet fun y hy => ?_
        have hy1 : ‖y‖ < 1 := by simpa using hy
        rw [show zeroTilt .. = ENNReal.rpow (ENNReal.ofReal ‖y‖) (-γ * a) by
            have h1 : normPlus y = 1 := max_eq_left hy1.le
            unfold zeroTilt
            simp [h1, ENNReal.rpow_neg, ENNReal.inv_rpow], sub_zero]
        grind [mul_le_of_le_one_right, zero_le, poleWeight_le_one_of_norm_le_one, window_eta_le_two_div]
      · refine (setLIntegral_mono' Metric.isOpen_ball.measurableSet.compl fun y hy => ?_).trans
          (setLIntegral_le_lintegral ..)
        · rw [zeroTilt_of_one_le_norm γ a (by simpa using hy), zeroTilt_zero]).trans_lt (ENNReal.add_lt_top.2 ⟨h1, h2⟩)

/-- A root of zero charge does not change the Coulomb weight. -/
theorem coulombWeight_cons_zero (x : ℂ) :
    coulombWeight γ (Fin.cons 0 α) (Fin.cons z₀ z) αinf x =
      coulombWeight γ α z αinf x := by
  simp [coulombWeight, Fin.prod_univ_succ]

theorem coulombMass_cons_zero :
    coulombMass γ μ (Fin.cons 0 α) (Fin.cons z₀ z) αinf =
      coulombMass γ μ α z αinf := by
  simp [coulombMass_eq_lintegral_coulombWeight, coulombWeight_cons_zero]

/-- The two roots of a two-root Coulomb mass may be listed in either order. -/
theorem coulombMass_swap (a₁ a₂ : ℝ) (z₁ z₂ : ℂ) :
    coulombMass γ μ ![a₁, a₂] ![z₁, z₂] αinf = coulombMass γ μ ![a₂, a₁] ![z₂, z₁] αinf := by
  rw [coulombMass_eq_lintegral_coulombWeight, coulombMass_eq_lintegral_coulombWeight]
  refine lintegral_congr fun x => ?_
  unfold coulombWeight
  rw [Fin.prod_univ_two, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- The translated roots. -/
theorem frame_translate_roots :
    (fun k => 1 * (![1 / 2, -1 / 2] : Fin 2 → ℂ) k + 1 / 2) = ![1, 0] := by
  funext k
  fin_cases k <;> norm_num

theorem frame_inverse_roots :
    (fun k => ((![2, -2] : Fin 2 → ℂ) k)⁻¹) = ![1 / 2, -1 / 2] := by
  funext k
  fin_cases k <;> norm_num

include hX hγ hγ2 hM

/-- **The frame identity** `E[Z_ℂ(x)^w] = 2^{-4w} E[ρ(x, α₂, α₃)^w]`, `w = 1 - x/γ`. -/
theorem lintegral_totalMass_rpow_eq_rho :
    ∫⁻ ω, poleTotalMass γ x (2 / γ + η) (2 / γ - η) (M ω) ^ (1 - x / γ) ∂P =
      ENNReal.ofReal (2 ^ (-(4 * (1 - x / γ)))) *
        ∫⁻ ω, rho γ (M ω) x (2 / γ + η) (2 / γ - η) ^ (1 - x / γ) ∂P := by
  have h0 : ∫⁻ ω, poleTotalMass γ x (2 / γ + η) (2 / γ - η) (M ω) ^ (1 - x / γ) ∂P =
      ∫⁻ ω, ENNReal.rpow (coulombMass γ (M ω)
        (Fin.cons x ![2 / γ + η, 2 / γ - η])
        (Fin.cons 0 ![2, -2]) 0) (1 - x / γ) ∂P := by
    refine lintegral_congr_ae ?_
    filter_upwards [gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM 0,
      gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM 2,
      gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM (-2)] with ω e0 e2 e2'
    rw [show poleTotalMass γ x _ _ _ = coulombMass γ _ (Fin.cons x ![2 / γ + η, 2 / γ - η] : Fin 3 → ℝ) (Fin.cons 0 ![2, -2] : Fin 3 → ℂ) 0 by
        rw [poleTotalMass_eq, coulombMass_eq_lintegral_coulombWeight]
        have e0 : ∀ᵐ y ∂( M ω  : Measure ℂ), y ≠ 0 := by
          rw [ae_iff]
          simpa using e0
        have e1 : ∀ᵐ y ∂( M ω  : Measure ℂ), y ≠ 2 := by
          rw [ae_iff]
          simpa using e2
        have e2 : ∀ᵐ y ∂( M ω  : Measure ℂ), y ≠ -2 := by
          rw [ae_iff]
          simpa using e2'
        refine lintegral_congr_ae ?_
        filter_upwards [e0, e1, e2] with y hy0 hy1 hy2
        have hw := poleWeight_eq_coulombWeight (γ := γ) (η := η) hy1 hy2
        unfold coulombWeight at hw ⊢
        rw [Fin.prod_univ_succ, hw]
        simp [zeroTilt, ENNReal.ofReal_div_of_pos (norm_pos_iff.mpr hy0)], ENNReal.rpow_eq_pow]
  -- step 1: inversion sends `x` to infinity; the zero-charge root drops
  have h1 := coulombMass_inv_moment_cons γ hγ ![2 / γ + η, 2 / γ - η] hX hγ2 hM x 0 ![2, -2] (by simp) (1 - x / γ)
  rw [show ENNReal.rpow .. = ENNReal.ofReal (2 ^ (-(4 * ( 1 - x / γ  : ℝ)))) by
      rw [Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, norm_neg]
      rw [show ‖(2 : ℂ)‖ = 2 by simp, ENNReal.rpow_eq_pow, ENNReal.rpow_eq_pow, ENNReal.rpow_eq_pow,
        ← ENNReal.rpow_add _ _ (by simp) ENNReal.ofReal_ne_top, ← ENNReal.rpow_mul,
        ENNReal.ofReal_rpow_of_pos (by norm_num)]
      grind, frame_inverse_roots] at h1
  simp_rw [coulombMass_cons_zero] at h1
  -- step 2: translation by `1/2`
  have h2 := coulombMass_affine_moment_inf hγ ![2 / γ + η, 2 / γ - η] hX hγ2 hM x ![1 / 2, -1 / 2] 1 (1 / 2) one_ne_zero
  rw [show -infSExp .. = 1 - x / γ by
      unfold infSExp
      grind [Q, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one], frame_translate_roots, norm_one, Real.one_rpow, ENNReal.ofReal_one,
    one_mul] at h2
  -- step 3: the root `0` first, then inversion sends `α₃` to infinity
  have h3 := coulombMass_inv_moment_cons γ hγ ![2 / γ + η] hX hγ2 hM (2 / γ - η) x ![1] (by simp) (1 - x / γ)
  rw [show ENNReal.rpow .. = 1 by simp, one_mul, show (fun k => ((![1] : Fin 1 → ℂ) k)⁻¹) = ![1] by
      funext k
      simp] at h3
  have hswap : ∀ ω, coulombMass .. =
      coulombMass γ _ (Fin.cons (2 / γ - η) ![2 / γ + η])
        (Fin.cons 0 ![1]) x :=
    fun ω => coulombMass_swap (M ω) γ x _ ..
  simp_rw [hswap] at h2
  -- step 4: the structure-constant mass
  have h4 : ∫⁻ ω, rho γ (M ω) x (2 / γ + η) (2 / γ - η) ^ (1 - x / γ) ∂P =
      ∫⁻ ω, ENNReal.rpow (coulombMass γ (M ω) (Fin.cons x ![2 / γ + η])
        (Fin.cons 0 ![1]) (2 / γ - η)) (1 - x / γ) ∂P := by
    refine lintegral_congr_ae ?_
    filter_upwards [gmc_rho_eq_coulombMass_ae γ hX hγ hγ2 hM x (2 / γ + η) (2 / γ - η)] with ω hω
    simp_all
  grind

/-- **The structure constant in the pole frame**:
`C̄(x, α₂, α₃) = (2/γ) (2^{4(1-x/γ)} E[Z_ℂ(x)^{1-x/γ}])`. -/
theorem unitVolumeStructureConstant_eq_frame :
    unitVolumeStructureConstant P M γ x (2 / γ + η) (2 / γ - η) =
      2 / γ * (ENNReal.ofReal (2 ^ (4 * (1 - x / γ))) *
        ∫⁻ ω, poleTotalMass γ x (2 / γ + η) (2 / γ - η) (M ω) ^ (1 - x / γ) ∂P).toReal := by
  unfold unitVolumeStructureConstant
  rw [show -sExp γ x _ _ = 1 - x / γ by
      unfold sExp Q
      grind, lintegral_totalMass_rpow_eq_rho   γ hX hγ hγ2 hM, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add two_pos, add_neg_cancel,
    Real.rpow_zero, ENNReal.ofReal_one, one_mul]

omit hX hγ hγ2 hM in
theorem extendedSeiberg3_swap23 {b c : ℝ} (h : ExtendedSeiberg3 γ a b c) :
    ExtendedSeiberg3 γ a c b := by
  obtain ⟨ha, hb, hc, hs⟩ := h
  refine ⟨ha, hc, hb, ?_⟩
  grind [sExp]

/-- The structure constant of the two-pole expansion in the order of the pole frame. -/
theorem unitVolumeStructureConstant_pole_order (hα : ExtendedSeiberg3 γ x (2 / γ + η) (2 / γ - η)) :
    unitVolumeStructureConstant P M γ (Q γ - η - γ / 2) x (2 / γ + η) =
      unitVolumeStructureConstant P M γ x (2 / γ + η) (2 / γ - η) := by
  grind [Q, extendedSeiberg3_swap23, unitVolumeStructureConstant_symmetric_extended]

end DOZZ.Proofs
