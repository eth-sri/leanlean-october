module

public import DOZZ.ShiftEquations.PoleSubtracted.MassBounds
public import DOZZ.Statements.Complex.ComplexPolydisc
import DOZZ.GMC.SharpMoments.SeibergMoment
import DOZZ.GMC.SharpMoments.MomentRange
import DOZZ.GMC.SharpMoments.LimitWeightedFatou
import DOZZ.ShiftEquations.Strip.SmallPower
import DOZZ.GMC.Moments.WeightedCutoffSubunit
import DOZZ.GMC.SharpMoments.SeibergWeight
import DOZZ.ShiftEquations.PoleSubtracted.Masses
public import DOZZ.Statements.ShiftEquations.TwoPoleWindow
public import DOZZ.Brownian.ReflectionExponentBounds
public import DOZZ.GMC.SharpMoments.SeibergPieces
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Statements.Complex.RealUpperTail

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} (hX : IsEquatorGFF P X)
  {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) {M : Ω → Measure ℂ} (hM : IsGMCOf P X γ M) {η r : ℝ}
  (hη : 0 ≤ η) {t : ℝ} (hr : 1 < r) (ht : 0 < t)

include hr

/-- Hölder's inequality with conjugate exponents `r` and `r/(r-1)`. -/
theorem lintegral_mul_le_holder {U V : Ω → ℝ≥0∞} (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    ∫⁻ ω, U ω * V ω ∂P ≤
      (∫⁻ ω, U ω ^ r ∂P) ^ (1 / r) * (∫⁻ ω, V ω ^ (r / (r - 1)) ∂P) ^ (1 / (r / (r - 1))) :=
  ENNReal.lintegral_mul_le_Lp_mul_Lq P ((Real.holderConjugate_iff_eq_conjExponent hr).2 rfl)
    hU hV

/-- Finite moments of conjugate orders give a finite mixed moment. -/
theorem lintegral_mul_lt_top_of_holder {U V : Ω → ℝ≥0∞} (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hUr : ∫⁻ ω, U ω ^ r ∂P < ⊤) (hVr : ∫⁻ ω, V ω ^ (r / (r - 1)) ∂P < ⊤) :
    ∫⁻ ω, U ω * V ω ∂P < ⊤ := (lintegral_mul_le_holder hr hU hV).trans_lt (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) hUr.ne) (ENNReal.rpow_lt_top_of_nonneg (by positivity) hVr.ne))

omit hr

/-- For `0 ≤ c < p (1 - 1/κ)` and `1 < κ` there is a Hölder exponent `1 < r < κ` with
`c r/(r-1) < p`. -/
theorem exists_holder_exponent {p c κ : ℝ} (hc : 0 ≤ c) (hκ : 1 < κ)
    (hcp : c < p * (1 - 1 / κ)) : ∃ r , 1 < r ∧ r < κ ∧ c * (r / (r - 1)) < p := by
  have hp : 0 < p := by
    by_contra h
    push Not at h
    have : 0 < 1 - 1 / κ := by
      bound
    nlinarith
  have hpc : 0 < p - c := by
    have : p * (1 - 1 / κ) ≤ p := by
      have : 0 ≤ 1 / κ := by positivity
      nlinarith
    linarith
  set r₀ : ℝ := p / (p - c) with hr₀
  have hr₀1 : 1 ≤ r₀ := by rw [hr₀, le_div_iff₀ hpc]; linarith
  have hr₀κ : r₀ < κ := by
    rw [hr₀, div_lt_iff₀ hpc]
    have : κ * (1 - 1 / κ) = κ - 1 := by field_simp
    nlinarith
  refine ⟨(r₀ + κ) / 2, by linarith, by linarith, ?_⟩
  set r : ℝ := (r₀ + κ) / 2 with hr
  rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
  have hrr₀ : r₀ < r := by linarith
  have : p < r * (p - c) := by
    rw [hr₀, div_lt_iff₀ hpc] at hrr₀
    linarith
  linarith

include hX hγ hγ2 hM ht

/-- The total mass has moments of every positive order below `4/γ²`. -/
theorem lintegral_mass_univ_rpow_lt_top (ht4 : t < 4 / γ ^ 2) :
    ∫⁻ ω, M ω univ ^ t ∂P < ⊤ := by
  have h := coulombMass_moment_lt_top_of_pos hX hγ hγ2 hM ![] (Function.injective_of_subsingleton _) ![] 0 ht ht4 (fun k => k.elim0) (by
      have : 2 / γ * (Q γ - 0) = 4 / γ ^ 2 + 1 := by
        grind [Q]
      linarith)
  simp_rw [show ∀ (μ : Measure ℂ), μ univ = coulombMass γ μ (![] : Fin 0 → ℝ) (![] : Fin 0 → ℂ) 0 by
      intro μ
      rw [coulombMass_eq_lintegral_coulombWeight, ← lintegral_one]
      refine lintegral_congr fun x => ?_
      unfold coulombWeight
      simp]
  assumption

include hη

/-- The total mass at zero charge has moments of every positive order below `1 - 2η/γ`. -/
theorem lintegral_totalMass_rpow_lt_top (htp : t < 1 - 2 * η / γ) :
    ∫⁻ ω, poleTotalMass γ 0 (2 / γ + η) (2 / γ - η) (M ω) ^ t ∂P < ⊤ := by
  have hηγ : 0 ≤ 2 * η / γ := div_nonneg (by linarith) hγ.le
  have h4 : t < 4 / γ ^ 2 := by
    have : 1 < 4 / γ ^ 2 := by
      rw [lt_div_iff₀ (by positivity)]
      nlinarith
    linarith
  have hk k : t < 2 / γ * (Q γ -  ![2 / γ + η, 2 / γ - η]  k) := by
    fin_cases k
    · simpa [show 2 / γ * (Q γ - (2 / γ + η)) = 1 - 2 * η / γ by
          rw [Q]
          grind] using htp
    · have : 2 / γ * (Q γ - (2 / γ - η)) = 1 + 2 * η / γ := by
        rw [Q]
        grind
      simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linarith
  have hinf : t < 2 / γ * (Q γ - 0) := by
    have : 2 / γ * (Q γ - 0) = 4 / γ ^ 2 + 1 := by
      grind [Q]
    linarith
  have h := coulombMass_moment_lt_top_of_pos hX hγ hγ2 hM ![2, -2] (by
      intro i j h
      fin_cases i <;> fin_cases j <;> first | rfl | norm_num at h) ![2 / γ + η, 2 / γ - η] 0 ht h4 hk hinf
  have hae : ∀ᵐ ω ∂P, poleTotalMass γ 0 (2 / γ + η) (2 / γ - η) (M ω) ^ t =
      ENNReal.rpow (coulombMass γ (M ω) ![2 / γ + η, 2 / γ - η] ![2, -2] 0) t := by
    filter_upwards [gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM 2,
      gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM (-2)] with ω h2 h2'
    rw [show poleTotalMass γ 0 _ _ _ = coulombMass γ _ ![2 / γ + η, 2 / γ - η] ![2, -2] 0 by
        rw [poleTotalMass_eq, coulombMass_eq_lintegral_coulombWeight]
        have e1 : ∀ᵐ x ∂ M ω , x ≠ 2 := by
          rw [ae_iff]
          simpa using h2
        have e2 : ∀ᵐ x ∂ M ω , x ≠ -2 := by
          rw [ae_iff]
          simpa using h2'
        refine lintegral_congr_ae ?_
        filter_upwards [e1, e2] with x hx1 hx2
        grind [zeroTilt_zero, poleWeight_eq_coulombWeight], ENNReal.rpow_eq_pow]
  rw [lintegral_congr_ae hae]
  assumption

omit ht

/-- The local mass has negative moments of all orders. -/
theorem lintegral_localMass_rpow_neg_lt_top (hηγ : η ≤ 2 / γ) {q : ℝ} (hq : 0 < q) :
    ∫⁻ ω, poleLocalMass γ (2 / γ + η) (2 / γ - η) (M ω) ^ (-q) ∂P < ⊤ := ((lintegral_mono (by
                                                                       intro ω
                                                                       have _ := hM.1 ω
                                                                       have hle : (1 / 9) * (M ω) (Metric.ball 2 (1 / 2)) ≤ poleLocalMass γ (2 / γ + η) (2 / γ - η) (M ω) := by
                                                                           rw [poleLocalMass_eq]
                                                                           exact ((setLIntegral_const _ _).symm.trans_le (setLIntegral_mono (measurable_poleWeight γ η) fun x =>
                                                                         (by
                                                                               intro hx
                                                                               have hx1  := mem_ball_two_iff.mp hx
                                                                               have h3 : 3 / 2 ≤ ‖x‖ := by linarith [two_le_norm_add_norm_sub (x := x)]
                                                                               have hnp : normPlus x = _ := max_eq_right (by linarith)
                                                                               have hup : ‖x + 2‖ ≤ 9 / 2 := by grind [norm_add_le_norm_sub_add]
                                                                               have hγη := mul_le_two _ _ hγ hηγ
                                                                               have hγη0  := mul_nonneg hγ.le hη
                                                                               have h13 :  ENNReal.ofReal (1 / 3)  ^ (2 : ℝ) = 1 / 9 := by
                                                                                 rw [ENNReal.ofReal_rpow_of_pos (by norm_num), Real.rpow_two,
                                                                                   show ((1 : ℝ) / 3) ^ 2 = 1 / 9 by norm_num, ENNReal.ofReal_div_of_pos (by norm_num)]
                                                                                 simp
                                                                               unfold poleWeight
                                                                               simp only [ENNReal.rpow_eq_pow, exponent_add _ _ hγ, exponent_sub _ _ hγ]
                                                                               calc _ = 1 ^ (2 + γ * η) *  ENNReal.ofReal (1 / 3)  ^ (2 : ℝ) := by
                                                                                     simp_all
                                                                                 _ ≤ _ := mul_le_mul' (ENNReal.rpow_le_rpow (one_le_ratio (by linarith) (by linarith)) (by linarith))
                                                                                     ((ENNReal.rpow_le_rpow_of_exponent_ge (by simp)
                                                                                       (by linarith)).trans (ENNReal.rpow_le_rpow (by
                                                                                   have hu : 0 < (‖_‖) := (by linarith [(show 4 ≤ ‖x + 2‖ + ‖x - 2‖ by
                                                                                                                                               have h := norm_sub_le (x + 2) (x - 2)
                                                                                                                                               have e : x + 2 - (x - 2) = 4 := by ring
                                                                                                                                               simp_all)])
                                                                                   rw [← ENNReal.ofReal_div_of_pos hu]
                                                                                   exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ hu).mpr (by linarith))) (by linarith)))))).trans (lintegral_mono_set fun x hx =>
                                                                                        Or.inl (Metric.ball_subset_ball (by norm_num) hx))
                                                                       calc poleLocalMass γ (2 / γ + η) (2 / γ - η) (M ω) ^ (-q)
                                                                           ≤ ( 1 / 9  * M ω (Metric.ball 2 (1 / 2))) ^ (-q) := by
                                                                             rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
                                                                             gcongr
                                                                         _ = 9 ^ q * ENNReal.rpow (M ω (Metric.ball 2 (1 / 2))) (-q) := by
                                                                             rw [ENNReal.mul_rpow_of_ne_top (by simp) (by simp), ENNReal.rpow_eq_pow,
                                                                               one_div, ENNReal.inv_rpow, ← ENNReal.rpow_neg, neg_neg])).trans_eq (by
                                                                 rw [lintegral_const_mul' _ _ (by simp)]
                                                                 rfl)).trans_lt (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hq.le (by simp)) ((equatorGFF_GMC_moment_range hX hγ hγ2 hM _ Metric.isOpen_ball Metric.isBounded_ball (by simp)).2
                                                                                                                                                       (by have : 0 < 4 / γ ^ 2 := by positivity
                                                                                                                                                           linarith)))

omit hη

/-- The mass of `B(0, e^{-n})` has `r`-th moment `O(e^{-n ζ(r)})`. -/
theorem exists_lintegral_ball_rpow_le (hr : r < 4 / γ ^ 2) :
    ∃ C , 0 < C ∧ ∀ n : ℕ,
      ∫⁻ ω, M ω (Metric.ball 0 (Real.exp (-n))) ^ r ∂P ≤
        ENNReal.ofReal (C * Real.exp (-n * (γ * Q γ * r - γ ^ 2 * r ^ 2 / 2))) := by
  obtain ⟨C, hC, hb⟩ := equatorGFF_GMC_ball_moment_bound hX hγ hγ2 hM hr isCompact_singleton
  refine ⟨C, hC, fun n => ?_⟩
  have h := (hb 0 rfl (Real.exp (-n)) (Real.exp_pos _)
    (by simp)).2
  simp_all [gmcMassMoment, Real.rpow_def_of_pos (Real.exp_pos _)]

theorem aemeasurable_measure_functional {β : Type*} [MeasurableSpace β] {H : Measure ℂ → β} (hH : Measurable H) : AEMeasurable (fun ω => H (M ω)) P :=
  hH.comp_aemeasurable (equatorGFF_GMC_aemeasurable hX hγ hγ2 hM)

include hη

/-- The total mass at zero charge is almost surely finite. -/
theorem ae_totalMass_lt_top (hηγ : η < γ / 2) :
    ∀ᵐ ω ∂P, poleTotalMass γ 0 (2 / γ + η) (2 / γ - η) (M ω) < ⊤ := by
  have hp : 0 < 1 - 2 * η / γ := by
    bound
  filter_upwards [ae_lt_top' ((aemeasurable_measure_functional hX hγ hγ2 hM (measurable_poleTotalMass γ η 0)).pow_const _) (lintegral_totalMass_rpow_lt_top hX hγ hγ2 hM hη (half_pos hp) (half_lt_self hp)).ne] with ω hω
  rw [lt_top_iff_ne_top]
  intro htop
  simp_all

end DOZZ.Proofs
