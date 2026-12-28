module

public import DOZZ.ShiftEquations.Strip.CoulombBounds
import DOZZ.GMC.SharpMoments.SeibergWeight
import DOZZ.ShiftEquations.PoleSubtracted.MassBounds
import DOZZ.ShiftEquations.PoleSubtracted.Masses
import DOZZ.ShiftEquations.PoleSubtracted.MomentBounds
import DOZZ.ShiftEquations.Strip.Representative
public import DOZZ.Statements.ShiftEquations.TwoPoleWindow
import Mathlib.Analysis.MeanInequalitiesPow
public import DOZZ.GMC.SharpMoments.ExteriorScale
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {γ : ℝ} {P : Measure Ω}

/-- The `r`-th moment exponent of a small ball, divided by `r`. -/
theorem ballExponent_div {r : ℝ} (hr : r ≠ 0) :
    (γ * Q γ * r - γ ^ 2 * r ^ 2 / 2) / r = γ * Q γ - γ ^ 2 * r / 2 := by
  field_simp

/-- A finite conjugate moment of `1 + Y^c`. -/
theorem lintegral_one_add_rpow_lt_top [IsProbabilityMeasure P] {Y : Ω → ℝ≥0∞} {c q : ℝ} (hq : 1 ≤ q) (hY : ∫⁻ ω, Y ω ^ (c * q) ∂P < ⊤) :
    ∫⁻ ω, (1 + Y ω ^ c) ^ q ∂P < ⊤ := by
  calc _ ≤ ∫⁻ ω, 2 ^ q * (1 + Y ω ^ (c * q)) ∂P := by
        refine lintegral_mono fun ω => ?_
        rw [ENNReal.rpow_mul]
        exact (ENNReal.rpow_add_le_mul_rpow_add_rpow 1 _ hq).trans (by
                grind [ENNReal.one_rpow, mul_le_mul_left, ENNReal.rpow_le_rpow_of_exponent_le, one_le_two])
    _ < ⊤ := Eq.trans_lt (by
          rw [lintegral_const_mul' _ _ (by simp),
            lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]) (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by linarith) (by simp))
   (ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, hY⟩))

/-- **Uniform exponential decay of the cutoff increments** (`estF1`). -/
theorem exists_lintegral_cutoffIncrement_le {X : Ω → Distr} (hX : IsEquatorGFF P X) (hγ : 0 < γ) (hγ2 : γ < 2) {M : Ω → Measure ℂ} (hM : IsGMCOf P X γ M) {η δ : ℝ} (hW : TwoPoleWindow γ η δ) {a₁ a₂ : ℝ} (ha₁ : -2 * η - δ < a₁) (ha₂ : a₂ < 1 / γ) :
    ∃ C κ , 0 ≤ C ∧ 0 < κ ∧ ∀ a ∈ Icc a₁ a₂, ∀ n ,
      ∫⁻ ω, (cutoffTiltedMass γ η a (n + 1) (M ω) - cutoffTiltedMass γ η a n (M ω)) *
        (cutoffTiltedMass γ η a (n + 1) (M ω) ^ (-a / γ) +
          cutoffTiltedMass γ η a n (M ω) ^ (-a / γ)) ∂P ≤
        ENNReal.ofReal (C * Real.exp (-κ * n)) := by
  have _ := hX.1
  have hη := (window_eta_pos hW).le
  have hηγ := window_eta_le_two_div hγ hγ2 hW
  have hp := window_threshold_pos hγ hW
  have hκ4 : 1 < 4 / γ ^ 2 := by
    rw [lt_div_iff₀ (by positivity)]
    linarith only [mul_lt_mul'' hγ2 hγ2 hγ.le hγ.le]
  have hγQ : γ * Q γ = 2 + γ ^ 2 / 2 := by
      rw [Q]
      field_simp
  set c₁ : ℝ := max (-a₁ / γ) 0 with hc₁
  set b₂ : ℝ := max a₂ 0 with hb₂
  have hc₁0 : 0 ≤ c₁ := le_max_right _ _
  have hb₂0 : 0 ≤ b₂ := le_max_right _ _
  have hγb₂ : γ * b₂ < 1 := by
    rcases le_or_gt a₂ 0 with h | h
    · simp_all
    · rw [hb₂, max_eq_left h.le, mul_comm]
      exact (lt_div_iff₀ hγ).1 ha₂
  have hroom' : 0 < (1 - 2 * η / γ) * (1 - 1 / (4 / γ ^ 2)) := by
    bound
  have hc₁p : c₁ < (1 - 2 * η / γ) * (1 - 1 / (4 / γ ^ 2)) := by
    rcases le_or_gt (-a₁ / γ) 0 with h | h
    · grind
    · rw [hc₁, max_eq_left h.le, show 1 / (4 / γ ^ 2) = γ ^ 2 / 4 by field_simp]
      refine lt_of_le_of_lt ?_ (window_holder_room hγ hγ2 hW)
      apply div_le_div_of_nonneg_right <;> grind
  -- the measurable pieces
  have hB : ∀ n : ℕ, AEMeasurable (fun ω => M ω (Metric.ball 0 (Real.exp (-(n : ℝ))))) P :=
    fun n => aemeasurable_measure_functional hX hγ hγ2 hM (Measure.measurable_coe Metric.isOpen_ball.measurableSet)
  have hL  :=
    aemeasurable_measure_functional hX hγ hγ2 hM (measurable_poleLocalMass γ η)
  have hV1 : AEMeasurable (fun ω =>
      1 + poleTotalMass γ 0 (2 / γ + η) (2 / γ - η) (M ω) ^ c₁) P :=
    aemeasurable_const.add ((aemeasurable_measure_functional hX hγ hγ2 hM (measurable_poleTotalMass γ η 0)).pow_const _)
  obtain ⟨r₁, hr₁1, hr₁4, hr₁c⟩ := exists_holder_exponent hc₁0 hκ4 hc₁p
  obtain ⟨Cb₁, -, hCb₁⟩ := exists_lintegral_ball_rpow_le hX hγ hγ2 hM hr₁4
  have hq₁ : 1 ≤ r₁ / (r₁ - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  obtain ⟨K₁, hK₁0, hK₁⟩ := holder_decay hB hV1 hr₁1 hCb₁ (by
      refine lintegral_one_add_rpow_lt_top hq₁ ?_
      rcases eq_or_lt_of_le hc₁0 with h0 | h0
      · simp [← h0]
      · exact lintegral_totalMass_rpow_lt_top hX hγ hγ2 hM hη (by positivity) hr₁c)
  -- term 2: a positive charge
  set r₂ : ℝ := min ((1 + 4 / γ ^ 2) / 2) (1 + (1 - γ * b₂) / γ ^ 2) with hr₂
  have hr₂1 : 1 < r₂ := by
    rw [hr₂]
    refine lt_min (by linarith) ?_
    simp_all
  obtain ⟨Cb₂, -, hCb₂⟩ := exists_lintegral_ball_rpow_le hX hγ hγ2 hM ((min_le_left _ _).trans_lt (by linarith) : r₂ < 4 / γ ^ 2)
  have hq₂ : 1 ≤ r₂ / (r₂ - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hV2r : ∫⁻ ω, (1 + poleLocalMass γ (2 / γ + η) (2 / γ - η) (M ω) ^ (-(b₂ / γ))) ^
      (r₂ / (r₂ - 1)) ∂P < ⊤ := by
    refine lintegral_one_add_rpow_lt_top hq₂ ?_
    have hs  := div_nonneg hb₂0 hγ.le
    rcases eq_or_lt_of_le hs with h0 | h0
    · simp [← h0]
    · have hq : 0 < b₂ / γ * (r₂ / (r₂ - 1)) := mul_pos h0 (by linarith)
      have h := lintegral_localMass_rpow_neg_lt_top hX hγ hγ2 hM hη hηγ hq
      rwa [neg_mul]
  obtain ⟨K₂, hK₂0, hK₂⟩ := holder_decay hB (by fun_prop) hr₂1 hCb₂ hV2r
  -- the rates
  set κ₁ : ℝ := (γ * Q γ * r₁ - γ ^ 2 * r₁ ^ 2 / 2) / r₁ with hκ₁
  set κ₂ : ℝ := (γ * Q γ * r₂ - γ ^ 2 * r₂ ^ 2 / 2) / r₂ - γ * b₂ with hκ₂
  have hκ₂0 : 0 < κ₂ := by
    rw [hκ₂, ballExponent_div (by linarith), hγQ]
    have h1 : r₂ ≤ 1 + (1 - γ * b₂) / γ ^ 2 := min_le_right _ _
    linarith only [(by
        have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ γ ^ 2)
        rwa [mul_add, mul_one, mul_div_cancel₀ _ (by positivity)] at this), hγb₂]
  refine ⟨2 * K₁ + 2 * K₂ * Real.exp (γ * b₂), min κ₁ κ₂, by positivity, lt_min (by
      rw [hκ₁, ballExponent_div (by linarith), hγQ]
      have : γ ^ 2 * r₁ < 4 := by
        have := (lt_div_iff₀ (by positivity)).1 hr₁4
        linarith
      grind [sq_nonneg]) hκ₂0,
    fun a ha n => ?_⟩
  have hA : AEMeasurable (fun ω => 2 * (M ω (Metric.ball 0 (Real.exp (-(n : ℝ)))) *
      (1 + poleTotalMass γ 0 (2 / γ + η) (2 / γ - η) (M ω) ^ c₁))) P :=
    ((hB n).mul hV1).const_mul _
  refine (lintegral_mono fun ω => (show (cutoffTiltedMass γ η a (n + 1) (M ω) - cutoffTiltedMass γ η a n (M ω)) * (cutoffTiltedMass γ η a (n + 1) (M ω) ^ (-a / γ) + cutoffTiltedMass γ η a n (M ω) ^ (-a / γ)) ≤ 2 * ((M ω) (Metric.ball 0 (Real.exp (-(n : ℝ)))) * (1 + poleTotalMass γ 0 (2 / γ + η) (2 / γ - η) (M ω) ^ max (-a₁ / γ) 0)) + 2 * ENNReal.ofReal (Real.exp (γ * max a₂ 0 * (n + 1))) * ((M ω) (Metric.ball 0 (Real.exp (-(n : ℝ)))) * (1 + poleLocalMass γ (2 / γ + η) (2 / γ - η) (M ω) ^ (-(max a₂ 0 / γ)))) by
      set T' := cutoffTiltedMass γ η a _ (M ω)
      set T := cutoffTiltedMass γ η a n (M ω)
      set T0 := poleTotalMass γ 0 _ _ (M ω)
      set L := poleLocalMass γ _ _ (M ω)
      set B := (M ω) _
      have hann : T' - T ≤ ENNReal.ofReal (Real.exp (γ * max a 0 * (n + 1))) * B := by
        rw [tsub_le_iff_left]
        exact (show cutoffTiltedMass γ η a (n + 1) (M ω) = cutoffTiltedMass γ η a n (M ω) + ∫⁻ x in cutoffRegion (n + 1) \ cutoffRegion n, zeroTilt γ a x * poleWeight γ η x ∂(M ω) by
            unfold cutoffTiltedMass
            rw [← lintegral_union
              ((measurableSet_cutoffRegion _).diff (measurableSet_cutoffRegion n))
              Set.disjoint_sdiff_right, Set.union_sdiff_cancel (cutoffRegion_mono (Nat.le_succ n))]).trans_le (add_le_add le_rfl (by
            have hf : ∀ x ∈ cutoffRegion (n + 1) \ cutoffRegion n,
                zeroTilt γ a x ≤ ENNReal.ofReal (Real.exp (γ * max a 0 * (n + 1))) := by
              intro x hx
              have h := zeroTilt_le_exp_max (a := a) hγ _ hx.1
              grind
            refine (setLIntegral_mul_le_aux (M ω)
            ((measurableSet_cutoffRegion _).diff (measurableSet_cutoffRegion n)) hf (by
              intro x hx
              exact poleWeight_le_one_of_norm_le_one hγ hη hηγ
                ((not_le.mp hx.2).le.trans (by simp)))).trans ?_
            rw [mul_one]
            refine mul_le_mul' le_rfl (measure_mono fun x hx => ?_)
            have hx2 : ¬ Real.exp _ ≤ ‖x‖ := hx.2
            simp_all))
      rcases le_or_gt a 0 with ha0 | ha0
      · have hs0 : 0 ≤ -a / γ := div_nonneg (by linarith) hγ.le
        have hsc : -a / γ ≤ max (-a₁ / γ) 0 :=
          le_max_of_le_left (div_le_div_of_nonneg_right (by grind) hγ.le)
        have hT'0 : T' ^ (_ / γ) ≤ 1 + T0 ^ max (_ / γ) 0 :=
          (ENNReal.rpow_le_rpow (cutoffTiltedMass_le_totalMass_zero hγ _ (M ω) ha0) hs0).trans
            (ennrpow_le_one_add_rpow hs0 hsc)
        have hT0 : T ^ (_ / γ) ≤ 1 + T0 ^ max (_ / γ) 0 :=
          (ENNReal.rpow_le_rpow (cutoffTiltedMass_le_totalMass_zero hγ n (M ω) ha0) hs0).trans
            (ennrpow_le_one_add_rpow hs0 hsc)
        have hann' : T' - T ≤ B := by
          simp_all
        exact ((mul_le_mul' hann' (add_le_add hT'0 hT0)).trans_eq (by ring)).trans le_self_add
      · have hs0 : -a / γ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hγ.le
        have hsc : -(max a₂ 0 / γ) ≤ -a / γ := by
          rw [neg_div, neg_le_neg_iff]
          apply div_le_div_of_nonneg_right <;> grind
        have hLT'  := localMass_le_cutoffTiltedMass (μ := M ω) γ η (n + 1) a
        have hLT : L ≤ T := localMass_le_cutoffTiltedMass (μ := M ω) γ η n a
        have hT'0 : T' ^ (_ / γ) ≤ 1 + L ^ (-(_ / γ)) :=
          (ennreal_rpow_antitone_of_nonpos hLT' hs0).trans (ennrpow_le_one_add_rpow_neg hs0 hsc)
        have hT0 : _ ≤ 1 + L ^ (-(_ / γ)) :=
          (ennreal_rpow_antitone_of_nonpos hLT hs0).trans (ennrpow_le_one_add_rpow_neg hs0 hsc)
        have hexp : ENNReal.ofReal (Real.exp (γ * max a 0 * (n + 1))) ≤
            ENNReal.ofReal (Real.exp (γ * max a₂ 0 * (n + 1))) := by
          apply ENNReal.ofReal_le_ofReal
          apply Real.exp_le_exp.2
          have : max a 0 ≤ max a₂ 0 := max_le_max ha.2 le_rfl
          gcongr
        exact ((mul_le_mul' (hann.trans (mul_le_mul_left hexp _)) (add_le_add hT'0 hT0)).trans_eq (by ring)).trans le_add_self)).trans ?_
  rw [lintegral_add_left' hA,
    lintegral_const_mul' _ _ (by simp), lintegral_const_mul' _ _
      (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top)]
  calc 2 * ∫⁻ ω, M ω (Metric.ball 0 (Real.exp (-n))) *
          (1 + poleTotalMass γ 0 (2 / γ + η) (2 / γ - η) (M ω) ^ c₁) ∂P +
        2 * ENNReal.ofReal (Real.exp (γ * b₂ * (n + 1))) *
          ∫⁻ ω, M ω (Metric.ball 0 (Real.exp (-n))) *
            (1 + poleLocalMass γ (2 / γ + η) (2 / γ - η) (M ω) ^ (-(b₂ / γ))) ∂P ≤ ENNReal.ofReal (2 * K₁ * Real.exp (-κ₁ * n)) +
          ENNReal.ofReal (2 * K₂ * Real.exp (γ * b₂) * Real.exp (-κ₂ * n)) := (add_le_add (mul_le_mul_right (hK₁ n) _) (mul_le_mul_right (hK₂ n) _)).trans_eq (by
          rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          · ring
          · rw [hκ₂, mul_assoc (2 * K₂), ← Real.exp_add, show 2 * Real.exp (γ * b₂ * (n + 1)) *
                (K₂ * Real.exp (-((γ * Q γ * r₂ - γ ^ 2 * r₂ ^ 2 / 2) / r₂) * n)) =
                2 * K₂ * (Real.exp (γ * b₂ * (n + 1)) *
                  Real.exp (-((γ * Q γ * r₂ - γ ^ 2 * r₂ ^ 2 / 2) / r₂) * n)) by ring,
              ← Real.exp_add]
            congr 2
            ring)
    _ ≤ ENNReal.ofReal ((2 * K₁ + 2 * K₂ * Real.exp (γ * b₂)) * Real.exp (-min κ₁ κ₂ * n)) :=
        (by
      have hC₂ : 0 ≤ (2 * K₂ * Real.exp (γ * b₂)) := (by positivity)
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have h1 : Real.exp (-κ₁ * n) ≤ Real.exp (-min κ₁ κ₂ * n) :=
        Real.exp_le_exp.2 (by bound)
      have h2 : Real.exp (-κ₂ * n) ≤ Real.exp (-min κ₁ κ₂ * n) :=
        Real.exp_le_exp.2 (by bound)
      nlinarith)

end DOZZ.Proofs
