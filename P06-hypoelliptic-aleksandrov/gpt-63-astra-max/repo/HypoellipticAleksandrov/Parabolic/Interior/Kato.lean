module
public import HypoellipticAleksandrov.Parabolic.Interior.Convex

/-! # A weighted Kato estimate

The same convex composition regularises both the absolute value of an adjoint
test and the minimum of two supersolutions. The regularisations can be removed
simultaneously with an error of order `ε` in the integral. -/

@[expose] public noncomputable section
namespace HypoellipticAleksandrov.Parabolic.Interior
open Set Filter MeasureTheory
open scoped MatrixOrder Matrix.Norms.Elementwise Topology

variable {d : ℕ} {A : CoefficientField d} {b : ℝ → PDE.Vec d → PDE.Vec d}
    {p q φ : TimeVelocity d → ℝ} {ε M : ℝ}

private theorem kato (he : 0 < ε) (hA : IsSmoothCoefficient A)
    (hb : ContDiff ℝ (⊤ : ℕ∞) (fun z : TimeVelocity d => b z.1 z.2))
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (z) (ha : (coefficientAt A z).PosSemidef) :
    -(|adj A b φ z| + ε * |adjPotential A b z|) ≤ adj A b (reg ε ∘ φ) z := by
  rw [adj_form hA hb hφ, adj_form hA hb ((smooth_reg he).comp hφ), neg_add]
  refine le_trans (add_le_add ?_ ?_) (form_reg he ha _ _ _ hφ z)
  · exact neg_le.mpr ((neg_le_abs _).trans (by
      rw [abs_mul]
      simpa using! mul_le_mul_of_nonneg_right (slope_le he (φ z))
        (abs_nonneg (form (-1) (coefficientAt A z) (adjDrift A b z) (adjPotential A b z) φ z))))
  · exact neg_le.mpr ((neg_le_abs _).trans (by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (reg_remainder he (φ z)) (abs_nonneg _)))

private def cap (ε : ℝ) (p q : TimeVelocity d → ℝ) (z : TimeVelocity d) :=
  p z + q z - reg ε (p z - q z)

private theorem cap_le (he : 0 < ε) (hp : ContDiff ℝ (⊤ : ℕ∞) p) (hq : ContDiff ℝ (⊤ : ℕ∞) q)
    (z : TimeVelocity d) (ha : (coefficientAt A z).PosSemidef)
    (hpz : scalarParabolicOperator A b p z ≤ -M) (hqz : scalarParabolicOperator A b q z ≤ -M) :
    scalarParabolicOperator A b (cap ε p q) z ≤ -M - M := by
  have h := (smooth_reg he).comp (hp.sub hq)
  rw [primal_form hp z] at hpz
  rw [primal_form hq z] at hqz
  change scalarParabolicOperator A b (fun x => p x + q x - (reg ε ∘ fun y => p y - q y) x) z ≤ _
  rw [primal_form ((hp.add hq).sub h) z, form_sub (hp.add hq) h, form_add hp hq]
  have hreg := form_reg he ha 1 (b z.1 z.2) 0 (hp.sub hq) z
  rw [form_sub hp hq, mul_zero, add_zero] at hreg
  obtain ⟨h1, h2⟩ := abs_le.mp (slope_le he (p z - q z))
  apply (sub_le_sub_left hreg _).trans
  simp only [coefficientAt]
  linarith only [mul_le_mul_of_nonneg_left hpz (sub_nonneg.mpr h2),
    mul_le_mul_of_nonneg_left hqz (show 0 ≤ 1 + slope ε (p z - q z) by linarith only [h1])]

private theorem estimate (he : 0 < ε) (he1 : ε ≤ 1) {r s g F x t j c : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hF : |F| ≤ M) (hg : g ≤ -M - M)
    (hj : -(|t| + ε * |c|) ≤ j) :
    |F * x| ≤ ((r + s - reg ε (r - s)) * j - g * reg ε x) +
      (2 * min r s * |t| + ε * (M + |t| + (2 * min r s + 1) * |c|)) := by
  obtain ⟨-, h1, h2⟩ := reg_bound he (r - s)
  have hm : r + s - |r - s| = 2 * min r s := by
    rcases le_total r s with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
  have hlo : 0 ≤ r + s - reg ε (r-s) := by linarith only [h2, hm, le_min hr hs]
  have hhi : r + s - reg ε (r-s) ≤ 2 * min r s + ε := by linarith only [h1, hm]
  have hM := (abs_nonneg F).trans hF
  have hn := (reg_bound he x).1
  have h3 := mul_le_mul_of_nonneg_left hj hlo
  have h4 := mul_le_mul_of_nonneg_right hhi (abs_nonneg t)
  have h5 := mul_le_mul_of_nonneg_right (hhi.trans (add_le_add_right he1 _))
    (mul_nonneg he.le (abs_nonneg c))
  rw [abs_mul]
  apply (mul_le_mul_of_nonneg_right hF (abs_nonneg x)).trans
  linarith only [h3, h4, h5, mul_le_mul_of_nonneg_right hg hn, mul_nonneg hM hn,
    mul_le_mul_of_nonneg_left (reg_bound he x).2.1 hM]

variable {U K : Set (TimeVelocity d)} {F : TimeVelocity d → ℝ}

theorem weighted_bound (hU : IsOpen U) (hK : IsCompact K) (hUK : U ⊆ K)
    (hA : IsSmoothCoefficient A) (ha : ∀ z, (coefficientAt A z).PosSemidef)
    (hb : ContDiff ℝ (⊤ : ℕ∞) (fun z : TimeVelocity d => b z.1 z.2))
    (hF : Continuous F) (hFM : ∀ z ∈ U, |F z| ≤ M)
    (hp : ContDiff ℝ (⊤ : ℕ∞) p) (hq : ContDiff ℝ (⊤ : ℕ∞) q)
    (hp0 : ∀ z ∈ U, 0 ≤ p z) (hq0 : ∀ z ∈ U, 0 ≤ q z)
    (hLp : ∀ z ∈ U, scalarParabolicOperator A b p z ≤ -M)
    (hLq : ∀ z ∈ U, scalarParabolicOperator A b q z ≤ -M) (h : Test U φ) :
    |∫ z in U, F z * φ z| ≤ ∫ z in U, 2 * min (p z) (q z) * |adj A b φ z| := by
  let B := fun z => 2 * min (p z) (q z)
  let E := fun z => M + |adj A b φ z| + (B z + 1) * |adjPotential A b z|
  have hcB : Continuous B := continuous_const.mul (hp.continuous.min hq.continuous)
  have hcJ := (h.adjTest hA hb).smooth.continuous.abs
  have hi : IntegrableOn E U :=
    ((continuous_const.add hcJ).add ((hcB.add continuous_const).mul
      (continuous_adjPotential hA hb).abs)).continuousOn.integrableOn_compact hK |>.mono_set hUK
  have hi' : IntegrableOn (fun z => B z * |adj A b φ z|) U := ((hcB.mul hcJ).continuousOn.integrableOn_compact hK (μ := volume)).mono_set hUK
  suffices ∀ᶠ ε in 𝓝[>] (0 : ℝ), |∫ z in U, F z * φ z| ≤
      (∫ z in U, B z * |adj A b φ z|) + ε * ∫ z in U, E z by
    simpa using le_of_tendsto_of_tendsto tendsto_const_nhds
      (tendsto_const_nhds.add (tendsto_nhdsWithin_of_tendsto_nhds
        tendsto_id |>.mul tendsto_const_nhds)) this
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)] with ε hε he
  have he0 : 0 < ε := hε
  have hr : Test U (reg ε ∘ φ) := by
    refine ⟨(smooth_reg he0).comp h.smooth, h.compact.comp_left (reg_zero he0),
      (closure_mono ?_).trans h.sub⟩
    intro z hz hzero
    exact hz (by simp [Function.comp_apply, hzero, reg_zero he0])
  have hcap : ContDiff ℝ (⊤ : ℕ∞) (cap ε p q) :=
    (hp.add hq).sub ((smooth_reg he0).comp (hp.sub hq))
  have h12 := isScalarC12On_of_contDiff_two (hcap.of_le (by simp)) U
  have h1 := (hr.adjTest hA hb).pair hcap.continuous.continuousOn
  have h2 := hr.pair (continuousOperator hA hb h12)
  apply (abs_integral_le_integral_abs).trans
  rw [← integral_const_mul, ← integral_add hi' (hi.const_mul ε)]
  refine (integral_mono_ae (h.pair hF.continuousOn).abs
    ((h1.sub h2).add (hi'.add (hi.const_mul ε))) ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem hU.measurableSet] with z hz
    exact estimate he0 (le_of_lt he) (hp0 z hz) (hq0 z hz) (hFM z hz)
      (cap_le he0 hp hq z (ha z) (hLp z hz) (hLq z hz)) (kato he0 hA hb h.smooth z (ha z))
  · refine (integral_add (h1.sub h2) (hi'.add (hi.const_mul ε))).trans ?_
    simp only [Pi.sub_apply, Pi.add_apply]
    rw [integral_sub h1 h2,
      integral_adjoint hU hA hb h12 hr, sub_self, zero_add]

end HypoellipticAleksandrov.Parabolic.Interior
