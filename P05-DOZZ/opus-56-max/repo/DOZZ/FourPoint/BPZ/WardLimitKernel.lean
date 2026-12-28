module

public import DOZZ.FourPoint.BPZ.WardStarC
public import DOZZ.FourPoint.Reflected.LateralCutoffCovariance
public import DOZZ.FourPoint.RetainedAnnuliJoint
public import DOZZ.FourPoint.BPZ.WardStar
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel

@[expose] public noncomputable section

section

open MeasureTheory ProbabilityTheory Filter Topology

open scoped ENNReal NNReal

namespace DOZZ.Proofs

/-- The limit root-derivative kernel `∂_v(-log|w|) = -⟨w, v⟩/|w|²`. -/
def bpzKern (v w : ℂ) : ℝ := -((w.re * v.re + w.im * v.im) / ‖w‖ ^ 2)

theorem bpzKern_neg (v w : ℂ) : bpzKern v (-w) = -bpzKern v w := by
  unfold bpzKern
  grind [norm_neg, Complex.neg_re, Complex.neg_im]

theorem bpzKern_zero (v : ℂ) : bpzKern v 0 = 0 := by simp [bpzKern]

theorem measurable_bpzKern (v : ℂ) : Measurable (bpzKern v) := by
  unfold bpzKern
  fun_prop

theorem abs_bpzKern_le (v w : ℂ) : |bpzKern v w| ≤ ‖v‖ / ‖w‖ := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp [bpzKern]
  · have hw'  := norm_pos_iff.mpr hw
    unfold bpzKern
    rw [abs_neg, abs_div, abs_of_pos (by positivity : (0 : ℝ) < ‖w‖ ^ 2),
      div_le_div_iff₀ (by positivity) hw']
    have hcs  := bpzSoft_abs_inner_le w v
    nlinarith

/-- The real-algebra core of the Lipschitz bound for the limit kernel. -/
theorem bpz_kern_alg {a b p p' d V η : ℝ} (hη : 0 < η) (ha : η ≤ a) (hb : η ≤ b)
    (hV : 0 ≤ V) (hd : 0 ≤ d) (hpp : |p - p'| ≤ d * V) (hp' : |p'| ≤ b * V)
    (hab : |a - b| ≤ d) : |-(p / a ^ 2) + p' / b ^ 2| ≤ 3 * V * d / η ^ 2 := by
  have ha0  := lt_of_lt_of_le hη ha
  have hb0 : 0 < b := lt_of_lt_of_le hη hb
  have hη2 : 0 < η ^ 2 := by positivity
  have e : -(p / a ^ 2) + p' / b ^ 2 =
      -((p - p') / a ^ 2) + p' * (a - b) * (a + b) / (a ^ 2 * b ^ 2) := by
    field_simp
    ring
  rw [e]
  have h1 : |(p - p') / a ^ 2| ≤ d * V / η ^ 2 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < a ^ 2)]
    gcongr
  have h2 : |p' * (a - b) * (a + b) / (a ^ 2 * b ^ 2)| ≤ 2 * V * d / η ^ 2 := by
    rw [abs_div, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < a + b),
      abs_of_pos (by positivity : 0 < a ^ 2 * b ^ 2)]
    have hnum : _ ≤ _ * (a + b) :=
      mul_le_mul_of_nonneg_right (mul_le_mul hp' hab (abs_nonneg _) (by positivity))
        (by positivity)
    have hden : b * V * d * (a + b) / (a ^ 2 * b ^ 2) = V * d * (1 / (a * b) + 1 / a ^ 2) := by
      field_simp
    have hab' : 1 / (a * b) ≤ 1 / _ :=
      one_div_le_one_div_of_le hη2 (by nlinarith)
    have haa : 1 / a ^ 2 ≤ 1 / _ :=
      one_div_le_one_div_of_le hη2 (pow_le_pow_left₀ hη.le ha 2)
    exact ((div_le_div_of_nonneg_right hnum (by positivity)).trans_eq hden).trans ((mul_le_mul_of_nonneg_left (add_le_add hab' haa) (by positivity)).trans_eq (by ring))
  exact (LE.le.trans (by
grind [abs_add_le]) (add_le_add h1 h2)).trans_eq (by ring)

/-- The limit kernel is Lipschitz away from the origin. -/
theorem abs_bpzKern_sub_le (v : ℂ) {η : ℝ} (hη : 0 < η) {w w' : ℂ} (hw : η ≤ ‖w‖)
    (hw' : η ≤ ‖w'‖) : |bpzKern v w - bpzKern v w'| ≤ 3 * ‖v‖ * ‖w - w'‖ / η ^ 2 := by
  have hpp : |(w.re * v.re + w.im * v.im) - (w'.re * v.re + w'.im * v.im)| ≤
      ‖w - w'‖ * ‖v‖ := by
    have := bpzSoft_abs_inner_le (w - w') v
    simp at this
    grind
  have hp' := bpz_kern_alg  hη hw hw' (norm_nonneg v) (norm_nonneg _) hpp
    ((bpzSoft_abs_inner_le ..).trans (by linarith))
    (abs_norm_sub_norm_le ..)
  unfold bpzKern
  grind

theorem bpzLamDeriv_zero (r : ℝ) : bpzLamDeriv r 0 = 0 := by
  unfold bpzLamDeriv
  simp_rw [show ∀ θ : ℝ,
      bpzTruncLogDeriv r (0 + Real.exp (-r) * Complex.exp (θ * Complex.I)) = 0 by
      intro θ
      unfold bpzTruncLogDeriv
      refine ite_eq_right fun hlt => ?_
      rw [zero_add, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hlt
      grind]
  simp

/-- The cutoff kernel derivative is odd. -/
theorem bpzLamDeriv_neg (r : ℝ) (w : ℂ) : bpzLamDeriv r (-w) = -bpzLamDeriv r w := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp [bpzLamDeriv_zero]
  have h3 : HasFDerivAt (fun x => bpzLam r (-x))
      ((bpzLamDeriv r (-w)).comp (-ContinuousLinearMap.id ℝ ℂ)) w :=
    (hasFDerivAt_bpzLam r (neg_ne_zero.mpr hw)).comp w (hasFDerivAt_id w).neg
  rw [funext (bpzLam_neg r)] at h3
  have huniq := (hasFDerivAt_bpzLam r hw).unique h3
  simp_all

theorem bpzLamDeriv_apply_eq_kern (r : ℝ) {w : ℂ} (hw : 2 * Real.exp (-r) < ‖w‖) (v : ℂ) :
    bpzLamDeriv r w v = bpzKern v w := by
  grind [bpzKern, bpzLamDeriv_eq_of_far, bpzSoft_innerSL_apply, smul_eq_mul]

theorem bpzTruncLogDeriv_apply_eq_kern (r : ℝ) {w : ℂ} (hw : Real.exp (-r) < ‖w‖) (v : ℂ) :
    bpzTruncLogDeriv r w v = bpzKern v w := by
  unfold bpzTruncLogDeriv
  rw [ite_eq_left hw, smul_apply, bpzSoft_innerSL_apply, smul_eq_mul, bpzKern]
  ring

theorem abs_bpzLamDeriv_apply_le (r : ℝ) (w v : ℂ) :
    |bpzLamDeriv r w v| ≤ 2 * ‖v‖ / ‖w‖ := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp [bpzLamDeriv_zero]
  rw [← Real.norm_eq_abs]
  exact ((bpzLamDeriv r w).le_opNorm v).trans ((mul_le_mul_of_nonneg_right (norm_bpzLamDeriv_le r hw) (norm_nonneg v)).trans_eq (by ring))

theorem abs_bpzTruncLogDeriv_apply_le (r : ℝ) (w v : ℂ) :
    |bpzTruncLogDeriv r w v| ≤ ‖v‖ / ‖w‖ := by
  by_cases h : Real.exp (-r) < ‖w‖
  · grind [bpzTruncLogDeriv_apply_eq_kern, abs_bpzKern_le]
  · unfold bpzTruncLogDeriv
    rw [ite_eq_right h, zero_apply, abs_zero]
    positivity

/-- The deterministic data of the limit of the cutoff Ward identity: the data of
`BPZWardData` without the cutoff, with a Lipschitz test function, a continuous cutoff weight on
the cutoff region, and the far weight equal to the limit of the pinned cutoff weight. -/
structure BPZLimitData (γ q δ : ℝ) (ρ kt k₂ φ : ℂ → ℝ) (D : Set ℂ) : Prop where
  γ_pos : 0 < γ
  q_ge : 1 ≤ q
  δ_pos : 0 < δ
  ρ_meas : Measurable ρ
  ρ_nonneg : ∀ y, 0 ≤ ρ y
  ρ_le_one : ∀ y, ρ y ≤ 1
  ρ_bdd : ∃ R : ℝ, ∀ y, R < ‖y‖ → ρ y = 0
  kt_meas : Measurable kt
  kt_nonneg : ∀ y, 0 ≤ kt y
  kt_bdd : ∃ B : ℝ, ∀ y, ρ y ≠ 0 → kt y ≤ B
  ρkt_cont : Continuous fun y => ρ y * kt y
  k₂_eq : ∀ y, k₂ y = kt y * normPlus y ^ (4 + γ ^ 2 * q)
  f_C1 : ContDiff ℝ 1 (fun x => φ x * kt x)
  φ_compact : HasCompactSupport φ
  φ_lip : ∃ L : ℝ≥0, LipschitzWith L φ
  kt_pos : ∃ c : ℝ, 0 < c ∧ ∀ x ∈ tsupport φ, c ≤ kt x
  sep : ∀ x ∈ tsupport φ, ∀ y, ρ y < 1 → 2 * δ ≤ ‖x - y‖
  D_meas : MeasurableSet D
  D_rho : ∀ y ∈ D, ρ y = 0
  D_low : ∃ c : ℝ, 0 < c ∧ ∀ y ∈ D, c ≤ k₂ y
  D_bdd : ∃ R : ℝ, ∀ y ∈ D, ‖y‖ ≤ R

namespace BPZLimitData

variable {γ q δ : ℝ} {ρ kt k₂ φ : ℂ → ℝ} {D : Set ℂ}

theorem k₂_meas (hd : BPZLimitData γ q δ ρ kt k₂ φ D) : Measurable k₂ := by
  rw [funext hd.k₂_eq]
  exact hd.kt_meas.mul (bpz_measurable_normPlus.pow_const _)

theorem k₂_nonneg (hd : BPZLimitData γ q δ ρ kt k₂ φ D) (y : ℂ) : 0 ≤ k₂ y := by
  rw [hd.k₂_eq]
  exact mul_nonneg (hd.kt_nonneg y) (Real.rpow_nonneg (bpz_normPlus_pos y).le _)

/-- The cutoff data at every cutoff below the separation scale. -/
theorem toWardData (hd : BPZLimitData γ q δ ρ kt k₂ φ D) {r : ℝ} (hr : 0 ≤ r)
    (hδr : Real.exp (-r) ≤ δ) : BPZWardData γ q r δ ρ kt k₂ φ D where
  γ_pos := hd.γ_pos
  q_ge := hd.q_ge
  r_nonneg := hr
  δ_pos := hd.δ_pos
  δ_r := hδr
  ρ_meas := hd.ρ_meas
  ρ_nonneg := hd.ρ_nonneg
  ρ_le_one := hd.ρ_le_one
  ρ_bdd := hd.ρ_bdd
  kt_meas := hd.kt_meas
  kt_nonneg := hd.kt_nonneg
  kt_bdd := hd.kt_bdd
  k₂_meas := hd.k₂_meas
  k₂_nonneg := hd.k₂_nonneg
  f_C1 := hd.f_C1
  φ_compact := hd.φ_compact
  kt_pos := hd.kt_pos
  sep := hd.sep
  D_meas := hd.D_meas
  D_rho := hd.D_rho
  D_low := hd.D_low
  D_bdd := hd.D_bdd

theorem eventually_wardData (hd : BPZLimitData γ q δ ρ kt k₂ φ D) :
    ∀ᶠ n : ℕ in atTop, BPZWardData γ q n δ ρ kt k₂ φ D := by
  filter_upwards [ (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop).eventually
           (gt_mem_nhds hd.δ_pos) ] with n hn
  apply hd.toWardData <;> grind

theorem rho_eq_one (hd : BPZLimitData γ q δ ρ kt k₂ φ D) {x : ℂ} (hx : x ∈ tsupport φ) :
    ρ x = 1 := by
  by_contra hne
  have h := hd.sep x hx x (lt_of_le_of_ne (hd.ρ_le_one x) hne)
  grind [sub_self, norm_zero, hd.δ_pos]

/-- Near the diagonal the antisymmetrized cutoff combination is a difference of `φ`. -/
theorem near_diag (hd : BPZLimitData γ q δ ρ kt k₂ φ D) {x y : ℂ} (hxy : ‖x - y‖ < 2 * δ) :
    φ x * ρ y - φ y * ρ x = φ x - φ y := by
  by_cases hx : φ x = 0
  · by_cases hy : φ y = 0
    · grind
    · have hρx : ρ x = 1 := by
        by_contra hne
        have h := hd.sep y (subset_tsupport φ hy) x (lt_of_le_of_ne (hd.ρ_le_one x) hne)
        grind [norm_sub_rev]
      grind
  · have hxt  := subset_tsupport φ hx
    rw [show ρ y = 1 by
        by_contra hne
        have h := hd.sep x hxt y (lt_of_le_of_ne (hd.ρ_le_one y) hne)
        linarith, hd.rho_eq_one hxt]; ring

/-- Uniform bounds for the pinned cutoff weights and their limit on the cutoff region. -/
theorem cutWeight_bound (hd : BPZLimitData γ q δ ρ kt k₂ φ D) :
    ∃ K , 0 ≤ K ∧ ∀ r , 0 ≤ r → ∀ y, ρ y ≠ 0 →
      bpzWardCutWeight γ q r kt y ≤ K ∧ kt y * normPlus y ^ (4 + γ ^ 2 * q) ≤ K := by
  obtain ⟨R, hR⟩ := hd.ρ_bdd
  obtain ⟨B, hB⟩ := hd.kt_bdd
  have hq0  := le_trans zero_le_one hd.q_ge
  set R₁ : ℝ := max R 0 + 1 with hR₁
  set K₁ : ℝ := max B 0 * R₁ ^ (4 : ℝ) * Real.exp (γ ^ 2 * q * (Real.log R₁ + 1))
  set K₂ : ℝ := max B 0 * R₁ ^ (4 + γ ^ 2 * q)
  refine ⟨max K₁ K₂, by positivity, fun r hr y hy => ?_⟩
  have hnp : normPlus y ≤ R₁ := by
    unfold normPlus
    grind
  have hnp0 := bpz_normPlus_pos y
  constructor
  · refine le_max_of_le_left ?_
    unfold bpzWardCutWeight
    have hpin : bpzPin r y ≤ Real.log R₁ + 1 := by
      have h1 := bpzPin_le_log_normPlus_add r y
      have h2 := Real.log_le_log hnp0 hnp
      grind [Real.exp_le_one_iff]
    bound
  bound

/-- The pinned cutoff weight converges uniformly on the cutoff region. -/
theorem cutWeight_tendsto (hd : BPZLimitData γ q δ ρ kt k₂ φ D) :
    ∀ ε , 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ y, ρ y ≠ 0 →
      |bpzWardCutWeight γ q n kt y - kt y * normPlus y ^ (4 + γ ^ 2 * q)| ≤ ε := by
  intro ε hε
  obtain ⟨K, hK0, hK⟩ := hd.cutWeight_bound
  have hq0 : 0 ≤ q := le_trans zero_le_one hd.q_ge
  set c : ℝ := γ ^ 2 * q with hc
  filter_upwards [(show Tendsto (fun n : ℕ => 2 * c * K * Real.exp (-(n : ℝ))) atTop _ by
      have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop).const_mul
        (2 * c * K)
      grind).eventually (ge_mem_nhds hε), (show Tendsto (fun n : ℕ => c * Real.exp (-(n : ℝ))) atTop _ by
      have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop).const_mul c
      grind).eventually (ge_mem_nhds zero_lt_one)]
    with n hn hn1 y hy
  obtain ⟨h1, h2⟩ := hK n (Nat.cast_nonneg n) y hy
  have hnp0 := bpz_normPlus_pos y
  have hpin := abs_bpzPin_sub_le n y
  have hsplit : normPlus y ^ (4 + c) = normPlus y ^ (4 : ℝ) * Real.exp (c * Real.log (normPlus y)) := by
    grind [Real.rpow_add, Real.rpow_def_of_pos]
  rw [show bpzWardCutWeight .. - kt y * normPlus y ^ (4 + c) =
      kt y * normPlus y ^ (4 + c) * (Real.exp (c * (bpzPin n y - Real.log (normPlus y))) - 1) by
      have e1 : Real.exp (c * Real.log (normPlus y)) *
          Real.exp (c * (bpzPin n y - Real.log (normPlus y))) =
            Real.exp (γ ^ 2 * q * bpzPin n y) := by
        rw [← Real.exp_add, hc]
        ring_nf
      unfold bpzWardCutWeight
      grind, abs_mul, abs_of_nonneg (mul_nonneg (hd.kt_nonneg y) (by positivity))]
  have habs : |c * (bpzPin n y - Real.log (normPlus y))| ≤ c * Real.exp (-n) := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    gcongr
  exact ((mul_le_mul h2 ((Real.abs_exp_sub_one_le (habs.trans hn1)).trans (by linarith) : |Real.exp _ - 1| ≤
      2 * (c * Real.exp (-(n : ℝ)))) (abs_nonneg _) hK0).trans_eq (by ring)).trans hn

end BPZLimitData

end DOZZ.Proofs

end
