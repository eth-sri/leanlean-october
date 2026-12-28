module

public import DOZZ.FourPoint.BPZ.WardLimitId
public import DOZZ.FourPoint.RetainedAnnuliJoint
public import DOZZ.FourPoint.BPZ.WardLimitConvA
public import DOZZ.FourPoint.BPZ.WardLimitKernel
public import DOZZ.FourPoint.BPZ.WardLimitBounds
public import DOZZ.FourPoint.BPZ.WardPsiPath
public import DOZZ.FourPoint.BPZ.WardStar
public import DOZZ.FourPoint.BPZ.WeakConv
public import DOZZ.FourPoint.BPZ.WeakConvGrid
public import DOZZ.FourPoint.Reflected.LateralCutoffCovariance
public import DOZZ.Statements.Complex.ComplexPolydisc
import DOZZ.FourPoint.BPZ.SoftUniform
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import DOZZ.FourPoint.BPZ.GammaAnalytic
public import DOZZ.FourPoint.BPZ.WardStarPrep
public import DOZZ.FourPoint.Reflected.MaximumParetoLaw
public import DOZZ.FourPoint.BPZ.WeakConvMixed
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Statements.FourPoint.FourPointSExp

@[expose] public noncomputable section

section

open MeasureTheory ProbabilityTheory Filter Topology

open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω]
  {γ q δ : ℝ} {ρ kt k₂ φ : ℂ → ℝ} {D : Set ℂ}
  {P : Measure Ω} {X : Ω → Distr} {M : Ω → Measure ℂ} {Xc : Ω → ℂ → ℝ → ℝ}

theorem bpz_rpow_neg_sub_one_mul_le {I A B q : ℝ} (hI : 0 < I) (hAI : A ≤ I) (hB0 : 0 ≤ B)
    (hBI : B ≤ I) : I ^ (-q - 1) * (A * B) ≤ I ^ (1 - q) := by
  calc _ ≤ I ^ (-q - 1 + 1 + 1) := (mul_le_mul_of_nonneg_left (mul_le_mul hAI hBI hB0 hI.le) (by positivity)).trans_eq (by grind [Real.rpow_add_one])
    _ = I ^ (1 - q) := by ring_nf

namespace BPZLimitData

theorem cutWeight_nonneg (hd : BPZLimitData γ q δ ρ kt k₂ φ D) (r : ℝ) (y : ℂ) :
    0 ≤ bpzWardCutWeight γ q r kt y := by
  unfold bpzWardCutWeight
  have := hd.kt_nonneg y
  have := Real.rpow_nonneg (bpz_normPlus_pos y).le (4 : ℝ)
  positivity

/-- The far mass dominates a multiple of the far-set chaos mass. -/
theorem far_mass_lower (hd : BPZLimitData γ q δ ρ kt k₂ φ D)
    (hp : BPZWardProb P X γ M Xc ρ k₂ D) :
    ∃ c , 0 < c ∧ ∀ᵐ ω ∂P, c * (M ω D).toReal ≤ ∫ y, (1 - ρ y) * k₂ y ∂M ω := by
  obtain ⟨c, hc, hck⟩ := hd.D_low
  refine ⟨c, hc, ?_⟩
  filter_upwards [hp.k₂_int] with ω hint
  exact bpz_integral_lower_on_set hd.D_meas hint
    (fun y => mul_nonneg (by linarith [hd.ρ_le_one y]) (hd.k₂_nonneg y))
    fun y hy => by rw [hd.D_rho y hy, sub_zero, one_mul]; grind

/-- The left integral is bounded by the cutoff part of the mixed mass. -/
theorem abs_leftInt_le (hd : BPZLimitData γ q δ ρ kt k₂ φ D) (v : ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (m : Measure ℂ) [IsFiniteMeasure m],
      |∫ x, bpzWardLeftWeight γ q n kt φ v x ∂m| ≤
        C * ∫ x, ρ x * bpzWardCutWeight γ q n kt x ∂m := by
  obtain ⟨K, hK0, hK⟩ := hd.cutWeight_bound
  obtain ⟨c, hc, hck⟩ := hd.kt_pos
  obtain ⟨Rφ, hRφ⟩ := hd.φ_compact.isCompact.isBounded.exists_norm_le
  have hf's x : max Rφ 0 < ‖x‖ → fderiv ℝ (fun x => φ x * kt x) x v = 0 := fun hx => bpz_fderiv_mul_zero_of_notMem v fun h => by
                     grind
  obtain ⟨B₁, hB₁⟩ := (hd.continuous_fderiv_apply v).bounded_above_of_compact_support (bpz_hasCompactSupport_of_ball hf's)
  set C : ℝ := max B₁ 0 / c with hCdef
  refine ⟨C, by positivity, fun n m _ => ?_⟩
  have hpt x : |bpzWardLeftWeight γ q n kt φ v x| ≤
      C * (ρ x * bpzWardCutWeight γ q n kt x) := by
    by_cases hx : x ∈ tsupport φ
    · have hkt  := lt_of_lt_of_le hc (hck x hx)
      rw [show bpzWardLeftWeight .. = fderiv ℝ (fun x => φ x * kt x) x v / kt x *
          bpzWardCutWeight γ q n kt x by
          unfold bpzWardLeftWeight bpzWardCutWeight
          field_simp, hd.rho_eq_one hx, one_mul, abs_mul, abs_of_nonneg (hd.cutWeight_nonneg ..)]
      apply mul_le_mul_of_nonneg_right _ (hd.cutWeight_nonneg ..)
      rw [abs_div, abs_of_pos hkt, div_le_div_iff₀ hkt hc]
      bound
    · unfold bpzWardLeftWeight
      rw [bpz_fderiv_mul_zero_of_notMem v hx]
      simp
      exact mul_nonneg (by positivity) (mul_nonneg (hd.ρ_nonneg x) (hd.cutWeight_nonneg ..))
  have hIρ : Integrable (fun x => _ * _) m :=
    integrable_of_bdd_finite (hd.ρ_meas.mul (hd.measurable_cutWeight n)) fun x => by
                rw [abs_mul, abs_of_nonneg (hd.ρ_nonneg x)]
                exact (hd.rho_abs_cutWeight_le hK hK0 ..).1
  rw [← integral_const_mul, ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le (hIρ.const_mul C) (Eventually.of_forall fun x => by
    simp_all)

/-- The symmetric double integral is bounded by the square of the cutoff part. -/
theorem abs_symInt_le (hd : BPZLimitData γ q δ ρ kt k₂ φ D) (v : ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (m : Measure ℂ) [IsFiniteMeasure m],
      |∫ x, ∫ y, bpzSymKer φ ρ (bpzWardCutWeight γ q n kt) (fun w => bpzLamDeriv n w v) x y ∂m ∂m|
        ≤ C * ((∫ x, ρ x * bpzWardCutWeight γ q n kt x ∂m) *
          ∫ x, ρ x * bpzWardCutWeight γ q n kt x ∂m) := by
  obtain ⟨K, hK0, hK⟩ := hd.cutWeight_bound
  obtain ⟨B, hB0, hB⟩ := hd.phi_bdd
  obtain ⟨Lφ, hLφ⟩ := hd.φ_lip
  have hδ := hd.δ_pos
  set C : ℝ := 2 * ‖v‖ * (Lφ + B / δ) with hCdef
  refine ⟨C, by positivity, fun n m _ => ?_⟩
  set w : ℂ → ℝ := fun x => ρ x * bpzWardCutWeight .. with hw
  have hw0 x : 0 ≤ w x := mul_nonneg (hd.ρ_nonneg x) (hd.cutWeight_nonneg ..)
  have hwb : ∀ x, |_| ≤ K := fun x => by
    rw [abs_of_nonneg (hw0 x)]
    have := (hd.rho_abs_cutWeight_le hK hK0 n x).1
    rwa [abs_of_nonneg (hd.cutWeight_nonneg ..)] at this
  have hwm  := hd.ρ_meas.mul (hd.measurable_cutWeight n)
  have hHm := measurable_bpzSymKer hd.phi_cont.measurable hd.ρ_meas (hd.measurable_cutWeight n)
    ((ContinuousLinearMap.apply ℝ ℝ v).continuous.measurable.comp (measurable_bpzLamDeriv n))
  have hpt x y : |bpzSymKer φ ρ (bpzWardCutWeight γ q n kt) (fun w' => bpzLamDeriv n w' v) x y|
      ≤ C * (w x * w y) := by
    have := hd.abs_symKer_le (k := bpzWardCutWeight γ q n kt) (L := fun w' => bpzLamDeriv n w' v)
      hB hLφ zero_le_two v (abs_bpzLamDeriv_apply_le n · v) x y
    simp_all [abs_of_nonneg (hd.cutWeight_nonneg ..), abs_of_nonneg (hd.cutWeight_nonneg ..)]
  have hbd x y : _
≤ C * _ := (hpt x y).trans (mul_le_mul_of_nonneg_left (mul_le_mul ((le_abs_self _).trans (hwb x))
                 ((le_abs_self _).trans (hwb y)) (hw0 y) hK0) (by positivity))
  have hIw : Integrable w m := integrable_of_bdd_finite hwm hwb
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc _ ≤ ∫ x, C * w x * ∫ y, w y ∂m ∂m := by
        refine integral_mono (bpz_integrable_inner hHm hbd).norm
          (by fun_prop) fun x => ?_
        rw [← integral_const_mul]
        refine (norm_integral_le_integral_norm _).trans (integral_mono
          (bpz_integrable_slice hHm hbd).norm (hIw.const_mul _) fun y => ?_)
        rw [Real.norm_eq_abs]
        grind
    _ = _ := by
        rw [integral_mul_const, integral_const_mul]; ring

/-- The far-region term is bounded by the product of the cutoff part and the far mass. -/
theorem abs_mixInt_le (hd : BPZLimitData γ q δ ρ kt k₂ φ D) (v : ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (m₁ m₂ : Measure ℂ) [IsFiniteMeasure m₁],
      Integrable (fun y => (1 - ρ y) * k₂ y) m₂ →
      |∫ x, bpzMixTest φ ρ (bpzWardCutWeight γ q n kt) k₂ (fun w => bpzTruncLogDeriv n w v) m₂ x
          ∂m₁| ≤ C * ((∫ x, ρ x * bpzWardCutWeight γ q n kt x ∂m₁) *
            ∫ y, (1 - ρ y) * k₂ y ∂m₂) := by
  obtain ⟨K, hK0, hK⟩ := hd.cutWeight_bound
  obtain ⟨B, hB0, hB⟩ := hd.phi_bdd
  have hδ := hd.δ_pos
  set C : ℝ := 1 * ‖v‖ / (2 * δ) * B with hCdef
  refine ⟨C, by positivity, fun n m₁ m₂ _ hint => ?_⟩
  set I₂ : ℝ := ∫ y, (1 - ρ y) * k₂ y ∂m₂
  have hpt x : |bpzMixTest φ ρ (bpzWardCutWeight γ q n kt) k₂
      (fun w => bpzTruncLogDeriv n w v) m₂ x| ≤ C * I₂ * (ρ x * bpzWardCutWeight γ q n kt x) := by
    have := hd.abs_mixTest_le (k := bpzWardCutWeight γ q n kt)
      (L := fun w => bpzTruncLogDeriv n w v) hB zero_le_one v (fun w => by
      grind [abs_bpzTruncLogDeriv_apply_le]) hint x
    rw [abs_of_nonneg (hd.cutWeight_nonneg ..)] at this
    linarith
  have hIw : Integrable (fun x => _ * _) m₁ :=
    integrable_of_bdd_finite (hd.ρ_meas.mul (hd.measurable_cutWeight n)) fun x => by
                rw [abs_mul, abs_of_nonneg (hd.ρ_nonneg x)]
                exact (hd.rho_abs_cutWeight_le hK hK0 ..).1
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hIw.const_mul (C * I₂))
    (Eventually.of_forall fun x => by simp_all)).trans (le_of_eq ?_)
  rw [integral_const_mul]
  ring

end BPZLimitData

end DOZZ.Proofs

end

section

open MeasureTheory ProbabilityTheory Filter Topology

open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω]
  {γ q δ : ℝ} {ρ kt k₂ φ : ℂ → ℝ} {D : Set ℂ}
  {P : Measure Ω} {X : Ω → Distr} {M : Ω → Measure ℂ} {Xc : Ω → ℂ → ℝ → ℝ}

namespace BPZLimitData

theorem measurable_mixTest_joint (hd : BPZLimitData γ q δ ρ kt k₂ φ D)
    (hp : BPZWardProb P X γ M Xc ρ k₂ D) {k L : ℂ → ℝ} (hk : Measurable k)
    (hL : Measurable L) :
    Measurable  fun p : Ω × ℂ => bpzMixTest φ ρ k k₂ L (M p.1) p.2  := measurable_integral_finite_family  (g := fun x y => (1 - ρ y) * k₂ y * (φ x * k x * L _)) hp.hMm hp.hM.1 (((measurable_const.sub (hd.ρ_meas.comp measurable_snd)).mul
                                                                     (hd.k₂_meas.comp measurable_snd)).mul
                                                                     (((hd.phi_cont.measurable.comp measurable_fst).mul (hk.comp measurable_fst)).mul
                                                                       (by fun_prop)))

/-- **The Ward identity in the limit.** -/
theorem ward_limit (hd : BPZLimitData γ q δ ρ kt k₂ φ D) (hp : BPZWardProb P X γ M Xc ρ k₂ D)
    (v : ℂ) :
    ∫ ω, (∫ y, ρ y * k₂ y ∂M ω + ∫ y, (1 - ρ y) * k₂ y ∂M ω) ^ (-q) *
        ∫ x, fderiv ℝ (fun x => φ x * kt x) x v * normPlus x ^ (4 + γ ^ 2 * q) ∂M ω ∂P =
      ∫ ω, q * ((∫ y, ρ y * k₂ y ∂M ω + ∫ y, (1 - ρ y) * k₂ y ∂M ω) ^ (-q - 1) *
        (γ ^ 2 * ( ∫ x, ∫ y, bpzSymKer φ ρ k₂ (bpzKern v) x y ∂M ω ∂M ω  +
          ∫ x, bpzMixTest φ ρ k₂ k₂ (bpzKern v) (M ω) x ∂M ω))) ∂P := by
  have  := hp.hX.1
  have hμ := bpzWeakConv_gmc P X hp.hX hd.γ_pos hp.γ2 M hp.hM hp.hMm Xc hp.hXc
  have hq0 : 0 ≤ q := le_trans zero_le_one hd.q_ge
  set μ : ℕ → Ω → Measure ℂ := fun n => bpzCutChaos P Xc γ n with hμdef
  set k₁ : ℕ → ℂ → ℝ := fun n => bpzWardCutWeight γ q n kt with hk₁
  -- the random variables
  set A : ℕ → Ω → ℝ := fun n ω => ∫ y, ρ y * k₁ n y ∂μ n ω with hA
  set I₂ : Ω → ℝ := fun ω => ∫ y, (1 - ρ y) * k₂ y ∂M ω with hI₂
  set Lw : ℕ → Ω → ℝ := fun n ω => ∫ x, bpzWardLeftWeight γ q n kt φ v x ∂μ n ω with hLw
  set S : ℕ → Ω → ℝ := fun n ω => ∫ x, ∫ y, bpzSymKer φ ρ (k₁ n) (fun w => bpzLamDeriv n w v) x y
    ∂μ n ω ∂μ n ω with hS
  set Mx : ℕ → Ω → ℝ := fun n ω => ∫ x, bpzMixTest φ ρ (k₁ n) k₂
    (fun w => bpzTruncLogDeriv n w v) (M ω) x ∂μ n ω with hMx
  -- measurability
  have hAm n : Measurable (A n) := (measurable_integral_measure (hd.ρ_meas.mul (hd.measurable_cutWeight n))).comp (hμ.meas n)
  have hI₂m : Measurable I₂ :=
    (measurable_integral_measure ((measurable_const.sub hd.ρ_meas).mul hd.k₂_meas)).comp hp.hMm
  have hLwm : ∀ n, Measurable (Lw n) := by
    intro n
    refine (measurable_integral_measure ?_).comp (hμ.meas n)
    exact ((hd.continuous_fderiv_apply v).measurable.mul (bpz_measurable_normPlus.pow_const _)).mul
      (Real.measurable_exp.comp ((continuous_bpzPin _).measurable.const_mul _))
  have hLm (n : ℕ) : Measurable fun w => bpzLamDeriv n w v := (ContinuousLinearMap.apply ℝ ℝ v).continuous.measurable.comp (measurable_bpzLamDeriv n)
  have hTm (n : ℕ) : Measurable fun w => bpzTruncLogDeriv n w v := (ContinuousLinearMap.apply ℝ ℝ v).continuous.measurable.comp (measurable_bpzTruncLogDeriv n)
  have hSm n : Measurable (S n) := bpz_measurable_double_integral (hμ.meas n) (hμ.fin n) (hμ.meas n) (hμ.fin n) _
                 (measurable_bpzSymKer hd.phi_cont.measurable hd.ρ_meas (hd.measurable_cutWeight n) (hLm n))
  have hMxm n : Measurable (Mx n) := BPZWeakConv.measurable_integral_random (hμ.meas n) (hμ.fin n)
                  (hd.measurable_mixTest_joint hp (hd.measurable_cutWeight n) (hTm n))
  -- convergences
  have hIconv  :=
    bpz_tendstoInMeasure_add (fun n => (hAm n).aestronglyMeasurable)
      (fun _ => hI₂m.aestronglyMeasurable) (hd.conv_cut hp)
      (tendstoInMeasure_of_tendsto_ae (fun _ => hI₂m.aestronglyMeasurable)
        (Eventually.of_forall fun _ => tendsto_const_nhds))
  have hLconv := hd.conv_left hp v
  have hSMconv  :=
    bpz_tendstoInMeasure_add (fun n => (hSm n).aestronglyMeasurable)
      (fun n => (hMxm n).aestronglyMeasurable) (hd.conv_sym hp v) (hd.conv_mix hp v)
  -- positivity of the limit mass
  obtain ⟨c, hc, hlow⟩ := hd.far_mass_lower hp
  have hDpos := bpzWard_far_mass_pos hp hd.D_meas
  have hA0 n ω : 0 ≤ A n ω := integral_nonneg fun y =>
mul_nonneg (hd.ρ_nonneg y) (hd.cutWeight_nonneg n y)
  have hρk0 ω : 0 ≤ ∫ y, ρ y * k₂ y ∂M ω := integral_nonneg fun y =>
mul_nonneg (hd.ρ_nonneg y) (hd.k₂_nonneg y)
  have hpos₀ : ∀ᵐ ω ∂P, 0 < ∫ y, ρ y * k₂ y ∂M ω + I₂ ω := by
    filter_upwards [hlow, hDpos] with ω h1 h2
    have := hρk0 ω
    nlinarith [mul_pos hc h2]
  -- the integrands
  obtain ⟨CL, hCL0, hCL⟩ := hd.abs_leftInt_le v
  obtain ⟨CS, hCS0, hCS⟩ := hd.abs_symInt_le v
  obtain ⟨CM, hCM0, hCM⟩ := hd.abs_mixInt_le v
  set Cd : ℝ := CL + q * γ ^ 2 * (CS + CM) with hCd
  set Bd : Ω → ℝ := fun ω => Cd * (c * (M ω D).toReal) ^ (-(q - 1)) with hBd
  have hBdint  :=
    (bpzWard_integrable_rpow_neg hp hd.D_meas (((Measure.measurable_coe hd.D_meas).comp hp.hMm).ennreal_toReal.const_mul c).aestronglyMeasurable hc
      (by simp) (p := q - 1) (by linarith [hd.q_ge])).const_mul Cd
  have hgood : ∀ᵐ ω ∂P, ∀ n : ℕ, 0 < c * (M ω D).toReal ∧
      c * (M ω D).toReal ≤ A n ω + I₂ ω ∧ Integrable (fun y => (1 - ρ y) * k₂ y) (M ω) := by
    filter_upwards [hlow, hDpos, hp.k₂_int] with ω h1 h2 h3 n
    grind [mul_pos]
  have hpow : ∀ {I Y : ℝ}, 0 < Y → Y ≤ I → I ^ (1 - q) ≤ Y ^ (-(q - 1)) := by
    intro I Y hY hYI
    rw [show -(q - 1) = 1 - q by ring]
    grind [Real.rpow_le_rpow_of_nonpos, hd.q_ge]
  have hZb : ∀ n : ℕ, ∀ᵐ ω ∂P, |(A n ω + I₂ ω) ^ (-q) * Lw n ω| ≤ Bd ω := by
    intro n
    filter_upwards [hgood] with ω hω
    obtain ⟨hY, hYI, -⟩ := hω n
    have hI  := lt_of_lt_of_le hY hYI
    have := hμ.fin n ω
    have hL := hCL n (μ n ω)
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have h1 : A n ω ≤ A n ω + I₂ ω := by
      have : 0 ≤ I₂ ω := integral_nonneg fun y =>
        mul_nonneg (by linarith [hd.ρ_le_one y]) (hd.k₂_nonneg y)
      linarith
    exact (((mul_le_mul_of_nonneg_left hL (by positivity)).trans_eq (by ring)).trans (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ((Real.rpow_add_one hI.ne' _).symm.trans (by ring_nf))) hCL0)).trans ((mul_le_mul_of_nonneg_left (hpow hY hYI) hCL0).trans (by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have : 0 ≤ q * γ ^ 2 * (CS + CM) := by positivity
    linarith))
  have hWb : ∀ n : ℕ, ∀ᵐ ω ∂P,
      |q * ((A n ω + I₂ ω) ^ (-q - 1) * (γ ^ 2 * (S n ω + Mx n ω)))| ≤ Bd ω := by
    intro n
    filter_upwards [hgood] with ω hω
    obtain ⟨hY, hYI, hint⟩ := hω n
    have hI  := lt_of_lt_of_le hY hYI
    have := hμ.fin n ω
    have hI₂0 : 0 ≤ I₂ ω := integral_nonneg fun y =>
      mul_nonneg (by linarith [hd.ρ_le_one y]) (hd.k₂_nonneg y)
    have hSb := hCS n (μ n ω)
    have hMb := hCM n (μ n ω) (M ω) hint
    have hSM  :=
      (abs_add_le _ _).trans (add_le_add hSb hMb)
    have hIp : 0 ≤ (A n ω + I₂ ω) ^ (-q - 1) := Real.rpow_nonneg hI.le _
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hq0, abs_of_nonneg hIp,
      abs_of_nonneg (sq_nonneg γ)]
    calc _
        ≤ q * ((A n ω + I₂ ω) ^ (-q - 1) * (γ ^ 2 * (CS * (A n ω * A n ω) +
            CM * (A n ω * I₂ ω)))) := by gcongr
      _ = q * γ ^ 2 * (CS * ((A n ω + I₂ ω) ^ (-q - 1) * (A n ω * A n ω)) +
            CM * ((A n ω + I₂ ω) ^ (-q - 1) * (A n ω * I₂ ω))) := by ring
      _ ≤ q * γ ^ 2 * (CS * (A n ω + I₂ ω) ^ (1 - q) + CM * (A n ω + I₂ ω) ^ (1 - q)) := by
          gcongr
          · apply bpz_rpow_neg_sub_one_mul_le <;> grind
          grind [bpz_rpow_neg_sub_one_mul_le]
      _ = q * γ ^ 2 * (CS + CM) * (A n ω + I₂ ω) ^ (1 - q) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (hpow hY hYI) (by positivity)).trans (by
            grind [mul_le_mul_of_nonneg_right, Real.rpow_nonneg])
  -- equal expectations along the sequence
  exact tendsto_nhds_unique (bpz_tendsto_integral_of_tendstoInMeasure (fun n => Measurable.aestronglyMeasurable (by fun_prop)) (bpz_tendstoInMeasure_map₂ (fun n => ((hAm n).add hI₂m).aestronglyMeasurable)
                                                                                                                   (fun n => (hLwm n).aestronglyMeasurable) hIconv hLconv (fun a b => a ^ (-q) * b)
                                                                                                                   (by fun_prop)
                                                                                                                   (hpos₀.mono fun ω h => (continuousAt_fst.rpow_const (Or.inl h.ne')).mul continuousAt_snd)) hBdint hZb)
          ((bpz_tendsto_integral_of_tendstoInMeasure (fun n => Measurable.aestronglyMeasurable (by fun_prop)) (bpz_tendstoInMeasure_map₂ (fun n => ((hAm n).add hI₂m).aestronglyMeasurable)
                                                                                                  (fun n => ((hSm n).add (hMxm n)).aestronglyMeasurable) hIconv hSMconv
                                                                                                  (fun a b => q * (a ^ (-q - 1) * (γ ^ 2 * b)))
                                                                                                  (by fun_prop)
                                                                                                  (hpos₀.mono fun ω h => by
                                                                                                    show ContinuousAt (fun p : ℝ × ℝ => q * (p.1 ^ (-q - 1) * (γ ^ 2 * p.2))) _
                                                                                                    exact continuousAt_const.mul ((continuousAt_fst.rpow_const (Or.inl h.ne')).mul
                                                                                                      (continuousAt_const.mul continuousAt_snd)))) hBdint hWb).congr'
            ((show ∀ᶠ n in atTop, ∫ ω, (A n ω + I₂ ω) ^ (-q) * Lw n ω ∂P =
      ∫ ω, q * ((A n ω + I₂ ω) ^ (-q - 1) * (γ ^ 2 * (S n ω + Mx n ω))) ∂P by
      filter_upwards [hd.eventually_wardData] with n hn
      exact hd.cutoff_identity_sym hp v hn).mono fun _ hn => hn.symm))

end BPZLimitData

end DOZZ.Proofs

end

section

open MeasureTheory ProbabilityTheory Filter Topology

open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω]
  {γ q δ : ℝ} {ρ kt k₂ φ : ℂ → ℝ} {D : Set ℂ}
  {P : Measure Ω} {X : Ω → Distr} {M : Ω → Measure ℂ} {Xc : Ω → ℂ → ℝ → ℝ}

namespace BPZLimitData

/-- The difference-quotient kernel is bounded by `Lip(φ)|v|/2` times the weights. -/
theorem abs_diffKer_le (hd : BPZLimitData γ q δ ρ kt k₂ φ D) {Lφ : ℝ≥0} (hLφ : LipschitzWith Lφ φ)
    (v x y : ℂ) :
    |(φ x - φ y) * (k₂ x * k₂ y) * bpzKern v (x - y) / 2| ≤
      Lφ * ‖v‖ / 2 * (k₂ x * k₂ y) := by
  have hk  := mul_nonneg (hd.k₂_nonneg x) (hd.k₂_nonneg y)
  rcases eq_or_ne x y with rfl | hxy
  · simp only [sub_self, zero_mul, zero_div, abs_zero]; positivity
  have hxy'  := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hlip : |φ x - φ y| ≤ Lφ * ‖x - y‖ := by
    rw [← Real.dist_eq, ← dist_eq_norm]; exact hLφ.dist_le_mul ..
  rw [abs_div, abs_two, abs_mul, abs_mul, abs_of_nonneg hk]
  calc _
      ≤  Lφ * ‖x - y‖  * (k₂ x * k₂ y) * (‖v‖ / ‖x - y‖) / 2 := by
        gcongr
        exact abs_bpzKern_le ..
    _ = _ := by field_simp

/-- Pathwise: the two antisymmetrized limit terms combine into the difference-quotient kernel. -/
theorem sym_add_mix_eq (hd : BPZLimitData γ q δ ρ kt k₂ φ D) (v : ℂ) {m : Measure ℂ}
    [IsFiniteMeasure m] (hk₂ : Integrable k₂ m) :
     ∫ x, ∫ y, bpzSymKer φ ρ k₂ (bpzKern v) x y ∂m ∂m  +
        ∫ x, bpzMixTest φ ρ k₂ k₂ (bpzKern v) m x ∂m =
      ∫ x, ∫ y, (φ x - φ y) * (k₂ x * k₂ y) * bpzKern v (x - y) / 2 ∂m ∂m := by
  obtain ⟨K, hK0, hK⟩ := hd.cutWeight_bound
  obtain ⟨B, hB0, hB⟩ := hd.phi_bdd
  obtain ⟨Lφ, hLφ⟩ := hd.φ_lip
  have hδ := hd.δ_pos
  have hk₂m := hd.k₂_meas
  have hφm := hd.phi_cont.measurable
  have hKm := measurable_bpzKern v
  have hρk x  := (hd.rho_abs_cutWeight_le hK hK0 0 x).2
  -- the three kernels as functions on the product
  set S : ℂ → ℂ → ℝ := bpzSymKer φ ρ k₂ _ with hSdef
  set F : ℂ → ℂ → ℝ := fun x y => (1 - ρ y) * k₂ y * (φ x * k₂ x * bpzKern v (x - y)) with hF
  set G : ℂ → ℂ → ℝ := fun x y => (φ x - φ y) * (k₂ x * k₂ y) * bpzKern v (x - y) / 2 with hG
  have hSi : Integrable (fun p  => S p.1 p.2) (m.prod m) := by
    have hb x y : |S x y| ≤ 2 * ‖v‖ * (Lφ + B / δ) * (K * K) := by
      refine (hd.abs_symKer_le hB hLφ zero_le_two v (fun w => (abs_bpzKern_le ..).trans
        (div_le_div_of_nonneg_right (by linarith [norm_nonneg v]) (norm_nonneg w))) x y).trans ?_
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hρk x) (hρk y)
        (mul_nonneg (hd.ρ_nonneg y) (abs_nonneg _)) hK0) (by positivity)
    exact bpz_integrable_prod_of_bdd (measurable_bpzSymKer hφm hd.ρ_meas hk₂m hKm) hb
  have hFi : Integrable (fun p  => F p.1 p.2) (m.prod m) := by
    refine ((integrable_const (1 : ℝ)).mul_prod hk₂).const_mul (1 * ‖v‖ / (2 * δ) * B * K)
      |>.mono' (((measurable_const.sub (hd.ρ_meas.comp measurable_snd)).mul (hk₂m.comp measurable_snd)).mul
                  (by fun_prop)).aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs]
    refine (hd.abs_mixIntegrand_le hB zero_le_one v  
    (fun w => by grind [abs_bpzKern_le]) hρk p.1 p.2).trans ?_
    exact (mul_le_mul_of_nonneg_left (by have := hd.ρ_nonneg p.2; have := hd.k₂_nonneg p.2; nlinarith) (by positivity)).trans_eq (by ring)
  have hmix : ∫ x, bpzMixTest φ ρ k₂ k₂ _ m x ∂m = ∫ x, ∫ y, F .. ∂m ∂m := rfl
  rw [hmix, bpz_integral_integral_symm (F := F) hFi]
  have hFs : Integrable (fun p : ℂ × ℂ => (_ + F p.2 p.1) / 2) _ :=
    (hFi.add hFi.swap).div_const 2
  rw [← integral_prod _ hSi,
    ← integral_prod _ hFs,
    ← integral_prod (fun p  => G p.1 p.2) (((hk₂.mul_prod hk₂).const_mul _).mono' (by fun_prop)
                                             (Eventually.of_forall fun p => by
                                               rw [Real.norm_eq_abs]; exact hd.abs_diffKer_le hLφ v p.1 p.2)), ← integral_add hSi hFs]
  congr 1
  funext p
  simp only [hSdef, hF, hG, bpzSymKer]
  rw [show p.2 - p.1 = -(p.1 - p.2) by ring, bpzKern_neg]
  ring

/-- **The Ward identity in the limit, without the auxiliary cutoff.** -/
theorem ward_limit_clean (hd : BPZLimitData γ q δ ρ kt k₂ φ D)
    (hp : BPZWardProb P X γ M Xc ρ k₂ D) (v : ℂ) :
    ∫ ω, (∫ x, k₂ x ∂M ω) ^ (-q) *
        ∫ x, fderiv ℝ (fun x => φ x * kt x) x v * normPlus x ^ (4 + γ ^ 2 * q) ∂M ω ∂P =
      ∫ ω, q * ((∫ x, k₂ x ∂M ω) ^ (-q - 1) *
        (γ ^ 2 * ∫ x, ∫ y, (φ x - φ y) * (k₂ x * k₂ y) * bpzKern v (x - y) / 2 ∂M ω ∂M ω))
        ∂P := by
  obtain ⟨K, hK0, hK⟩ := hd.cutWeight_bound
  have hgood : ∀ᵐ ω ∂P, Integrable k₂ (M ω) ∧
      ∫ y, ρ y * k₂ y ∂M ω + ∫ y, (1 - ρ y) * k₂ y ∂M ω = ∫ x, k₂ x ∂M ω := by
    filter_upwards [hp.k₂_int] with ω hω
    have := hp.hM.1 ω
    have h1 : Integrable (fun y => _ * _) (M ω) :=
      integrable_of_bdd_finite (hd.ρ_meas.mul hd.k₂_meas) fun y => by
                       rw [abs_mul, abs_of_nonneg (hd.ρ_nonneg y)]
                       exact (hd.rho_abs_cutWeight_le hK hK0 0 y).2
    have hsum : Integrable (fun y => _ + _ * k₂ y) _ := h1.add hω
    rw [show (fun y => ρ y * k₂ y + (1 - ρ y) * k₂ y) = k₂ by grind] at hsum
    refine ⟨hsum, ?_⟩
    rw [← integral_add h1 hω]
    ring_nf
  exact (Eq.trans (by
  refine integral_congr_ae ?_
  filter_upwards [hgood] with ω hω
  grind) (hd.ward_limit hp v)).trans (by
          refine integral_congr_ae ?_
          filter_upwards [hgood] with ω hω
          have := hp.hM.1 ω
          rw [hω.2, hd.sym_add_mix_eq v hω.1])

end BPZLimitData

end DOZZ.Proofs

end

section

open MeasureTheory ProbabilityTheory Filter Topology

open scoped ENNReal NNReal

namespace DOZZ.Proofs

/-- The open region where the degenerate four-point weight is smooth and positive. -/
def bpzRegular (z : ℂ) : Set ℂ := {x | x ≠ 0 ∧ x ≠ 1 ∧ x ≠ z}

theorem bpz_contDiffAt_norm_sub_rpow {c x : ℂ} (hx : x ≠ c) (p : ℝ) :
    ContDiffAt ℝ 1 (fun y => ‖y - c‖ ^ p) x := ((contDiffAt_norm ℝ (sub_ne_zero.mpr hx)).comp x (contDiffAt_id.sub contDiffAt_const)).rpow_const_of_ne (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx))

variable {γ χ α₁ α₂ α₃ : ℝ}

theorem bpzTildeWeight_contDiffAt {z x : ℂ} (hx : x ∈ bpzRegular z) :
    ContDiffAt ℝ 1 (bpzTildeWeight γ χ α₁ α₂ z) x := by
  obtain ⟨h0, h1, hz⟩ := hx
  exact ((bpz_contDiffAt_norm_sub_rpow hz _).mul (by simpa using bpz_contDiffAt_norm_sub_rpow  h0 (-(γ * α₁)))).mul (bpz_contDiffAt_norm_sub_rpow h1 _)

theorem bpzTildeWeight_nonneg (z x : ℂ) : 0 ≤ bpzTildeWeight γ χ α₁ α₂ z x := by
  unfold bpzTildeWeight
  positivity

theorem bpzSoftWeight_zero_eq (z x : ℂ) :
    bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x =
      bpzTildeWeight γ χ α₁ α₂ z x * normPlus x ^ (γ * (α₁ + α₂ + α₃ - χ)) := by
  unfold bpzSoftWeight bpzBaseWeight bpzTildeWeight
  have hn : (Complex.normSq (x - z) + (0 : ℝ) ^ 2) ^ (γ * χ / 2) = ‖x - z‖ ^ (γ * χ) := by
    rw [show  (0 : ℝ) ^ 2  = 0 by norm_num, add_zero, Complex.normSq_eq_norm_sq,
      ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    ring_nf
  grind

/-- The auxiliary cutoff: `1` within `2δ` of `K`, `0` beyond `3δ`, linear in between. -/
def bpzRhoCut (K : Set ℂ) (δ : ℝ) (y : ℂ) : ℝ :=
  max 0 (min 1 ((3 * δ - Metric.infDist y K) / δ))

theorem continuous_bpzRhoCut (K : Set ℂ) (δ : ℝ) : Continuous (bpzRhoCut K δ) := by
  unfold bpzRhoCut
  fun_prop

/-- The degenerate four-point weight is almost surely integrable against the chaos. -/
theorem bpz_fourPoint_integrable_ae {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (hX : IsEquatorGFF P X) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ)
    (hM : IsGMCOf P X γ M) (hχ : 0 < χ) (hα₁ : α₁ < Q γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ)
    {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    ∀ᵐ ω ∂P, Integrable (bpzSoftWeight γ χ α₁ α₂ α₃ 0 z) (M ω) := by
  filter_upwards [bpzMass_lt_top_ae P X hX hγ hγ2 M hM hχ hα₁ hα₂ hα₃ 0 z hz0 hz1] with ω hω
  refine ⟨(measurable_bpzSoftWeight ..).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall (bpzSoftWeight_nonneg 0 z))]
  assumption

/-- The probabilistic data of the cutoff Ward identity for the degenerate four-point weight. -/
theorem bpz_fourPoint_wardProb {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ)
    (hM : IsGMCOf P X γ M) (hMm : Measurable M) (Xc : Ω → ℂ → ℝ → ℝ)
    (hXc : IsCircleAverage P X Xc) (hχ : 0 < χ) (hα₁ : α₁ < Q γ) (hα₂ : α₂ < Q γ)
    (hα₃ : α₃ < Q γ) {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) {ρ : ℂ → ℝ} (hρm : Measurable ρ)
    (hρ0 : ∀ y, 0 ≤ ρ y) (hρ1 : ∀ y, ρ y ≤ 1) (R : ℝ) :
    BPZWardProb P X γ M Xc ρ (bpzSoftWeight γ χ α₁ α₂ α₃ 0 z) (bpzFarBall R) where
  hX := hX
  γ2 := hγ2
  hM := hM
  hMm := hMm
  hXc := hXc
  k₂_int := by
    filter_upwards [bpz_fourPoint_integrable_ae P X hX hγ hγ2 M hM hχ hα₁ hα₂ hα₃ hz0 hz1]
      with ω hω
    refine hω.mono'  (by fun_prop)  (Eventually.of_forall fun y => ?_)
    have hk := bpzSoftWeight_nonneg (γ := γ) (χ := χ) (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) 0 z y
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by grind) hk)]
    have := hρ0 y
    nlinarith
  D_neg :=  bpz_farBall_negMoment_lt_top P X hX hγ hγ2 M hM R 

/-- **The Ward identity for the degenerate four-point weight.** -/
theorem bpz_fourPoint_ward {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ)
    (hM : IsGMCOf P X γ M) (hMm : Measurable M) (hχ : 0 < χ) (hα₁ : α₁ < Q γ)
    (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) (hs : 0 ≤ fourPointSExp γ (-χ) α₁ α₂ α₃)
    {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) {φ : ℂ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) (hφU : tsupport φ ⊆ bpzRegular z) (v : ℂ) :
    ∫ ω, (∫ x, bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x ∂M ω) ^ (-(fourPointSExp γ (-χ) α₁ α₂ α₃ + 1)) *
        ∫ x, fderiv ℝ (fun x => φ x * bpzTildeWeight γ χ α₁ α₂ z x) x v *
          normPlus x ^ (γ * (α₁ + α₂ + α₃ - χ)) ∂M ω ∂P =
      ∫ ω, (fourPointSExp γ (-χ) α₁ α₂ α₃ + 1) *
        ((∫ x, bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x ∂M ω) ^
          (-(fourPointSExp γ (-χ) α₁ α₂ α₃ + 1) - 1) *
        (γ ^ 2 * ∫ x, ∫ y, (φ x - φ y) * (bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x *
          bpzSoftWeight γ χ α₁ α₂ α₃ 0 z y) * bpzKern v (x - y) / 2 ∂M ω ∂M ω)) ∂P := by
  set q : ℝ := fourPointSExp γ _ α₁ α₂ α₃ + 1 with hqdef
  have hq : 4 + γ ^ 2 * (fourPointSExp γ (-χ) α₁ α₂ α₃ + 1) = γ * (α₁ + α₂ + α₃ - χ) := by
      unfold fourPointSExp Q
      grind
  rw [← hqdef] at hq
  obtain ⟨Xc, hXc, -⟩ := hM.2
  obtain ⟨δ, ρ, R, hR0, hzR, hd⟩ :=  show ∃ (δ : ℝ) (ρ : ℂ → ℝ) (R : ℝ), 0 ≤ R ∧ ‖z‖ ≤ R ∧ BPZLimitData γ q δ ρ (bpzTildeWeight γ χ α₁ α₂ z) (bpzSoftWeight γ χ α₁ α₂ α₃ 0 z) φ (bpzFarBall R) by
      set U := bpzRegular z with hU
      set kt := bpzTildeWeight γ χ α₁ α₂ z with hkt
      set p₀ : ℂ := ((‖z‖ + 2 : ℝ) : ℂ) with hp₀
      have hp₀n : ‖p₀‖ = ‖z‖ + 2 := by
        rw [hp₀, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      set K : Set ℂ := tsupport φ ∪ {p₀} with hK
      have hKc : IsCompact K := hφc.isCompact.union isCompact_singleton
      have hKU : K ⊆ U := Set.union_subset hφU (Set.singleton_subset_iff.mpr (by
          refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
          · grind [norm_zero, norm_nonneg]
          · grind [norm_one, norm_nonneg]
          grind))
      have hKne : K.Nonempty := ⟨p₀, Or.inr rfl⟩
      obtain ⟨δ₀, hδ₀, hsub⟩ := hKc.exists_cthickening_subset_open (show IsOpen (bpzRegular z) by
          rw [show bpzRegular z = {x | x ≠ 0} ∩ ({x | x ≠ 1} ∩ {x | x ≠ z}) by rfl]
          exact isOpen_ne.inter (isOpen_ne.inter isOpen_ne)) hKU
      set δ : ℝ := δ₀ / 3 with hδdef
      have hδ : 0 < δ := by positivity
      set ρ : ℂ → ℝ := bpzRhoCut K δ with hρ
      set L : Set ℂ := Metric.cthickening (3 * δ) K with hL
      have hLc : IsCompact L := hKc.cthickening
      have hLU : L ⊆ U := by grind
      have hρL : ∀ y, ρ y ≠ 0 → y ∈ L := fun y =>  show ∀ (hy : bpzRhoCut K δ y ≠ 0), y ∈ Metric.cthickening _ K by
          intro hy
          have hlt : Metric.infDist y K < 3 * δ := by
            simp_all [bpzRhoCut]
          obtain ⟨x, hxK, hxy⟩ := (Metric.infDist_lt_iff hKne).mp hlt
          grind [Metric.mem_cthickening_of_dist_le] 
      obtain ⟨RL, hRL⟩ := hLc.isBounded.exists_norm_le
      set R : ℝ := max (max RL ‖z‖) 0 + 1 with hR
      have hR0 : 0 ≤ R := by positivity
      have hRL' : RL < R := by
        grind
      have hzR : ‖z‖ ≤ R := by
        grind
      have hktc : ContinuousOn kt U := fun x hx =>
        (bpzTildeWeight_contDiffAt hx).continuousAt.continuousWithinAt
      obtain ⟨B, hB⟩ := hLc.exists_bound_of_continuousOn (hktc.mono hLU)
      obtain ⟨x₀, hx₀K, hx₀min⟩ := hKc.exists_isMinOn hKne (hktc.mono hKU)
      obtain ⟨c, hc, hck⟩ := bpzSoftWeight_ge_on_farBall    
         R hR0
      exact ⟨δ, ρ, R, hR0, hzR, {
                             γ_pos := hγ
                             q_ge :=  by linarith 
                             δ_pos := hδ
                             ρ_meas := (continuous_bpzRhoCut K δ).measurable
                             ρ_nonneg :=  fun y => le_max_left _ _ 
                             ρ_le_one :=  fun y => max_le zero_le_one (by simp) 
                             ρ_bdd := ⟨RL, fun y hy => by
                               grind⟩
                             kt_meas := (show Measurable (bpzTildeWeight γ χ α₁ α₂ z) by
          unfold bpzTildeWeight
          fun_prop)
                             kt_nonneg := bpzTildeWeight_nonneg z
                             kt_bdd := ⟨B, fun y hy => by
                               grind [Real.norm_eq_abs]⟩
                             ρkt_cont := by
                               rw [continuous_iff_continuousAt]
                               intro x
                               by_cases hx : x ∈ U
                               · exact (continuous_bpzRhoCut K δ).continuousAt.mul
                                   (bpzTildeWeight_contDiffAt hx).continuousAt
                               · exact continuousAt_const.congr (show (fun y => ρ y * kt y) =ᶠ[𝓝 x] fun _ => 0 by
                                     filter_upwards [hLc.isClosed.isOpen_compl.mem_nhds fun h => hx (hLU h)] with y hy
                                     grind).symm
                             k₂_eq := fun y => by rw [bpzSoftWeight_zero_eq, hq]
                             f_C1 := by
                               rw [contDiff_iff_contDiffAt]
                               intro x
                               by_cases hx : x ∈ U
                               · exact hφ.contDiffAt.mul (bpzTildeWeight_contDiffAt hx)
                               · exact contDiffAt_const.congr_of_eventuallyEq (by
                                     filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds fun h => hx (hφU h)] with y hy
                                     rw [image_eq_zero_of_notMem_tsupport hy, zero_mul])
                             φ_compact := hφc
                             φ_lip := by
                               grind [ContDiff.lipschitzWith_of_hasCompactSupport, one_ne_zero]
                             kt_pos := ⟨kt x₀, show 0 < bpzTildeWeight γ χ α₁ α₂ z x₀ by
          obtain ⟨h0, h1, hz⟩ :=  hKU hx₀K 
          unfold bpzTildeWeight
          have a := Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hz)) (γ * χ)
          have c := Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h1)) (-(γ * α₂))
          positivity, fun x hx => hx₀min (Or.inl hx)⟩
                             sep := fun x hx y => (show ∀ (hy : bpzRhoCut K δ y < 1), 2 * δ ≤ ‖x - y‖ by
          have hx : x ∈ K :=  Or.inl hx 
          intro hy
          have h : 2 * δ < Metric.infDist y K := by
            by_contra h
            push Not at h
            rw [show bpzRhoCut K δ y = 1 by
                unfold bpzRhoCut
                have : 1 ≤ (3 * δ - Metric.infDist y K) / δ := by
                  rw [le_div_iff₀ hδ]; linarith
                grind] at hy
            grind
          have := Metric.infDist_le_dist_of_mem (x := y) hx
          grind [dist_eq_norm, norm_sub_rev])
                             D_meas := bpzFarBall_measurableSet R
                             D_rho := fun y hy => by
                               by_contra h
                               have h1 := hRL y (hρL y h)
                               have h2 : R + 3 ≤ ‖y‖ := by
                                   unfold bpzFarBall at hy
                                   rw [Metric.mem_ball, dist_eq_norm] at hy
                                   have h1 := norm_sub_norm_le ( (R + 4 : ℝ)  : ℂ) y
                                   grind [norm_sub_rev, Complex.norm_real, Real.norm_eq_abs, abs_of_pos]
                               linarith
                             D_low := ⟨c, hc,  hck z hzR 0 le_rfl zero_le_one ⟩
                             D_bdd := by
                               obtain ⟨Rd, hRd⟩ := (bpzFarBall_bounded R).exists_norm_le
                               exact ⟨Rd, hRd⟩ }⟩ 
  have h := hd.ward_limit_clean (bpz_fourPoint_wardProb P X hX hγ hγ2 M hM hMm Xc hXc hχ hα₁ hα₂ hα₃ hz0 hz1
                        hd.ρ_meas hd.ρ_nonneg hd.ρ_le_one R) v
  grind

end DOZZ.Proofs

end
