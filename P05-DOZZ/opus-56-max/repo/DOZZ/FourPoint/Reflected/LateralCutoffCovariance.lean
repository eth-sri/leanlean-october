module

public import DOZZ.GMC.SharpMoments.SeibergWeight
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.GMC.SharpMoments.SeibergMoment
public import DOZZ.GMC.SharpMoments.SeibergPieces
public import DOZZ.GMC.SharpMoments.MomentRange
public import DOZZ.Statements.FourPoint.FourPointT
public import DOZZ.GMC.Moments.ExactScaleBallMass
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.FourPoint.FourPointSExp
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import DOZZ.Brownian.ReflectionRLimit
import Mathlib.Tactic
public import DOZZ.Brownian.Lateral.CircleRegularization
public import DOZZ.Brownian.Lateral.CircleProjection
public import DOZZ.GFFStructure.CircleVersion
public import DOZZ.GFFStructure.GaussianClosure
public import DOZZ.GMC.FieldGaussianCommonScalar

@[expose] public noncomputable section

section

open MeasureTheory

open scoped ENNReal NNReal

namespace DOZZ.Proofs

/-- The `z`-independent factor of the degenerate four-point weight. -/
def bpzBaseWeight (γ χ α₁ α₂ α₃ : ℝ) (x : ℂ) : ℝ :=
  ‖x‖ ^ (-(γ * α₁)) * ‖x - 1‖ ^ (-(γ * α₂)) * normPlus x ^ (γ * (α₁ + α₂ + α₃ - χ))

/-- The degenerate four-point weight with the degenerate root softened at scale `ε`. At
`ε = 0` it is the Coulomb weight off the finite roots. -/
def bpzSoftWeight (γ χ α₁ α₂ α₃ ε : ℝ) (z x : ℂ) : ℝ :=
  (Complex.normSq (x - z) + ε ^ 2) ^ (γ * χ / 2) * bpzBaseWeight γ χ α₁ α₂ α₃ x

variable {γ χ α₁ α₂ α₃ : ℝ}

theorem bpz_normPlus_pos (x : ℂ) : 0 < normPlus x :=
  lt_of_lt_of_le zero_lt_one (le_max_left _ _)

theorem bpz_one_le_normPlus (x : ℂ) : 1 ≤ normPlus x := le_max_left _ _

theorem bpz_measurable_normPlus : Measurable normPlus := by
  unfold normPlus
  fun_prop

theorem bpz_continuous_normPlus : Continuous normPlus := by
  unfold normPlus
  fun_prop

theorem bpzBaseWeight_nonneg (x : ℂ) : 0 ≤ bpzBaseWeight γ χ α₁ α₂ α₃ x := by
  unfold bpzBaseWeight
  have h3 := Real.rpow_nonneg (bpz_normPlus_pos x).le (γ * (α₁ + α₂ + α₃ - χ))
  positivity

theorem bpzSoftWeight_nonneg (ε : ℝ) (z x : ℂ) : 0 ≤ bpzSoftWeight γ χ α₁ α₂ α₃ ε z x :=
  mul_nonneg (Real.rpow_nonneg (add_nonneg (Complex.normSq_nonneg _) (sq_nonneg ε)) _) (bpzBaseWeight_nonneg x)

theorem measurable_bpzBaseWeight : Measurable (bpzBaseWeight γ χ α₁ α₂ α₃) := by
  refine ((measurable_norm.pow_const _).mul ?_).mul (bpz_measurable_normPlus.pow_const _)
  fun_prop

theorem measurable_bpzSoftWeight (ε : ℝ) (z : ℂ) :
    Measurable (bpzSoftWeight γ χ α₁ α₂ α₃ ε z) := by
  refine Measurable.mul ?_ measurable_bpzBaseWeight
  fun_prop

/-- At `ε = 0` the softened factor is the power of the distance to the degenerate root. -/
theorem bpzSoftWeight_zero (z x : ℂ) :
    bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x =
      ‖x - z‖ ^ (γ * χ) * bpzBaseWeight γ χ α₁ α₂ α₃ x := by
  have h : (Complex.normSq (x - z) + (0 : ℝ) ^ 2) ^ (γ * χ / 2) = ‖x - z‖ ^ (γ * χ) := by
    rw [show Complex.normSq _ + (0 : ℝ) ^ 2 = ‖x - z‖ ^ ((2 : ℕ) : ℝ) by
        simp [Complex.normSq_eq_norm_sq], ← Real.rpow_mul (norm_nonneg _)]
    ring_nf
  unfold bpzSoftWeight
  grind

theorem bpz_div_rpow_eq (n d e : ℝ) (hn : 0 < n) (hd : 0 < d) :
    (n / d) ^ e = n ^ e * d ^ (-e) := by
  grind [Real.div_rpow, Real.rpow_neg]

/-- The real identity behind the Coulomb weight off the finite roots. -/
theorem bpz_coulomb_real_identity (n d₀ d₁ d₂ : ℝ) (hn : 0 < n) (h₀ : 0 < d₀) (h₁ : 0 < d₁)
    (h₂ : 0 < d₂) :
    (n / d₀) ^ (γ * -χ) * ((n / d₁) ^ (γ * α₁) * (n / d₂) ^ (γ * α₂)) * n ^ (γ * α₃) =
      d₀ ^ (γ * χ) * (d₁ ^ (-(γ * α₁)) * d₂ ^ (-(γ * α₂)) *
        n ^ (γ * (α₁ + α₂ + α₃ - χ))) := by
  rw [bpz_div_rpow_eq n d₀ _ hn h₀, bpz_div_rpow_eq n d₁ _ hn h₁, bpz_div_rpow_eq n d₂ _ hn h₂, show γ * (α₁ + α₂ + α₃ - χ) = γ * -χ + (γ * α₁ + (γ * α₂ + γ * α₃)) by ring, Real.rpow_add hn, Real.rpow_add hn, Real.rpow_add hn,
    show -(γ * -χ) = γ * χ by ring]
  ring

/-- For a measure without atoms at the three finite roots, the Coulomb mass is the
integral of the real weight. -/
theorem coulombMass_eq_lintegral_bpzSoftWeight (μ : Measure ℂ) (z : ℂ) (hz : μ {z} = 0)
    (h0 : μ {0} = 0) (h1 : μ {1} = 0) :
    coulombMass γ μ ![-χ, α₁, α₂] ![z, 0, 1] α₃ =
      ∫⁻ x, ENNReal.ofReal (bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x) ∂μ := by
  rw [coulombMass_eq_lintegral_coulombWeight]
  apply lintegral_congr_ae
  have hz' : ∀ᵐ x ∂μ, x ≠ z := by apply ae_iff.mpr; simpa using hz
  have h0' : ∀ᵐ x ∂μ, x ≠ 0 := by apply ae_iff.mpr; simpa using h0
  have h1' : ∀ᵐ x ∂μ, x ≠ 1 := by apply ae_iff.mpr; simpa using h1
  filter_upwards [hz', h0', h1'] with x hxz hx0 hx1
  have hn  := bpz_normPlus_pos x
  have h₀  := norm_pos_iff.mpr (sub_ne_zero.mpr hxz)
  have h₁  := norm_pos_iff.mpr hx0
  have h₂  := norm_pos_iff.mpr (sub_ne_zero.mpr hx1)
  unfold coulombWeight
  simp only [Fin.prod_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Fin.prod_univ_zero, mul_one, sub_zero]
  change   _  ^ (γ * _) *
      ( _  ^ (γ * α₁) *
       _  ^ (γ * α₂))  *
       ENNReal.ofReal _  ^ (γ * α₃) = _
  rw [ENNReal.ofReal_rpow_of_pos (by positivity), ENNReal.ofReal_rpow_of_pos (by positivity),
    ENNReal.ofReal_rpow_of_pos (by positivity), ENNReal.ofReal_rpow_of_pos hn,
    ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), bpzSoftWeight_zero, bpz_coulomb_real_identity _ _ _ _ hn h₀ h₁ h₂]
  rfl

end DOZZ.Proofs

end

section

open MeasureTheory ProbabilityTheory Filter Topology

open scoped ENNReal NNReal

namespace DOZZ.Proofs

/-- The softened degenerate four-point mass of a measure. -/
def bpzMass (γ χ α₁ α₂ α₃ ε : ℝ) (m : Measure ℂ) (z : ℂ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (bpzSoftWeight γ χ α₁ α₂ α₃ ε z x) ∂m

variable {γ χ α₁ α₂ α₃ : ℝ}

/-- The far disk used for lower bounds of the mass, for `z` in the closed ball of radius `R`. -/
def bpzFarBall (R : ℝ) : Set ℂ := Metric.ball (((R + 4 : ℝ)) : ℂ) (1 / 2)

theorem bpzFarBall_isOpen (R : ℝ) : IsOpen (bpzFarBall R) := Metric.isOpen_ball

theorem bpzFarBall_measurableSet (R : ℝ) : MeasurableSet (bpzFarBall R) :=
  (bpzFarBall_isOpen R).measurableSet

theorem bpzFarBall_bounded (R : ℝ) : Bornology.IsBounded (bpzFarBall R) := Metric.isBounded_ball

/-- The softened weight is bounded below on the far disk, uniformly for `‖z‖ ≤ R` and
`0 ≤ ε ≤ 1`. -/
theorem bpzSoftWeight_ge_on_farBall (R : ℝ) (hR : 0 ≤ R) :
    ∃ c , 0 < c ∧ ∀ z , ‖z‖ ≤ R → ∀ ε , 0 ≤ ε → ε ≤ 1 →
      ∀ x ∈ bpzFarBall R, c ≤ bpzSoftWeight γ χ α₁ α₂ α₃ ε z x := by
  set L : ℝ := (2 * R + 6) ^ 2 + 1 with hL
  have hL1 : 1 ≤ L := by bound
  have hLinv  := inv_le_one_of_one_le₀ hL1
  refine ⟨L ^ (-|γ * χ / 2|) * (L ^ (-|-(γ * α₁)|) * L ^ (-|-(γ * α₂)|) *
      L ^ (-|γ * (α₁ + α₂ + α₃ - χ)|)), by positivity, ?_⟩
  intro z hz ε hε0 hε1 x hx
  obtain ⟨hx1, hx2⟩ :=  show R + 3 ≤ ‖x‖ ∧ ‖x‖ ≤ R + 5 by
      rw [bpzFarBall, Metric.mem_ball, dist_eq_norm] at hx
      have hc : ‖( (R + 4 : ℝ)  : ℂ)‖ = R + 4 := by
        grind [Complex.norm_real, Real.norm_eq_abs]
      have h1 := norm_sub_norm_le x  (R + 4 : ℝ) 
      have h2 := norm_sub_norm_le ( (R + 4 : ℝ)  : ℂ) x
      grind [norm_sub_rev] 
  have hxz1 : R + 3 - R ≤ ‖x - z‖ := by
    have := norm_sub_norm_le x z
    linarith
  have hxz2 : ‖x - z‖ ≤ 2 * R + 5 := by
    have := norm_sub_le x z
    linarith
  have hxo1 : R + 2 ≤ ‖x - 1‖ := by
    have := norm_sub_norm_le x 1
    grind [norm_one]
  have hxo2 : ‖x - 1‖ ≤ R + 6 := by
    grind [norm_sub_le, norm_one]
  have hnp : normPlus x = _ := max_eq_right (by linarith)
  have hRL : R + 6 ≤ L := by
    nlinarith
  -- the four bases lie in `[1, L]`
  have hb0a : 1 ≤ Complex.normSq (x - z) + ε ^ 2 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith
  have hb0b : Complex.normSq (x - z) + ε ^ 2 ≤ L := by
    rw [Complex.normSq_eq_norm_sq, hL]
    bound
  have f0 := coulombWeight_le_rpow hL1 (by linarith) hb0b (γ * χ / 2)
  have f1 := coulombWeight_le_rpow hL1 (le_trans hLinv (by linarith)) (by linarith : ‖x‖ ≤ L)
    (-(γ * α₁))
  have f2 := coulombWeight_le_rpow hL1 (le_trans hLinv (by linarith))
    (by linarith : ‖x - 1‖ ≤ L) (-(γ * α₂))
  have f3 := coulombWeight_le_rpow hL1 (le_trans hLinv (by linarith))
    (by linarith : normPlus x ≤ L) (γ * (α₁ + α₂ + α₃ - χ))
  unfold bpzSoftWeight bpzBaseWeight
  gcongr

/-- The mass is at least a fixed positive multiple of the chaos mass of the far disk. -/
theorem bpzMass_ge_farBall (R : ℝ) (hR : 0 ≤ R) :
    ∃ c , 0 < c ∧ ∀ z , ‖z‖ ≤ R → ∀ ε , 0 ≤ ε → ε ≤ 1 → ∀ m ,
      ENNReal.ofReal c * m (bpzFarBall R) ≤ bpzMass γ χ α₁ α₂ α₃ ε m z := by
  obtain ⟨c, hc, hcw⟩ := bpzSoftWeight_ge_on_farBall   
      R hR
  refine ⟨c, hc, fun z hz ε hε0 hε1 m => ?_⟩
  rw [← setLIntegral_const, bpzMass]
  exact LE.le.trans (by
          apply setLIntegral_mono' (bpzFarBall_measurableSet R)
          bound) (setLIntegral_le_lintegral ..)

/-- Every negative moment of the chaos mass of the far disk is finite. -/
theorem bpz_farBall_negMoment_lt_top
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (R q : ℝ) (hq : 0 ≤ q) :
    ∫⁻ ω, ENNReal.rpow (M ω (bpzFarBall R)) (-q) ∂P < ⊤ := by
  have h := (equatorGFF_GMC_moment_range hX hγ hγ2 hM (-q) (bpzFarBall_isOpen R) (bpzFarBall_bounded R) (Metric.nonempty_ball.mpr (by norm_num))).mpr
    (by have : 0 < 4 / γ ^ 2 := by positivity
        linarith)
  assumption

/-- A lower bound transfers to negative powers. -/
theorem bpz_rpow_neg_le_of_le {a b : ℝ≥0∞} {c : ℝ} (hc : 0 < c) (hb : b ≠ ⊤)
    (hab : ENNReal.ofReal c * b ≤ a) (q : ℝ) (hq : 0 ≤ q) :
    ENNReal.rpow a (-q) ≤ ENNReal.ofReal (c ^ (-q)) * ENNReal.rpow b (-q) := by
  have hmono : a ^ (-q) ≤ (ENNReal.ofReal c * b) ^ (-q) := by
    rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
    gcongr
  exact (rfl.trans_le hmono).trans_eq ((ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top hb _).trans (by
rw [ENNReal.ofReal_rpow_of_pos hc]
rfl))

/-- Uniform finiteness of the negative moments of the mass. -/
theorem bpzMass_negMoment_uniform
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (R : ℝ) (hR : 0 ≤ R) (q : ℝ) (hq : 0 ≤ q) :
    ∃ B , B < ⊤ ∧ ∀ z , ‖z‖ ≤ R → ∀ ε , 0 ≤ ε → ε ≤ 1 →
      ∫⁻ ω, ENNReal.rpow (bpzMass γ χ α₁ α₂ α₃ ε (M ω) z) (-q) ∂P ≤ B := by
  obtain ⟨c, hc, hlow⟩ := bpzMass_ge_farBall    
     R hR
  refine ⟨ENNReal.ofReal (c ^ (-q)) *
      ∫⁻ ω, ENNReal.rpow _ _ ∂P,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (bpz_farBall_negMoment_lt_top P X hX hγ hγ2 M hM R q hq), ?_⟩
  intro z hz ε hε0 hε1
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro ω
  exact bpz_rpow_neg_le_of_le hc (by
      have := hM.1 ω
      simp) (hlow z hz ε hε0 hε1 _) q hq

/-- The mass is almost surely positive. -/
theorem bpzMass_pos_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (z : ℂ) :
    ∀ᵐ ω ∂P, 0 < bpzMass γ χ α₁ α₂ α₃ ε (M ω) z := by
  set R : ℝ := ‖z‖
  obtain ⟨c, hc, hlow⟩ := bpzMass_ge_farBall    
     R (norm_nonneg z)
  have hfin' : ∫⁻ ω, M ω _ ^ (-1 : ℝ) ∂P ≠ ⊤ := (bpz_farBall_negMoment_lt_top P X hX hγ hγ2 M hM R 1 zero_le_one).ne
  filter_upwards [ ae_lt_top' ((gmc_set_mass_aemeasurable_of_isGMCOf P X hX γ hγ hγ2 M hM _ (bpzFarBall_measurableSet R)).pow_const _) hfin' ] with ω hω
  have hpos : M ω (bpzFarBall R) ≠ 0 := by
    intro h0
    simp_all
  refine lt_of_lt_of_le ?_ (hlow z le_rfl ε hε0 hε1 _)
  positivity

/-- The power-`2a` subadditivity used to compare softened and unsoftened weights. -/
theorem bpz_add_rpow_le (u v a : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (ha : 0 ≤ a) :
    (u + v) ^ a ≤ 2 ^ a * (u ^ a + v ^ a) := by
  calc _ ≤ (2 * max u v) ^ a :=
        Real.rpow_le_rpow (by positivity) (by grind) ha
    _ ≤ 2 ^ a * (u ^ a + v ^ a) := (Real.mul_rpow (by norm_num) (le_max_of_le_left hu)).trans_le (by
          gcongr
          grind [Real.rpow_nonneg])

/-- The reduced four-point function, written with the real degenerate weight. -/
theorem fourPointT_eq_bpzMass
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M) (μ : ℝ) (z : ℂ) :
    fourPointT P M γ μ (-χ) α₁ α₂ α₃ z =
      2 * μ ^ (-fourPointSExp γ (-χ) α₁ α₂ α₃) / γ *
        Real.Gamma (fourPointSExp γ (-χ) α₁ α₂ α₃) *
        (∫⁻ ω, ENNReal.rpow (bpzMass γ χ α₁ α₂ α₃ 0 (M ω) z)
          (-fourPointSExp γ (-χ) α₁ α₂ α₃) ∂P).toReal := by
  unfold fourPointT
  congr 2
  apply lintegral_congr_ae
  filter_upwards [gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM z,
    gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM 0,
    gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM 1] with ω hz h0 h1
  rw [coulombMass_eq_lintegral_bpzSoftWeight _ z hz h0 h1]
  rfl

theorem bpz_ae_lt_top_of_moment
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → ℝ≥0∞} (hY : AEMeasurable Y P)
    {t : ℝ} (ht : 0 < t) (hfin : ∫⁻ ω, ENNReal.rpow (Y ω) t ∂P < ⊤) : ∀ᵐ ω ∂P, Y ω < ⊤ := by
  filter_upwards [ae_lt_top' (hY.pow_const t) hfin.ne] with ω hω
  by_contra h
  simp_all

/-- A positive order below six positive bounds. -/
theorem bpz_exists_pos_lt_six {a b c d e f : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (he : 0 < e) (hf : 0 < f) :
    ∃ t , 0 < t ∧ t < a ∧ t < b ∧ t < c ∧ t < d ∧ t < e ∧ t < f := by
  refine ⟨min a (min b (min c (min d (min e f)))) / 2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · positivity
  all_goals
    have h0 : 0 < min a (min b (min c (min d (min e f)))) := by
      simp only [lt_min_iff]; exact ⟨ha, hb, hc, hd, he, hf⟩
  · grind
  · grind
  · grind
  · grind
  · grind
  grind

/-- The degenerate four-point mass is almost surely finite. -/
theorem bpzMass_lt_top_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (hχ : 0 < χ) (hα₁ : α₁ < Q γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ)
    (ε : ℝ) (z : ℂ) (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    ∀ᵐ ω ∂P, bpzMass γ χ α₁ α₂ α₃ ε (M ω) z < ⊤ := by
  have hQ : 0 < Q γ := by unfold Q; positivity
  have hg : 0 < 2 / γ := by positivity
  obtain ⟨t, htpos, ht1, ht2, ht3, ht4, ht5, ht6⟩ := bpz_exists_pos_lt_six
    (by positivity : (0 : ℝ) < 4 / γ ^ 2)
    (mul_pos hg (by linarith) : 0 < 2 / γ * (Q γ - -χ))
    (mul_pos hg (by linarith) : 0 < 2 / γ * (Q γ - α₁))
    (mul_pos hg (by linarith) : 0 < 2 / γ * (Q γ - α₂))
    (mul_pos hg (by linarith) : 0 < 2 / γ * (Q γ - α₃))
    (mul_pos hg (by linarith) : 0 < 2 / γ * (Q γ - (α₃ - χ)))
  -- the three-root Coulomb mass is almost surely finite
  filter_upwards [ bpz_ae_lt_top_of_moment
       (gmc_coulombMass_aemeasurable hX hγ hγ2 hM ![z, 0, 1] _ α₃) htpos (coulombMass_moment_lt_top_of_pos hX hγ hγ2 hM ![z, 0, 1] (by
      intro i j hij
      fin_cases i <;> fin_cases j
      all_goals first
        | rfl
        | (exfalso; revert hij; simp [hz0, hz1, eq_comm])) ![-χ, α₁, α₂] α₃ htpos ht1 fun k => by fin_cases k <;> simp <;> linarith ht5) ,  bpz_ae_lt_top_of_moment
              (gmc_coulombMass_aemeasurable hX hγ hγ2 hM ![0, 1] _ _) htpos (coulombMass_moment_lt_top_of_pos hX hγ hγ2 hM ![0, 1] (by simp) ![α₁, α₂] _ htpos ht1 fun k => by fin_cases k <;> simpa ht6) , gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM z,
    gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM 0,
    gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM 1] with ω h3 h2 hz h0 h1
  rw [coulombMass_eq_lintegral_bpzSoftWeight _ z hz h0 h1] at h3
  rw [show coulombMass γ _ _ _ _ = ∫⁻ x, ENNReal.ofReal (bpzBaseWeight γ χ α₁ α₂ α₃ x) ∂ M ω  by
      rw [coulombMass_eq_lintegral_coulombWeight]
      apply lintegral_congr_ae
      have h0' : ∀ᵐ x ∂ M ω , x ≠ 0 := by apply ae_iff.mpr; simpa using h0
      have h1' : ∀ᵐ x ∂ M ω , x ≠ 1 := by apply ae_iff.mpr; simpa using h1
      filter_upwards [h0', h1'] with x hx0 hx1
      have hn  := bpz_normPlus_pos x
      have h₁ : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have h₂  := norm_pos_iff.mpr (sub_ne_zero.mpr hx1)
      unfold coulombWeight
      simp only [Fin.prod_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
        Fin.prod_univ_zero, mul_one, sub_zero]
      change   ENNReal.ofReal _  ^ (γ * α₁) *
           ENNReal.ofReal _  ^ (γ * α₂)  *
           ENNReal.ofReal _  ^ (γ * (α₃ - χ)) = _
      rw [ENNReal.ofReal_rpow_of_pos (by positivity), ENNReal.ofReal_rpow_of_pos (by positivity),
        ENNReal.ofReal_rpow_of_pos hn,
        ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      unfold bpzBaseWeight
      rw [Real.div_rpow hn.le h₁.le, Real.div_rpow hn.le h₂.le, Real.rpow_neg h₁.le,
        Real.rpow_neg h₂.le,
        show γ * (α₁ + α₂ + α₃ - χ) = γ * α₁ + (γ * α₂ + γ * (α₃ - χ)) by ring,
        Real.rpow_add hn, Real.rpow_add hn]
      field_simp] at h2
  have hγχ : 0 ≤ γ * χ := by positivity
  set A : ℝ := 2 ^ (γ * χ / 2)
  set c : ℝ := (ε ^ 2) ^ (γ * χ / 2)
  have hA : 0 ≤ A := by positivity
  have hc : 0 ≤ c := Real.rpow_nonneg (sq_nonneg ε) _
  have hm0 : Measurable fun x => ENNReal.ofReal (bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x) :=
    ENNReal.measurable_ofReal.comp (measurable_bpzSoftWeight ..)
  have hmb : Measurable fun x => ENNReal.ofReal (bpzBaseWeight γ χ α₁ α₂ α₃ x) :=
    ENNReal.measurable_ofReal.comp measurable_bpzBaseWeight
  calc _
      ≤ ∫⁻ x, ENNReal.ofReal A * (ENNReal.ofReal (bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x) +
          ENNReal.ofReal c * ENNReal.ofReal (bpzBaseWeight γ χ α₁ α₂ α₃ x)) ∂M ω := by
        apply lintegral_mono
        intro x
        beta_reduce
        rw [← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_add (bpzSoftWeight_nonneg ..)
          (mul_nonneg hc (bpzBaseWeight_nonneg x)), ← ENNReal.ofReal_mul hA]
        exact ENNReal.ofReal_le_ofReal (by
            have hb := bpzBaseWeight_nonneg (γ := γ) (χ := χ) (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) x
            have hle := bpz_add_rpow_le (Complex.normSq (x - z)) _ (γ * χ / 2)
              (Complex.normSq_nonneg _) (sq_nonneg ε) (by linarith)
            unfold bpzSoftWeight
            rw [show (0 : ℝ) ^ 2 = 0 by norm_num, add_zero]
            nlinarith)
    _ = ENNReal.ofReal A * (∫⁻ x, ENNReal.ofReal (bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x) ∂M ω +
          ENNReal.ofReal c * ∫⁻ x, ENNReal.ofReal (bpzBaseWeight γ χ α₁ α₂ α₃ x) ∂M ω) := by
        have hsum : Measurable fun x => _ +
            ENNReal.ofReal c * _ :=
          hm0.add (hmb.const_mul _)
        simp_all
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.add_lt_top.mpr ⟨h3, ENNReal.mul_lt_top ENNReal.ofReal_lt_top h2⟩)

end DOZZ.Proofs

end

open Complex MeasureTheory Filter Topology ProbabilityTheory Set
open scoped ComplexConjugate

namespace DOZZ.Proofs

/-- The real `z`-derivative of `(|x − z|² + ε²)^a`: `h ↦ −2a N^{a−1} ⟨x − z, h⟩`. -/
def bpzSoftDeriv (a ε : ℝ) (x z : ℂ) : ℂ →L[ℝ] ℝ :=
  (-2 * a * (Complex.normSq (x - z) + ε ^ 2) ^ (a - 1)) • innerSL ℝ (x - z)

/-- The second real `z`-derivative:
`(h, k) ↦ 4a(a−1) N^{a−2} ⟨x−z,h⟩⟨x−z,k⟩ + 2a N^{a−1} ⟨h,k⟩`.

The last term is the real inner product viewed as an `ℝ`-bilinear map; the `id` records the
(definitional) identification of `innerSL ℝ`, a map that is conjugate-linear over the trivially
conjugated `ℝ`, with an ordinary bilinear map. -/
def bpzSoftDeriv2 (a ε : ℝ) (x z : ℂ) : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
  (4 * a * (a - 1) * (Complex.normSq (x - z) + ε ^ 2) ^ (a - 2)) •
      (innerSL ℝ (x - z)).smulRight (innerSL ℝ (x - z)) +
    (2 * a * (Complex.normSq (x - z) + ε ^ 2) ^ (a - 1)) •
      (id (innerSL ℝ) : ℂ →L[ℝ] ℂ →L[ℝ] ℝ)

variable {a ε : ℝ} (u : ℂ) (hε : 0 < ε) {w : ℂ → ℝ} {ε₀ : ℝ} (hw : Measurable w) (x h : ℂ)
  {z' : ℂ} (hw0 : ∀ x, 0 ≤ w x) (z : ℂ) {m : Measure ℂ} {k : ℂ} (hzz : ‖z - z'‖ ≤ 1) {z₀ : ℂ}
  (hxz : x ≠ z) (hN : 0 < Complex.normSq (x - z₀) + ε₀ ^ 2)

/-- The real inner product on `ℂ` in coordinates. -/
theorem bpzSoft_innerSL_apply : innerSL ℝ u h = u.re * h.re + u.im * h.im := by
  rw [innerSL_apply_apply, Complex.inner]
  grind [Complex.mul_re, Complex.conj_re, Complex.conj_im]

/-- The bilinear form `id (innerSL ℝ)` used in `bpzSoftDeriv2`, in coordinates. -/
theorem bpzSoft_innerBilin_apply :
    (id (innerSL ℝ) : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) h k = h.re * k.re + h.im * k.im :=
  bpzSoft_innerSL_apply h k

/-- Cauchy–Schwarz for the real inner product on `ℂ`, in coordinates. -/
theorem bpzSoft_abs_inner_le : |u.re * h.re + u.im * h.im| ≤ ‖u‖ * ‖h‖ := by
  rw [← bpzSoft_innerSL_apply, innerSL_apply_apply]
  exact abs_real_inner_le_norm u h

/-- The softened base `|x - z|² + ε²` is nonnegative. -/
theorem bpzSoft_normSq_add_nonneg : 0 ≤ Complex.normSq u + ε ^ 2 :=
  add_nonneg (Complex.normSq_nonneg u) (sq_nonneg ε)

/-- The first derivative in coordinates. -/
theorem bpzSoftDeriv_apply :
    bpzSoftDeriv a ε x z h =
      -2 * a * (Complex.normSq (x - z) + ε ^ 2) ^ (a - 1) *
        ((x - z).re * h.re + (x - z).im * h.im) := by
  grind [bpzSoftDeriv, smul_eq_mul, bpzSoft_innerSL_apply]

/-- The second derivative in coordinates. -/
theorem bpzSoftDeriv2_apply :
    bpzSoftDeriv2 a ε x z h k =
      4 * a * (a - 1) * (Complex.normSq (x - z) + ε ^ 2) ^ (a - 2) *
          (((x - z).re * h.re + (x - z).im * h.im) * ((x - z).re * k.re + (x - z).im * k.im)) +
        2 * a * (Complex.normSq (x - z) + ε ^ 2) ^ (a - 1) * (h.re * k.re + h.im * k.im) := by
  simp only [bpzSoftDeriv2, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul, bpzSoft_innerBilin_apply,
    bpzSoft_innerSL_apply]

/-- The derivative of the softened base `z ↦ |x - z|² + ε²`. -/
theorem bpzSoft_hasFDerivAt_base :
    HasFDerivAt (fun w  => Complex.normSq (x - w) + ε ^ 2)
      ((-2 : ℝ) • innerSL ℝ (x - z)) z := by
  rw [show (fun w  => Complex.normSq _ + ε ^ 2) = fun w  => ‖x - w‖ ^ 2 + ε ^ 2 by
      funext w
      rw [Complex.normSq_eq_norm_sq]]
  refine ((((hasFDerivAt_id z).const_sub x).norm_sq).add_const _).congr_fderiv ?_
  ext h
  simp
  ring

/-- `bpzSoftDeriv2` is the `z`-derivative of `bpzSoftDeriv` where `N > 0`. -/
theorem hasFDerivAt_bpzSoftDeriv (hN : 0 < Complex.normSq (x - z) + ε ^ 2) :
    HasFDerivAt (fun w  => bpzSoftDeriv a ε x w) (bpzSoftDeriv2 a ε x z) z := by
  have hc : HasFDerivAt (fun w : ℂ => -2 * a * (Complex.normSq (x - w) + ε ^ 2) ^ (a - 1))
      ((4 * a * (a - 1) * (Complex.normSq (x - z) + ε ^ 2) ^ (a - 2)) • innerSL ℝ (x - z)) z := by
    refine (((bpzSoft_hasFDerivAt_base (ε := ε) ..).rpow_const (p := a - 1)
      (Or.inl hN.ne')).const_mul _).congr_fderiv ?_
    ext h
    grind [smul_eq_mul]
  have hL : HasFDerivAt (fun w : ℂ => innerSL ℝ (x - w))
      ((id (innerSL ℝ) : ℂ →L[ℝ] ℂ →L[ℝ] ℝ).comp (-(ContinuousLinearMap.id ℝ ℂ))) z :=
    (id _ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ).hasFDerivAt.comp z
      ((hasFDerivAt_id z).const_sub x)
  refine (hc.smul hL).congr_fderiv ?_
  ext h k
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    neg_apply, ContinuousLinearMap.id_apply, bpzSoftDeriv2_apply, bpzSoft_innerBilin_apply,
    map_neg, smul_eq_mul, bpzSoft_innerSL_apply, neg_mul, mul_neg]
  ring

/-- Operator-norm bound on the first derivative. -/
theorem norm_bpzSoftDeriv_le :
    ‖bpzSoftDeriv a ε x z‖ ≤ 2 * |a| * (Complex.normSq (x - z) + ε ^ 2) ^ (a - 1) * ‖x - z‖ := by
  unfold bpzSoftDeriv
  rw [norm_smul, innerSL_apply_norm, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (bpzSoft_normSq_add_nonneg  _) _)]
  norm_num

/-- Operator-norm bound on the second derivative: the factor `|x - z|² ≤ N` absorbs one power
of `N`. -/
theorem norm_bpzSoftDeriv2_le (hN : 0 < Complex.normSq (x - z) + ε ^ 2) :
    ‖bpzSoftDeriv2 a ε x z‖ ≤
      (4 * |a * (a - 1)| + 2 * |a|) * (Complex.normSq (x - z) + ε ^ 2) ^ (a - 1) := by
  set N : ℝ := Complex.normSq _ + ε ^ 2
  have hQ : N ^ (a - 1) = N ^ (a - 2) * N := by
    rw [show a - 1 =  a - 2  + 1 by ring, Real.rpow_add hN, Real.rpow_one]
  have hu : ‖x - z‖ ^ 2 ≤ N := by
    grind [Complex.normSq_eq_norm_sq, sq_nonneg]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun k => ?_
  rw [bpzSoftDeriv2_apply, Real.norm_eq_abs]
  have hhk := bpzSoft_abs_inner_le h k
  have habs1 : |4 * a * (a - 1) * N ^ (a - 2)| = 4 * |a * (a - 1)| * N ^ (a - 2) := by
    simp [mul_assoc 4 a _, abs_of_nonneg (Real.rpow_nonneg hN.le _)]
  have habs2 : |2 * a * N ^ (a - 1)| = 2 * |a| * N ^ (a - 1) := by
    simp [abs_of_nonneg (Real.rpow_nonneg hN.le _)]
  have hprod : |((x - z).re * h.re + (x - z).im * h.im) *
        ((x - z).re * k.re + (x - z).im * k.im)| ≤ ‖x - z‖ ^ 2 * (‖h‖ * ‖k‖) := by
    rw [abs_mul]
    exact (mul_le_mul (bpzSoft_abs_inner_le _ h) (bpzSoft_abs_inner_le ..) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  calc |4 * a * (a - 1) * N ^ (a - 2) *
          (((x - z).re * h.re + (x - z).im * h.im) * ((x - z).re * k.re + (x - z).im * k.im)) +
        2 * a * N ^ (a - 1) * (h.re * k.re + h.im * k.im)| ≤  4 * |a * (a - 1)| * N ^ (a - 2)  *
          |((x - z).re * h.re + (x - z).im * h.im) * ((x - z).re * k.re + (x - z).im * k.im)| +
         2 * |a| * N ^ (a - 1)  * |h.re * k.re + h.im * k.im| := (abs_add_le _ _).trans_eq (by grind)
    _ ≤  4 * |a * (a - 1)| * N ^ (a - 2)  * (‖x - z‖ ^ 2 * (‖h‖ * ‖k‖)) +
         2 * |a| * N ^ (a - 1)  * (‖h‖ * ‖k‖) := by
      gcongr
    _ ≤  4 * |a * (a - 1)| * N ^ (a - 2)  * (N * (‖h‖ * ‖k‖)) +
         2 * |a| * N ^ (a - 1)  * (‖h‖ * ‖k‖) := by
      gcongr
    _ = _ := by
      grind

/-- Wirtinger form of the first derivative. -/
theorem bpzSoftDeriv_wirtinger :
    ( bpzSoftDeriv a ε x z 1  - Complex.I *  bpzSoftDeriv a ε x z Complex.I ) / 2 =
      -(a * (Complex.normSq (x - z) + ε ^ 2) ^ (a - 1) : ℝ) * conj (x - z) := by
  rw [bpzSoftDeriv_apply, bpzSoftDeriv_apply]
  apply Complex.ext <;> simp <;> ring

/-- Wirtinger form of the second derivative. -/
theorem bpzSoftDeriv2_wirtinger :
    ( bpzSoftDeriv2 a ε x z 1 1  - 2 * Complex.I *  bpzSoftDeriv2 a ε x z 1 Complex.I  -
         bpzSoftDeriv2 a ε x z Complex.I Complex.I ) / 4 =
      (a * (a - 1) * (Complex.normSq (x - z) + ε ^ 2) ^ (a - 2) : ℝ) * conj (x - z) ^ 2 := by
  rw [bpzSoftDeriv2_apply, bpzSoftDeriv2_apply, bpzSoftDeriv2_apply]
  apply Complex.ext <;> simp [pow_two] <;> ring

include hxz

/-- At `ε = 0` and `x ≠ z` the Wirtinger derivatives are the meromorphic expressions. -/
theorem bpzSoftDeriv_wirtinger_zero :
    ( bpzSoftDeriv a 0 x z 1  - Complex.I *  bpzSoftDeriv a 0 x z Complex.I ) / 2 =
      (a * Complex.normSq (x - z) ^ a : ℝ) / (z - x) := by
  rw [bpzSoftDeriv_wirtinger]
  have hu : x - z ≠ 0 := sub_ne_zero.mpr hxz
  have hc : conj (x - z) ≠ 0 := (map_ne_zero _).mpr hu
  have hNc : _ = (x - z) * _ :=
    (Complex.mul_conj _).symm
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  rw [Real.rpow_sub_one (Complex.normSq_pos.mpr hu).ne' a, show  z - x  = -(x - z) by ring]
  push_cast
  grind

/-- Second-order version of `bpzSoftDeriv_wirtinger_zero`. -/
theorem bpzSoftDeriv2_wirtinger_zero :
    ( bpzSoftDeriv2 a 0 x z 1 1  - 2 * Complex.I *  bpzSoftDeriv2 a 0 x z 1 Complex.I  -
         bpzSoftDeriv2 a 0 x z Complex.I Complex.I ) / 4 =
      (a * (a - 1) * Complex.normSq (x - z) ^ a : ℝ) / (z - x) ^ 2 := by
  rw [bpzSoftDeriv2_wirtinger]
  have hu : x - z ≠ 0 := sub_ne_zero.mpr hxz
  have hc : conj (x - z) ≠ 0 := (map_ne_zero _).mpr hu
  have hNc : _ = (x - z) * _ :=
    (Complex.mul_conj _).symm
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  rw [show Complex.normSq _ ^ (a - 2) =
      Complex.normSq _ ^ a / Complex.normSq _ ^ 2 by rw [Real.rpow_sub (Complex.normSq_pos.mpr hu), Real.rpow_two], show  z - x  = -(x - z) by ring]
  push_cast
  grind

omit hxz

include hN

/-- Joint continuity in `(ε, z)` where `N > 0`. -/
theorem continuousAt_bpzSoftDeriv :
    ContinuousAt (fun p  => bpzSoftDeriv a p.1 x p.2) (ε₀, z₀) := (continuousAt_const.mul ((show ContinuousAt _ (ε₀, z₀) by fun_prop).rpow_const (Or.inl hN.ne'))).smul (by fun_prop)

/-- Joint continuity in `(ε, z)` of the second derivative where `N > 0`. -/
theorem continuousAt_bpzSoftDeriv2 :
    ContinuousAt (fun p  => bpzSoftDeriv2 a p.1 x p.2) (ε₀, z₀) := by
  have hbase : ContinuousAt (fun p  => Complex.normSq (x - p.2) + p.1 ^ 2) (ε₀, z₀) := by
    fun_prop
  have hL : Continuous  fun p : ℝ × ℂ => innerSL ℝ (x - p.2)  :=
    (innerSL ℝ).continuous.comp (continuous_const.sub continuous_snd)
  exact ((continuousAt_const.mul (hbase.rpow_const (Or.inl hN.ne'))).smul ((ContinuousLinearMap.smulRightL ℝ ℂ _).continuous₂.comp₂ hL hL).continuousAt).add ((continuousAt_const.mul (hbase.rpow_const (Or.inl hN.ne'))).smul continuousAt_const)

omit hN

/-- The softened mass `∫ (|x − z|² + ε²)^a w(x) dm(x)`. -/
def bpzSoftMassReal (a ε : ℝ) (w : ℂ → ℝ) (m : Measure ℂ) (z : ℂ) : ℝ :=
  ∫ x, (Complex.normSq (x - z) + ε ^ 2) ^ a * w x ∂m

/-- The first derivative `∫ w(x) D_z (|x − z|² + ε²)^a dm(x)` of the softened mass, as a
continuous linear functional on `ℂ`. -/
def bpzSoftMassDeriv (a ε : ℝ) (w : ℂ → ℝ) (m : Measure ℂ) (z : ℂ) : ℂ →L[ℝ] ℝ :=
  ∫ x, w x • bpzSoftDeriv a ε x z ∂m

/-- The second derivative `∫ w(x) D_z² (|x − z|² + ε²)^a dm(x)` of the softened mass, as a
continuous bilinear form on `ℂ`. -/
def bpzSoftMassDeriv2 (a ε : ℝ) (w : ℂ → ℝ) (m : Measure ℂ) (z : ℂ) :
    ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
  ∫ x, w x • bpzSoftDeriv2 a ε x z ∂m

local instance (priority := low) bpzNormedAddCommGroupBilin :
    NormedAddCommGroup (ℂ →L[ℝ] ℂ →L[ℝ] ℝ) := inferInstance

local instance (priority := low) bpzNormedSpaceBilin :
    NormedSpace ℝ (ℂ →L[ℝ] ℂ →L[ℝ] ℝ) := inferInstance

include hε

/-- The softened base `|x − z|² + ε²` is positive when `ε > 0`. -/
theorem bpzSoft_base_pos :
    0 < Complex.normSq (x - z) + ε ^ 2 :=
  add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) (by positivity)

/-- Comparison of the softened bases at two parameters `z, z'`. -/
theorem bpzSoft_comp_le :
    Complex.normSq (x - z') + ε ^ 2 ≤
      2 * (1 + ‖z - z'‖ ^ 2 / ε ^ 2) * (Complex.normSq (x - z) + ε ^ 2) := by
  have hε2  := pow_pos hε 2
  have htri : ‖x - z'‖ ≤ ‖x - z‖ + ‖z - z'‖ := Eq.trans_le (by simp) (norm_add_le ..)
  have hsq : ‖x - z'‖ ^ 2 ≤ 2 * ‖x - z‖ ^ 2 + 2 * ‖z - z'‖ ^ 2 := by
    nlinarith [norm_nonneg (x - z'), sq_nonneg (‖x - z‖ - ‖z - z'‖)]
  set q : ℝ := ‖z - z'‖ ^ 2 / ε ^ 2 with hq
  have hDq : ‖z - z'‖ ^ 2 = q * ε ^ 2 := by grind
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  nlinarith

include hzz

/-- For `‖z − z'‖ ≤ 1` the softened bases at `z` and `z'` are comparable with the constant
`2 (1 + 1/ε²)`. -/
theorem bpzSoft_ratio_le :
    Complex.normSq (x - z') + ε ^ 2 ≤
      2 * (1 + 1 / ε ^ 2) * (Complex.normSq (x - z) + ε ^ 2) := by
  refine (bpzSoft_comp_le  hε x z).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (bpzSoft_base_pos hε ..).le
  bound

omit hε hzz in
/-- A two-sided multiplicative comparison of positive reals gives one for every real power. -/
theorem bpzSoft_rpow_le_aux {P Q C : ℝ} (hP : 0 < P) (hQ : 0 < Q) (hC : 0 < C) (h1 : P ≤ C * Q) (h2 : Q ≤ C * P) : P ^ a ≤ C ^ |a| * Q ^ a := by
  rcases le_total 0 a with ha | ha
  · rw [abs_of_nonneg ha]
    exact (Real.rpow_le_rpow hP.le h1 ha).trans_eq (Real.mul_rpow hC.le hQ.le)
  · rw [abs_of_nonpos ha]
    exact (Real.rpow_le_rpow_of_nonpos (by positivity) (by
        rw [div_le_iff₀ hC]
        linarith) ha).trans_eq ((Real.div_rpow hQ.le hC.le a).trans (by grind [Real.rpow_neg]))

/-- For `‖z − z'‖ ≤ 1`: `N(z')^a ≤ (2 (1 + 1/ε²))^|a| N(z)^a` for every real `a`. -/
theorem bpzSoft_rpow_le_of_norm_le_one :
    (Complex.normSq (x - z') + ε ^ 2) ^ a ≤
      (2 * (1 + 1 / ε ^ 2)) ^ |a| * (Complex.normSq (x - z) + ε ^ 2) ^ a := by
  refine bpzSoft_rpow_le_aux (bpzSoft_base_pos hε x z') (bpzSoft_base_pos hε x z) (by positivity) (bpzSoft_ratio_le hε x _ hzz) ?_
  grind [bpzSoft_ratio_le, norm_sub_rev]

omit hε hzz

/-- Measurability of the softened power in `x`. -/
theorem bpzSoft_measurable_rpow :
    Measurable  fun x  => (Complex.normSq (x - z) + ε ^ 2) ^ a  := by
  fun_prop

include hε

/-- Continuity of the first derivative in the integration variable `x`. -/
theorem bpzSoftDeriv_continuous_left :
    Continuous  fun x  => bpzSoftDeriv a ε x z  := (continuous_const.mul ((show Continuous  _  by fun_prop).rpow_const fun x => Or.inl (bpzSoft_base_pos hε x z).ne')).smul (by fun_prop)

/-- Continuity of the second derivative in the integration variable `x`. -/
theorem bpzSoftDeriv2_continuous_left :
    Continuous  fun x  => bpzSoftDeriv2 a ε x z  := by
  have hbase : Continuous  fun x  => Complex.normSq (x - z) + ε ^ 2  := by fun_prop
  exact ((continuous_const.mul (hbase.rpow_const fun x => Or.inl (bpzSoft_base_pos hε ..).ne')).smul (by fun_prop)).add ((continuous_const.mul (hbase.rpow_const fun x => Or.inl (bpzSoft_base_pos hε ..).ne')).smul continuous_const)

include hw in
/-- If the softened mass is finite at one point `z₀`, it is finite at every point. -/
theorem integrable_bpzSoftMass_of (hw0 : ∀ x, 0 ≤ w x) (hint : Integrable (fun x => (Complex.normSq (x - z₀) + ε ^ 2) ^ a * w x) m) :
    ∀ z, Integrable (fun x => (Complex.normSq (x - z) + ε ^ 2) ^ a * w x) m := by
  intro z
  refine Integrable.mono' (hint.const_mul ((2 * (1 + ‖z₀ - z‖ ^ 2 / ε ^ 2)) ^ |a|)) ((bpzSoft_measurable_rpow   z).mul hw).aestronglyMeasurable ?_
  · refine Eventually.of_forall fun x => ?_
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (bpzSoft_base_pos hε ..).le a) (hw0 x)), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by
        refine bpzSoft_rpow_le_aux (bpzSoft_base_pos hε ..) (bpzSoft_base_pos hε ..) (by positivity) (bpzSoft_comp_le  hε ..) ?_
        grind [bpzSoft_comp_le, norm_sub_rev]) (hw0 x)

include hw0

/-- Pointwise bound for the first-derivative integrand at the same point. -/
theorem bpzSoftDeriv_norm_smul_le_self :
    ‖w x • bpzSoftDeriv a ε x z‖ ≤
      2 * |a| / ε * ((Complex.normSq (x - z) + ε ^ 2) ^ a * w x) := by
  rw [norm_smul, Real.norm_of_nonneg (hw0 x)]
  exact (mul_le_mul_of_nonneg_left (show ‖bpzSoftDeriv ..‖ ≤ 2 * |a| / ε * (Complex.normSq _ + ε ^ 2) ^ a by
      refine (norm_bpzSoftDeriv_le (a := a) (ε := ε) ..).trans ?_
      calc 2 * |a| * (Complex.normSq _ + ε ^ 2) ^ (a - 1) * ‖x - z‖ ≤ 2 * |a| * ((Complex.normSq _ + ε ^ 2) ^ a / ε) := Eq.trans_le (by ring) (mul_le_mul_of_nonneg_left (show (Complex.normSq _ + ε ^ 2) ^ (a - 1) * ‖(x - z)‖ ≤ (Complex.normSq _ + ε ^ 2) ^ a / ε by
          have hN : 0 < Complex.normSq (x - z) + ε ^ 2 := add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _)
            (by positivity)
          have hu : ‖(x - z)‖ * ε ≤ Complex.normSq (x - z) + ε ^ 2 := by
            rw [Complex.normSq_eq_norm_sq]
            nlinarith
          rw [Real.rpow_sub_one hN.ne', div_mul_eq_mul_div, div_le_div_iff₀ hN hε]
          exact Eq.trans_le (by ring) (mul_le_mul_of_nonneg_left hu (by positivity))) (by positivity))
        _ = 2 * |a| / ε * (Complex.normSq _ + ε ^ 2) ^ a := by ring) (hw0 x)).trans_eq (by ring)

/-- Pointwise bound for the second-derivative integrand at the same point. -/
theorem bpzSoftDeriv2_norm_smul_le_self :
    ‖w x • bpzSoftDeriv2 a ε x z‖ ≤
      (4 * |a * (a - 1)| + 2 * |a|) / ε ^ 2 *
        ((Complex.normSq (x - z) + ε ^ 2) ^ a * w x) := by
  rw [norm_smul, Real.norm_of_nonneg (hw0 x)]
  exact (mul_le_mul_of_nonneg_left (show ‖bpzSoftDeriv2 ..‖ ≤ (4 * |a * (a - 1)| + 2 * |a|) / ε ^ 2 * (Complex.normSq _ + ε ^ 2) ^ a by
      refine (norm_bpzSoftDeriv2_le (a := a) x z (bpzSoft_base_pos hε ..)).trans ?_
      exact (mul_le_mul_of_nonneg_left (show (Complex.normSq _ + ε ^ 2) ^ (a - 1) ≤ (Complex.normSq _ + ε ^ 2) ^ a / ε ^ 2 by
          have hN : 0 < Complex.normSq (x - z) + ε ^ 2 := add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _)
            (by positivity)
          rw [Real.rpow_sub_one hN.ne']
          exact div_le_div_of_nonneg_left (by positivity) (by positivity)
            (le_add_of_nonneg_left (Complex.normSq_nonneg _))) (by positivity)).trans_eq (by ring)) (hw0 x)).trans_eq (by ring)

omit hw0

include hw

/-- The first-derivative integrand is integrable. -/
theorem bpzSoftMassDeriv_integrable_integrand (hw0 : ∀ x, 0 ≤ w x) (hint : Integrable (fun x => (Complex.normSq (x - z₀) + ε ^ 2) ^ a * w x) m) :
    Integrable (fun x => w x • bpzSoftDeriv a ε x z₀) m := by
  refine Integrable.mono' (by fun_prop) ?_
    (Eventually.of_forall fun x => bpzSoftDeriv_norm_smul_le_self hε x hw0 z₀)
  exact hw.aestronglyMeasurable.smul (bpzSoftDeriv_continuous_left  hε z₀).aestronglyMeasurable

/-- The softened mass is differentiable, with derivative `bpzSoftMassDeriv`. -/
theorem hasFDerivAt_bpzSoftMassReal (hw0 : ∀ x, 0 ≤ w x) (hint : Integrable (fun x => (Complex.normSq (x - z₀) + ε ^ 2) ^ a * w x) m) :
    HasFDerivAt (bpzSoftMassReal a ε w m) (bpzSoftMassDeriv a ε w m z₀) z₀ := by
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := m)
    (F := fun z x => (Complex.normSq _ + ε ^ 2) ^ a * w x)
    (F' := fun z x => w x • bpzSoftDeriv a ε x z)
    (bound := fun x => 2 * |a| / ε * (2 * (1 + 1 / ε ^ 2)) ^ |a| *
      ((Complex.normSq _ + ε ^ 2) ^ a * w x))
    (Metric.ball_mem_nhds z₀ one_pos) (Eventually.of_forall fun z =>
                                   ((bpzSoft_measurable_rpow (a := a) (ε := ε) z).mul hw).aestronglyMeasurable) hint (hw.aestronglyMeasurable.smul (bpzSoftDeriv_continuous_left (a := a) hε z₀).aestronglyMeasurable) ?_ (hint.const_mul _) ?_
  · refine Eventually.of_forall fun x z hz => ?_
    rw [Metric.mem_ball', dist_eq_norm] at hz
    refine (bpzSoftDeriv_norm_smul_le_self hε x hw0 z).trans ?_
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (bpzSoft_rpow_le_of_norm_le_one  hε x _ hz.le) (hw0 x)) (by positivity)).trans_eq (by ring)
  · refine Eventually.of_forall fun x z _ => ?_
    exact (show HasFDerivAt .. by
        refine ((bpzSoft_hasFDerivAt_base  ..).rpow_const (Or.inl (bpzSoft_base_pos hε ..).ne')).congr_fderiv ?_
        ext h
        grind [bpzSoftDeriv_apply, smul_eq_mul, bpzSoft_innerSL_apply]).mul_const _

/-- The first derivative of the softened mass is bounded by `(2|a|/ε)` times the mass. -/
theorem norm_bpzSoftMassDeriv_le (hw0 : ∀ x, 0 ≤ w x) (hint : Integrable (fun x => (Complex.normSq (x - z₀) + ε ^ 2) ^ a * w x) m) :
    ‖bpzSoftMassDeriv a ε w m z₀‖ ≤ 2 * |a| / ε * bpzSoftMassReal a ε w m z₀ := (rfl.trans_le (norm_integral_le_integral_norm _)).trans ((integral_mono (bpzSoftMassDeriv_integrable_integrand hε hw hw0 hint).norm (by fun_prop) fun x => bpzSoftDeriv_norm_smul_le_self hε x hw0 z₀).trans_eq (integral_const_mul _ _))

omit hε hw

/-- A logarithm near one is controlled uniformly by the relative distance. -/
theorem reflected_log_near_one_bound (x : ℝ) {q : ℝ} (hq : 0 ≤ q) (hq₂ : q ≤ 1 / 2) (hlo : 1 - q ≤ x) (hhi : x ≤ 1 + q) : |Real.log x| ≤ 2 * q := by
  have hx : 0 < x := by linarith
  have hu := Real.log_le_sub_one_of_pos hx
  have hl := Real.one_sub_inv_le_log_of_pos hx
  have hinv : x⁻¹ ≤ 1 + 2 * q := by
    rw [inv_eq_one_div, div_le_iff₀ hx]
    nlinarith
  grind

/-- The actual cutoff cross-covariance bound is the radius ratio plus an arbitrary cutoff error. -/
theorem reflected_lateral_cutoff_cross_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} {Xc : Ω → ℂ → ℝ → ℝ} (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc) (hm : Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 p.2.1 p.2.2)) {ρ : ℝ} (hρ : 0 < ρ) {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ originLateralChart ρ) {R s η : ℝ} (hR : R ≤ 1 / 2) (hs : 0 < s) (hη : 0 < η) :
    ∃ d : ℝ, 0 < d ∧ ∀ ε ε', 0 < ε → ε ≤ min d ρ →
      0 < ε' → ε' ≤ min d ρ → ∀ x ∈ K, ∀ y ∈ K,
      s ≤ ‖x - y‖ → ‖y‖ ≤ R * ‖x‖ →
      |gaussianCovariance P (fun ω => originLateralCircleRegularization Xc ρ ω ε x)
        (fun ω => originLateralCircleRegularization Xc ρ ω ε' y)| ≤ 2 * R + η := by
  obtain ⟨d, hd, hb⟩ := (show ∃ d : ℝ, 0 < d ∧ ∀ ε ε', 0 < ε → ε ≤ min d ρ → 0 < ε' → ε' ≤ min d ρ → ∀ x ∈ K, ∀ y ∈ K, s ≤ ‖x - y‖ → |gaussianCovariance P (fun ω => originLateralCircleRegularization Xc ρ ω ε x) (fun ω => originLateralCircleRegularization Xc ρ ω ε' y) - (gffKernel x y - originRadialCovariance (-Real.log ‖x‖) y)| < η by
      obtain ⟨δ, hδ, hR⟩ := originCircleRadialL2_uniform_mixed_covariance_approx hX ρ hc hρ hK (half_pos hη)
      let d := min δ (min (s / 4) (η / 4))
      refine ⟨d, lt_min hδ (lt_min (by positivity) (by positivity)), ?_⟩
      intro ε ε' hε hεd hε' hε'd x hx y hy hxy
      have hdδ : d ≤ δ := min_le_left _ _
      have hds : d ≤ _ := (min_le_right _ _).trans (min_le_left _ _)
      have hdη : d ≤ _ := (min_le_right _ _).trans (min_le_right _ _)
      have hεs  := (hεd.trans (min_le_left _ _)).trans hds
      have hε's  := (hε'd.trans (min_le_left _ _)).trans hds
      have hεη  := (hεd.trans (min_le_left _ _)).trans hdη
      have hε'η  := (hε'd.trans (min_le_left _ _)).trans hdη
      have hrad := hR ε ε' hε (le_min
                    ((hεd.trans (min_le_left _ _)).trans hdδ) (hεd.trans (min_le_right _ _))) hε' (le_min
                           ((hε'd.trans (min_le_left _ _)).trans hdδ) (hε'd.trans (min_le_right _ _))) x hx y hy
      have hcircle := abs_circleKernel_sub_gffKernel_le x y _ (Real.log (1 / ε')) (by
        rw [exp_neg_log_one_div hε, exp_neg_log_one_div hε']
        linarith)
      rw [exp_neg_log_one_div hε, exp_neg_log_one_div hε'] at hcircle
      rw [originLateralCircleRegularization_gaussianCovariance hX ρ hc hm hρ,
        originCircleLateralL2_covariance_expansion hX hc hρ x hρ y _ _ (originLateralChart_cutoff_lower ρ (hKU hx) hε (hεd.trans (min_le_right _ _))) (originLateralChart_cutoff_lower ρ (hKU hy) hε' (hε'd.trans (min_le_right _ _))),
        ← gaussianCovariance_circleL2_eq hX hc,
        (fun x y r s => isCircleAverage_covariance hX x hc r y s)]
      rw [show clampedRadialPointCovariance hc ρ x y = originRadialCovariance (-Real.log ‖x‖) y by
          have hx := (hKU hx)
          have hy := (hKU hy)
          change 2 * ρ < _ at hx
          change 2 * ρ < _ at hy
          unfold clampedRadialPointCovariance
          rw [clampedLogRadius_eq (ρ := ρ) x (by linarith),
            clampedLogRadius_eq (ρ := ρ) y (by linarith),
            covariance_congr_ae (circleAverageL2_ae_eq _ hc) (circleAverageL2_ae_eq _ hc)]
          exact origin_circle_radial_covariance X Xc hX hc _ y] at hrad
      rw [show ∀ A B C D : ℝ,  A - B  - (C - D) =  A - C  - (B - D) by grind]
      exact ((abs_sub
    _
    _).trans_lt (add_lt_add_of_le_of_lt hcircle hrad)).trans_le
        (by linarith))
  refine ⟨d, hd, ?_⟩
  intro ε ε' hε hεd hε' hε'd x hx y hy hxy hrelative
  have hlimit := hb ε ε' hε hεd hε' hε'd x hx y hy hxy
  have hkernel : |gffKernel x y - originRadialCovariance (-Real.log ‖x‖) y| ≤ 2 * R := by
      have hw := (originLateralChart_ne_zero ρ hρ (hKU hx))
      have hwpos  := norm_pos_iff.mpr hw
      exact (show |gffKernel x y - originRadialCovariance (-Real.log ‖x‖) y| ≤ 2 * (‖y‖ / ‖x‖) by
          have hv : y ≠ 0 := (originLateralChart_ne_zero ρ hρ (hKU hy))
          have hsep : ‖y‖ ≤ ‖x‖ / 2 := (by nlinarith)
          have hwpos : 0 < ‖x‖ := norm_pos_iff.mpr hw
          have hnorm : ‖y‖ < ‖x‖ := by linarith
          have hupper := norm_sub_le x y
          have hlower : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by
            simpa using norm_add_le (x - y) y
          have hlog := reflected_log_near_one_bound (q := ‖y‖ / ‖x‖) (‖x - y‖ / ‖x‖) (div_nonneg (norm_nonneg _) hwpos.le) ((div_le_iff₀ hwpos).mpr (by linarith)) (by
              rw [← div_self hwpos.ne', ← sub_div, div_le_div_iff_of_pos_right hwpos]
              linarith) (by
              rw [← div_self hwpos.ne', ← add_div, div_le_div_iff_of_pos_right hwpos]
              assumption)
          rw [origin_lateralKernel_cancellation hw hv, max_eq_left hnorm.le]
          have he : -Real.log ‖x - y‖ + Real.log ‖x‖ =
              -Real.log (‖x - y‖ / ‖x‖) := by
            rw [Real.log_div (norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hnorm.ne (congrArg norm h.symm))).ne' hwpos.ne']
            ring
          rwa [he, abs_neg]).trans
        (mul_le_mul_of_nonneg_left ((div_le_iff₀ hwpos).mpr hrelative) (by norm_num))
  have htri := abs_sub_le
    (gaussianCovariance P (fun ω => originLateralCircleRegularization Xc ρ ω ε x)
      fun ω => originLateralCircleRegularization Xc ρ ω ε' y)
    (gffKernel x y - originRadialCovariance (-Real.log ‖x‖) y) 0
  grind

end DOZZ.Proofs
