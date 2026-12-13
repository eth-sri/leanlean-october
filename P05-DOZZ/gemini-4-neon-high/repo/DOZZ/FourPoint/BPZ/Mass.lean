/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.FourPoint.BPZ.Weight
public import DOZZ.GMC.SharpMoments.SeibergMoment
public import DOZZ.GMC.SharpMoments.SeibergPieces
public import DOZZ.GMC.SharpMoments.MomentRange
public import DOZZ.Statements.FourPoint.FourPointT

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace DOZZ.Proofs

/-- The softened degenerate four-point mass of a measure. -/
noncomputable def bpzMass (γ χ α₁ α₂ α₃ ε : ℝ) (m : Measure ℂ) (z : ℂ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (bpzSoftWeight γ χ α₁ α₂ α₃ ε z x) ∂m

variable {γ χ α₁ α₂ α₃ : ℝ}

theorem measurable_bpzMass_measure (ε : ℝ) (z : ℂ) :
    Measurable (fun m : Measure ℂ => bpzMass γ χ α₁ α₂ α₃ ε m z) :=
  Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp (measurable_bpzSoftWeight ε z))

/-- The far disk used for lower bounds of the mass, for `z` in the closed ball of radius `R`. -/
noncomputable def bpzFarBall (R : ℝ) : Set ℂ := Metric.ball (((R + 4 : ℝ)) : ℂ) (1 / 2)

theorem bpzFarBall_measurableSet (R : ℝ) : MeasurableSet (bpzFarBall R) :=
  Metric.isOpen_ball.measurableSet

theorem bpzFarBall_bounded (R : ℝ) : Bornology.IsBounded (bpzFarBall R) := Metric.isBounded_ball

/-- The softened weight is bounded below on the far disk, uniformly for `‖z‖ ≤ R` and
`0 ≤ ε ≤ 1`. -/
theorem bpzSoftWeight_ge_on_farBall (R : ℝ) (hR : 0 ≤ R) :
    ∃ c : ℝ, 0 < c ∧ ∀ z : ℂ, ‖z‖ ≤ R → ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 →
      ∀ x ∈ bpzFarBall R, c ≤ bpzSoftWeight γ χ α₁ α₂ α₃ ε z x := by
  set L : ℝ := (2 * R + 6) ^ 2 + 1 with hL
  have hL1 : 1 ≤ L := by rw [hL]; linarith only [sq_nonneg (2 * R + 6)]
  have hLinv : L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL1
  refine ⟨L ^ (-|γ * χ / 2|) * (L ^ (-|-(γ * α₁)|) * L ^ (-|-(γ * α₂)|) *
      L ^ (-|γ * (α₁ + α₂ + α₃ - χ)|)), by positivity, fun z hz ε hε0 hε1 x hx => ?_⟩
  rw [bpzFarBall, Metric.mem_ball, dist_eq_norm] at hx
  have hc : ‖(((R + 4 : ℝ)) : ℂ)‖ = R + 4 := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have h2 := norm_sub_norm_le (((R + 4 : ℝ)) : ℂ) x; rw [norm_sub_rev, hc] at h2
  have hx1 : R + 3 ≤ ‖x‖ := by linarith
  have hx2 : ‖x‖ ≤ R + 5 := by linarith [norm_sub_norm_le x (((R + 4 : ℝ)) : ℂ), hc]
  have hxz1 : 3 ≤ ‖x - z‖ := by linarith [norm_sub_norm_le x z]
  have hxz2 : ‖x - z‖ ≤ 2 * R + 5 := by linarith [norm_sub_le x z]
  have hxo1 : R + 2 ≤ ‖x - 1‖ := by linarith [norm_sub_norm_le x 1, norm_one (α := ℂ)]
  have hxo2 : ‖x - 1‖ ≤ R + 6 := by linarith [norm_sub_le x 1, norm_one (α := ℂ)]
  have hnp : normPlus x = ‖x‖ := max_eq_right (by linarith)
  have hRL : R + 6 ≤ L := by rw [hL]; nlinarith
  have hb0a : 1 ≤ Complex.normSq (x - z) + ε ^ 2 := by
    rw [Complex.normSq_eq_norm_sq]; linarith only [sq_nonneg ε, pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) hxz1 2]
  have hb0b : Complex.normSq (x - z) + ε ^ 2 ≤ L := by
    rw [Complex.normSq_eq_norm_sq, hL]; linarith only [pow_le_pow_left₀ (norm_nonneg _) hxz2 2, pow_le_one₀ (n := 2) hε0 hε1, hR]
  have f0 := coulombWeight_le_rpow hL1 (hLinv.trans hb0a) hb0b (γ * χ / 2)
  have f1 := coulombWeight_le_rpow hL1 (hLinv.trans (by linarith)) (by linarith : ‖x‖ ≤ L) (-(γ * α₁))
  have f2 := coulombWeight_le_rpow hL1 (hLinv.trans (by linarith)) (by linarith : ‖x - 1‖ ≤ L) (-(γ * α₂))
  have f3 := coulombWeight_le_rpow hL1 (hLinv.trans (by rw [hnp]; linarith)) (by rw [hnp]; linarith : normPlus x ≤ L) (γ * (α₁ + α₂ + α₃ - χ))
  unfold bpzSoftWeight bpzBaseWeight
  have _ : 0 ≤ ‖x‖ ^ (-(γ * α₁)) := Real.rpow_nonneg (norm_nonneg _) _
  have _ : 0 ≤ ‖x - 1‖ ^ (-(γ * α₂)) := Real.rpow_nonneg (norm_nonneg _) _
  gcongr

/-- The mass is at least a fixed positive multiple of the chaos mass of the far disk. -/
theorem bpzMass_ge_farBall (R : ℝ) (hR : 0 ≤ R) :
    ∃ c : ℝ, 0 < c ∧ ∀ z : ℂ, ‖z‖ ≤ R → ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 → ∀ m : Measure ℂ,
      ENNReal.ofReal c * m (bpzFarBall R) ≤ bpzMass γ χ α₁ α₂ α₃ ε m z := by
  obtain ⟨c, hc, hcw⟩ := bpzSoftWeight_ge_on_farBall (γ := γ) (χ := χ) (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) R hR
  refine ⟨c, hc, fun z hz ε hε0 hε1 m => ?_⟩
  rw [← setLIntegral_const, bpzMass]
  exact (setLIntegral_mono' (bpzFarBall_measurableSet R) fun x hx =>
    ENNReal.ofReal_le_ofReal (hcw z hz ε hε0 hε1 x hx)).trans (setLIntegral_le_lintegral _ _)

/-- Every negative moment of the chaos mass of the far disk is finite. -/
theorem bpz_farBall_negMoment_lt_top
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (R q : ℝ) (hq : 0 ≤ q) :
    ∫⁻ ω, ENNReal.rpow (M ω (bpzFarBall R)) (-q) ∂P < ⊤ := by
  simpa [gmcMassMoment] using (equatorGFF_GMC_moment_range P X hX γ hγ hγ2 M hM (bpzFarBall R)
    Metric.isOpen_ball Metric.isBounded_ball (Metric.nonempty_ball.mpr (by norm_num)) (-q)).mpr
    (by have : 0 < 4 / γ ^ 2 := by positivity; linarith)

/-- A lower bound transfers to negative powers. -/
theorem bpz_rpow_neg_le_of_le {a b : ℝ≥0∞} {c : ℝ} (hc : 0 < c) (hb : b ≠ ⊤)
    (hab : ENNReal.ofReal c * b ≤ a) (q : ℝ) (hq : 0 ≤ q) :
    ENNReal.rpow a (-q) ≤ ENNReal.ofReal (c ^ (-q)) * ENNReal.rpow b (-q) := by
  calc ENNReal.rpow a (-q) ≤ (ENNReal.ofReal c * b) ^ (-q) := by
        rw [ENNReal.rpow_neg, ENNReal.rpow_neg]; exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow hab hq)
    _ = ENNReal.ofReal c ^ (-q) * b ^ (-q) := ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top hb (-q)
    _ = ENNReal.ofReal (c ^ (-q)) * ENNReal.rpow b (-q) := by rw [ENNReal.ofReal_rpow_of_pos hc]; rfl

/-- Uniform finiteness of the negative moments of the mass. -/
theorem bpzMass_negMoment_uniform
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (R : ℝ) (hR : 0 ≤ R) (q : ℝ) (hq : 0 ≤ q) :
    ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ z : ℂ, ‖z‖ ≤ R → ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 →
      ∫⁻ ω, ENNReal.rpow (bpzMass γ χ α₁ α₂ α₃ ε (M ω) z) (-q) ∂P ≤ B := by
  obtain ⟨c, hc, hlow⟩ := bpzMass_ge_farBall (γ := γ) (χ := χ) (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) R hR
  refine ⟨ENNReal.ofReal (c ^ (-q)) * ∫⁻ ω, ENNReal.rpow (M ω (bpzFarBall R)) (-q) ∂P,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (bpz_farBall_negMoment_lt_top P X hX hγ hγ2 M hM R q hq),
    fun z hz ε hε0 hε1 => by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_mono fun ω => by
        have := hM.1 ω
        exact bpz_rpow_neg_le_of_le hc (measure_ne_top _ _) (hlow z hz ε hε0 hε1 (M ω)) q hq⟩

/-- The mass is almost surely positive. -/
theorem bpzMass_pos_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (z : ℂ) :
    ∀ᵐ ω ∂P, 0 < bpzMass γ χ α₁ α₂ α₃ ε (M ω) z := by
  obtain ⟨c, hc, hlow⟩ := bpzMass_ge_farBall (γ := γ) (χ := χ) (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) ‖z‖ (norm_nonneg z)
  have hae := ae_lt_top' ((gmc_set_mass_aemeasurable_of_isGMCOf P X hX γ hγ hγ2 M hM _ (bpzFarBall_measurableSet ‖z‖)).pow_const (-1 : ℝ))
    (bpz_farBall_negMoment_lt_top P X hX hγ hγ2 M hM ‖z‖ 1 zero_le_one).ne
  filter_upwards [hae] with ω hω
  have hpos : M ω (bpzFarBall ‖z‖) ≠ 0 := fun h0 => by rw [h0] at hω; simp [ENNReal.zero_rpow_of_neg] at hω
  exact lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc).ne' hpos).bot_lt (hlow z le_rfl ε hε0 hε1 (M ω))

/-- The reduced four-point function, written with the real degenerate weight. -/
theorem fourPointT_eq_bpzMass
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M) (μ : ℝ) (z : ℂ) :
    fourPointT P M γ μ (-χ) α₁ α₂ α₃ z =
      2 * μ ^ (-fourPointSExp γ (-χ) α₁ α₂ α₃) / γ *
        Real.Gamma (fourPointSExp γ (-χ) α₁ α₂ α₃) *
        (∫⁻ ω, ENNReal.rpow (bpzMass γ χ α₁ α₂ α₃ 0 (M ω) z)
          (-fourPointSExp γ (-χ) α₁ α₂ α₃) ∂P).toReal := by
  unfold fourPointT; congr 2; refine lintegral_congr_ae ?_
  filter_upwards [gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM z,
    gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM 0,
    gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM 1] with ω hz h0 h1
  rw [coulombMass_eq_lintegral_bpzSoftWeight (M ω) z hz h0 h1]; rfl

/-- The degenerate four-point mass is almost surely finite. -/
theorem bpzMass_lt_top_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (hχ : 0 < χ) (hα₁ : α₁ < Q γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ)
    (ε : ℝ) (z : ℂ) (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    ∀ᵐ ω ∂P, bpzMass γ χ α₁ α₂ α₃ ε (M ω) z < ⊤ := by
  have hQ : 0 < Q γ := by unfold Q; positivity
  have hg : 0 < 2 / γ := by positivity
  let t : ℝ := min (4 / γ ^ 2) (min (2 / γ * (Q γ - -χ)) (min (2 / γ * (Q γ - α₁))
    (min (2 / γ * (Q γ - α₂)) (min (2 / γ * (Q γ - α₃)) (2 / γ * (Q γ - (α₃ - χ))))))) / 2
  have hm0 : 0 < 2 * t := by
    dsimp [t]; rw [mul_div_cancel₀ _ two_ne_zero]
    simp only [lt_min_iff]
    exact ⟨by positivity, mul_pos hg (by linarith), mul_pos hg (by linarith), mul_pos hg (by linarith),
      mul_pos hg (by linarith), mul_pos hg (by linarith)⟩
  have htpos : 0 < t := by linarith
  have ht1 : t < 4 / γ ^ 2 := by linarith [min_le_left (4 / γ ^ 2) (min (2 / γ * (Q γ - -χ)) (min (2 / γ * (Q γ - α₁)) (min (2 / γ * (Q γ - α₂)) (min (2 / γ * (Q γ - α₃)) (2 / γ * (Q γ - (α₃ - χ)))))))]
  have ht2 : t < 2 / γ * (Q γ - -χ) := by linarith [(min_le_right _ _).trans (min_le_left _ _)]
  have ht3 : t < 2 / γ * (Q γ - α₁) := by linarith [(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))]
  have ht4 : t < 2 / γ * (Q γ - α₂) := by linarith [(min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))]
  have ht5 : t < 2 / γ * (Q γ - α₃) := by linarith [(min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))]
  have ht6 : t < 2 / γ * (Q γ - (α₃ - χ)) := by linarith [(min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))]
  have hae_fin : ∀ {Y : Ω → ℝ≥0∞}, AEMeasurable Y P → ∫⁻ ω, ENNReal.rpow (Y ω) t ∂P < ⊤ → ∀ᵐ ω ∂P, Y ω < ⊤ :=
    fun hY hfin => (ae_lt_top' (hY.pow_const t) hfin.ne).mono fun ω hω => by_contra fun h => by
      rw [not_lt, top_le_iff] at h; rw [h, ENNReal.top_rpow_of_pos htpos] at hω; exact lt_irrefl _ hω
  have hfin3 := hae_fin (gmc_coulombMass_aemeasurable P X hX γ hγ hγ2 M hM ![-χ, α₁, α₂] ![z, 0, 1] α₃)
    (coulombMass_moment_lt_top_of_pos P X hX γ hγ hγ2 M hM ![z, 0, 1]
      (fun i j hij => by fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; revert hij; simp [hz0, hz1, eq_comm]))
      ![-χ, α₁, α₂] α₃ t htpos ht1 (fun k => by fin_cases k <;> simp <;> linarith) ht5)
  have hfin2 := hae_fin (gmc_coulombMass_aemeasurable P X hX γ hγ hγ2 M hM ![α₁, α₂] ![0, 1] (α₃ - χ))
    (coulombMass_moment_lt_top_of_pos P X hX γ hγ hγ2 M hM ![0, 1]
      (fun i j hij => by fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; revert hij; simp))
      ![α₁, α₂] (α₃ - χ) t htpos ht1 (fun k => by fin_cases k <;> simpa) ht6)
  filter_upwards [hfin3, hfin2, gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM z,
    gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM 0,
    gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM 1] with ω h3 h2 hz h0 h1
  rw [coulombMass_eq_lintegral_bpzSoftWeight (M ω) z hz h0 h1] at h3
  have h2' : ∫⁻ x, ENNReal.ofReal (bpzBaseWeight γ χ α₁ α₂ α₃ x) ∂M ω < ⊤ := by
    rw [coulombMass_eq_lintegral_coulombWeight] at h2
    refine (lintegral_congr_ae ?_).symm.trans_lt h2
    filter_upwards [ae_iff.mpr (by simpa using h0 : M ω {x | ¬x ≠ 0} = 0),
      ae_iff.mpr (by simpa using h1 : M ω {x | ¬x ≠ 1} = 0)] with x hx0 hx1
    have hn : 0 < normPlus x := bpz_normPlus_pos x
    have h₁ : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have h₂ : 0 < ‖x - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx1)
    unfold coulombWeight
    simp only [Fin.prod_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.prod_univ_zero, mul_one, sub_zero]
    change ((ENNReal.ofReal (normPlus x / ‖x‖)) ^ (γ * α₁) * (ENNReal.ofReal (normPlus x / ‖x - 1‖)) ^ (γ * α₂)) *
        (ENNReal.ofReal (normPlus x)) ^ (γ * (α₃ - χ)) = _
    rw [ENNReal.ofReal_rpow_of_pos (div_pos hn h₁), ENNReal.ofReal_rpow_of_pos (div_pos hn h₂), ENNReal.ofReal_rpow_of_pos hn,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (div_pos hn h₁).le _),
      ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (div_pos hn h₁).le _) (Real.rpow_nonneg (div_pos hn h₂).le _))]
    congr 1; unfold bpzBaseWeight
    rw [Real.div_rpow hn.le h₁.le, Real.div_rpow hn.le h₂.le, Real.rpow_neg h₁.le, Real.rpow_neg h₂.le,
      show γ * (α₁ + α₂ + α₃ - χ) = γ * α₁ + (γ * α₂ + γ * (α₃ - χ)) by ring, Real.rpow_add hn, Real.rpow_add hn]; field_simp
  let A : ℝ := 2 ^ (γ * χ / 2); let c : ℝ := (ε ^ 2) ^ (γ * χ / 2)
  have hA : 0 ≤ A := by positivity
  have hc : 0 ≤ c := Real.rpow_nonneg (sq_nonneg ε) _
  have hm0' : Measurable fun x => ENNReal.ofReal (bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x) :=
    ENNReal.measurable_ofReal.comp (measurable_bpzSoftWeight 0 z)
  have hmb : Measurable fun x => ENNReal.ofReal (bpzBaseWeight γ χ α₁ α₂ α₃ x) :=
    ENNReal.measurable_ofReal.comp measurable_bpzBaseWeight
  calc bpzMass γ χ α₁ α₂ α₃ ε (M ω) z
      ≤ ∫⁻ x, ENNReal.ofReal A * (ENNReal.ofReal (bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x) +
          ENNReal.ofReal c * ENNReal.ofReal (bpzBaseWeight γ χ α₁ α₂ α₃ x)) ∂M ω := lintegral_mono fun x => by
        rw [← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_add (bpzSoftWeight_nonneg 0 z x) (mul_nonneg hc (bpzBaseWeight_nonneg x)),
          ← ENNReal.ofReal_mul hA]
        refine ENNReal.ofReal_le_ofReal ?_
        have hadd : (Complex.normSq (x - z) + ε ^ 2) ^ (γ * χ / 2) ≤
            A * (Complex.normSq (x - z) ^ (γ * χ / 2) + c) := by
          have hu := Complex.normSq_nonneg (x - z); have hv := sq_nonneg ε
          calc (Complex.normSq (x - z) + ε ^ 2) ^ (γ * χ / 2)
              ≤ (2 * max (Complex.normSq (x - z)) (ε ^ 2)) ^ (γ * χ / 2) :=
                Real.rpow_le_rpow (add_nonneg hu hv) (by rcases le_total (Complex.normSq (x - z)) (ε ^ 2) with h | h <;> [rw [max_eq_right h]; rw [max_eq_left h]] <;> linarith) (by positivity)
            _ = A * (max (Complex.normSq (x - z)) (ε ^ 2)) ^ (γ * χ / 2) := Real.mul_rpow (by norm_num) (le_max_of_le_left hu)
            _ ≤ A * (Complex.normSq (x - z) ^ (γ * χ / 2) + c) := mul_le_mul_of_nonneg_left
                (by rcases le_total (Complex.normSq (x - z)) (ε ^ 2) with h | h <;> [rw [max_eq_right h]; rw [max_eq_left h]] <;> linarith [Real.rpow_nonneg hu (γ * χ / 2), Real.rpow_nonneg hv (γ * χ / 2)]) hA
        unfold bpzSoftWeight; rw [show (0 : ℝ) ^ 2 = 0 by norm_num, add_zero]
        exact (mul_le_mul_of_nonneg_right hadd (bpzBaseWeight_nonneg x)).trans_eq (by ring)
    _ = ENNReal.ofReal A * (∫⁻ x, ENNReal.ofReal (bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x) ∂M ω +
          ENNReal.ofReal c * ∫⁻ x, ENNReal.ofReal (bpzBaseWeight γ χ α₁ α₂ α₃ x) ∂M ω) := by
        rw [lintegral_const_mul _ (hm0'.add (hmb.const_mul _)), lintegral_add_left hm0', lintegral_const_mul _ hmb]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr ⟨h3, ENNReal.mul_lt_top ENNReal.ofReal_lt_top h2'⟩)

end DOZZ.Proofs
