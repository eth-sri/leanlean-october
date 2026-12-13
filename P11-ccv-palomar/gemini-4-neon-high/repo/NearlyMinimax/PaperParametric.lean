module

public import NearlyMinimax.Projection
public import NearlyMinimax.CellPolynomialProjection
public import NearlyMinimax.GridProjection
public import NearlyMinimax.HolderTaylorBridge
public import NearlyMinimax.ConditionalLaw
public import NearlyMinimax.Risk
public import NearlyMinimax.ParametricLower
public import NearlyMinimax.PaperGoals

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal

noncomputable section
namespace NearlyMinimax

set_option maxHeartbeats 1000000 in
private lemma quad_cov_rule {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ε : ι → Ω → ℝ) (V : ℝ)
    (hε : ∀ i, MemLp (ε i) 4 μ) (hind : iIndepFun ε μ)
    (hmean : ∀ i, (∫ ω, ε i ω ∂μ) = 0) (hsecond : ∀ i, (∫ ω, ε i ω ^ 2 ∂μ) = V)
    (hprodLp : ∀ i j, MemLp (fun ω => ε i ω * ε j ω) 2 μ)
    (hcov : ∀ i j, (∫ ω, ε i ω * ε j ω ∂μ) = if i = j then V else 0) (i j l m : ι) :
    covariance (fun ω => ε i ω * ε j ω) (fun ω => ε l ω * ε m ω) μ =
      (if i = l ∧ j = m then (if i = j then (∫ ω, ε i ω ^ 4 ∂μ) - V ^ 2 else V ^ 2) else 0) +
      (if i = m ∧ j = l ∧ i ≠ j then V ^ 2 else 0) := by
  have h4 : (∫ ω, ε i ω * ε j ω * ε l ω * ε m ω ∂μ) =
      if i = j then if l = m then (if i = l then (∫ ω, ε i ω ^ 4 ∂μ) else V ^ 2) else 0
      else if i = l ∧ j = m then V ^ 2 else if i = m ∧ j = l then V ^ 2 else 0 := by
    let L : List ι := [i, j, l, m]
    have hid (ω : Ω) : ε i ω * ε j ω * ε l ω * ε m ω = ∏ u : ι, ε u ω ^ L.count u := by
      have h1 := Finset.prod_list_map_count L (fun u => ε u ω)
      simp only [L, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, ← mul_assoc] at h1
      rw [h1]
      exact Finset.prod_subset (Finset.subset_univ _) fun u _ hu => by
        rw [List.count_eq_zero.mpr (by simpa using hu), pow_zero]
    simp_rw [hid]
    have hiP : iIndepFun (fun u ω => ε u ω ^ L.count u) μ :=
      hind.comp (fun u y => y ^ L.count u) (fun _ => measurable_id.pow_const _)
    rw [hiP.integral_fun_prod_eq_prod_integral fun u => ((hε u).aestronglyMeasurable).pow _,
      ← Finset.prod_subset (Finset.subset_univ L.toFinset) fun u _ hu => by
        simp [List.count_eq_zero.mpr (by simpa using hu)]]
    clear hid hiP hprodLp hcov
    by_cases hij : i = j <;> by_cases hil : i = l <;> by_cases him : i = m <;>
      by_cases hjl : j = l <;> by_cases hjm : j = m <;> by_cases hlm : l = m <;>
      subst_vars <;>
      simp_all [L, List.toFinset_cons, List.toFinset_nil, List.count_cons, List.count_nil,
        Finset.prod_insert, Finset.prod_singleton, pow_one, pow_two] <;>
      simp_all [eq_comm, pow_two]
    all_goals exact Or.inl (hsecond _)
  rw [covariance_eq_sub (hprodLp i j) (hprodLp l m)]
  simp only [Pi.mul_apply]; simp_rw [← mul_assoc]
  rw [h4, hcov i j, hcov l m]
  clear hcov hprodLp hε hind hmean hsecond h4
  by_cases hij : i = j <;> by_cases hil : i = l <;> by_cases him : i = m <;>
    by_cases hjl : j = l <;> by_cases hjm : j = m <;> by_cases hlm : l = m <;>
    subst_vars <;> simp_all [eq_comm, pow_two]

theorem paper_parametric {d : ℕ} (C : ModelConstants d) : ParametricClaim C := by
  intro _ hparametric
  obtain ⟨c, hc, hlower⟩ := parametric_minimax_lower C
  let q : ℕ := (C.order + 1) ^ d
  have hq : 0 < q := by positivity
  let Kgrid : ℝ := 4 * max C.fourthBound (2 * C.varianceUpper ^ 2) + 32 * C.varianceUpper * C.holderBound ^ 2
  let Kapprox : ℝ := 4 * (taylorErrorFactor C * C.holderBound * (2 * (2 * q : ℝ) ^ ((d : ℝ)⁻¹)) ^ C.smoothness) ^ 4
  let K : ℝ := Kgrid + Kapprox + 2 * q * (C.varianceUpper - C.varianceLower) ^ 2
  have hV : 0 < C.varianceUpper := C.varianceLower_pos.trans C.variance_interval
  have hKgrid : 0 ≤ Kgrid := by
    have : 0 ≤ max C.fourthBound (2 * C.varianceUpper ^ 2) := (by positivity : 0 ≤ 2 * C.varianceUpper ^ 2).trans (le_max_right _ _)
    dsimp [Kgrid]; positivity
  have hKapprox : 0 ≤ Kapprox := by dsimp [Kapprox]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let A := max (Real.sqrt (2 * K)) (max 1 c⁻¹)
  have hA1 : (1 : ℝ) ≤ A := (le_max_left 1 c⁻¹).trans (le_max_right _ _)
  have hA : 0 < A := lt_of_lt_of_le zero_lt_one hA1
  have hAc : A⁻¹ ≤ c := ((inv_le_inv₀ hA (inv_pos.mpr hc)).mpr ((le_max_right 1 c⁻¹).trans (le_max_right _ _))).trans_eq (inv_inv c)
  refine ⟨A, hA, fun n hn => ?_⟩
  have hnpos : 0 < n := by omega
  have hnreal : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hscale := Real.rpow_nonneg hnreal.le (-(1 / 2 : ℝ))
  refine ⟨(ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hAc hscale)).trans (hlower n hn), ?_⟩
  have hMSE : minimaxRisk C n ≤ ENNReal.ofReal (K * (1 / (n : ℝ) + (n : ℝ) ^ (-(4 * C.smoothness / d)))) := by
    by_cases hbudget : 2 * q ≤ n
    · let r := ((n : ℝ) / (2 * q)) ^ ((d : ℝ)⁻¹)
      let k := ⌊r⌋₊
      have hdreal : (0 : ℝ) < d := by exact_mod_cast C.dimension_pos
      have hnreal2 : 2 * (q : ℝ) ≤ n := by exact_mod_cast hbudget
      have hr1 : 1 ≤ r := Real.one_le_rpow ((le_div_iff₀ (by positivity : (0 : ℝ) < 2 * q)).mpr (by simpa using hnreal2)) (inv_nonneg.mpr hdreal.le)
      have hk : 0 < k := Nat.floor_pos.mpr hr1
      have hroot : r ^ d = (n : ℝ) / (2 * q) := Real.rpow_inv_natCast_pow (by positivity) C.dimension_pos.ne'
      have hcolumns : (k : ℝ) ^ d * (C.order + 1 : ℕ) ^ d ≤ (n : ℝ) / 2 := by
        have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * q)).mp ((pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) d).trans_eq hroot)
        rw [show ((C.order + 1 : ℕ) : ℝ) ^ d = q by simp only [q, Nat.cast_pow]]; linarith
      have hr2k : r ≤ 2 * k := by
        have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
        linarith [Nat.lt_floor_add_one r]
      let est : Estimator d n :=
        ⟨fun z => projectionEstimator (1 - empiricalDesignProjection (cellPolynomialDesign (ℓ := C.order)
            (fun i => regularGridCell k hk (z i).1) (fun i => (z i).1))) (fun i => (z i).2), by
          apply empirical_residual_estimator_measurable
          · apply cell_polynomial_design_measurable
            · exact measurable_pi_iff.mpr fun _ => (regular_grid_cell_measurable k hk).comp (by fun_prop)
            · fun_prop
          · fun_prop⟩
      refine (minimaxRisk_le_worstCaseRisk C est).trans (iSup_le fun ⟨θ, hθ⟩ => ?_)
      letI := designLaw_isProbability C θ hθ
      letI : IsProbabilityMeasure (designVectorLaw θ n) := inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Fin n => designLaw θ))
      rw [meanSquaredRisk_conditioning C est θ hθ]
      have hcond : ∀ᵐ x ∂designVectorLaw θ n,
          (∫⁻ u, ENNReal.ofReal ((est.val (samplesFromDesignErrors θ (x, u)) - θ.variance) ^ 2) ∂conditionalErrorLaw θ x) ≤
          ENNReal.ofReal (K * (1 / (n : ℝ) + (n : ℝ) ^ (-(4 * C.smoothness / d)))) := by
        filter_upwards [admissible_conditional_error_facts C θ hθ n] with x ⟨hcube, hε, hind, hmean, hsecond, hfourth⟩
        let μ := conditionalErrorLaw θ x
        let ε : Fin n → (Fin n → ℝ) → ℝ := fun i u => u i
        let B := cellPolynomialDesign (ℓ := C.order) (fun i => regularGridCell k hk (x i)) x
        let Pmat := 1 - empiricalDesignProjection B
        let f : Fin n → ℝ := fun i => θ.regression (x i)
        have hP := empirical_design_projection_spec B
        have hPm := projection_complement _ hP.1 hP.2.1
        have htwo (i : Fin n) : MemLp (ε i) 2 μ := (hε i).mono_exponent (by norm_num : (2 : ENNReal) ≤ 4)
        have hprodLp (i j : Fin n) : MemLp (fun ω => ε i ω * ε j ω) 2 μ := by
          letI : ENNReal.HolderTriple 4 4 2 := ⟨by
            rw [← two_mul, show (4 : ENNReal) = 2 * 2 by norm_num, ENNReal.mul_inv (by simp) (by simp),
              ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]⟩
          convert (hε j).mul (r := 2) (hε i) using 1; funext ω; exact mul_comm (ω i) (ω j)
        have hsq : Integrable (fun ω => (projectionEstimator Pmat (f + fun i => ε i ω) - θ.variance) ^ 2) μ := by
          have hX := projection_estimator_memLp_two μ Pmat hPm.1 f (fun ω i => ε i ω) htwo hprodLp
          simpa only [Real.norm_eq_abs, sq_abs, Pi.sub_apply] using
            (hX.sub (memLp_const θ.variance)).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
        change (∫⁻ ω, ENNReal.ofReal ((projectionEstimator Pmat (f + fun i => ε i ω) - θ.variance) ^ 2) ∂μ) ≤ _
        rw [← ofReal_integral_eq_lintegral_ofReal hsq (Eventually.of_forall fun _ => sq_nonneg _)]
        apply ENNReal.ofReal_le_ofReal
        have hdeg : (n : ℝ) / 2 ≤ Pmat.trace := by
          have := cell_polynomial_residual_degrees (ℓ := C.order) (fun i => regularGridCell k hk (x i)) x
          simp only [Fintype.card_fin, Fintype.card_fun, Nat.cast_pow] at this; linarith
        have htr : 0 < Pmat.trace := (half_pos hnreal).trans_le hdeg
        have hcov := projection_coordinate_covariance μ (fun ω i => ε i ω) θ.variance htwo hind hmean hsecond
        have hraw := projection_estimator_mse_bound μ Pmat hPm.1 hPm.2 htr f (fun ω i => ε i ω)
          θ.variance (max C.fourthBound (2 * θ.variance ^ 2)) (fun i => (∫ ω, ε i ω ^ 4 ∂μ) - θ.variance ^ 2)
          htwo hmean hcov hprodLp (quad_cov_rule μ ε θ.variance hε hind hmean hsecond hprodLp hcov)
          (fun i => by linarith [hfourth i, le_max_left C.fourthBound (2 * θ.variance ^ 2), sq_nonneg θ.variance])
          (le_max_right _ _)
        let b := taylorErrorFactor C * C.holderBound * (1 / k) ^ C.smoothness
        have hb0 : 0 ≤ b := mul_nonneg (mul_nonneg (taylorErrorFactor_pos C).le C.holderBound_pos.le) (Real.rpow_nonneg (by positivity) _)
        have hres : projectionEnergy (Pmat *ᵥ f) ≤ n * b ^ 2 := by
          classical
          choose P hP using fun c => admissible_regression_taylor_cell C θ hθ (regularGridCorner k c) (regular_grid_corner_mem_cube k hk c) (1 / k) (by positivity)
          simpa only [Fintype.card_fin] using cell_polynomial_residual_bound (fun i => regularGridCell k hk (x i)) x f P
            (fun c => (hP c).1) b hb0 fun i => (hP _).2 (x i) (hcube i) (regular_grid_cell_radius k hk (x i) (hcube i))
        have hunif : projectionEnergy (Pmat *ᵥ f) ≤ n * C.holderBound ^ 2 := by
          refine (projection_energy_le Pmat hPm.1 hPm.2 f).trans ?_
          unfold projectionEnergy dotProduct
          exact (Finset.sum_le_sum (g := fun _ => C.holderBound ^ 2) fun i _ => by
            have hs := (sq_le_sq₀ (abs_nonneg _) C.holderBound_pos.le).mpr (admissible_regression_value_bound C θ hθ (x i) (hcube i))
            rw [sq_abs] at hs; simpa only [pow_two] using hs).trans_eq (by simp)
        have hV0 : 0 ≤ θ.variance := C.varianceLower_pos.le.trans hθ.2.2.2.2.2.1
        have hM4 : 0 ≤ max C.fourthBound (2 * θ.variance ^ 2) := (by positivity : 0 ≤ 2 * θ.variance ^ 2).trans (le_max_right _ _)
        have halg : (2 * max C.fourthBound (2 * θ.variance ^ 2) * Pmat.trace + 8 * θ.variance * projectionEnergy (Pmat *ᵥ f)) / Pmat.trace ^ 2 +
            (projectionEnergy (Pmat *ᵥ f) / Pmat.trace) ^ 2 ≤
            (4 * max C.fourthBound (2 * θ.variance ^ 2) + 32 * θ.variance * C.holderBound ^ 2) / n + 4 * b ^ 4 := by
          let e := projectionEnergy (Pmat *ᵥ f)
          have he0 : 0 ≤ e := projectionEnergy_nonneg _
          have hnsq : (n : ℝ) ^ 2 ≤ 4 * Pmat.trace ^ 2 := by
            have := (sq_le_sq₀ hnreal.le (by positivity : 0 ≤ 2 * Pmat.trace)).mpr (by linarith : (n : ℝ) ≤ 2 * Pmat.trace); linarith only [this]
          have hesq : e ^ 2 ≤ (n : ℝ) ^ 2 * b ^ 4 := by
            have := (sq_le_sq₀ he0 (mul_nonneg hnreal.le (sq_nonneg b))).mpr hres; linarith only [this]
          rw [div_pow, ← add_div, show (4 * max C.fourthBound (2 * θ.variance ^ 2) + 32 * θ.variance * C.holderBound ^ 2) / n + 4 * b ^ 4 =
            (4 * max C.fourthBound (2 * θ.variance ^ 2) + 32 * θ.variance * C.holderBound ^ 2 + 4 * b ^ 4 * n) / n by field_simp]
          apply (div_le_div_iff₀ (sq_pos_of_pos htr) hnreal).mpr
          have h1 := mul_nonneg (mul_nonneg hM4 htr.le) (by linarith : 0 ≤ 2 * Pmat.trace - n)
          have h2 := mul_le_mul_of_nonneg_left hunif (by positivity : 0 ≤ 8 * θ.variance * n)
          have h3 := mul_le_mul_of_nonneg_left hnsq (by positivity : 0 ≤ 8 * θ.variance * C.holderBound ^ 2)
          have h4 := mul_le_mul_of_nonneg_left hesq hnreal.le
          have h5 := mul_le_mul_of_nonneg_left hnsq (by positivity : 0 ≤ (n : ℝ) * b ^ 4)
          linarith only [h1, h2, h3, h4, h5]
        have hK1 : 4 * max C.fourthBound (2 * θ.variance ^ 2) + 32 * θ.variance * C.holderBound ^ 2 ≤ Kgrid := by
          have hVu := hθ.2.2.2.2.2.2.1
          have hm := max_le_max_left C.fourthBound (mul_le_mul_of_nonneg_left ((sq_le_sq₀ hV0 (hV0.trans hVu)).mpr hVu) (by norm_num : (0 : ℝ) ≤ 2))
          have hl := mul_le_mul_of_nonneg_right hVu (by positivity : 0 ≤ 32 * C.holderBound ^ 2)
          linarith only [hm, hl]
        have hK2 : 4 * b ^ 4 ≤ Kapprox * (n : ℝ) ^ (-(4 * C.smoothness / d)) := by
          have hkreal : (0 : ℝ) < k := by exact_mod_cast hk
          have hinv : 1 / (k : ℝ) ≤ (2 * (2 * q : ℝ) ^ ((d : ℝ)⁻¹)) * (n : ℝ) ^ (-((d : ℝ)⁻¹)) := by
            have hrpos : 0 < r := Real.rpow_pos_of_pos (by positivity) _
            refine ((div_le_div_iff₀ hkreal hrpos).mpr (by simpa only [one_mul] using hr2k)).trans_eq ?_
            dsimp [r]; rw [Real.div_rpow hnreal.le (by positivity), Real.rpow_neg hnreal.le]; field_simp
          have hp := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hinv C.smoothness_pos.le)
            (mul_nonneg (taylorErrorFactor_pos C).le C.holderBound_pos.le)
          refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb0 hp 4) (by norm_num : (0 : ℝ) ≤ 4)).trans_eq ?_
          rw [Real.mul_rpow (by positivity) (by positivity)]
          have hpow : (((n : ℝ) ^ (-((d : ℝ)⁻¹))) ^ C.smoothness) ^ 4 = (n : ℝ) ^ (-(4 * C.smoothness / d)) := by
            rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by positivity), ← Real.rpow_mul hnreal.le]; congr 1; ring
          simp only [mul_pow, hpow, Kapprox]; ring
        have hfinal : Kgrid / n + Kapprox * (n : ℝ) ^ (-(4 * C.smoothness / d)) ≤
            K * (1 / (n : ℝ) + (n : ℝ) ^ (-(4 * C.smoothness / d))) := by
          have h1 : Kgrid / n ≤ K / n := div_le_div_of_nonneg_right (by dsimp [K]; linarith [show 0 ≤ 2 * (q : ℝ) * (C.varianceUpper - C.varianceLower) ^ 2 by positivity]) hnreal.le
          have h2 : Kapprox * (n : ℝ) ^ (-(4 * C.smoothness / d)) ≤ K * (n : ℝ) ^ (-(4 * C.smoothness / d)) :=
            mul_le_mul_of_nonneg_right (by dsimp [K]; linarith [show 0 ≤ 2 * (q : ℝ) * (C.varianceUpper - C.varianceLower) ^ 2 by positivity]) (Real.rpow_nonneg hnreal.le _)
          linarith [show K * (1 / (n : ℝ) + (n : ℝ) ^ (-(4 * C.smoothness / d))) = K / n + K * (n : ℝ) ^ (-(4 * C.smoothness / d)) by ring]
        exact hraw.trans (halg.trans ((add_le_add (div_le_div_of_nonneg_right hK1 hnreal.le) hK2).trans hfinal))
      exact (lintegral_mono_ae hcond).trans_eq (by simp)
    · refine (minimaxRisk_le_worstCaseRisk C (constantEstimator d n C.varianceLower)).trans (iSup_le fun ⟨θ, hθ⟩ => ?_)
      refine (constantEstimator_risk_bound C θ hθ).trans (ENNReal.ofReal_le_ofReal ?_)
      have hsmall : (n : ℝ) ≤ 2 * q := by exact_mod_cast (by omega : n ≤ 2 * q)
      have hdiam : (C.varianceUpper - C.varianceLower) ^ 2 ≤ K / n := (le_div_iff₀ hnreal).mpr <| by
        nlinarith [mul_le_mul_of_nonneg_left hsmall (sq_nonneg (C.varianceUpper - C.varianceLower)),
          show 2 * (q : ℝ) * (C.varianceUpper - C.varianceLower) ^ 2 ≤ K by dsimp [K]; linarith]
      have hrate : 0 ≤ (n : ℝ) ^ (-(4 * C.smoothness / d)) := Real.rpow_nonneg hnreal.le _
      rw [show K * (1 / (n : ℝ) + (n : ℝ) ^ (-(4 * C.smoothness / d))) = K / n + K * (n : ℝ) ^ (-(4 * C.smoothness / d)) by ring]
      nlinarith [mul_nonneg hK hrate]
  have hrm : minimaxRMS C n ≤ ENNReal.ofReal (Real.sqrt (2 * K) * (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
    have hdreal : (0 : ℝ) < d := by exact_mod_cast C.dimension_pos
    have hexp : -(4 * C.smoothness / d) ≤ (-1 : ℝ) := by
      have := (le_div_iff₀ hdreal).mpr (by linarith [hparametric] : (1 : ℝ) * d ≤ 4 * C.smoothness); linarith
    have hpow : (n : ℝ) ^ (-(4 * C.smoothness / d)) ≤ 1 / (n : ℝ) := by
      simpa only [Real.rpow_neg_one, one_div] using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hnpos : (1 : ℝ) ≤ n) hexp
    have hreal : K * (1 / (n : ℝ) + (n : ℝ) ^ (-(4 * C.smoothness / d))) ≤ 2 * K * ((n : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 := by
      rw [← Real.rpow_mul_natCast hnreal.le]; norm_num; rw [Real.rpow_neg_one]
      have := mul_le_mul_of_nonneg_left hpow hK; rw [one_div] at this; linarith
    refine (ENNReal.rpow_le_rpow (hMSE.trans (ENNReal.ofReal_le_ofReal hreal)) (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow,
      Real.sqrt_mul (by positivity), Real.sqrt_sq hscale]
  exact hrm.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hscale))

end NearlyMinimax
