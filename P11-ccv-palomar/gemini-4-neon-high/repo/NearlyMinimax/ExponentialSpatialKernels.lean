module

public import NearlyMinimax.GaussianSpatialDomination
public import NearlyMinimax.GammaTailBounds
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal
namespace NearlyMinimax
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

def exactEuclideanDistance {d : ℕ} (x y : Covariate d) : ℝ := Real.sqrt (spatialSquaredDistance x y)
theorem exactEuclideanDistance_nonneg {d : ℕ} (x y : Covariate d) : 0 ≤ exactEuclideanDistance x y := Real.sqrt_nonneg _
theorem exactEuclideanDistance_eq_norm {d : ℕ} (x y : Covariate d) : exactEuclideanDistance x y = ‖WithLp.toLp 2 (y - x)‖ := by
  rw [EuclideanSpace.norm_eq]; unfold exactEuclideanDistance spatialSquaredDistance; simp [Real.norm_eq_abs, sq_abs]
theorem exactEuclideanDistance_continuous {d : ℕ} : Continuous (fun xy : Covariate d × Covariate d => exactEuclideanDistance xy.1 xy.2) := by
  unfold exactEuclideanDistance spatialSquaredDistance; fun_prop

def spatialExponentialConstant (d : ℕ) : ℝ := (d : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) * Real.Gamma d
theorem spatialExponentialConstant_nonneg (d : ℕ) : 0 ≤ spatialExponentialConstant d :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg d) ENNReal.toReal_nonneg) (Real.Gamma_nonneg_of_nonneg (Nat.cast_nonneg d))

theorem exactEuclideanDistance_exponential_integrable {d : ℕ} (hd : 0 < d) {N : ℝ} (hN : 0 < N) (x : Covariate d) :
    Integrable (fun y => Real.exp (-(N * exactEuclideanDistance x y))) volume := by
  letI : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have hi : Integrable (fun z : EuclideanSpace ℝ (Fin d) => Real.exp (-(N * ‖z‖))) volume := by
    apply (integrable_fun_norm_addHaar volume (f := fun r : ℝ => Real.exp (-(N * r)))).2
    have hi0 := integrableOn_rpow_mul_exp_neg_mul_rpow (s := ((d - 1 : ℕ) : ℝ)) (p := 1) (b := N)
      (lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) (Nat.cast_nonneg _)) zero_lt_one hN
    simpa only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul, Real.rpow_natCast, Real.rpow_one, neg_mul] using hi0
  rw [← (PiLp.volume_preserving_toLp (Fin d)).integrable_comp_emb (MeasurableEquiv.toLp 2 _).measurableEmbedding] at hi
  simpa only [exactEuclideanDistance_eq_norm, Function.comp_def] using hi.comp_sub_right x

theorem exactEuclideanDistance_exponential_integral {d : ℕ} (hd : 0 < d) {N : ℝ} (hN : 0 < N) (x : Covariate d) :
    (∫ y, Real.exp (-(N * exactEuclideanDistance x y))) = spatialExponentialConstant d / N ^ d := by
  letI : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  simp_rw [exactEuclideanDistance_eq_norm]
  rw [integral_sub_right_eq_self (μ := volume) (fun z : Covariate d => Real.exp (-(N * ‖WithLp.toLp 2 z‖))),
    (PiLp.volume_preserving_toLp (Fin d)).integral_comp (MeasurableEquiv.toLp 2 _).measurableEmbedding
      (fun z : EuclideanSpace ℝ (Fin d) => Real.exp (-(N * ‖z‖))),
    integral_fun_norm_addHaar volume (fun r : ℝ => Real.exp (-(N * r)))]
  simp only [finrank_euclideanSpace, Fintype.card_fin, nsmul_eq_mul, smul_eq_mul]
  simp_rw [show ∀ r : ℝ, r ^ (d - 1) = r ^ ((d : ℝ) - 1) from fun r => by rw [← Real.rpow_natCast, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]]
  rw [Real.integral_rpow_mul_exp_neg_mul_Ioi (by exact_mod_cast hd) hN, Real.rpow_natCast]
  unfold spatialExponentialConstant; simp only [div_pow, one_pow]; ring

theorem pair_defect_exponential_absorption (t : ℝ) (ht : 0 ≤ t) : (1 + t) ^ 2 * Real.exp (-(2 * t)) ≤ 6 * Real.exp (-t) := by
  have hp := Real.pow_div_factorial_le_exp t ht 2
  norm_num only [Nat.factorial, Nat.cast_ofNat, Nat.cast_one, mul_one] at hp
  have hh := mul_le_mul_of_nonneg_right (show (1 + t) ^ 2 ≤ 6 * Real.exp t by nlinarith [Real.one_le_exp_iff.mpr ht, sq_nonneg (t - 1)]) (Real.exp_nonneg (-(2 * t)))
  rwa [mul_assoc, ← Real.exp_add, show t + -(2 * t) = -t by ring] at hh

theorem spatialPatchBox_volume (d : ℕ) : volume (spatialPatchBox d) = (2 : ℝ≥0∞) ^ d := by
  simp only [spatialPatchBox, Real.volume_Icc_pi, sub_neg_eq_add, Finset.prod_const, Finset.card_univ, Fintype.card_fin]; norm_num
theorem spatialPatchBox_real_volume (d : ℕ) : volume.real (spatialPatchBox d) = (2 : ℝ) ^ d := by
  rw [measureReal_def, spatialPatchBox_volume, ENNReal.toReal_pow]; norm_num
instance spatialPatchBox_isFinite (d : ℕ) : IsFiniteMeasure (volume.restrict (spatialPatchBox d)) :=
  ⟨by rw [Measure.restrict_apply_univ, spatialPatchBox_volume]; finiteness⟩

theorem spatialPatchBox_pair_exponential_integral_le {d : ℕ} (hd : 0 < d) {T : ℝ} (hT : 0 < T) :
    (∫ xy : Covariate d × Covariate d, Real.exp (-(T * exactEuclideanDistance xy.1 xy.2))
      ∂(volume.restrict (spatialPatchBox d)).prod (volume.restrict (spatialPatchBox d))) ≤
      (2 : ℝ) ^ d * spatialExponentialConstant d / T ^ d := by
  let μ : Measure (Covariate d) := volume.restrict (spatialPatchBox d)
  have hi : Integrable (fun xy : Covariate d × Covariate d => Real.exp (-(T * exactEuclideanDistance xy.1 xy.2))) (μ.prod μ) :=
    Integrable.of_bound ((exactEuclideanDistance_continuous (d := d) |>.const_mul T |>.neg |>.rexp).measurable.aestronglyMeasurable) 1
      (Filter.Eventually.of_forall fun xy => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hT.le (exactEuclideanDistance_nonneg _ _))))
  rw [integral_prod _ hi]
  refine (integral_mono hi.integral_prod_left (integrable_const (spatialExponentialConstant d / T ^ d)) fun x =>
    (integral_mono_measure Measure.restrict_le_self (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
      (exactEuclideanDistance_exponential_integrable hd hT x)).trans_eq (exactEuclideanDistance_exponential_integral hd hT x)).trans_eq ?_
  simp only [integral_const, smul_eq_mul, μ, measureReal_def, Measure.restrict_apply_univ, spatialPatchBox_volume, ENNReal.toReal_pow]
  norm_num; ring

section Orthant
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def exponentialOrthantMeasure (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi (fun _ : ι => volume.restrict (Ici (0 : ℝ)))
instance exponentialOrthantMeasure_sigmaFinite : SigmaFinite (exponentialOrthantMeasure ι) := by
  unfold exponentialOrthantMeasure; infer_instance

theorem exponential_orthant_measure_eq_restrict : exponentialOrthantMeasure ι = volume.restrict (Ici (0 : ι → ℝ)) := by
  rw [show Ici (0 : ι → ℝ) = Set.univ.pi (fun _ : ι => Ici (0 : ℝ)) by ext s; simp [mem_pi]; rfl]
  exact (Measure.restrict_pi_pi (μ := fun _ : ι => (volume : Measure ℝ)) _).symm

theorem orthant_cube_indicator_integrable (A C : ℝ) :
    Integrable ((Icc (0 : ι → ℝ) (fun _ => A)).indicator (fun _ => C)) (exponentialOrthantMeasure ι) := by
  rw [integrable_indicator_iff measurableSet_Icc, IntegrableOn, exponential_orthant_measure_eq_restrict,
    Measure.restrict_restrict_of_subset (fun _ hs => hs.1)]
  exact integrableOn_const isCompact_Icc.measure_lt_top.ne

theorem orthant_cube_indicator_integral {A : ℝ} (hA : 0 ≤ A) (C : ℝ) :
    (∫ s : ι → ℝ, (Icc (0 : ι → ℝ) (fun _ => A)).indicator (fun _ => C) s ∂exponentialOrthantMeasure ι) = A ^ Fintype.card ι * C := by
  rw [integral_indicator measurableSet_Icc, exponential_orthant_measure_eq_restrict,
    Measure.restrict_restrict_of_subset (fun _ hs => hs.1), integral_const]
  simp only [Measure.real, Measure.restrict_apply_univ, smul_eq_mul]
  rw [Real.volume_Icc_pi_toReal (a := (0 : ι → ℝ)) (b := fun _ => A) (fun _ => hA)]
  simp only [Pi.zero_apply, sub_zero, Finset.prod_const, Finset.card_univ]

def finiteOrthantTail {q : ℕ} (b A : ℝ) (s : Fin q → ℝ) : ℝ :=
  if A ≤ ∑ j, s j then Real.exp (-(b * ∑ j, s j)) else 0

private theorem scalar_exp_int {b : ℝ} (hb : 0 < b) : IntegrableOn (fun v : ℝ => Real.exp (-(b * v))) (Ici 0) := by
  simpa only [pow_zero, one_mul] using gamma_monomial_integrable hb 0
private theorem scalar_exp_tail {b : ℝ} (hb : 0 < b) (A : ℝ) : (∫ v : ℝ in Ici A, Real.exp (-(b * v))) = Real.exp (-(b * A)) / b := by
  simpa [div_eq_mul_inv] using gamma_polynomial_tail_integral hb A 0

private theorem orthant_exp_int {b : ℝ} (hb : 0 < b) :
    Integrable (fun s : ι → ℝ => Real.exp (-(b * ∑ j, s j))) (exponentialOrthantMeasure ι) := by
  have he (s : ι → ℝ) : Real.exp (-(b * ∑ j, s j)) = ∏ j, Real.exp (-(b * s j)) := by
    rw [← Real.exp_sum, Finset.mul_sum, Finset.sum_neg_distrib]
  simp_rw [he]
  exact Integrable.fintype_prod (𝕜 := ℝ) (f := fun (_ : ι) (v : ℝ) => Real.exp (-(b * v)))
    (μ := fun _ : ι => volume.restrict (Ici (0 : ℝ))) fun _ => scalar_exp_int hb

private theorem orthant_sum_tail_int {b : ℝ} (hb : 0 < b) (A : ℝ) :
    Integrable (fun z : ℝ × (ι → ℝ) => if A ≤ z.1 + ∑ j, z.2 j then Real.exp (-(b * (z.1 + ∑ j, z.2 j))) else 0)
      ((volume.restrict (Ici (0 : ℝ))).prod (exponentialOrthantMeasure ι)) := by
  have hb0 := (scalar_exp_int hb).mul_prod (orthant_exp_int (ι := ι) hb)
  rw [show (fun z : ℝ × (ι → ℝ) => Real.exp (-(b * z.1)) * Real.exp (-(b * ∑ j, z.2 j))) =
    fun z => Real.exp (-(b * (z.1 + ∑ j, z.2 j))) from funext fun z => by rw [← Real.exp_add]; congr 1; ring] at hb0
  have hmeas : MeasurableSet {z : ℝ × (ι → ℝ) | A ≤ z.1 + ∑ j, z.2 j} :=
    measurableSet_le measurable_const (measurable_fst.add (Finset.measurable_sum Finset.univ fun j _ => (measurable_pi_apply j).comp measurable_snd))
  convert hb0.indicator hmeas using 1
  funext z; simp only [Set.indicator, mem_setOf_eq]

theorem finite_orthant_tail_integrable {m : ℕ} {b : ℝ} (hb : 0 < b) (A : ℝ) :
    Integrable (finiteOrthantTail b A : (Fin (m + 1) → ℝ) → ℝ) (exponentialOrthantMeasure (Fin (m + 1))) := by
  have hp := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => volume.restrict (Ici (0 : ℝ))) 0).symm
  refine (hp.integrable_comp_emb (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm.measurableEmbedding).mp ?_
  convert orthant_sum_tail_int (ι := Fin m) hb A using 1
  · funext z; simp only [Function.comp_apply, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      finiteOrthantTail, Fin.sum_univ_succ, Fin.insertNth_zero, Equiv.coe_fn_mk, Fin.cons_succ, Fin.zero_succAbove, cast_eq, Fin.cons_zero]
  · rfl

theorem finite_orthant_tail_integral_uniform {m : ℕ} {b A : ℝ} (hb : (1 / 2 : ℝ) ≤ b) (hA : 0 ≤ A) :
    (∫ s : Fin (m + 1) → ℝ, finiteOrthantTail b A s ∂exponentialOrthantMeasure (Fin (m + 1))) ≤
      8 ^ (m + 1) * Real.exp (-(b * A)) * (1 + A) ^ m := by
  have hbpos : 0 < b := lt_of_lt_of_le (by norm_num) hb
  have hsplit : (∫ s : Fin (m + 1) → ℝ, finiteOrthantTail b A s ∂exponentialOrthantMeasure (Fin (m + 1))) =
      ∫ s : Fin m → ℝ, Real.exp (-(b * max A (∑ j, s j))) / b ∂exponentialOrthantMeasure (Fin m) := by
    have h1 : (∫ s : Fin (m + 1) → ℝ, finiteOrthantTail b A s ∂exponentialOrthantMeasure (Fin (m + 1))) =
        ∫ z : ℝ × (Fin m → ℝ), (if A ≤ z.1 + ∑ j, z.2 j then Real.exp (-(b * (z.1 + ∑ j, z.2 j))) else 0)
          ∂((volume.restrict (Ici (0 : ℝ))).prod (exponentialOrthantMeasure (Fin m))) := by
      unfold exponentialOrthantMeasure
      rw [← ((measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => volume.restrict (Ici (0 : ℝ))) 0).symm).integral_comp']
      exact integral_congr_ae (Filter.Eventually.of_forall fun z => by
        simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, finiteOrthantTail, Fin.sum_univ_succ, Fin.insertNth_zero, Equiv.coe_fn_mk, Fin.cons_succ, Fin.zero_succAbove, cast_eq, Fin.cons_zero])
    rw [h1, integral_prod_symm _ (orthant_sum_tail_int (ι := Fin m) hbpos A)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
    have h2 : (fun v : ℝ => if A ≤ v + ∑ j, s j then Real.exp (-(b * (v + ∑ j, s j))) else 0) =
        (Ici (A - ∑ j, s j)).indicator fun v => Real.exp (-(b * ∑ j, s j)) * Real.exp (-(b * v)) :=
      funext fun v => by
        simp only [Set.indicator, mem_Ici, show A ≤ v + ∑ j, s j ↔ A - ∑ j, s j ≤ v by constructor <;> intro h <;> linarith]
        split_ifs <;> [rw [← Real.exp_add]; rfl]; congr 1; ring
    dsimp only
    rw [h2, integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici, Set.Ici_inter_Ici,
      integral_const_mul, scalar_exp_tail hbpos, div_eq_mul_inv, ← mul_assoc, ← Real.exp_add,
      show -(b * ∑ j, s j) + -(b * max (A - ∑ j, s j) 0) = -(b * (∑ j, s j + max (A - ∑ j, s j) 0)) by ring,
      show ∑ j, s j + max (A - ∑ j, s j) 0 = max A (∑ j, s j) by by_cases h : ∑ j, s j ≤ A <;> [rw [max_eq_left (by linarith), max_eq_left h]; rw [max_eq_right (by linarith), max_eq_right (le_of_not_ge h)]] <;> ring]
    rfl
  let ct (j : Fin m) (s : Fin m → ℝ) := ∏ l, if l = j then (Ioi A).indicator (fun v => Real.exp (-(b * v))) (s l) else Real.exp (-(b * s l))
  have hctI (j : Fin m) : Integrable (ct j) (exponentialOrthantMeasure (Fin m)) :=
    Integrable.fintype_prod (𝕜 := ℝ) (f := fun (l : Fin m) (v : ℝ) => if l = j then (Ioi A).indicator (fun v => Real.exp (-(b * v))) v else Real.exp (-(b * v)))
      (μ := fun _ : Fin m => volume.restrict (Ici (0 : ℝ))) fun l => by
      split_ifs <;> [exact (scalar_exp_int hbpos).indicator measurableSet_Ioi; exact scalar_exp_int hbpos]
  have hctV (j : Fin m) : (∫ s, ct j s ∂exponentialOrthantMeasure (Fin m)) = Real.exp (-(b * A)) / b ^ m := by
    unfold ct exponentialOrthantMeasure
    rw [integral_fintype_prod_eq_prod (fun (l : Fin m) (v : ℝ) => if l = j then (Ioi A).indicator (fun v => Real.exp (-(b * v))) v else Real.exp (-(b * v)))]
    have h1 (l : Fin m) : (∫ v : ℝ in Ici 0, if l = j then (Ioi A).indicator (fun v => Real.exp (-(b * v))) v else Real.exp (-(b * v))) =
        if l = j then Real.exp (-(b * A)) / b else 1 / b := by
      split_ifs
      · rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
          (Set.inter_eq_left (s := Ioi A) (t := Ici 0)).mpr fun v hv => le_of_lt (lt_of_le_of_lt hA hv),
          ← integral_Ici_eq_integral_Ioi, scalar_exp_tail hbpos]
      · simpa using scalar_exp_tail hbpos (0 : ℝ)
    simp_rw [h1]; rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), ite_eq_left rfl,
      Finset.prod_congr rfl fun l hl => ite_eq_right (Finset.mem_erase.mp hl).1,
      Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
    have hm0 : 0 < m := Fin.pos_iff_nonempty.mpr ⟨j⟩
    rw [show b ^ m = b ^ (m - 1) * b by conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ], div_pow, one_pow]; field_simp
  let cube := Icc (0 : Fin m → ℝ) (fun _ => A)
  let G (s : Fin m → ℝ) := cube.indicator (fun _ => Real.exp (-(b * A)) / b) s + (1 / b) * ∑ j, ct j s
  have hheadI : Integrable (fun s : Fin m → ℝ => Real.exp (-(b * max A (∑ j, s j))) / b) (exponentialOrthantMeasure (Fin m)) :=
    ((orthant_exp_int hbpos).div_const b).mono'
      ((Real.continuous_exp.comp (continuous_const.mul (continuous_const.max (continuous_finsetSum _ fun j _ => continuous_apply j))).neg).div_const b).aestronglyMeasurable
      (Filter.Eventually.of_forall fun s => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [le_max_right A (∑ j, s j)])) hbpos.le)
  have hmain : (∫ s : Fin m → ℝ, Real.exp (-(b * max A (∑ j, s j))) / b ∂exponentialOrthantMeasure (Fin m)) ≤
      Real.exp (-(b * A)) * (A ^ m / b + (m : ℝ) / b ^ (m + 1)) := by
    have hdom : (fun s : Fin m → ℝ => Real.exp (-(b * max A (∑ j, s j))) / b) ≤ᵐ[exponentialOrthantMeasure (Fin m)] G := by
      filter_upwards [by rw [exponential_orthant_measure_eq_restrict]; exact ae_restrict_mem measurableSet_Ici] with s hs
      have hct0 (j : Fin m) : 0 ≤ ct j s := Finset.prod_nonneg fun l _ => by split_ifs; exacts [Set.indicator_nonneg (fun _ _ => Real.exp_nonneg _) _, Real.exp_nonneg _]
      by_cases hc : s ∈ cube
      · simp only [G, Set.indicator_of_mem hc]
        have h1 : Real.exp (-(b * max A (∑ j, s j))) / b ≤ Real.exp (-(b * A)) / b :=
          div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [le_max_left A (∑ j, s j)])) hbpos.le
        nlinarith [mul_nonneg (by positivity : 0 ≤ 1 / b) (Finset.sum_nonneg (s := Finset.univ) fun j _ => hct0 j)]
      · obtain ⟨j, hj⟩ : ∃ j, A < s j := by by_contra h; exact hc ⟨hs, fun j => le_of_not_gt fun hj => h ⟨j, hj⟩⟩
        have hctj : ct j s = Real.exp (-(b * ∑ l, s l)) := by
          rw [show Real.exp (-(b * ∑ l, s l)) = ∏ l, Real.exp (-(b * s l)) by rw [← Real.exp_sum, Finset.mul_sum, Finset.sum_neg_distrib]]
          exact Finset.prod_congr rfl fun l _ => by
            by_cases h : l = j
            · subst l; simp only [ite_true]; exact Set.indicator_of_mem hj _
            · simp only [h, ite_false]
        have hle := Finset.single_le_sum (fun l _ => hct0 l) (Finset.mem_univ j)
        rw [hctj] at hle; simp only [G, Set.indicator_of_notMem hc, zero_add]
        exact (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (le_max_right A (∑ l, s l)) hbpos.le))) hbpos.le).trans
          (by convert mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 1 / b) using 1 <;> ring)
    have h := integral_mono_ae hheadI ((orthant_cube_indicator_integrable A _).add ((integrable_finsetSum _ fun j _ => hctI j).const_mul _)) hdom
    dsimp [G] at h
    rw [integral_add (orthant_cube_indicator_integrable A _) ((integrable_finsetSum _ fun j _ => hctI j).const_mul _),
      orthant_cube_indicator_integral hA, integral_const_mul, integral_finsetSum _ fun j _ => hctI j] at h
    simp_rw [hctV] at h; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    convert h using 1 <;> rw [pow_succ] <;> ring
  rw [hsplit]; refine hmain.trans ?_
  have hinv : 1 / b ≤ 2 := by simpa using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 2) hb
  have h2le : (2 : ℝ) ≤ 2 ^ (m + 1) := by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 1 ≤ m + 1)
  have hA1 : 1 ≤ (1 + A) ^ m := one_le_pow₀ (by linarith)
  have h1 : A ^ m / b ≤ 2 ^ (m + 1) * (1 + A) ^ m := by
    convert mul_le_mul (pow_le_pow_left₀ hA (by linarith : A ≤ 1 + A) m) (hinv.trans h2le) (by positivity) (by positivity) using 1 <;> ring
  have h2 : (m : ℝ) / b ^ (m + 1) ≤ (m : ℝ) * 2 ^ (m + 1) * (1 + A) ^ m := by
    have hp := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hinv (m + 1)) (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
    rw [div_pow, one_pow] at hp
    exact ((show (m : ℝ) / b ^ (m + 1) = (m : ℝ) * (1 / b ^ (m + 1)) by ring).trans_le hp).trans
      (by simpa using mul_le_mul_of_nonneg_left hA1 (by positivity : 0 ≤ (m : ℝ) * 2 ^ (m + 1)))
  have hm4Aux (k : ℕ) : (k : ℝ) + 2 ≤ 4 ^ (k + 1) := by
    induction k with
    | zero => norm_num
    | succ k ih => rw [Nat.cast_succ, show k + 1 + 1 = (k + 1) + 1 by omega, pow_succ]; nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4) (n := k + 1)]
  have hm4 := hm4Aux m
  have hc : ((m : ℝ) + 1) * 2 ^ (m + 1) ≤ 8 ^ (m + 1) := by
    have h := mul_le_mul_of_nonneg_right hm4 (by positivity : 0 ≤ (2 : ℝ) ^ (m + 1))
    rw [← mul_pow] at h; norm_num only at h; nlinarith
  have hsum : A ^ m / b + (m : ℝ) / b ^ (m + 1) ≤ 8 ^ (m + 1) * (1 + A) ^ m := by
    nlinarith [mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (1 + A) ^ m)]
  convert mul_le_mul_of_nonneg_left hsum (Real.exp_nonneg (-(b * A))) using 1 <;> ring

end Orthant
end NearlyMinimax
