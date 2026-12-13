module
public import GuthMaynard.Improvement.ShortDetectorContour
public import GuthMaynard.Improvement.ShortDetectorGamma
public import GuthMaynard.Improvement.ShortGammaPacking
public import GuthMaynard.Improvement.ShortTypeIIPacking
public import GuthMaynard.Improvement.ShortLocalZeroCount
public import GuthMaynard.Improvement.SeparatedSecondMoment
public import MathCollab.Density.Stronger.MomentFromPeaks
public import MathCollab.Density.Stronger.ShortPoweredHeight
public import MathCollab.Density.Stronger.ShortZeroCount
public import MathCollab.Density.DensityDyadicSummation

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

open Complex Real MeasureTheory Set Filter Finset
open MathCollab.Density MathCollab.Density.Stronger MathCollab.Density.Contour
open scoped BigOperators Topology

namespace GuthMaynard.Improvement

/-! # Direct self-contained proof of Ingham's zero-density estimate on `[1/2, 9/13]` -/

private lemma ingham_half {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      (zetaDensityCount (1 / 2) T : ℝ) ≤ C * T ^ (3 * (1 - (1 / 2 : ℝ)) / (2 - 1 / 2) + ε) := by
  have hexp : 3 * (1 - (1 / 2 : ℝ)) / (2 - 1 / 2) = 1 := by norm_num
  rw [hexp]
  obtain ⟨Cb, hCb, hloc⟩ := half_zeta_local_multiplicity_bound
  have hlog := (isLittleO_log_rpow_rpow_atTop (1 : ℝ) hε).tendsto_div_nhds_zero
  have hslab : ∀ᶠ T : ℝ in atTop,
      (zetaSlabCount (1 / 2) T (2 * T) : ℝ) ≤ (6 * Cb) * T ^ ((1 : ℝ) + ε) := by
    filter_upwards [eventually_ge_atTop (4 : ℝ),
      hlog.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with T hT hlg
    have hT0 : 0 < T := by linarith
    have hlog2 : Real.log (2 * T) ≤ 2 * T ^ ε := by
      rw [Real.log_mul (by norm_num) hT0.ne']
      have h1 : Real.log T / T ^ ε < 1 / 2 := by simpa [Real.rpow_one] using hlg
      have h2 : Real.log T ≤ (1 / 2) * T ^ ε := by
        have := (div_lt_iff₀ (Real.rpow_pos_of_pos hT0 ε)).mp h1; linarith
      have h3 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      have h4 : 1 ≤ T ^ ε := Real.one_le_rpow (by linarith) hε.le
      linarith
    let bins  := Finset.Icc ⌊T⌋ ⌊2 * T⌋
    have hcov : zetaZeroFinset (1 / 2) T (2 * T) ⊆
        bins.biUnion (fun k => (zetaZeroFinset (1 / 2) T (2 * T)).filter (fun ρ => ordinateBin ρ = k)) := by
      intro ρ hρ
      have hmem := mem_zetaZeroFinset.mp hρ
      refine Finset.mem_biUnion.mpr ⟨ordinateBin ρ, Finset.mem_Icc.mpr
        ⟨Int.floor_mono hmem.2.2.1, Int.floor_mono hmem.2.2.2⟩,
        Finset.mem_filter.mpr ⟨hρ, rfl⟩⟩
    have hdisj : Set.PairwiseDisjoint (↑bins : Set ℤ)
        (fun k => (zetaZeroFinset (1 / 2) T (2 * T)).filter (fun ρ => ordinateBin ρ = k)) := by
      intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]; intro ρ hi hj
      exact hij ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2)
    have hcard_bins : (bins.card : ℝ) ≤ 3 * T := by
      have h1 : (⌊2 * T⌋ : ℝ) ≤ 2 * T := Int.floor_le _
      have h2 : T - 1 < (⌊T⌋ : ℝ) := Int.sub_one_lt_floor _
      have hle : ⌊T⌋ ≤ ⌊2 * T⌋ := Int.floor_mono (by linarith)
      have hcard : (bins.card : ℤ) = ⌊2 * T⌋ + 1 - ⌊T⌋ := by
        rw [Int.card_Icc]; omega
      have hcardR : (bins.card : ℝ) = (⌊2 * T⌋ : ℝ) + 1 - (⌊T⌋ : ℝ) := by exact_mod_cast hcard
      linarith
    have hsum : (zetaSlabCount (1 / 2) T (2 * T) : ℝ) ≤
        (bins.card : ℝ) * (Cb * Real.log (2 * T)) := by
      unfold zetaSlabCount
      rw [Nat.cast_sum]
      calc (∑ ρ ∈ zetaZeroFinset (1 / 2) T (2 * T), (zetaMultiplicity ρ : ℝ))
          ≤ ∑ ρ ∈ bins.biUnion (fun k => (zetaZeroFinset (1 / 2) T (2 * T)).filter
              (fun ρ => ordinateBin ρ = k)), (zetaMultiplicity ρ : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hcov (fun _ _ _ => by positivity)
        _ = ∑ k ∈ bins, ∑ ρ ∈ (zetaZeroFinset (1 / 2) T (2 * T)).filter
              (fun ρ => ordinateBin ρ = k), (zetaMultiplicity ρ : ℝ) :=
            Finset.sum_biUnion hdisj
        _ ≤ ∑ _k ∈ bins, (Cb * Real.log (2 * T)) :=
            Finset.sum_le_sum fun k _ => hloc (1 / 2) T le_rfl (by linarith) k
        _ = (bins.card : ℝ) * (Cb * Real.log (2 * T)) := by simp
    have hlog_nn : 0 ≤ Real.log (2 * T) := Real.log_nonneg (by linarith)
    calc (zetaSlabCount (1 / 2) T (2 * T) : ℝ)
        ≤ (bins.card : ℝ) * (Cb * Real.log (2 * T)) := hsum
      _ ≤ (3 * T) * (Cb * (2 * T ^ ε)) := by gcongr
      _ = (6 * Cb) * (T ^ (1 : ℝ) * T ^ ε) := by rw [Real.rpow_one]; ring
      _ = (6 * Cb) * T ^ ((1 : ℝ) + ε) := by rw [← Real.rpow_add hT0]
  exact zetaDensity_bound_of_eventual_slabs (by positivity) (by positivity) hslab

private lemma ingham_detector_contour_identity {ρ : ℂ} {X Y : ℝ}
    (hY : 1 ≤ Y) (hβ : 1 / 2 < ρ.re) (hβ' : ρ.re < 1) (hZero : riemannZeta ρ = 0) :
    smoothedDetector ρ X (1 / Y) = detectorResidue ρ X Y + detectorIntegral ρ X Y := by
  have hYpos : 0 < Y := by linarith
  have hδ : 0 < ρ.re - 1 / 2 := by linarith
  have hLeftInt : Integrable (fun t : ℝ => detectorKernel ρ X Y (((1 / 2 - ρ.re : ℝ) : ℂ) + (t : ℂ) * I)) :=
    integrable_detectorKernel_left_of hYpos
      (short_continuous_Gamma_detector_strip (by linarith) (by linarith))
      ((integrable_detectorGammaMajorant.const_mul (1 / (4 * (ρ.re - 1 / 2)))).mono'
        ((continuous_const.add continuous_abs).mul (short_continuous_Gamma_detector_strip (by linarith) (by linarith)).norm).aestronglyMeasurable
        (Eventually.of_forall fun t => by
          have hg := short_detector_gamma_bound hδ (by linarith) t
          rw [show -(ρ.re - 1 / 2) = 1 / 2 - ρ.re by ring] at hg
          rw [Real.norm_of_nonneg (by positivity)]
          dsimp [detectorGammaMajorant]
          calc (1 + |t|) * ‖Complex.Gamma (((1 / 2 - ρ.re : ℝ) : ℂ) + (t : ℂ) * I)‖
              ≤ (1 + |t|) * ((12 / (ρ.re - 1 / 2)) * (1 + |t|) * Real.exp (-|t|)) := by gcongr
            _ = _ := by field_simp; ring))
  rw [smoothedDetector_eq_rightContour_of hYpos hβ]
  exact vertical_contour_shift_of_rectangle (detectorKernel ρ X Y) (1 / 2 - ρ.re) (1 / 2) (detectorResidue ρ X Y)
    hLeftInt (integrable_detectorKernel_right_of hYpos hβ)
    (fun sgn hsgn => tendsto_detector_horizontal_integral_of hY (by linarith) hβ'.le hsgn)
    ((eventually_gt_atTop |ρ.im|).mono fun R hR => short_detector_finite_rectangle_kernel hYpos hβ hβ' hR hZero)

private lemma norm_zetaMollifier_half_le (X u : ℝ) (hX : 1 ≤ X) :
    ‖zetaMollifier X ((1 / 2 : ℂ) + (u : ℂ) * I)‖ ≤ 2 * Real.sqrt X := by
  unfold zetaMollifier
  calc ‖∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (ArithmeticFunction.moebius n : ℂ) * (n : ℂ) ^ (-((1 / 2 : ℂ) + (u : ℂ) * I))‖
      ≤ ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ‖(ArithmeticFunction.moebius n : ℂ) * (n : ℂ) ^ (-((1 / 2 : ℂ) + (u : ℂ) * I))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (1 : ℝ) / Real.sqrt n := Finset.sum_le_sum fun n hn => by
        have hn1  := (Finset.mem_Icc.mp hn).1
        have hnPos : (0 : ℝ) < n := by exact_mod_cast hn1
        rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hnPos]
        have hre : (-((1 / 2 : ℂ) + (u : ℂ) * I)).re = -(1 / 2 : ℝ) := by simp
        rw [hre, Real.rpow_neg hnPos.le, ← Real.sqrt_eq_rpow, ← one_div]
        have hmu : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_intCast]
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
        exact mul_le_of_le_one_left (by positivity) hmu
    _ ≤ 2 * Real.sqrt (⌊X⌋₊ : ℝ) := by
        have hsum : ∀ N : ℕ, ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / Real.sqrt n ≤ 2 * Real.sqrt N := fun N => by
          induction N with
          | zero => simp
          | succ k ih =>
            rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by ext x; simp; omega,
              Finset.sum_insert (by simp)]
            have hp : 0 < Real.sqrt (k + 1 : ℕ) := Real.sqrt_pos.mpr (by positivity)
            have hstep : (1 : ℝ) / Real.sqrt (k + 1 : ℕ) ≤ 2 * Real.sqrt (k + 1 : ℕ) - 2 * Real.sqrt k := by
              rw [div_le_iff₀ hp]
              have hsq : (Real.sqrt (k + 1 : ℕ)) ^ 2 = (k : ℝ) + 1 := by
                rw [Real.sq_sqrt (by positivity)]; push_cast; rfl
              have hsq'  := Real.sq_sqrt (Nat.cast_nonneg k)
              have hle  := Real.sqrt_le_sqrt (by push_cast; linarith)
              nlinarith [sq_nonneg (Real.sqrt (k + 1 : ℕ) - Real.sqrt k)]
            linarith
        exact hsum ⌊X⌋₊
    _ ≤ 2 * Real.sqrt X := by gcongr; exact Nat.floor_le (by linarith)

private lemma norm_detectingPolynomial_eq_boundedPolynomial (M : ℕ)
    (a : ℕ → ℂ) (t : ℝ) :
    ‖detectingPolynomial M a t‖ = ‖boundedPolynomial (M : ℝ) a t‖ := by
  have hIoc : Finset.Ioc M (2 * M) = Finset.Ioc ⌊(M : ℝ)⌋₊ ⌊2 * (M : ℝ)⌋₊ := by
    rw [Nat.floor_natCast, show 2 * (M : ℝ) = ((2 * M : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
  unfold detectingPolynomial boundedPolynomial
  rw [hIoc]
  congr 1; refine Finset.sum_congr rfl fun n _ => ?_
  unfold MathCollab.Density.dirichletPhase; congr 2; push_cast; ring

private lemma ingham_dichotomy {σ y δ : ℝ}
    (hσlo : 1 / 2 < σ) (hy : 0 < y) (hδ : 0 < δ) (hyd : y + δ ≤ 1) :
    ∀ᶠ T : ℝ in atTop, ∀ ρ : ℂ,
      σ ≤ ρ.re → ρ.re < 1 → T ≤ |ρ.im| → |ρ.im| ≤ 2 * T → riemannZeta ρ = 0 →
      (1 / 2 : ℝ) ≤ ‖detectorTail ρ (T ^ δ) (T ^ y)‖ ∨
      (1 / 4 : ℝ) ≤ ‖detectorIntegral ρ (T ^ δ) (T ^ y)‖ := by
  have hYbig := (tendsto_rpow_atTop hy).eventually (eventually_ge_atTop (16 : ℝ))
  have hResSmall : ∀ᶠ T : ℝ in atTop, (12 * (1 + 2 * T) * Real.exp (-T)) * T ^ (y + δ) ≤ 1 / 8 := by
    have hexp : Tendsto (fun T : ℝ => T ^ (2 : ℝ) * Real.exp (-T)) atTop (𝓝 0) := by
      have h := (isLittleO_pow_exp_atTop (n := 2)).tendsto_div_nhds_zero
      refine h.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with T _
      rw [Real.rpow_two, Real.exp_neg, div_eq_mul_inv]
    filter_upwards [eventually_ge_atTop (4 : ℝ),
      hexp.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (8 * 36) by norm_num))] with T hT h2
    have hT1 : 1 ≤ T := by linarith
    have hpow : T ^ (y + δ) ≤ T := by
      simpa using Real.rpow_le_rpow_of_exponent_le hT1 hyd
    have h12 : 12 * (1 + 2 * T) * T ^ (y + δ) ≤ 36 * T ^ (2 : ℝ) := by
      rw [Real.rpow_two]; nlinarith [mul_le_mul_of_nonneg_left hpow (show 0 ≤ 1 + 2 * T by positivity)]
    calc (12 * (1 + 2 * T) * Real.exp (-T)) * T ^ (y + δ)
        = (12 * (1 + 2 * T) * T ^ (y + δ)) * Real.exp (-T) := by ring
      _ ≤ (36 * T ^ (2 : ℝ)) * Real.exp (-T) := mul_le_mul_of_nonneg_right h12 (Real.exp_pos _).le
      _ = 36 * (T ^ (2 : ℝ) * Real.exp (-T)) := by ring
      _ ≤ 1 / 8 := by linarith [h2.le]
  filter_upwards [eventually_ge_atTop (4 : ℝ), hYbig, hResSmall] with T hT hY16 hRes
  intro ρ hβ hβ' hγlo hγhi hzero
  have hT0 : 0 < T := by linarith
  have hYpos : 0 < T ^ y := by linarith
  have hXpos : 0 < T ^ δ := Real.rpow_pos_of_pos hT0 δ
  have hX1 : 1 ≤ T ^ δ := Real.one_le_rpow (by linarith) hδ.le
  have h1 := ingham_detector_contour_identity (X := T ^ δ) (Y := T ^ y)
    (by linarith) (by linarith) hβ' hzero
  have hdecomp := detectorTail_decomposition (ρ := ρ) hX1 hYpos (by linarith : 0 ≤ ρ.re)
  have hexp1 : (7 / 8 : ℝ) ≤ Real.exp (-1 / T ^ y) := by
    have h := Real.add_one_le_exp (-1 / T ^ y)
    have : 1 / T ^ y ≤ 1 / 8 := (div_le_iff₀ hYpos).mpr (by linarith)
    rw [neg_div] at h ⊢; linarith
  have hres_bd : ‖detectorResidue ρ (T ^ δ) (T ^ y)‖ ≤ 1 / 8 := by
    unfold detectorResidue
    rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hYpos]
    have hre1 : (1 - ρ).re = 1 - ρ.re := by simp
    have hYpow : (T ^ y) ^ (1 - ρ).re ≤ T ^ y := by
      rw [hre1]
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith : 1 - ρ.re ≤ 1)
    have hGam : ‖Complex.Gamma (1 - ρ)‖ ≤ 12 * (1 + 2 * T) * Real.exp (-T) := by
      have hne : (1 - ρ : ℂ) ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
      have hshift : Complex.Gamma (2 - ρ) = (1 - ρ) * Complex.Gamma (1 - ρ) := by
        rw [show (2 - ρ : ℂ) = (1 - ρ) + 1 by ring, Complex.Gamma_add_one _ hne]
      have hnorm1 : (1 : ℝ) ≤ ‖1 - ρ‖ := by
        have h1  := Complex.abs_im_le_norm (1 - ρ)
        have h2 : |(1 - ρ).im| = |ρ.im| := by simp
        linarith
      have hdiv : ‖Complex.Gamma (1 - ρ)‖ ≤ ‖Complex.Gamma (2 - ρ)‖ := by
        have hm := congrArg norm hshift
        rw [norm_mul] at hm
        nlinarith [norm_nonneg (Complex.Gamma (1 - ρ))]
      have h := GammaBounds.norm_Gamma_positive_strip_le_exp (s := 2 - ρ.re) (t := -ρ.im)
        (by linarith) (by linarith)
      have hpt : GammaBounds.stripPoint (2 - ρ.re) (-ρ.im) = 2 - ρ := by
        unfold GammaBounds.stripPoint; apply Complex.ext <;> simp
      rw [hpt, abs_neg] at h
      refine (hdiv.trans h).trans ?_
      have h1 : 1 + |ρ.im| ≤ 1 + 2 * T := by linarith
      have h2  := Real.exp_le_exp.mpr (by linarith)
      gcongr
    have hMol  :=
      (norm_zetaMollifier_le_cutoff (T ^ δ) (s := 1) (by simp)).trans (Nat.floor_le hXpos.le)
    calc (T ^ y) ^ (1 - ρ).re * ‖Complex.Gamma (1 - ρ)‖ * ‖zetaMollifier (T ^ δ) 1‖
        ≤ T ^ y * (12 * (1 + 2 * T) * Real.exp (-T)) * T ^ δ := by gcongr
      _ = (12 * (1 + 2 * T) * Real.exp (-T)) * T ^ (y + δ) := by rw [Real.rpow_add hT0]; ring
      _ ≤ 1 / 8 := hRes
  have hnorm : (7 / 8 : ℝ) ≤ ‖detectorResidue ρ (T ^ δ) (T ^ y)‖ +
      ‖detectorIntegral ρ (T ^ δ) (T ^ y)‖ + ‖detectorTail ρ (T ^ δ) (T ^ y)‖ := by
    have he : (Real.exp (-1 / T ^ y) : ℂ) =
        detectorResidue ρ (T ^ δ) (T ^ y) + detectorIntegral ρ (T ^ δ) (T ^ y) -
          detectorTail ρ (T ^ δ) (T ^ y) := by
      rw [← h1, ← hdecomp]; ring
    have hn : ‖(Real.exp (-1 / T ^ y) : ℂ)‖ ≤
        ‖detectorResidue ρ (T ^ δ) (T ^ y)‖ + ‖detectorIntegral ρ (T ^ δ) (T ^ y)‖ +
          ‖detectorTail ρ (T ^ δ) (T ^ y)‖ := by
      rw [he]
      exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hn
    linarith
  by_contra h; push Not at h; linarith [h.1, h.2]

private lemma ingham_typeII_count {σ ε δ : ℝ}
    (hσlo : 1 / 2 < σ) (hσhi : σ ≤ 9 / 13) (hε : 0 < ε) (hδ : 0 < δ) (hδε : δ ≤ ε / 100) (hδc : δ ≤ 1 / 40) :
    let y : ℝ := 1 / (2 - σ) / 2
    ∃ CII : ℝ, 0 < CII ∧ ∀ᶠ T : ℝ in atTop, ∀ (W : Finset ℝ) (ρ : ℝ → ℂ),
      oneSeparated W → (∀ u ∈ W, u ∈ Icc T (2 * T)) →
      (∀ u ∈ W, (ρ u).im = u ∧ σ ≤ (ρ u).re ∧ (ρ u).re < 1) →
      (∀ u ∈ W, (1 / 4 : ℝ) ≤ ‖detectorIntegral (ρ u) (T ^ δ) (T ^ y)‖) →
      (W.card : ℝ) ≤ CII * T ^ (3 * (1 - σ) / (2 - σ) + ε / 2) := by
  intro y
  have hy_pos : 0 < y := by dsimp [y]; exact div_pos (div_pos one_pos (by linarith)) (by norm_num)
  obtain ⟨C4, hC4nn, hfourth⟩ := actual_fourth_moment_eventually δ hδ
  let C4' : ℝ := C4 + 1
  have hC4' : 0 < C4' := by dsimp [C4']; linarith
  let Gσ : ℝ := (12 / (σ - 1 / 2)) * ∫ t : ℝ, (1 + |t|) * Real.exp (-|t|)
  have hGint : Integrable (fun t : ℝ => (1 + |t|) * Real.exp (-|t|)) :=
    (integrable_detectorGammaMajorant.const_mul (1 / 48)).mono' (by fun_prop)
      (Eventually.of_forall fun t => by
        rw [Real.norm_of_nonneg (by positivity)]; dsimp [detectorGammaMajorant]
        have h1 : 1 + |t| ≤ (1 + |t|) ^ 2 := by nlinarith [abs_nonneg t]
        nlinarith [Real.exp_pos (-|t|)])
  have hGpos : 0 < Gσ := by
    dsimp [Gσ]
    refine mul_pos (div_pos (by norm_num) (by linarith))
      (integral_pos_of_integrable_nonneg_nonzero (by fun_prop) hGint (fun _ => by positivity)
        (show (1 + |(0 : ℝ)|) * Real.exp (-|(0 : ℝ)|) ≠ 0 by norm_num))
  let Kσ : ℝ := (72 / (σ - 1 / 2)) * Real.exp 1
  have hKσ : 0 < Kσ := by dsimp [Kσ]; positivity
  have hGdec : ∀ β t : ℝ, σ ≤ β → β ≤ 1 →
      ‖Complex.Gamma (((1 / 2 - β : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ Kσ / (1 + |t|) ^ 2 := by
    intro β t hβ hβ'
    have hg := short_detector_gamma_bound (by linarith : 0 < β - 1 / 2) (by linarith) t
    rw [show -(β - 1 / 2) = 1 / 2 - β by ring] at hg
    have hc : 12 / (β - 1 / 2) ≤ 12 / (σ - 1 / 2) := div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
    have h3 : (1 + |t|) ^ 3 ≤ 6 * Real.exp (1 + |t|) := by
      have := Real.pow_div_factorial_le_exp (1 + |t|) (by positivity) 3; norm_num at this; linarith
    have he : Real.exp (1 + |t|) * Real.exp (-|t|) = Real.exp 1 := by rw [← Real.exp_add]; congr 1; ring
    apply (le_div_iff₀ (by positivity : 0 < (1 + |t|) ^ 2)).mpr
    calc ‖Complex.Gamma (((1 / 2 - β : ℝ) : ℂ) + (t : ℂ) * I)‖ * (1 + |t|) ^ 2
        ≤ ((12 / (σ - 1 / 2)) * (1 + |t|) * Real.exp (-|t|)) * (1 + |t|) ^ 2 := by
          have := hg.trans (by gcongr : (12 / (β - 1 / 2)) * (1 + |t|) * Real.exp (-|t|) ≤
            (12 / (σ - 1 / 2)) * (1 + |t|) * Real.exp (-|t|))
          exact mul_le_mul_of_nonneg_right this (by positivity)
      _ = (12 / (σ - 1 / 2)) * ((1 + |t|) ^ 3 * Real.exp (-|t|)) := by ring
      _ ≤ (12 / (σ - 1 / 2)) * ((6 * Real.exp (1 + |t|)) * Real.exp (-|t|)) := by gcongr
      _ = Kσ := by dsimp [Kσ]; rw [mul_assoc, he]; ring
  have hTailII : ∀ᶠ T : ℝ in atTop,
      (1 / (2 * Real.pi)) * (T ^ y) ^ (1 / 2 - σ) * (2 * Real.sqrt (T ^ δ)) *
        (4 * (1 + 2 * T) * (12 / (σ - 1 / 2))) *
        (∫ v in (Icc (-(T / 2)) (T / 2))ᶜ, (1 + |v|) ^ 2 * Real.exp (-|v|)) ≤ 1 / 8 := by
    have hint2 : Integrable (fun v : ℝ => (1 + |v|) ^ 2 * Real.exp (-(|v| / 2))) := by
      have hsub := integrable_detectorGammaMajorant.comp_mul_left' (by norm_num : (1 / 2 : ℝ) ≠ 0)
      refine (hsub.const_mul (4 / 48)).mono' (by fun_prop) (Eventually.of_forall fun v => ?_)
      rw [Real.norm_of_nonneg (by positivity)]; dsimp [detectorGammaMajorant]
      have habs : |(1 / 2 : ℝ) * v| = |v| / 2 := by rw [abs_mul, abs_of_pos (by norm_num)]; ring
      rw [habs]
      have hsq : (1 + |v|) ^ 2 ≤ 4 * (1 + |v| / 2) ^ 2 := by nlinarith [abs_nonneg v]
      nlinarith [Real.exp_pos (-(|v| / 2))]
    have htail_bd : ∀ T : ℝ, 4 ≤ T →
        ∫ v in (Icc (-(T / 2)) (T / 2))ᶜ, (1 + |v|) ^ 2 * Real.exp (-|v|) ≤
          Real.exp (-(T / 4)) * ∫ v : ℝ, (1 + |v|) ^ 2 * Real.exp (-(|v| / 2)) := by
      intro T hT
      calc ∫ v in (Icc (-(T / 2)) (T / 2))ᶜ, (1 + |v|) ^ 2 * Real.exp (-|v|)
          ≤ ∫ v in (Icc (-(T / 2)) (T / 2))ᶜ,
              Real.exp (-(T / 4)) * ((1 + |v|) ^ 2 * Real.exp (-(|v| / 2))) := by
            refine setIntegral_mono_on ?_ (hint2.const_mul _).integrableOn
              measurableSet_Icc.compl fun v hv => ?_
            · exact (integrable_detectorGammaMajorant.const_mul (1 / 48)).mono' (by fun_prop)
                (Eventually.of_forall fun x => by
                  rw [Real.norm_of_nonneg (by positivity)]; dsimp [detectorGammaMajorant]; ring_nf; rfl)
                |>.integrableOn
            · have hv2 : T / 2 ≤ |v| := by
                simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hv
                rcases hv with h | h
                · rw [abs_of_neg (by linarith)]; linarith
                · rw [abs_of_pos (by linarith)]; linarith
              have he : Real.exp (-|v|) ≤ Real.exp (-(T / 4)) * Real.exp (-(|v| / 2)) := by
                rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
              have := mul_le_mul_of_nonneg_left he (sq_nonneg (1 + |v|)); linarith
        _ = Real.exp (-(T / 4)) * ∫ v in (Icc (-(T / 2)) (T / 2))ᶜ, (1 + |v|) ^ 2 * Real.exp (-(|v| / 2)) :=
            integral_const_mul _ _
        _ ≤ Real.exp (-(T / 4)) * ∫ v : ℝ, (1 + |v|) ^ 2 * Real.exp (-(|v| / 2)) :=
            mul_le_mul_of_nonneg_left
              (setIntegral_le_integral hint2 (Eventually.of_forall fun _ => by positivity))
              (Real.exp_pos _).le
    let I0 : ℝ := ∫ v : ℝ, (1 + |v|) ^ 2 * Real.exp (-(|v| / 2))
    have hI0 : 0 ≤ I0 := integral_nonneg fun _ => by positivity
    let M0 : ℝ := (1 / (2 * Real.pi)) * 2 * (4 * 3 * (12 / (σ - 1 / 2))) * (I0 + 1)
    have hM0 : 0 < M0 := by dsimp [M0]; positivity
    have hexp : Tendsto (fun T : ℝ => T ^ (2 : ℝ) * Real.exp (-(T / 4))) atTop (𝓝 0) := by
      have h := ((isLittleO_pow_exp_atTop (n := 2)).tendsto_div_nhds_zero).comp
        (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 4))
      have h16 : Tendsto (fun T : ℝ => 16 * ((1 / 4 * T) ^ 2 / Real.exp (1 / 4 * T))) atTop (𝓝 0) := by
        simpa only [Function.comp_def, id_eq, mul_zero] using h.const_mul 16
      refine h16.congr' ?_
      filter_upwards with T
      rw [Real.rpow_two, Real.exp_neg, ← div_eq_mul_inv, show (1 / 4 * T) ^ 2 = T ^ 2 / 16 by ring]
      field_simp
    filter_upwards [eventually_ge_atTop (4 : ℝ),
      hexp.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (8 * M0) by positivity))] with T hT h2
    have hT0 : 0 < T := by linarith
    have hT1 : 1 ≤ T := by linarith
    have hY1 : 1 ≤ T ^ y := Real.one_le_rpow hT1 hy_pos.le
    have hYneg : (T ^ y) ^ (1 / 2 - σ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hY1 (by linarith)
    have hXsq : Real.sqrt (T ^ δ) ≤ T := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hT0.le]
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hT1 (by linarith : δ * (1 / 2) ≤ 1)
    have h12T : 1 + 2 * T ≤ 3 * T := by linarith
    have h1 : (1 / (2 * Real.pi)) * (T ^ y) ^ (1 / 2 - σ) * (2 * Real.sqrt (T ^ δ)) *
          (4 * (1 + 2 * T) * (12 / (σ - 1 / 2))) ≤
        (1 / (2 * Real.pi)) * 1 * (2 * T) * (4 * (3 * T) * (12 / (σ - 1 / 2))) := by gcongr
    calc (1 / (2 * Real.pi)) * (T ^ y) ^ (1 / 2 - σ) * (2 * Real.sqrt (T ^ δ)) *
          (4 * (1 + 2 * T) * (12 / (σ - 1 / 2))) *
          (∫ v in (Icc (-(T / 2)) (T / 2))ᶜ, (1 + |v|) ^ 2 * Real.exp (-|v|))
        ≤ ((1 / (2 * Real.pi)) * 1 * (2 * T) * (4 * (3 * T) * (12 / (σ - 1 / 2)))) *
            (Real.exp (-(T / 4)) * (I0 + 1)) :=
          mul_le_mul h1 ((htail_bd T hT).trans (mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le))
            (setIntegral_nonneg measurableSet_Icc.compl fun _ _ => by positivity) (by positivity)
      _ = M0 * (T ^ (2 : ℝ) * Real.exp (-(T / 4))) := by dsimp [M0]; rw [Real.rpow_two]; ring
      _ ≤ M0 * (1 / (8 * M0)) := mul_le_mul_of_nonneg_left h2.le hM0.le
      _ = 1 / 8 := by field_simp [hM0.ne']
  let CII : ℝ := 8 ^ 4 * 16 * Gσ ^ 3 * (Kσ * separationMass + 1) * (20 * C4')
  refine ⟨CII, by have := separationMass_nonneg; positivity, ?_⟩
  have hf1 := (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)).eventually hfourth
  have hf3 := (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).eventually hfourth
  filter_upwards [eventually_ge_atTop (4 : ℝ), hTailII, hf1, hfourth, hf3] with T hT htail h4a h4b h4c
  intro W ρ hsep hW hρ hlarge
  have hT0 : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hX1 : 1 ≤ T ^ δ := Real.one_le_rpow hT1 hδ.le
  have hY1 : 1 ≤ T ^ y := Real.one_le_rpow hT1 hy_pos.le
  have hYpos : 0 < T ^ y := by linarith
  have hpoint : ∀ u ∈ W, (1 : ℝ) ≤ 8 ^ 4 * 16 * (T ^ y) ^ (4 * (1 / 2 - σ)) * (T ^ δ) ^ 2 * Gσ ^ 3 *
      ∫ v in Icc (-(T / 2)) (T / 2),
        ‖Complex.Gamma (((1 / 2 - (ρ u).re : ℝ) : ℂ) + (v : ℂ) * I)‖ *
          (zetaMomentCriticalNorm (u + v)) ^ 4 := by
    intro u hu
    obtain ⟨him, hβlo, hβhi⟩ := hρ u hu
    have hu_mem := hW u hu
    have hker_bd : ∀ v : ℝ,
        ‖detectorKernel (ρ u) (T ^ δ) (T ^ y) (((1 / 2 - (ρ u).re : ℝ) : ℂ) + (v : ℂ) * I)‖ ≤
          (T ^ y) ^ (1 / 2 - σ) * (2 * Real.sqrt (T ^ δ)) *
            ‖Complex.Gamma (((1 / 2 - (ρ u).re : ℝ) : ℂ) + (v : ℂ) * I)‖ *
            zetaMomentCriticalNorm (u + v) := by
      intro v
      have harg : ρ u + (((1 / 2 - (ρ u).re : ℝ) : ℂ) + (v : ℂ) * I) =
          (1 / 2 : ℂ) + ((u + v : ℝ) : ℂ) * I := by apply Complex.ext <;> simp [him]
      dsimp [detectorKernel]
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hYpos,
        show (((1 / 2 - (ρ u).re : ℝ) : ℂ) + (v : ℂ) * I).re = 1 / 2 - (ρ u).re by simp, harg]
      have hYle : (T ^ y) ^ (1 / 2 - (ρ u).re) ≤ (T ^ y) ^ (1 / 2 - σ) :=
        Real.rpow_le_rpow_of_exponent_le hY1 (by linarith)
      have hMle := norm_zetaMollifier_half_le (T ^ δ) (u + v) hX1
      have hzeq : ‖riemannZeta ((1 / 2 : ℂ) + ((u + v : ℝ) : ℂ) * I)‖ = zetaMomentCriticalNorm (u + v) := by
        unfold zetaMomentCriticalNorm; congr 2; push_cast; ring
      rw [hzeq]
      have hznn : 0 ≤ zetaMomentCriticalNorm (u + v) := by unfold zetaMomentCriticalNorm; positivity
      calc (T ^ y) ^ (1 / 2 - (ρ u).re) * ‖Complex.Gamma (((1 / 2 - (ρ u).re : ℝ) : ℂ) + (v : ℂ) * I)‖ *
            ‖zetaMollifier (T ^ δ) ((1 / 2 : ℂ) + ((u + v : ℝ) : ℂ) * I)‖ * zetaMomentCriticalNorm (u + v)
          ≤ (T ^ y) ^ (1 / 2 - σ) * ‖Complex.Gamma (((1 / 2 - (ρ u).re : ℝ) : ℂ) + (v : ℂ) * I)‖ *
            (2 * Real.sqrt (T ^ δ)) * zetaMomentCriticalNorm (u + v) := by gcongr
        _ = _ := by ring
    have hker_dom : ∀ v : ℝ,
        ‖detectorKernel (ρ u) (T ^ δ) (T ^ y) (((1 / 2 - (ρ u).re : ℝ) : ℂ) + (v : ℂ) * I)‖ ≤
          ((T ^ y) ^ (1 / 2 - σ) * (2 * Real.sqrt (T ^ δ)) * (4 * (1 + 2 * T) * (12 / (σ - 1 / 2)))) *
            ((1 + |v|) ^ 2 * Real.exp (-|v|)) := fun v => by
      refine (hker_bd v).trans ?_
      have hg := short_detector_gamma_bound (by linarith : 0 < (ρ u).re - 1 / 2) (by linarith) v
      rw [show -((ρ u).re - 1 / 2) = 1 / 2 - (ρ u).re by ring] at hg
      have hc : 12 / ((ρ u).re - 1 / 2) ≤ 12 / (σ - 1 / 2) :=
        div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
      have hz := norm_riemannZeta_critical_le_linear (u + v)
      have hzt : zetaMomentCriticalNorm (u + v) ≤ 4 * (1 + 2 * T) * (1 + |v|) := by
        have heq : zetaMomentCriticalNorm (u + v) = ‖riemannZeta ((1 / 2 : ℂ) + ((u + v : ℝ) : ℂ) * I)‖ := by
          unfold zetaMomentCriticalNorm; congr 2; push_cast; ring
        rw [heq]
        have h1 := abs_add_le u v
        have hu2 : |u| ≤ 2 * T := by rw [abs_of_nonneg (by linarith [hu_mem.1])]; exact hu_mem.2
        have hprod : 0 ≤ 2 * T * |v| := by positivity
        nlinarith
      have hg' : ‖Complex.Gamma (((1 / 2 - (ρ u).re : ℝ) : ℂ) + (v : ℂ) * I)‖ ≤
          (12 / (σ - 1 / 2)) * (1 + |v|) * Real.exp (-|v|) := hg.trans (by gcongr)
      have hznn : 0 ≤ zetaMomentCriticalNorm (u + v) := by unfold zetaMomentCriticalNorm; positivity
      calc (T ^ y) ^ (1 / 2 - σ) * (2 * Real.sqrt (T ^ δ)) *
            ‖Complex.Gamma (((1 / 2 - (ρ u).re : ℝ) : ℂ) + (v : ℂ) * I)‖ * zetaMomentCriticalNorm (u + v)
          ≤ (T ^ y) ^ (1 / 2 - σ) * (2 * Real.sqrt (T ^ δ)) *
            ((12 / (σ - 1 / 2)) * (1 + |v|) * Real.exp (-|v|)) * (4 * (1 + 2 * T) * (1 + |v|)) := by gcongr
        _ = _ := by ring
    have hdom_int : Integrable (fun v : ℝ => (1 + |v|) ^ 2 * Real.exp (-|v|)) :=
      (integrable_detectorGammaMajorant.const_mul (1 / 48)).mono' (by fun_prop)
        (Eventually.of_forall fun v => by
          rw [Real.norm_of_nonneg (by positivity)]; dsimp [detectorGammaMajorant]; ring_nf; rfl)
    have hfull_int : Integrable (fun v : ℝ =>
        detectorKernel (ρ u) (T ^ δ) (T ^ y) (((1 / 2 - (ρ u).re : ℝ) : ℂ) + (v : ℂ) * I)) := by
      refine (hdom_int.const_mul _).mono' ?_ (Eventually.of_forall hker_dom)
      unfold detectorKernel
      refine (Continuous.mul (Continuous.mul (Continuous.mul ?_ ?_) ?_) ?_).aestronglyMeasurable
      · exact Continuous.cpow continuous_const (by fun_prop) (fun _ => Or.inl (by simpa using hYpos))
      · exact short_continuous_Gamma_detector_strip (by linarith) (by linarith)
      · exact continuous_iff_continuousAt.mpr fun t =>
          (differentiableAt_zetaMollifier (T ^ δ) _).continuousAt.comp (by fun_prop)
      · refine continuous_iff_continuousAt.mpr fun t =>
          (differentiableAt_riemannZeta fun h => ?_).continuousAt.comp (by fun_prop)
        have := congrArg Complex.re h; simp at this
    have hsplit := integral_add_compl (s := Icc (-(T / 2)) (T / 2)) measurableSet_Icc hfull_int
    have htail_u : (1 / (2 * Real.pi)) * ‖∫ v in (Icc (-(T / 2)) (T / 2))ᶜ,
          detectorKernel (ρ u) (T ^ δ) (T ^ y) (((1 / 2 - (ρ u).re : ℝ) : ℂ) + (v : ℂ) * I)‖ ≤ 1 / 8 := by
      refine le_trans ?_ htail
      rw [show (1 / (2 * Real.pi)) * (T ^ y) ^ (1 / 2 - σ) * (2 * Real.sqrt (T ^ δ)) *
          (4 * (1 + 2 * T) * (12 / (σ - 1 / 2))) *
          (∫ v in (Icc (-(T / 2)) (T / 2))ᶜ, (1 + |v|) ^ 2 * Real.exp (-|v|)) =
        (1 / (2 * Real.pi)) * ∫ v in (Icc (-(T / 2)) (T / 2))ᶜ,
          ((T ^ y) ^ (1 / 2 - σ) * (2 * Real.sqrt (T ^ δ)) * (4 * (1 + 2 * T) * (12 / (σ - 1 / 2)))) *
            ((1 + |v|) ^ 2 * Real.exp (-|v|)) by rw [integral_const_mul]; ring]
      refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans ?_) (by positivity)
      exact setIntegral_mono_on hfull_int.norm.integrableOn (hdom_int.const_mul _).integrableOn
        measurableSet_Icc.compl fun v _ => hker_dom v
    have hg_cont : Continuous (fun v : ℝ => ‖Complex.Gamma (((1 / 2 - (ρ u).re : ℝ) : ℂ) + (v : ℂ) * I)‖) :=
      (short_continuous_Gamma_detector_strip (by linarith) (by linarith)).norm
    have hz_cont : Continuous (fun v : ℝ => zetaMomentCriticalNorm (u + v)) := by
      unfold zetaMomentCriticalNorm
      refine Continuous.norm (continuous_iff_continuousAt.mpr fun v =>
        (differentiableAt_riemannZeta fun h => ?_).continuousAt.comp (by fun_prop))
      have := congrArg Complex.re h; norm_num at this
    have hwin_lo : (1 / 8 : ℝ) ≤ (1 / (2 * Real.pi)) * (T ^ y) ^ (1 / 2 - σ) * (2 * Real.sqrt (T ^ δ)) *
        ∫ v in Icc (-(T / 2)) (T / 2),
          ‖Complex.Gamma (((1 / 2 - (ρ u).re : ℝ) : ℂ) + (v : ℂ) * I)‖ *
            zetaMomentCriticalNorm (u + v) := by
      have hlg := hlarge u hu
      unfold detectorIntegral at hlg
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), ← hsplit] at hlg
      have htri := norm_add_le
        (∫ v in Icc (-(T / 2)) (T / 2), detectorKernel (ρ u) (T ^ δ) (T ^ y) (((1 / 2 - (ρ u).re : ℝ) : ℂ) + (v : ℂ) * I))
        (∫ v in (Icc (-(T / 2)) (T / 2))ᶜ, detectorKernel (ρ u) (T ^ δ) (T ^ y) (((1 / 2 - (ρ u).re : ℝ) : ℂ) + (v : ℂ) * I))
      have hwin : (1 / 8 : ℝ) ≤ (1 / (2 * Real.pi)) * ‖∫ v in Icc (-(T / 2)) (T / 2),
          detectorKernel (ρ u) (T ^ δ) (T ^ y) (((1 / 2 - (ρ u).re : ℝ) : ℂ) + (v : ℂ) * I)‖ := by
        have := mul_le_mul_of_nonneg_left htri (show 0 ≤ 1 / (2 * Real.pi) by positivity); linarith
      refine hwin.trans ?_
      rw [show (1 / (2 * Real.pi)) * (T ^ y) ^ (1 / 2 - σ) * (2 * Real.sqrt (T ^ δ)) *
          (∫ v in Icc (-(T / 2)) (T / 2),
            ‖Complex.Gamma (((1 / 2 - (ρ u).re : ℝ) : ℂ) + (v : ℂ) * I)‖ *
              zetaMomentCriticalNorm (u + v)) =
        (1 / (2 * Real.pi)) * ∫ v in Icc (-(T / 2)) (T / 2),
          ((T ^ y) ^ (1 / 2 - σ) * (2 * Real.sqrt (T ^ δ))) *
            (‖Complex.Gamma (((1 / 2 - (ρ u).re : ℝ) : ℂ) + (v : ℂ) * I)‖ *
              zetaMomentCriticalNorm (u + v)) by rw [integral_const_mul]; ring]
      refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans ?_) (by positivity)
      refine setIntegral_mono_on hfull_int.norm.integrableOn
        ((continuous_const.mul (hg_cont.mul hz_cont)).integrableOn_Icc) measurableSet_Icc fun v _ => ?_
      simpa [mul_assoc] using hker_bd v
    have h12pi : 1 / (2 * Real.pi) ≤ 1 := by rw [div_le_one Real.two_pi_pos]; linarith [Real.pi_gt_three]
    have hwin2 : (1 / 8 : ℝ) ≤ (T ^ y) ^ (1 / 2 - σ) * (2 * Real.sqrt (T ^ δ)) *
        ∫ v in Icc (-(T / 2)) (T / 2),
          ‖Complex.Gamma (((1 / 2 - (ρ u).re : ℝ) : ℂ) + (v : ℂ) * I)‖ *
            zetaMomentCriticalNorm (u + v) := by
      refine hwin_lo.trans ?_
      have hnn : 0 ≤ (T ^ y) ^ (1 / 2 - σ) * (2 * Real.sqrt (T ^ δ)) *
          ∫ v in Icc (-(T / 2)) (T / 2),
            ‖Complex.Gamma (((1 / 2 - (ρ u).re : ℝ) : ℂ) + (v : ℂ) * I)‖ *
              zetaMomentCriticalNorm (u + v) :=
        mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Icc fun _ _ =>
          mul_nonneg (norm_nonneg _) (by unfold zetaMomentCriticalNorm; positivity))
      have := mul_le_mul_of_nonneg_right h12pi hnn; linarith
    have hpow4 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 8) hwin2 4
    rw [mul_pow, mul_pow] at hpow4
    have hhol := short_window_fourth_holder (fun _ => norm_nonneg _) hg_cont hz_cont (-(T / 2)) (T / 2)
    have hGmass : (∫ v in Icc (-(T / 2)) (T / 2),
        ‖Complex.Gamma (((1 / 2 - (ρ u).re : ℝ) : ℂ) + (v : ℂ) * I)‖) ≤ Gσ := by
      have hdom : Integrable (fun v : ℝ => (12 / (σ - 1 / 2)) * ((1 + |v|) * Real.exp (-|v|))) := hGint.const_mul _
      have hgp : ∀ v : ℝ, ‖Complex.Gamma (((1 / 2 - (ρ u).re : ℝ) : ℂ) + (v : ℂ) * I)‖ ≤
          (12 / (σ - 1 / 2)) * ((1 + |v|) * Real.exp (-|v|)) := fun v => by
        have hg := short_detector_gamma_bound (by linarith : 0 < (ρ u).re - 1 / 2) (by linarith) v
        rw [show -((ρ u).re - 1 / 2) = 1 / 2 - (ρ u).re by ring] at hg
        have hc : 12 / ((ρ u).re - 1 / 2) ≤ 12 / (σ - 1 / 2) :=
          div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
        exact hg.trans (by rw [← mul_assoc]; gcongr)
      have hgi : Integrable (fun v : ℝ => ‖Complex.Gamma (((1 / 2 - (ρ u).re : ℝ) : ℂ) + (v : ℂ) * I)‖) :=
        hdom.mono' hg_cont.aestronglyMeasurable (Eventually.of_forall fun v => by
          rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hgp v)
      exact (setIntegral_le_integral hgi (Eventually.of_forall fun _ => norm_nonneg _)).trans
        ((integral_mono hgi hdom hgp).trans_eq (integral_const_mul _ _))
    have hG3 := pow_le_pow_left₀ (setIntegral_nonneg measurableSet_Icc fun _ _ => norm_nonneg _) hGmass 3
    have hhol' := hhol.trans (mul_le_mul_of_nonneg_right hG3 (setIntegral_nonneg measurableSet_Icc fun _ _ => by positivity))
    have hX4 : (2 * Real.sqrt (T ^ δ)) ^ 4 = 16 * (T ^ δ) ^ 2 := by
      rw [mul_pow, show (Real.sqrt (T ^ δ)) ^ 4 = ((Real.sqrt (T ^ δ)) ^ 2) ^ 2 by ring,
        Real.sq_sqrt (by positivity)]; norm_num
    have hY4 : ((T ^ y) ^ (1 / 2 - σ)) ^ 4 = (T ^ y) ^ (4 * (1 / 2 - σ)) := by
      rw [← Real.rpow_mul_natCast (by positivity)]; push_cast; ring_nf
    rw [hX4, hY4] at hpow4
    have hcomb := hpow4.trans (mul_le_mul_of_nonneg_left hhol' (by positivity))
    have h18 : (1 / 8 : ℝ) ^ 4 = 1 / 8 ^ 4 := by norm_num
    rw [h18, div_le_iff₀ (by positivity)] at hcomb; linarith
  have hz4_cont : Continuous (fun t : ℝ => (zetaMomentCriticalNorm t) ^ 4) := by
    refine Continuous.pow ?_ 4; unfold zetaMomentCriticalNorm
    refine Continuous.norm (continuous_iff_continuousAt.mpr fun t =>
      (differentiableAt_riemannZeta fun h => ?_).continuousAt.comp (by fun_prop))
    have := congrArg Complex.re h; norm_num at this
  have hpack : (∑ u ∈ W, ∫ v in Icc (-(T / 2)) (T / 2),
        ‖Complex.Gamma (((1 / 2 - (ρ u).re : ℝ) : ℂ) + (v : ℂ) * I)‖ *
          (zetaMomentCriticalNorm (u + v)) ^ 4) ≤
      (Kσ * separationMass + 1) * ∫ t in Icc (T / 2) (3 * T), (zetaMomentCriticalNorm t) ^ 4 := by
    let F := fun t : ℝ => (zetaMomentCriticalNorm t) ^ 4
    let q := fun u t : ℝ => Kσ / (1 + |t - u|) ^ 2
    have hq_cont (u : ℝ) : Continuous (q u) :=
      continuous_const.div ((continuous_const.add (continuous_id.sub continuous_const).abs).pow 2) (fun _ => by positivity)
    have hi (u : ℝ) : IntegrableOn (fun t => q u t * F t) (Icc (T / 2) (3 * T)) :=
      ((hq_cont u).mul hz4_cont).integrableOn_Icc
    have hone (u : ℝ) (hu : u ∈ W) :
        (∫ v in Icc (-(T / 2)) (T / 2),
          ‖Complex.Gamma (((1 / 2 - (ρ u).re : ℝ) : ℂ) + (v : ℂ) * I)‖ * F (u + v)) ≤
        ∫ t in Icc (T / 2) (3 * T), q u t * F t := by
      obtain ⟨_, hβlo, hβhi⟩ := hρ u hu
      let g := fun v : ℝ => ‖Complex.Gamma (((1 / 2 - (ρ u).re : ℝ) : ℂ) + (v : ℂ) * I)‖
      have hg : Continuous g := (short_continuous_Gamma_detector_strip (by linarith) (by linarith)).norm
      have he := short_setIntegral_comp_add_Icc (fun t => g (t - u) * F t) u (T / 2)
      simp only [add_sub_cancel_left] at he
      change (∫ v in Icc (-(T / 2)) (T / 2), g v * F (u + v)) ≤ _
      rw [he]
      refine (setIntegral_mono_on (((hg.comp (continuous_id.sub continuous_const)).mul hz4_cont).integrableOn_Icc)
        (((hq_cont u).mul hz4_cont).integrableOn_Icc) measurableSet_Icc fun t _ =>
          mul_le_mul_of_nonneg_right (hGdec (ρ u).re (t - u) hβlo hβhi.le) (by dsimp [F]; positivity)).trans ?_
      refine setIntegral_mono_set (hi u) (Eventually.of_forall fun _ => by dsimp [q, F]; positivity)
        (Eventually.of_forall fun t ht => ⟨by linarith [(hW u hu).1, ht.1], by linarith [(hW u hu).2, ht.2]⟩)
    calc _ ≤ ∑ u ∈ W, ∫ t in Icc (T / 2) (3 * T), q u t * F t := Finset.sum_le_sum hone
      _ = ∫ t in Icc (T / 2) (3 * T), ∑ u ∈ W, q u t * F t := (integral_finsetSum W fun u _ => hi u).symm
      _ ≤ ∫ t in Icc (T / 2) (3 * T), (Kσ * separationMass + 1) * F t := by
          refine integral_mono (integrable_finsetSum W fun u _ => hi u) (hz4_cont.integrableOn_Icc.const_mul _) fun t => ?_
          dsimp only; rw [← Finset.sum_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by dsimp [F]; positivity)
          have hh := mul_le_mul_of_nonneg_left (separated_decay_row hsep t) hKσ.le
          have he : (∑ u ∈ W, q u t) = Kσ * ∑ u ∈ W, 1 / (1 + |t - u|) ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by dsimp [q]; ring
          rw [he]; linarith
      _ = _ := integral_const_mul _ _
  have h4tot : (∫ t in Icc (T / 2) (3 * T), (zetaMomentCriticalNorm t) ^ 4) ≤ 20 * C4' * T ^ (1 + δ) := by
    have hi1 : IntervalIntegrable (fun t => (zetaMomentCriticalNorm t) ^ 4) volume (T / 2) T :=
      hz4_cont.intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun t => (zetaMomentCriticalNorm t) ^ 4) volume T (2 * T) :=
      hz4_cont.intervalIntegrable _ _
    have hi3 : IntervalIntegrable (fun t => (zetaMomentCriticalNorm t) ^ 4) volume (2 * T) (4 * T) :=
      hz4_cont.intervalIntegrable _ _
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    have hle4 : (∫ t in (T / 2)..(3 * T), (zetaMomentCriticalNorm t) ^ 4) ≤
        ∫ t in (T / 2)..(4 * T), (zetaMomentCriticalNorm t) ^ 4 := by
      rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith)]
      exact setIntegral_mono_set hz4_cont.integrableOn_Ioc (Eventually.of_forall fun _ => by positivity)
        (Eventually.of_forall fun t ht => ⟨ht.1, by linarith [ht.2]⟩)
    have hadd1 := intervalIntegral.integral_add_adjacent_intervals hi1 (hi2.trans hi3)
    have hadd2 := intervalIntegral.integral_add_adjacent_intervals hi2 hi3
    have h4a' : (∫ t in (T / 2)..T, (zetaMomentCriticalNorm t) ^ 4) ≤ C4' * T ^ (1 + δ) := by
      have h : (∫ t in ((1 / 2 : ℝ) * T)..(2 * ((1 / 2 : ℝ) * T)), (zetaMomentCriticalNorm t) ^ 4) ≤
          C4 * ((1 / 2 : ℝ) * T) ^ (1 + δ) := h4a
      rw [show (1 / 2 : ℝ) * T = T / 2 by ring, show 2 * (T / 2) = T by ring] at h
      have hpow : (T / 2) ^ (1 + δ) ≤ T ^ (1 + δ) := Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
      calc _ ≤ C4 * (T / 2) ^ (1 + δ) := h
        _ ≤ C4' * T ^ (1 + δ) := mul_le_mul (by dsimp [C4']; linarith) hpow (by positivity) hC4'.le
    have h4b' : (∫ t in T..(2 * T), (zetaMomentCriticalNorm t) ^ 4) ≤ C4' * T ^ (1 + δ) :=
      h4b.trans (mul_le_mul_of_nonneg_right (by dsimp [C4']; linarith) (by positivity))
    have h4c' : (∫ t in (2 * T)..(4 * T), (zetaMomentCriticalNorm t) ^ 4) ≤ 4 * C4' * T ^ (1 + δ) := by
      have h : (∫ t in (2 * T)..(2 * (2 * T)), (zetaMomentCriticalNorm t) ^ 4) ≤
          C4 * (2 * T) ^ (1 + δ) := h4c
      rw [show 2 * (2 * T) = 4 * T by ring] at h
      have h2p : (2 : ℝ) ^ (1 + δ) ≤ 4 := by
        calc (2 : ℝ) ^ (1 + δ) ≤ (2 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 4 := by norm_num
      rw [Real.mul_rpow (by norm_num) hT0.le] at h
      calc _ ≤ C4 * ((2 : ℝ) ^ (1 + δ) * T ^ (1 + δ)) := h
        _ ≤ C4' * (4 * T ^ (1 + δ)) := mul_le_mul (by dsimp [C4']; linarith)
            (mul_le_mul_of_nonneg_right h2p (by positivity)) (by positivity) hC4'.le
        _ = 4 * C4' * T ^ (1 + δ) := by ring
    linarith [mul_pos hC4' (Real.rpow_pos_of_pos hT0 (1 + δ))]
  have hcard_le : (W.card : ℝ) ≤ CII * ((T ^ y) ^ (4 * (1 / 2 - σ)) * (T ^ δ) ^ 2 * T ^ (1 + δ)) := by
    have hsum := Finset.sum_le_sum hpoint
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.mul_sum] at hsum
    have h1 := hsum.trans (mul_le_mul_of_nonneg_left
      (hpack.trans (mul_le_mul_of_nonneg_left h4tot (by have := separationMass_nonneg; positivity))) (by positivity))
    convert h1 using 1; dsimp [CII]; ring
  refine hcard_le.trans (mul_le_mul_of_nonneg_left ?_ (by dsimp [CII]; have := separationMass_nonneg; positivity))
  rw [← Real.rpow_mul hT0.le, ← Real.rpow_mul_natCast hT0.le, ← Real.rpow_add hT0, ← Real.rpow_add hT0]
  refine Real.rpow_le_rpow_of_exponent_le hT1 ?_
  have halg : y * (4 * (1 / 2 - σ)) + 1 = 3 * (1 - σ) / (2 - σ) := by
    dsimp [y]; field_simp [show (2 - σ : ℝ) ≠ 0 by linarith]; ring
  push_cast; linarith

private lemma ingham_typeI_count {σ ε δ : ℝ}
    (hσlo : 1 / 2 < σ) (hσhi : σ ≤ 9 / 13) (hε : 0 < ε) (hδ : 0 < δ) (hδε : δ ≤ ε / 100) (hδc : δ ≤ 1 / 40) :
    let y : ℝ := 1 / (2 - σ) / 2
    ∃ CI : ℝ, 0 < CI ∧ ∀ᶠ T : ℝ in atTop, ∀ (W : Finset ℝ) (ρ : ℝ → ℂ),
      oneSeparated W → (∀ u ∈ W, u ∈ Icc T (2 * T)) →
      (∀ u ∈ W, (ρ u).im = u ∧ σ ≤ (ρ u).re ∧ (ρ u).re < 1) →
      (∀ u ∈ W, (1 / 2 : ℝ) ≤ ‖detectorTail (ρ u) (T ^ δ) (T ^ y)‖) →
      (W.card : ℝ) ≤ CI * T ^ (3 * (1 - σ) / (2 - σ) + ε / 2) := by
  classical
  intro y
  let a : ℝ := 1 / (2 - σ)
  have ha_lo : 2 / 3 < a := by dsimp [a]; rw [div_lt_div_iff₀ (by norm_num) (by linarith)]; linarith
  have ha_hi : a ≤ 13 / 17 := by dsimp [a]; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hy_eq : y = a / 2 := rfl
  have hy_pos : 0 < y := by dsimp [y]; exact div_pos (div_pos one_pos (by linarith)) (by norm_num)
  have hy_le1 : y ≤ 1 := by linarith
  let Kmax : ℕ := ⌈a / (δ / 2)⌉₊ + 1
  let Cscale : ℝ := (2 : ℝ) ^ Kmax
  have hCscale : 1 ≤ Cscale := one_le_pow₀ (by norm_num)
  let CI : ℝ := 144 * (Kmax + 1 : ℝ) * (Kmax + 1 : ℝ) * (102 * 2 * Cscale ^ 2 * 4) + 1
  refine ⟨CI, by positivity, ?_⟩
  have hlog_pow := (isLittleO_log_rpow_rpow_atTop (3 : ℝ) hδ).tendsto_div_nhds_zero
  have hlog_sq := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (by positivity : 0 < δ / 2)).tendsto_div_nhds_zero
  filter_upwards [eventually_ge_atTop (16 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 16,
    log_sq_eventually_le_height,
    shortTaylor_cutoff_error_eventually,
    exists_normalizedSmoothPowered_height hδ Kmax,
    normalizedSmoothPoweredCoefficient_eventually hδ Kmax,
    hlog_pow.eventually (gt_mem_nhds one_pos),
    hlog_sq.eventually (gt_mem_nhds one_pos),
    (tendsto_rpow_atTop (by positivity : 0 < δ / 2)).eventually (eventually_ge_atTop (max 8 (2 * Cscale)))]
    with T hT hlog hlogSq hsc hpow_ht hnorm_c hlg3 hlg2 hTd_big
  intro W ρ hsep hW hρ hlarge
  have hTd8 : 8 ≤ T ^ (δ / 2) := (le_max_left _ _).trans hTd_big
  have hTdCs : 2 * Cscale ≤ T ^ (δ / 2) := (le_max_right _ _).trans hTd_big
  have hT0 : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hXpos : 0 < T ^ δ := Real.rpow_pos_of_pos hT0 δ
  have hXT : T ^ δ ≤ T := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hT1 (by linarith : δ ≤ 1)
  have hY1 : 1 ≤ T ^ y := Real.one_le_rpow hT1 hy_pos.le
  have hYpos : 0 < T ^ y := by linarith
  have hYT : T ^ y ≤ T := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hT1 hy_le1
  let R : ℝ := T ^ y * (Real.log T) ^ 2
  have hR1 : 1 ≤ R := by dsimp [R]; nlinarith
  have hRT2 : R ≤ T ^ 2 := by
    dsimp [R]; calc T ^ y * (Real.log T) ^ 2 ≤ T * T := mul_le_mul hYT hlogSq (sq_nonneg _) hT0.le
      _ = T ^ 2 := by ring
  have hlog2_le : (Real.log T) ^ 2 ≤ T ^ (δ / 2) := by
    have h := (div_lt_iff₀ (Real.rpow_pos_of_pos hT0 (δ / 2))).mp hlg2
    rw [show (Real.log T) ^ (2 : ℝ) = (Real.log T) ^ 2 by rw [Real.rpow_two]] at h; linarith
  have hlog3_le : (Real.log T) ^ 3 ≤ T ^ δ := by
    have h := (div_lt_iff₀ (Real.rpow_pos_of_pos hT0 δ)).mp hlg3
    rw [show (Real.log T) ^ (3 : ℝ) = (Real.log T) ^ 3 by exact_mod_cast Real.rpow_natCast (Real.log T) 3] at h
    linarith
  have hR_le : R ≤ T ^ (y + δ / 2) := by dsimp [R]; rw [Real.rpow_add hT0]; gcongr
  have hX4_ge : T ^ (δ / 2) ≤ T ^ δ / 4 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4), show T ^ δ = T ^ (δ / 2) * T ^ (δ / 2) by
      rw [← Real.rpow_add hT0]; congr 1; ring]
    nlinarith [Real.rpow_pos_of_pos hT0 (δ / 2)]
  let Jraw := (((smoothScaleIndices R).product
    ((Finset.range 2).product (Finset.range (detectorTaylorCutoff T + 1)))).product
    ((Finset.Icc 1 Kmax).product (Finset.range Kmax)))
  let J := Jraw.filter fun q =>
    let M : ℕ := 2 ^ q.2.2 * (smoothHalfScale q.1.1 q.1.2.1) ^ q.2.1
    q.2.2 < q.2.1 ∧ T ^ a ≤ (M : ℝ) ∧ (M : ℝ) ≤ Cscale * T ^ (3 * a / 2 + δ / 2) ∧
      (2 * (smoothHalfScale q.1.1 q.1.2.1 : ℝ)) ^ q.2.1 ≤ T ^ 2
  have hcover : ∀ u ∈ W, ∃ q ∈ J,
      let M : ℕ := 2 ^ q.2.2 * (smoothHalfScale q.1.1 q.1.2.1) ^ q.2.1
      (M : ℝ) ^ σ * T ^ (-2 * δ) ≤
        ‖detectingPolynomial M (normalizedSmoothPoweredCoefficient δ T (T ^ δ) (T ^ y)
          q.1.1 q.1.2.1 q.1.2.2 q.2.1) u‖ := by
    intro u hu
    obtain ⟨him, hβlo, hβhi⟩ := hρ u hu
    have htail := smoothDetectorBlock_scale_tail_le_two_rpow hT1 hlog hXpos.le hXT hY1 hYT (by linarith : 0 ≤ (ρ u).re)
    have hsmall2 : 2 * T ^ (-2 : ℝ) ≤ 1 / 4 := by
      rw [Real.rpow_neg hT0.le, Real.rpow_two, show 2 * (T ^ 2)⁻¹ = 2 / T ^ 2 by ring,
        div_le_iff₀ (sq_pos_of_pos hT0)]
      nlinarith
    have htailR : (∑' j : ℤ, if R < (2 : ℝ) ^ j then ‖smoothDetectorBlock (ρ u) (T ^ δ) (T ^ y) j‖ else 0) ≤
        (1 / 2 : ℝ) / 2 := by
      have h1 : (1 / 2 : ℝ) / 2 = 1 / 4 := by norm_num
      rw [h1]; exact htail.trans hsmall2
    obtain ⟨j, hj, h2j_lo, hblk⟩ := exists_smoothDetectorBlock hYpos (by linarith : 0 ≤ (ρ u).re) hR1
      (by norm_num : (0 : ℝ) < 1 / 2) (hlarge u hu) htailR
    have hcardR := smoothScaleIndices_card_le_log hT1 (by linarith) hR1 hRT2
    have hblk' : 1 / (24 * Real.log T) ≤ ‖smoothDetectorBlock (ρ u) (T ^ δ) (T ^ y) j‖ := by
      refine le_trans ?_ hblk
      have hpos1 : 0 < 4 * ((smoothScaleIndices R).card : ℝ) := by
        have := Finset.card_pos.mpr (smoothScaleIndices_nonempty hR1); positivity
      rw [show (1 / 2 : ℝ) / (2 * ((smoothScaleIndices R).card : ℝ)) =
        1 / (4 * ((smoothScaleIndices R).card : ℝ)) by ring]
      exact one_div_le_one_div_of_le hpos1 (by linarith)
    have h2j_le_R : (2 : ℝ) ^ j ≤ R := (mem_smoothScaleIndices.mp hj).2
    obtain ⟨hjpos, e, he, r, hr, htay⟩ := exists_smoothBlock_Taylor_member hYpos hT1
      (by positivity : 0 < 24 * Real.log T) (by linarith : 0 ≤ (ρ u).re) hβhi.le
      (h2j_le_R.trans hRT2) (by convert hsc.2.2 using 1; ring) hblk'
    have hN_bds := smoothHalfScale_bounds hjpos (Finset.mem_range.mp he)
    let N : ℕ := smoothHalfScale j e
    have hN_lo : T ^ (δ / 2) ≤ (N : ℝ) := hX4_ge.trans (by dsimp [N]; linarith)
    have hN_hi : (N : ℝ) ≤ T ^ (y + δ / 2) := hN_bds.2.trans (h2j_le_R.trans hR_le)
    have hN_gt1 : 1 < (N : ℝ) := lt_of_lt_of_le (by linarith) (hTd8.trans hN_lo)
    have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos hN_gt1
    have hlogN_lo : (δ / 2) * Real.log T ≤ Real.log (N : ℝ) := by
      rw [← Real.log_rpow hT0]; exact Real.log_le_log (by positivity) hN_lo
    let k : ℕ := ⌈a * Real.log T / Real.log (N : ℝ)⌉₊
    have hk_pos : 1 ≤ k := Nat.ceil_pos.mpr (div_pos (mul_pos (by linarith) (by linarith)) hlogN_pos)
    have hk_le : k ≤ Kmax := by
      dsimp [k, Kmax]
      have h1 : a * Real.log T / Real.log (N : ℝ) ≤ a / (δ / 2) := by
        rw [div_le_div_iff₀ hlogN_pos (by positivity)]
        have := mul_le_mul_of_nonneg_left hlogN_lo (show 0 ≤ a by linarith); linarith
      exact (Nat.ceil_mono h1).trans (Nat.le_succ _)
    have hNk_lo : T ^ a ≤ (N : ℝ) ^ k := by
      have h1 : a * Real.log T ≤ (k : ℝ) * Real.log (N : ℝ) := (div_le_iff₀ hlogN_pos).mp (Nat.le_ceil _)
      rw [← Real.log_rpow hT0, ← Real.log_pow] at h1
      exact (Real.log_le_log_iff (by positivity) (by positivity)).mp h1
    have hNk_hi : (N : ℝ) ^ k ≤ T ^ (3 * a / 2 + δ / 2) := by
      have h1 : (k : ℝ) < a * Real.log T / Real.log (N : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : (k : ℝ) * Real.log (N : ℝ) ≤ a * Real.log T + Real.log (N : ℝ) := by
        have := mul_lt_mul_of_pos_right h1 hlogN_pos
        rw [add_mul, div_mul_cancel₀ _ hlogN_pos.ne', one_mul] at this; exact this.le
      have h3 : Real.log (N : ℝ) ≤ (y + δ / 2) * Real.log T := by
        rw [← Real.log_rpow hT0]; exact Real.log_le_log (by positivity) hN_hi
      have h4 : (k : ℝ) * Real.log (N : ℝ) ≤ (3 * a / 2 + δ / 2) * Real.log T := by
        rw [hy_eq] at h3; linarith
      rw [← Real.log_pow, ← Real.log_rpow hT0] at h4
      exact (Real.log_le_log_iff (by positivity) (by positivity)).mp h4
    have h2Nk : (2 * (N : ℝ)) ^ k ≤ T ^ 2 := by
      rw [mul_pow]
      have h2k : (2 : ℝ) ^ k ≤ Cscale := pow_le_pow_right₀ (by norm_num) hk_le
      calc (2 : ℝ) ^ k * (N : ℝ) ^ k
          ≤ Cscale * T ^ (3 * a / 2 + δ / 2) := mul_le_mul h2k hNk_hi (by positivity) (by positivity)
        _ ≤ T ^ (δ / 2) * T ^ (3 * a / 2 + δ / 2) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = T ^ (3 * a / 2 + δ) := by rw [← Real.rpow_add hT0]; congr 1; ring
        _ ≤ T ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
        _ = T ^ 2 := Real.rpow_two T
    have htay' : (N : ℝ) ^ σ / (192 * Real.log T) ≤
        ‖genericTaylorPolynomial (smoothShortCoefficient (T ^ δ) (T ^ y) ((2 : ℝ) ^ j)) N r u‖ := by
      have hp : (N : ℝ) ^ σ ≤ (N : ℝ) ^ (ρ u).re :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast smoothHalfScale_pos j e) hβlo
      have hdiv := div_le_div_of_nonneg_right hp (by positivity : 0 ≤ 192 * Real.log T)
      rw [← him]; exact hdiv.trans (by convert htay using 1; ring)
    obtain ⟨l, hl, hdet⟩ := hpow_ht σ (T ^ δ) (T ^ y) u j e r k (by linarith) hk_pos hk_le htay'
    refine ⟨((j, (e, r)), (k, l)), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_product.mpr ⟨hj, Finset.mem_product.mpr ⟨he, hr⟩⟩,
       Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hk_pos, hk_le⟩,
         Finset.mem_range.mpr ((Finset.mem_range.mp hl).trans_le hk_le)⟩⟩,
      Finset.mem_range.mp hl, ?_, ?_, h2Nk⟩, hdet⟩
    · have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ l := one_le_pow₀ (by norm_num)
      have : (N : ℝ) ^ k ≤ ((2 ^ l * N ^ k : ℕ) : ℝ) := by
        push_cast; nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) N) k]
      exact hNk_lo.trans this
    · have h2l : (2 : ℝ) ^ l ≤ Cscale := pow_le_pow_right₀ (by norm_num) ((Finset.mem_range.mp hl).le.trans hk_le)
      push_cast; exact mul_le_mul h2l hNk_hi (by positivity) (by positivity)
  let Wq : ((ℤ × ℕ × ℕ) × ℕ × ℕ) → Finset ℝ := fun q => W.filter fun u =>
    let M : ℕ := 2 ^ q.2.2 * (smoothHalfScale q.1.1 q.1.2.1) ^ q.2.1
    (M : ℝ) ^ σ * T ^ (-2 * δ) ≤
      ‖detectingPolynomial M (normalizedSmoothPoweredCoefficient δ T (T ^ δ) (T ^ y)
        q.1.1 q.1.2.1 q.1.2.2 q.2.1) u‖
  have hWq_bd : ∀ q ∈ J, ((Wq q).card : ℝ) ≤
      (102 * 2 * Cscale ^ 2 * 4) * (Real.log T) * T ^ (4 * δ + δ + 3 * (1 - σ) / (2 - σ)) := by
    intro q hq
    obtain ⟨_, hlk, hMlo, hMhi, h2Nk⟩ := Finset.mem_filter.mp hq
    let M : ℕ := 2 ^ q.2.2 * (smoothHalfScale q.1.1 q.1.2.1) ^ q.2.1
    have hMpos : 0 < M := mul_pos (by positivity) (pow_pos (smoothHalfScale_pos _ _) _)
    have hM2 : (2 : ℝ) ≤ (M : ℝ) := by
      have h16 : (2 : ℝ) ≤ (16 : ℝ) ^ (2 / 3 : ℝ) := by
        have h := Real.rpow_le_rpow (by norm_num) (show (8 : ℝ) ≤ 16 by norm_num) (by norm_num : (0 : ℝ) ≤ 2 / 3)
        have h8 : (8 : ℝ) ^ (2 / 3 : ℝ) = 4 := by
          rw [show (8 : ℝ) = 2 ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
        linarith
      exact h16.trans (((Real.rpow_le_rpow_of_exponent_le (by norm_num) ha_lo.le).trans
        (Real.rpow_le_rpow (by norm_num) hT (by linarith))).trans hMlo)
    have hcoef : ∀ n ∈ sourceRatioIndices (M : ℝ),
        ‖normalizedSmoothPoweredCoefficient δ T (T ^ δ) (T ^ y) q.1.1 q.1.2.1 q.1.2.2 q.2.1 n‖ ≤ 1 := by
      intro n _
      have hqmem := Finset.mem_product.mp (Finset.mem_filter.mp hq).1
      have hk_le : q.2.1 ≤ Kmax := (Finset.mem_Icc.mp (Finset.mem_product.mp hqmem.2).1).2
      exact hnorm_c (T ^ δ) (T ^ y) q.1.1 q.1.2.1 q.1.2.2 q.2.1 hYpos hk_le h2Nk n
    have hmvt := separated_second_moment (N := (M : ℝ)) (T := T) (t₀ := T) hM2 hT0.le
      (normalizedSmoothPoweredCoefficient δ T (T ^ δ) (T ^ y) q.1.1 q.1.2.1 q.1.2.2 q.2.1)
      hcoef (Wq q)
      (fun u hu => by have := hW u (Finset.mem_filter.mp hu).1; exact ⟨this.1, by linarith [this.2]⟩)
      (fun u hu v hv huv => hsep u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1 huv)
    have hlow : ((Wq q).card : ℝ) * ((M : ℝ) ^ σ * T ^ (-2 * δ)) ^ 2 ≤
        ∑ u ∈ Wq q, ‖boundedPolynomial (M : ℝ)
          (normalizedSmoothPoweredCoefficient δ T (T ^ δ) (T ^ y) q.1.1 q.1.2.1 q.1.2.2 q.2.1) u‖ ^ 2 := by
      calc ((Wq q).card : ℝ) * ((M : ℝ) ^ σ * T ^ (-2 * δ)) ^ 2
          = ∑ _u ∈ Wq q, ((M : ℝ) ^ σ * T ^ (-2 * δ)) ^ 2 := by simp
        _ ≤ _ := Finset.sum_le_sum fun u hu => by
            rw [← norm_detectingPolynomial_eq_boundedPolynomial M]
            exact pow_le_pow_left₀ (by positivity) (Finset.mem_filter.mp hu).2 2
    have hcomb := hlow.trans hmvt
    have hlogM : Real.log (2 * (M : ℝ)) ≤ 4 * Real.log T := by
      have h2M : 2 * (M : ℝ) ≤ T ^ 4 := by
        calc 2 * (M : ℝ) ≤ (2 * Cscale) * T ^ (3 * a / 2 + δ / 2) := by nlinarith
          _ ≤ T ^ (δ / 2) * T ^ (3 * a / 2 + δ / 2) :=
              mul_le_mul_of_nonneg_right hTdCs (by positivity)
          _ = T ^ (3 * a / 2 + δ) := by rw [← Real.rpow_add hT0]; congr 1; ring
          _ ≤ T ^ (4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
          _ = T ^ 4 := by exact_mod_cast Real.rpow_natCast T 4
      have hl := Real.log_le_log (by positivity) h2M
      rw [Real.log_pow] at hl; push_cast at hl; exact hl
    have hVpos : 0 < ((M : ℝ) ^ σ * T ^ (-2 * δ)) ^ 2 := by positivity
    rw [← le_div_iff₀ hVpos] at hcomb
    refine hcomb.trans ?_
    have hMposR : (0 : ℝ) < (M : ℝ) := by positivity
    have hVeq : ((M : ℝ) ^ σ * T ^ (-2 * δ)) ^ 2 = (M : ℝ) ^ (2 * σ) * T ^ (-4 * δ) := by
      rw [mul_pow, ← Real.rpow_mul_natCast hMposR.le, ← Real.rpow_mul_natCast hT0.le]; push_cast; ring_nf
    rw [hVeq]
    have hdiv_eq : 102 * (M : ℝ) * (T + (M : ℝ) * Real.log (2 * (M : ℝ))) /
          ((M : ℝ) ^ (2 * σ) * T ^ (-4 * δ)) =
        102 * T ^ (4 * δ) * (T * (M : ℝ) ^ (1 - 2 * σ) + (M : ℝ) ^ (2 - 2 * σ) * Real.log (2 * (M : ℝ))) := by
      have h1 : (M : ℝ) / (M : ℝ) ^ (2 * σ) = (M : ℝ) ^ (1 - 2 * σ) := by
        calc (M : ℝ) / (M : ℝ) ^ (2 * σ) = (M : ℝ) ^ (1 : ℝ) / (M : ℝ) ^ (2 * σ) := by rw [Real.rpow_one]
          _ = (M : ℝ) ^ (1 - 2 * σ) := (Real.rpow_sub hMposR _ _).symm
      have h2 : (M : ℝ) * (M : ℝ) / (M : ℝ) ^ (2 * σ) = (M : ℝ) ^ (2 - 2 * σ) := by
        calc (M : ℝ) * (M : ℝ) / (M : ℝ) ^ (2 * σ) = (M : ℝ) ^ (2 : ℝ) / (M : ℝ) ^ (2 * σ) := by
              rw [Real.rpow_two]; ring
          _ = (M : ℝ) ^ (2 - 2 * σ) := (Real.rpow_sub hMposR _ _).symm
      have h3 : (T ^ (-4 * δ))⁻¹ = T ^ (4 * δ) := by
        rw [show -4 * δ = -(4 * δ) by ring, Real.rpow_neg hT0.le, inv_inv]
      rw [mul_add, div_mul_eq_div_div, div_eq_mul_inv _ (T ^ (-4 * δ)), h3]
      have hsplit : (102 * (M : ℝ) * T + 102 * (M : ℝ) * ((M : ℝ) * Real.log (2 * (M : ℝ)))) / (M : ℝ) ^ (2 * σ) =
          102 * (T * ((M : ℝ) / (M : ℝ) ^ (2 * σ)) +
            ((M : ℝ) * (M : ℝ) / (M : ℝ) ^ (2 * σ)) * Real.log (2 * (M : ℝ))) := by ring
      rw [hsplit, h1, h2]; ring
    rw [hdiv_eq]
    have hterm1 : T * (M : ℝ) ^ (1 - 2 * σ) ≤ T ^ (3 * (1 - σ) / (2 - σ)) := by
      have h1 : (M : ℝ) ^ (1 - 2 * σ) ≤ (T ^ a) ^ (1 - 2 * σ) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hMlo (by linarith)
      calc T * (M : ℝ) ^ (1 - 2 * σ)
          ≤ T * (T ^ a) ^ (1 - 2 * σ) := mul_le_mul_of_nonneg_left h1 hT0.le
        _ = T ^ (1 : ℝ) * T ^ (a * (1 - 2 * σ)) := by rw [Real.rpow_one, ← Real.rpow_mul hT0.le]
        _ = T ^ (1 + a * (1 - 2 * σ)) := (Real.rpow_add hT0 _ _).symm
        _ = T ^ (3 * (1 - σ) / (2 - σ)) := by
            congr 1; dsimp [a]; field_simp [show (2 - σ : ℝ) ≠ 0 by linarith]; ring
    have hterm2 : (M : ℝ) ^ (2 - 2 * σ) ≤ Cscale ^ 2 * T ^ (3 * (1 - σ) / (2 - σ) + δ) := by
      have h1 : (M : ℝ) ^ (2 - 2 * σ) ≤ (Cscale * T ^ (3 * a / 2 + δ / 2)) ^ (2 - 2 * σ) :=
        Real.rpow_le_rpow hMposR.le hMhi (by linarith)
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hT0.le] at h1
      have hCs2 : Cscale ^ (2 - 2 * σ) ≤ Cscale ^ 2 := by
        rw [← Real.rpow_two]; exact Real.rpow_le_rpow_of_exponent_le hCscale (by linarith)
      have hexp2 : (3 * a / 2 + δ / 2) * (2 - 2 * σ) ≤ 3 * (1 - σ) / (2 - σ) + δ := by
        have h3a : (3 * a / 2) * (2 - 2 * σ) = 3 * (1 - σ) / (2 - σ) := by dsimp [a]; ring
        nlinarith
      exact h1.trans (mul_le_mul hCs2 (Real.rpow_le_rpow_of_exponent_le hT1 hexp2) (by positivity) (by positivity))
    have hT1_le : T ^ (3 * (1 - σ) / (2 - σ)) ≤ T ^ (3 * (1 - σ) / (2 - σ) + δ) :=
      Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
    have hCs1 : (1 : ℝ) ≤ Cscale ^ 2 := by nlinarith
    have hbr : T * (M : ℝ) ^ (1 - 2 * σ) + (M : ℝ) ^ (2 - 2 * σ) * Real.log (2 * (M : ℝ)) ≤
        2 * Cscale ^ 2 * (4 * Real.log T) * T ^ (3 * (1 - σ) / (2 - σ) + δ) := by
      have hA : T * (M : ℝ) ^ (1 - 2 * σ) ≤
          Cscale ^ 2 * (4 * Real.log T) * T ^ (3 * (1 - σ) / (2 - σ) + δ) := by
        have : 1 ≤ Cscale ^ 2 * (4 * Real.log T) := by nlinarith
        calc T * (M : ℝ) ^ (1 - 2 * σ)
            ≤ 1 * T ^ (3 * (1 - σ) / (2 - σ) + δ) := by rw [one_mul]; exact hterm1.trans hT1_le
          _ ≤ (Cscale ^ 2 * (4 * Real.log T)) * T ^ (3 * (1 - σ) / (2 - σ) + δ) :=
              mul_le_mul_of_nonneg_right this (by positivity)
      have hB : (M : ℝ) ^ (2 - 2 * σ) * Real.log (2 * (M : ℝ)) ≤
          Cscale ^ 2 * (4 * Real.log T) * T ^ (3 * (1 - σ) / (2 - σ) + δ) := by
        have hnn : 0 ≤ Real.log (2 * (M : ℝ)) := Real.log_nonneg (by linarith)
        calc (M : ℝ) ^ (2 - 2 * σ) * Real.log (2 * (M : ℝ))
            ≤ (Cscale ^ 2 * T ^ (3 * (1 - σ) / (2 - σ) + δ)) * (4 * Real.log T) :=
              mul_le_mul hterm2 hlogM hnn (by positivity)
          _ = Cscale ^ 2 * (4 * Real.log T) * T ^ (3 * (1 - σ) / (2 - σ) + δ) := by ring
      linarith
    calc 102 * T ^ (4 * δ) * (T * (M : ℝ) ^ (1 - 2 * σ) + (M : ℝ) ^ (2 - 2 * σ) * Real.log (2 * (M : ℝ)))
        ≤ 102 * T ^ (4 * δ) * (2 * Cscale ^ 2 * (4 * Real.log T) * T ^ (3 * (1 - σ) / (2 - σ) + δ)) :=
          mul_le_mul_of_nonneg_left hbr (by positivity)
      _ = (102 * 2 * Cscale ^ 2 * 4) * Real.log T * (T ^ (4 * δ) * T ^ (3 * (1 - σ) / (2 - σ) + δ)) := by ring
      _ = (102 * 2 * Cscale ^ 2 * 4) * Real.log T * T ^ (4 * δ + δ + 3 * (1 - σ) / (2 - σ)) := by
          rw [← Real.rpow_add hT0]; congr 2; ring
  have hsub : W ⊆ J.biUnion Wq := by
    intro u hu
    obtain ⟨q, hq, hdet⟩ := hcover u hu
    exact Finset.mem_biUnion.mpr ⟨q, hq, Finset.mem_filter.mpr ⟨hu, hdet⟩⟩
  have hcardJ : (J.card : ℝ) ≤ 144 * (Real.log T) ^ 2 * (Kmax + 1 : ℝ) * (Kmax + 1 : ℝ) := by
    have h1 : J.card ≤ Jraw.card := Finset.card_le_card (Finset.filter_subset _ _)
    have h2 : (Jraw.card : ℝ) = ((smoothScaleIndices R).card : ℝ) * 2 * (detectorTaylorCutoff T + 1 : ℕ) *
        Kmax * Kmax := by
      dsimp [Jraw]; simp [Finset.card_product]; ring
    have hcardR := smoothScaleIndices_card_le_log hT1 (by linarith) hR1 hRT2
    have hcardT := detectorTaylorCutoff_le_log (by linarith : 1 ≤ Real.log T)
    have hK1 : (Kmax : ℝ) ≤ Kmax + 1 := by linarith
    calc (J.card : ℝ) ≤ (Jraw.card : ℝ) := by exact_mod_cast h1
      _ = ((smoothScaleIndices R).card : ℝ) * 2 * (detectorTaylorCutoff T + 1 : ℕ) * Kmax * Kmax := h2
      _ ≤ (6 * Real.log T) * 2 * (12 * Real.log T) * (Kmax + 1 : ℝ) * (Kmax + 1 : ℝ) := by push_cast; gcongr
      _ = 144 * (Real.log T) ^ 2 * (Kmax + 1 : ℝ) * (Kmax + 1 : ℝ) := by ring
  calc (W.card : ℝ) ≤ ∑ q ∈ J, ((Wq q).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ J, ((102 * 2 * Cscale ^ 2 * 4) * (Real.log T) * T ^ (4 * δ + δ + 3 * (1 - σ) / (2 - σ))) :=
        Finset.sum_le_sum hWq_bd
    _ = (J.card : ℝ) * ((102 * 2 * Cscale ^ 2 * 4) * (Real.log T) * T ^ (4 * δ + δ + 3 * (1 - σ) / (2 - σ))) := by simp
    _ ≤ (144 * (Real.log T) ^ 2 * (Kmax + 1 : ℝ) * (Kmax + 1 : ℝ)) *
          ((102 * 2 * Cscale ^ 2 * 4) * (Real.log T) * T ^ (4 * δ + δ + 3 * (1 - σ) / (2 - σ))) := by gcongr
    _ = (144 * (Kmax + 1 : ℝ) * (Kmax + 1 : ℝ) * (102 * 2 * Cscale ^ 2 * 4)) *
          ((Real.log T) ^ 3 * T ^ (4 * δ + δ + 3 * (1 - σ) / (2 - σ))) := by ring
    _ ≤ CI * (T ^ δ * T ^ (4 * δ + δ + 3 * (1 - σ) / (2 - σ))) := by
          refine mul_le_mul (by dsimp [CI]; linarith) (mul_le_mul_of_nonneg_right hlog3_le (by positivity))
            (by positivity) (by positivity)
    _ = CI * T ^ (6 * δ + 3 * (1 - σ) / (2 - σ)) := by rw [← Real.rpow_add hT0]; congr 2; ring
    _ ≤ CI * T ^ (3 * (1 - σ) / (2 - σ) + ε / 2) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)) (by positivity)

private lemma ingham_interior {σ ε : ℝ} (hσlo : 1 / 2 < σ) (hσhi : σ ≤ 9 / 13) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      (zetaDensityCount σ T : ℝ) ≤ C * T ^ (3 * (1 - σ) / (2 - σ) + ε) := by
  classical
  let y : ℝ := 1 / (2 - σ) / 2
  let δ : ℝ := min (ε / 100) (min ((σ - 1 / 2) / 10) (1 / 40))
  have hδ : 0 < δ := lt_min (by positivity) (lt_min (by linarith) (by norm_num))
  have hδε : δ ≤ ε / 100 := min_le_left _ _
  have hδc : δ ≤ 1 / 40 := (min_le_right _ _).trans (min_le_right _ _)
  have hy_pos : 0 < y := by exact div_pos (div_pos one_pos (by linarith)) (by norm_num)
  have hyd : y + δ ≤ 1 := by
    have : 1 / (2 - σ) ≤ 13 / 17 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    dsimp [y]; linarith
  have hdich := ingham_dichotomy hσlo hy_pos hδ hyd
  obtain ⟨CI, hCI, hI⟩ := ingham_typeI_count hσlo hσhi hε hδ hδε hδc
  obtain ⟨CII, hCII, hII⟩ := ingham_typeII_count hσlo hσhi hε hδ hδε hδc
  obtain ⟨Cb, hCb, hloc⟩ := half_zeta_local_multiplicity_bound
  have hlog_eps := (isLittleO_log_rpow_rpow_atTop (1 : ℝ) (by positivity : 0 < ε / 2)).tendsto_div_nhds_zero
  have hslab : ∀ᶠ T : ℝ in atTop,
      (zetaSlabCount σ T (2 * T) : ℝ) ≤ (4 * Cb * (CI + CII)) * T ^ (3 * (1 - σ) / (2 - σ) + ε) := by
    filter_upwards [eventually_ge_atTop (4 : ℝ), hdich, hI, hII,
      hlog_eps.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with T hT hd hIT hIIT hlg
    have hT0 : 0 < T := by linarith
    have hlog2 : Real.log (2 * T) ≤ 2 * T ^ (ε / 2) := by
      rw [Real.log_mul (by norm_num) hT0.ne']
      have h1 : Real.log T / T ^ (ε / 2) < 1 / 2 := by simpa [Real.rpow_one] using hlg
      have h2 : Real.log T ≤ (1 / 2) * T ^ (ε / 2) := by
        have := (div_lt_iff₀ (Real.rpow_pos_of_pos hT0 (ε / 2))).mp h1; linarith
      have h3 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      have h4 : 1 ≤ T ^ (ε / 2) := Real.one_le_rpow (by linarith) (by positivity)
      linarith
    have hB_nn : 0 ≤ Cb * Real.log (2 * T) := mul_nonneg hCb.le (Real.log_nonneg (by linarith))
    obtain ⟨R, hRsub, hRcard, hRsep, hRmult⟩ := weighted_separated_extraction
      (zetaZeroFinset σ T (2 * T)) (fun ρ => (zetaMultiplicity ρ : ℝ)) hB_nn
      (fun k => hloc σ T (by linarith) (by linarith) k)
    let W := R.image Complex.im
    have hex : ∀ u : ℝ, ∃ ρ₀ : ℂ, u ∈ W → ρ₀ ∈ R ∧ ρ₀.im = u := fun u => by
      by_cases hu : u ∈ W
      · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hu; exact ⟨z, fun _ => ⟨hz, rfl⟩⟩
      · exact ⟨0, fun h => (hu h).elim⟩
    choose ρfn hρfn using hex
    let W1 := W.filter fun u => (1 / 2 : ℝ) ≤ ‖detectorTail (ρfn u) (T ^ δ) (T ^ y)‖
    let W2 := W.filter fun u => (1 / 4 : ℝ) ≤ ‖detectorIntegral (ρfn u) (T ^ δ) (T ^ y)‖
    have hWcov : W ⊆ W1 ∪ W2 := by
      intro u hu
      obtain ⟨hzR, him⟩ := hρfn u hu
      obtain ⟨hz, hβ, hlo, hhi⟩ := mem_zetaZeroFinset.mp (hRsub hzR)
      have habs : T ≤ |(ρfn u).im| ∧ |(ρfn u).im| ≤ 2 * T := by
        rw [abs_of_nonneg (by linarith)]; exact ⟨hlo, hhi⟩
      rcases hd (ρfn u) hβ hz.2.2 habs.1 habs.2 hz.1 with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu, h2⟩)
    have hW1_bd := hIT W1 ρfn
      (fun u hu v hv huv => hRsep u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1 huv)
      (fun u hu => by
        obtain ⟨hzR, him⟩ := hρfn u (Finset.mem_filter.mp hu).1
        obtain ⟨_, _, hlo, hhi⟩ := mem_zetaZeroFinset.mp (hRsub hzR)
        rw [← him]; exact ⟨hlo, hhi⟩)
      (fun u hu => by
        obtain ⟨hzR, him⟩ := hρfn u (Finset.mem_filter.mp hu).1
        obtain ⟨hz, hβ, _, _⟩ := mem_zetaZeroFinset.mp (hRsub hzR)
        exact ⟨him, hβ, hz.2.2⟩)
      (fun u hu => (Finset.mem_filter.mp hu).2)
    have hW2_bd := hIIT W2 ρfn
      (fun u hu v hv huv => hRsep u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1 huv)
      (fun u hu => by
        obtain ⟨hzR, him⟩ := hρfn u (Finset.mem_filter.mp hu).1
        obtain ⟨_, _, hlo, hhi⟩ := mem_zetaZeroFinset.mp (hRsub hzR)
        rw [← him]; exact ⟨hlo, hhi⟩)
      (fun u hu => by
        obtain ⟨hzR, him⟩ := hρfn u (Finset.mem_filter.mp hu).1
        obtain ⟨hz, hβ, _, _⟩ := mem_zetaZeroFinset.mp (hRsub hzR)
        exact ⟨him, hβ, hz.2.2⟩)
      (fun u hu => (Finset.mem_filter.mp hu).2)
    have hWcard : (W.card : ℝ) ≤ (CI + CII) * T ^ (3 * (1 - σ) / (2 - σ) + ε / 2) := by
      have h1 : (W.card : ℝ) ≤ (W1.card : ℝ) + (W2.card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hWcov).trans (Finset.card_union_le W1 W2)
      linarith
    have hslab_eq : (zetaSlabCount σ T (2 * T) : ℝ) =
        ∑ z ∈ zetaZeroFinset σ T (2 * T), (zetaMultiplicity z : ℝ) := by
      unfold zetaSlabCount; rw [Nat.cast_sum]
    rw [hslab_eq]
    calc (∑ z ∈ zetaZeroFinset σ T (2 * T), (zetaMultiplicity z : ℝ))
        ≤ 2 * (Cb * Real.log (2 * T)) * (R.card : ℝ) := hRmult
      _ = 2 * (Cb * Real.log (2 * T)) * (W.card : ℝ) := by rw [hRcard]
      _ ≤ 2 * (Cb * (2 * T ^ (ε / 2))) * ((CI + CII) * T ^ (3 * (1 - σ) / (2 - σ) + ε / 2)) := by gcongr
      _ = (4 * Cb * (CI + CII)) * (T ^ (3 * (1 - σ) / (2 - σ) + ε / 2) * T ^ (ε / 2)) := by ring
      _ = (4 * Cb * (CI + CII)) * T ^ (3 * (1 - σ) / (2 - σ) + ε) := by
          rw [← Real.rpow_add hT0]; congr 2; ring
  have hp : 0 < 3 * (1 - σ) / (2 - σ) + ε := by
    have : 0 < 3 * (1 - σ) / (2 - σ) := div_pos (by linarith) (by linarith); linarith
  exact zetaDensity_bound_of_eventual_slabs hp (by positivity) hslab

/-- Direct self-contained Ingham density estimate on `[1/2, 9/13]`. -/
theorem ingham_lower_density (σ : ℝ) (hσLower : 1 / 2 ≤ σ) (hσUpper : σ ≤ 9 / 13)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      (zetaDensityCount σ T : ℝ) ≤ C * T ^ (3 * (1 - σ) / (2 - σ) + ε) := by
  rcases hσLower.eq_or_lt with rfl | hgt
  · exact ingham_half hε
  · exact ingham_interior hgt hσUpper hε

end GuthMaynard.Improvement
