module
public import Mathlib.MeasureTheory.Function.Floor

public import DOZZ.GFFStructure.CircleCovariance
public import Mathlib.Probability.Process.Kolmogorov
public import DOZZ.GFFStructure.HolderVersions
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import DOZZ.GFFStructure.AnnularCircleEnergy
public import DOZZ.GFFStructure.CirclePotential
public import DOZZ.GFFStructure.GaussianClosure
public import DOZZ.Statements.Complex.ComplexPolydisc

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Metric
open scoped Topology ENNReal NNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} (r : ℝ)
  {Xc Y : Ω → ℂ → ℝ → ℝ} (m : ℕ) (s : ℝ) (p : ℂ × ℝ)

/-- The radius-truncated logarithmic potential has an explicit transport error bound. -/
theorem integral_circle_logmax_sub_le (x y : ℂ) :
     ∫ z, Real.log (max (Real.exp (-s)) ‖y - z‖) ∂circleMeasure x r  -
      Real.log (Real.exp (-s)) ≤
        (‖x - y‖ + |Real.exp (-r) - Real.exp (-s)|) / Real.exp (-s) := by
  let _ := circleMeasure_isProbability x r
  let a := Real.exp (-r)
  let b := Real.exp (-s)
  let D := ‖x - y‖ + |a - b|
  have hb : 0 < b := Real.exp_pos _
  have hD : 0 ≤ D := add_nonneg (norm_nonneg _) (abs_nonneg _)
  have hlog : Continuous  fun z : ℂ => Real.log (max b ‖y - z‖)  :=
    (continuous_const.max (by fun_prop)).log
      fun _ => ne_of_gt (by positivity)
  have hmean := integral_mono_ae (integrable_circleMeasure_of_circleIntegrable x r hlog.measurable hlog.continuousOn.circleIntegrable') (integrable_const (Real.log (b + D))) (by
      filter_upwards [ae_norm_sub_center_circleMeasure ..] with z hz
      apply Real.log_le_log (by positivity)
      apply max_le (le_add_of_nonneg_right hD)
      have hdist : ‖y - z‖ ≤ ‖x - y‖ + a := by
        calc
          _ ≤ ‖y - x‖ + ‖x - z‖ := Eq.trans_le (by simp) (norm_add_le _ _)
          _ = ‖x - y‖ + a := by grind [norm_sub_rev]
      grind)
  rw [integral_const, probReal_univ, one_smul] at hmean
  have hratio : Real.log (b + D) - Real.log b ≤ D / b := by
    have h := Real.log_le_sub_one_of_pos (div_pos (add_pos_of_pos_of_nonneg hb hD) hb)
    grind [Real.log_div]
  linarith

/-- Quantitative second moment bound for moving both the center and logarithmic radius. -/
theorem circleAverage_increment_variance_le (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc) (x y : ℂ) :
    variance (fun ω => Xc ω x r - Xc ω y s) P ≤ |r - s| +
      2 * (‖x - y‖ + |Real.exp (-r) - Real.exp (-s)|) / Real.exp (-s) := by
  rw [show ∀ (x y : ℂ) (r s : ℝ), variance (fun ω => Xc ω x r - Xc ω y s) P = r + s + 2 * (∫ z, Real.log (max (Real.exp (-s)) ‖y - z‖) ∂circleMeasure x r) by
      intro x y r s
      let _ := hX.1
      have hm : AEMeasurable (fun ω => _ - Xc ..) P :=
        ((hc.2.1 x r).sub (hc.2.1 y s)).aemeasurable
      rw [← covariance_self hm,
        covariance_fun_sub_fun_sub (hc.2.1 x r) (hc.2.1 y s) (hc.2.1 x r) (hc.2.1 y s),
        circleAverage_covariance_self X Xc hX hc,
        circleAverage_covariance_self X Xc hX hc, covariance_comm fun ω => Xc ω y s,
        (fun x y r => circleAverage_covariance_integral x y hX r hc),
        integral_integral_gffKernel_eq_logmax, circleSelfEnergy_eq, circleSelfEnergy_eq]
      ring]
  have h := integral_circle_logmax_sub_le r s x y
  grind [Real.log_exp]

/-- The original circle witness as an element of the given probability space's L². -/
def circleAverageL2 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → Distr} {Xc : Ω → ℂ → ℝ → ℝ}
    (hc : IsCircleAverage P X Xc) (p : ℂ × ℝ) : Lp ℝ 2 P :=
  (hc.2.1 p.1 p.2).toLp (fun ω => Xc ω p.1 p.2)

/-- The chosen L² representative agrees with the original coordinate almost surely. -/
theorem circleAverageL2_ae_eq (hc : IsCircleAverage P X Xc) :
    circleAverageL2 hc p =ᵐ[P] fun ω => Xc ω p.1 p.2 :=
  MemLp.coeFn_toLp _

/-- Circle averages depend continuously on center and radius in L², before construction of
an almost surely continuous sample version. -/
theorem continuous_circleAverageL2 (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc) :
    Continuous (circleAverageL2 hc) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  have hbound q : ‖circleAverageL2 hc q - circleAverageL2 hc p‖ ^ 2 ≤
      |q.2 - p.2| + 2 * (‖q.1 - p.1‖ + |Real.exp (-q.2) - Real.exp (-p.2)|) /
        Real.exp (-p.2) := by
    rw [show ∀ (p q : ℂ × ℝ), ‖circleAverageL2 hc p - circleAverageL2 hc q‖ ^ 2 = variance _ P by
        intro p q
        let _ := hX.1
        let D := circleAverageL2 hc p - circleAverageL2 hc q
        have hae : D =ᵐ[P] fun ω => Xc ω p.1 p.2 - Xc ω q.1 q.2 := by
          filter_upwards [Lp.coeFn_sub (circleAverageL2 hc p) (circleAverageL2 hc q),
            circleAverageL2_ae_eq p hc, circleAverageL2_ae_eq q hc] with ω hD hp hq
          grind [Pi.sub_apply]
        have hm : AEMeasurable (fun ω => Xc ω p.1 p.2 - Xc ω q.1 q.2) P :=
          ((hc.2.1 p.1 p.2).sub (hc.2.1 q.1 q.2)).aemeasurable
        have hcov := covariance_L2_eq D D
        rw [show (∫ ω, D ω ∂P) = 0 by
            rw [integral_congr_ae hae, integral_sub ((hc.2.1 p.1 p.2).integrable (by norm_num))
        ((hc.2.1 q.1 q.2).integrable (by norm_num)), (circleAverage_isGaussianProcess P X Xc hX hc).2,
              (circleAverage_isGaussianProcess P X Xc hX hc).2, sub_self], zero_mul, sub_zero, real_inner_self_eq_norm_sq] at hcov
        rw [← covariance_self hm, ← covariance_congr_ae hae hae, hcov]]
    apply circleAverage_increment_variance_le <;> assumption
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using (Real.continuous_sqrt.continuousAt.tendsto.comp (squeeze_zero (fun q : ℂ × ℝ => sq_nonneg _)
                                                                                                                              hbound (by
                                                                                                                                simpa using (show Continuous (fun q : ℂ × ℝ =>
                                                                                                                                      |q.2 - p.2| + 2 * (‖q.1 - p.1‖ + |Real.exp (-q.2) - Real.exp (-p.2)|) /
                                                                                                                                        Real.exp (-p.2)) by fun_prop).continuousAt.tendsto (x := p))))

/-- Coordinatewise modifications preserve the energy-limit clause of `DOZZ.IsCircleAverage` and L²
membership; the only separate requirement is its literal measurability clause. -/
theorem isCircleAverage_of_ae_eq (hc : IsCircleAverage P X Xc) (hmeas : ∀ r, Measurable  fun p : Ω × ℂ => Y p.1 p.2 r ) (heq : ∀ x r, (fun ω => Y ω x r) =ᵐ[P]  fun ω => Xc ω x r ) :
    IsCircleAverage P X Y := by
  refine ⟨hmeas, (fun x r => MemLp.ae_eq (heq ..).symm (hc.2.1 x r)), ?_⟩
  intro x r f hf
  have hn n : eLpNorm (fun ω => X ω (f n) - Y ω x r) 2 P =
      eLpNorm (fun ω => X ω (f n) - Xc ω x r) 2 P := by
    apply eLpNorm_congr_ae
    filter_upwards [heq x r] with ω hω
    grind
  simpa only [hn] using hc.2.2 x r f hf

/-- Relative radius error is controlled locally by logarithmic radius error. -/
theorem exp_neg_relative_error_le (hrs : |r - s| ≤ 1) :
    |Real.exp (-r) - Real.exp (-s)| / Real.exp (-s) ≤ 2 * |r - s| := by
  have h := Real.abs_exp_sub_one_le (x := s - r) (by grind)
  rw [← show (Real.exp (-r) - Real.exp _) / Real.exp (-s) = Real.exp _ - 1 by
      rw [sub_div, div_self (Real.exp_ne_zero _), ← Real.exp_sub]
      ring_nf, abs_div, abs_of_pos (Real.exp_pos _)] at h
  grind

/-- Even moments of a centered real Gaussian scale as the corresponding variance power,
including the zero-variance law. -/
theorem integral_abs_pow_gaussianReal (v : ℝ≥0) :
     ∫ x , |x| ^ (2 * m) ∂gaussianReal 0 v  =
      v ^ m *  ∫ x , |x| ^ (2 * m) ∂gaussianReal 0 1  := by
  let a := Real.sqrt v
  have ha2  := Real.sq_sqrt v.coe_nonneg
  rw [← show (gaussianReal 0 1).map (fun x  => a * x) = gaussianReal .. by
      rw [gaussianReal_map_const_mul, mul_zero, mul_one]
      congr 1
      exact NNReal.eq ha2, integral_map (by fun_prop) (by fun_prop)]
  have hp x : |a * x| ^ (2 * m) = v ^ m * |x| ^ (2 * m) := by
    grind [mul_pow, Real.sqrt_nonneg, pow_mul]
  grind [integral_const_mul]

/-- Gaussian even moments are controlled by any nonnegative variance bound. -/
theorem hasGaussianLaw_integral_abs_pow_le {U : Ω → ℝ} (hG : HasGaussianLaw U P) (hmean :  ∫ ω, U ω ∂P  = 0) {B : ℝ} (hB : variance U P ≤ B) :
     ∫ ω, |U ω| ^ (2 * m) ∂P  ≤
      B ^ m *  ∫ x , |x| ^ (2 * m) ∂gaussianReal 0 1  := by
  rw [show  ∫ ω, |U ω| ^ (2 * m) ∂P  =
       variance U P  ^ m *  ∫ x , |x| ^ (2 * m) ∂gaussianReal 0 1  by
      have hi := integral_map hG.aemeasurable
        (show AEStronglyMeasurable (fun x  => |x| ^ (2 * m)) _ by fun_prop)
      grind [hG.map_eq_gaussianReal, integral_abs_pow_gaussianReal, Real.coe_toNNReal, variance_nonneg]]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by simp) hB _)
    (by positivity)

/-- The point of `ℂ × ℝ` with dyadic coordinates `k / 2ⁿ`. -/
def dyadicPoint (n : ℕ) (k : ℤ × ℤ × ℤ) : ℂ × ℝ := (⟨k.1 / 2 ^ n, k.2.1 / 2 ^ n⟩, k.2.2 / 2 ^ n)

/-- The index of the dyadic cell of mesh `2⁻ⁿ` containing a point. -/
def dyadicIndex (n : ℕ) (t : ℂ × ℝ) : ℤ × ℤ × ℤ := (⌊t.1.re * 2 ^ n⌋, ⌊t.1.im * 2 ^ n⌋, ⌊t.2 * 2 ^ n⌋)

theorem dyadicIndex_dyadicPoint (n : ℕ) (k : ℤ × ℤ × ℤ) : dyadicIndex n (dyadicPoint n k) = k := by
  simp [dyadicIndex, dyadicPoint]

theorem dist_dyadicPoint_le (n : ℕ) (t : ℂ × ℝ) {e : ℤ × ℤ × ℤ} (he : e ∈ Finset.Icc (-1) 1) :
    dist (dyadicPoint n (dyadicIndex n t + e)) t ≤ 4 / 2 ^ n := by
  have h (a : ℝ) {i : ℤ} (h0 : -1 ≤ i) (h1 : i ≤ 1) : |((⌊a * 2 ^ n⌋ + i : ℤ) : ℝ) / 2 ^ n - a| ≤ 2 / 2 ^ n := by
    have := Int.floor_le (a * 2 ^ n)
    have := Int.lt_floor_add_one (a * 2 ^ n)
    have h0 : (-1 : ℝ) ≤ i := mod_cast h0
    have h1 : (i : ℝ) ≤ 1 := mod_cast h1
    rw [div_sub' (by positivity), abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ n)]
    gcongr
    rw [abs_le]
    push_cast
    constructor <;> linarith
  obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ := Finset.mem_Icc.1 he
  refine max_le ?_ ((h t.2 h3 h6).trans (by gcongr; norm_num))
  rw [Complex.dist_eq]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ((add_le_add (h t.1.re h1 h4) (h t.1.im h2 h5)).trans_eq (by ring))

/-- A Gaussian field on an open set of `ℂ × ℝ` whose increments have locally Lipschitz variance has a
jointly measurable modification with continuous paths. -/
theorem exists_continuous_gaussian_modification [IsProbabilityMeasure P] {X : ℂ × ℝ → Ω → ℝ} (hm : ∀ t, Measurable (X t)) {D : Set (ℂ × ℝ)} (hD : IsOpen D)
    (hloc : ∀ t ∈ D, ∃ U ∈ 𝓝 t, ∃ C : ℝ, ∀ s ∈ U, ∀ s' ∈ U, HasGaussianLaw (fun ω => X s ω - X s' ω) P ∧
      ∫ ω, (X s ω - X s' ω) ∂P = 0 ∧ variance (fun ω => X s ω - X s' ω) P ≤ C * dist s s') :
    ∃ Y : ℂ × ℝ → Ω → ℝ, Measurable (fun p : Ω × (ℂ × ℝ) => Y p.2 p.1) ∧
      (∀ ω, ContinuousOn (fun t => Y t ω) D) ∧ ∀ t ∈ D, Y t =ᵐ[P] X t := by
  classical
  choose! U hU C hC using hloc
  obtain ⟨S, hSD, hSc, hS⟩ := TopologicalSpace.countable_cover_nhdsWithin (f := fun t => interior (U t)) fun t ht => mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.2 (hU t ht))
  let A₈ := ∫ x, |x| ^ 8 ∂gaussianReal 0 1
  have hA₈ : 0 ≤ A₈ := integral_nonneg fun x => by positivity
  have hmom {x} (hx : x ∈ D) {s s'} (hs : s ∈ U x) (hs' : s' ∈ U x) {b : ℝ} (hb : dist s s' ≤ b) :
      ∫⁻ ω, ENNReal.ofReal (|X s ω - X s' ω| ^ 8) ∂P ≤ ENNReal.ofReal ((|C x| * b) ^ 4 * A₈) := by
    obtain ⟨hG, h0, hv⟩ := hC x hx s hs s' hs'
    have hi : Integrable (fun ω => |X s ω - X s' ω| ^ 8) P := (hG.memLp (by norm_num)).integrable_norm_pow'
    rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun ω => by positivity)]
    exact ENNReal.ofReal_le_ofReal (hasGaussianLaw_integral_abs_pow_le 4 hG h0 (hv.trans (mul_le_mul (le_abs_self _) hb dist_nonneg (abs_nonneg _))))
  have hsum {f : ℕ → Ω → ℝ≥0∞} (hf : ∀ n, Measurable (f n)) {K : ℝ} (hK : ∀ n, ∫⁻ ω, f n ω ∂P ≤ ENNReal.ofReal (K * (3 / 4) ^ n)) :
      ∀ᵐ ω ∂P, ∑' n, f n ω < ∞ := by
    refine ae_lt_top (.tsum hf) ?_
    rw [lintegral_tsum fun n => (hf n).aemeasurable]
    exact ne_top_of_le_ne_top ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left K).tsum_ofReal_ne_top (ENNReal.tsum_le_tsum hK)
  let θ : ℝ := 24 / 25
  let J (N n : ℕ) : Finset ((ℤ × ℤ × ℤ) × ℤ × ℤ × ℤ) := Finset.Icc (-(N * 2 ^ n : ℤ), -(N * 2 ^ n : ℤ), -(N * 2 ^ n : ℤ)) (N * 2 ^ n, N * 2 ^ n, N * 2 ^ n) ×ˢ Finset.Icc (-1) 1
  let f (x : ℂ × ℝ) (N n : ℕ) (ω : Ω) : ℝ≥0∞ := ∑ j ∈ J N n, if dyadicPoint n j.1 ∈ U x ∧ dyadicPoint n (j.1 + j.2) ∈ U x then
    ENNReal.ofReal (|X (dyadicPoint n j.1) ω - X (dyadicPoint n (j.1 + j.2)) ω| ^ 8 * (25 / 24) ^ (8 * n)) else 0
  have hf x N n : Measurable (f x N n) := by
    refine Finset.measurable_fun_sum _ fun j _ => ?_
    split_ifs <;> fun_prop
  let A : Set Ω := {ω | ∀ x ∈ S, ∀ N, ∑' n, f x N n ω < ∞}
  have hA : MeasurableSet A := by
    simp only [A, ofPred_forall]
    exact .biInter hSc fun x _ => .iInter fun N => measurableSet_lt (.tsum (hf x N)) measurable_const
  have hAe : ∀ᵐ ω ∂P, ω ∈ A := by
    refine (ae_ball_iff hSc).2 fun x hx => ae_all_iff.2 fun N => hsum (hf x N) (K := (3 * (N + 1)) ^ 3 * 27 * ((|C x| * 4) ^ 4 * A₈)) fun n => ?_
    have h1 : ∀ j ∈ J N n, ∫⁻ ω, (if dyadicPoint n j.1 ∈ U x ∧ dyadicPoint n (j.1 + j.2) ∈ U x then
        ENNReal.ofReal (|X (dyadicPoint n j.1) ω - X (dyadicPoint n (j.1 + j.2)) ω| ^ 8 * (25 / 24) ^ (8 * n)) else 0) ∂P ≤
          ENNReal.ofReal ((|C x| * (4 / 2 ^ n)) ^ 4 * A₈ * (25 / 24) ^ (8 * n)) := by
      intro j hj
      split_ifs with h
      · simp only [ENNReal.ofReal_mul (pow_nonneg (abs_nonneg _) 8)]
        rw [lintegral_mul_const _ (by fun_prop), ENNReal.ofReal_mul (by positivity)]
        gcongr
        refine hmom (hSD hx) h.1 h.2 ?_
        have := dist_dyadicPoint_le n (dyadicPoint n j.1) (Finset.mem_product.1 hj).2
        rwa [dyadicIndex_dyadicPoint, dist_comm] at this
      · simp
    have hc : (J N n).card = (2 * N * 2 ^ n + 1) ^ 3 * 27 := by
      have : ((N * 2 ^ n : ℤ) + 1 - -(N * 2 ^ n)).toNat = 2 * N * 2 ^ n + 1 := by
        rw [show (N * 2 ^ n : ℤ) + 1 - -(N * 2 ^ n) = (2 * N * 2 ^ n + 1 : ℕ) by push_cast; ring, Int.toNat_natCast]
      rw [Finset.card_product, Finset.card_Icc_prod, Finset.card_Icc_prod, Int.card_Icc, this,
        show (Finset.Icc (-1 : ℤ × ℤ × ℤ) 1).card = 27 from rfl]
      ring
    have hN : (2 * N * 2 ^ n + 1 : ℝ) ≤ 3 * (N + 1) * 2 ^ n := by
      nlinarith [one_le_pow₀ (one_le_two : (1 : ℝ) ≤ 2) (n := n), (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    rw [lintegral_finsetSum _ fun j _ => by split_ifs <;> fun_prop]
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_const, hc, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    push_cast
    calc
      _ ≤ (3 * (N + 1) * 2 ^ n : ℝ) ^ 3 * 27 * ((|C x| * (4 / 2 ^ n)) ^ 4 * A₈ * (25 / 24) ^ (8 * n)) := by gcongr
      _ = (3 * (N + 1)) ^ 3 * 27 * ((|C x| * 4) ^ 4 * A₈) * ((25 / 24) ^ 8 / 2) ^ n := by
        rw [pow_mul, div_pow ((25 / 24 : ℝ) ^ 8)]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) n) (by positivity)
  let Z (n : ℕ) (t : ℂ × ℝ) (ω : Ω) : ℝ := X (dyadicPoint n (dyadicIndex n t)) ω
  have hZ {ω} (hω : ω ∈ A) {t₀} (ht₀ : t₀ ∈ D) : ∃ r > 0, ∃ n₀ : ℕ, ∃ B : ℝ, ∀ n ≥ n₀, ∀ t ∈ ball t₀ r, |Z n t ω - Z (n + 1) t ω| ≤ B * θ ^ n ∧
      ∀ s ∈ ball t₀ r, dist s t ≤ 1 / 2 ^ n → |Z n s ω - Z n t ω| ≤ B * θ ^ n := by
    obtain ⟨x, hx, hxt⟩ := mem_iUnion₂.1 (hS ht₀)
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior t₀ hxt
    obtain ⟨N, hN⟩ := exists_nat_gt (‖t₀‖ + r)
    obtain ⟨n₀, hn₀⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < r / 8) (by norm_num : (1 / 2 : ℝ) < 1)
    let T := (∑' n, f x N n ω).toReal
    have hT : 0 ≤ T := ENNReal.toReal_nonneg
    have key {n} {k e : ℤ × ℤ × ℤ} (hk : k ∈ Finset.Icc (-(N * 2 ^ n : ℤ), -(N * 2 ^ n : ℤ), -(N * 2 ^ n : ℤ)) (N * 2 ^ n, N * 2 ^ n, N * 2 ^ n)) (he : e ∈ Finset.Icc (-1) 1)
        (h1 : dyadicPoint n k ∈ U x) (h2 : dyadicPoint n (k + e) ∈ U x) : |X (dyadicPoint n k) ω - X (dyadicPoint n (k + e)) ω| ≤ (T + 1) * θ ^ n := by
      have h := hω x hx N
      have h3 := (Finset.single_le_sum (f := fun j : (ℤ × ℤ × ℤ) × ℤ × ℤ × ℤ => if dyadicPoint n j.1 ∈ U x ∧ dyadicPoint n (j.1 + j.2) ∈ U x then
        ENNReal.ofReal (|X (dyadicPoint n j.1) ω - X (dyadicPoint n (j.1 + j.2)) ω| ^ 8 * (25 / 24) ^ (8 * n)) else 0) (fun _ _ => zero_le) (Finset.mk_mem_product hk he)).trans (ENNReal.le_tsum (f := fun n => f x N n ω) n)
      simp only [h1, h2, and_self, ite_true] at h3
      have h4 := (ENNReal.ofReal_le_iff_le_toReal h.ne).1 h3
      have h5 : |X (dyadicPoint n k) ω - X (dyadicPoint n (k + e)) ω| * (25 / 24) ^ n ≤ T + 1 := by
        refine le_of_pow_le_pow_left₀ (n := 8) (by norm_num) (by positivity) ?_
        rw [mul_pow, ← pow_mul, mul_comm n]
        exact h4.trans ((le_add_of_nonneg_right zero_le_one).trans (le_self_pow₀ (by linarith) (by norm_num)))
      calc
        _ = |X (dyadicPoint n k) ω - X (dyadicPoint n (k + e)) ω| * (25 / 24) ^ n * θ ^ n := by
          rw [mul_assoc, ← mul_pow]
          norm_num [θ]
        _ ≤ _ := by gcongr
    have hpt {n} (hn : n₀ ≤ n) {t} (ht : t ∈ ball t₀ (r / 2)) {e : ℤ × ℤ × ℤ} (he : e ∈ Finset.Icc (-1) 1) : dyadicPoint n (dyadicIndex n t + e) ∈ U x := by
      refine interior_subset (hball ((dist_triangle _ t _).trans_lt ?_))
      have h1 := dist_dyadicPoint_le n t he
      have h2 := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hn
      rw [div_pow, one_pow] at h2
      rw [mem_ball] at ht
      rw [div_eq_mul_one_div] at h1
      linarith
    have hbox {n t} (ht : t ∈ ball t₀ (r / 2)) : dyadicIndex n t ∈ Finset.Icc (-(N * 2 ^ n : ℤ), -(N * 2 ^ n : ℤ), -(N * 2 ^ n : ℤ)) (N * 2 ^ n, N * 2 ^ n, N * 2 ^ n) := by
      have h (a : ℝ) (ha : |a| ≤ ‖t‖) : -(N * 2 ^ n : ℤ) ≤ ⌊a * 2 ^ n⌋ ∧ ⌊a * 2 ^ n⌋ ≤ (N * 2 ^ n : ℤ) := by
        have h1 := norm_le_norm_add_norm_sub' t t₀
        rw [mem_ball, dist_eq_norm] at ht
        have h2 := abs_le.1 (ha.trans (by linarith : ‖t‖ ≤ N))
        have h3 : (0 : ℝ) < 2 ^ n := by positivity
        refine ⟨Int.le_floor.2 ?_, Int.cast_le.1 ((Int.floor_le (a * 2 ^ n)).trans ?_)⟩ <;> push_cast <;> nlinarith
      have h1 := h _ ((Complex.abs_re_le_norm t.1).trans (norm_fst_le t))
      have h2 := h _ ((Complex.abs_im_le_norm t.1).trans (norm_fst_le t))
      have h3 := h _ (norm_snd_le t)
      exact Finset.mem_Icc.2 ⟨⟨h1.1, h2.1, h3.1⟩, h1.2, h2.2, h3.2⟩
    have h0 : (0 : ℤ × ℤ × ℤ) ∈ Finset.Icc (-1) 1 := by decide
    refine ⟨r / 2, by positivity, n₀, T + 1, fun n hn t ht => ⟨?_, fun s hs hst => ?_⟩⟩
    · have hfl (a : ℝ) : -1 ≤ 2 * ⌊a * 2 ^ n⌋ - ⌊a * 2 ^ (n + 1)⌋ ∧ 2 * ⌊a * 2 ^ n⌋ - ⌊a * 2 ^ (n + 1)⌋ ≤ 1 := by
        have h1 := Int.floor_le (a * 2 ^ n)
        have h2 := Int.lt_floor_add_one (a * 2 ^ n)
        have h3 := Int.floor_le (a * 2 ^ (n + 1))
        have h4 := Int.lt_floor_add_one (a * 2 ^ (n + 1))
        have h5 : (⌊a * 2 ^ (n + 1)⌋ : ℝ) < 2 * ⌊a * 2 ^ n⌋ + 2 := by
          rw [pow_succ] at *
          linarith
        have h6 : (2 * ⌊a * 2 ^ n⌋ : ℝ) < ⌊a * 2 ^ (n + 1)⌋ + 1 := by
          rw [pow_succ] at *
          linarith
        generalize ⌊a * 2 ^ n⌋ = i at *
        generalize ⌊a * 2 ^ (n + 1)⌋ = j at *
        norm_cast at h5 h6
        omega
      have he : dyadicPoint (n + 1) (dyadicIndex (n + 1) t + (2 * dyadicIndex n t - dyadicIndex (n + 1) t)) = dyadicPoint n (dyadicIndex n t) := by
        rw [add_sub_cancel]
        simp only [dyadicPoint, Prod.fst_mul, Prod.snd_mul, Prod.fst_ofNat, Prod.snd_ofNat, Int.cast_mul, Int.cast_ofNat, pow_succ']
        simp only [mul_div_mul_left _ _ (two_ne_zero : (2 : ℝ) ≠ 0)]
      have h := key (n := n + 1) (hbox ht) (e := 2 * dyadicIndex n t - dyadicIndex (n + 1) t) (Finset.mem_Icc.2 ⟨⟨(hfl _).1, (hfl _).1, (hfl _).1⟩, (hfl _).2, (hfl _).2, (hfl _).2⟩) (by simpa using hpt (by omega) ht h0) (by rw [he]; simpa using hpt hn ht h0)
      rw [he, abs_sub_comm] at h
      exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num [θ]) (by norm_num [θ]) n.le_succ) (by positivity))
    · have hfl (a b : ℝ) (h : |a - b| ≤ dist s t) : -1 ≤ ⌊b * 2 ^ n⌋ - ⌊a * 2 ^ n⌋ ∧ ⌊b * 2 ^ n⌋ - ⌊a * 2 ^ n⌋ ≤ 1 := by
        have h := (le_div_iff₀ (by positivity)).1 (h.trans hst)
        have h := abs_le.1 (by rwa [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ n)] : |(a - b) * 2 ^ n| ≤ 1)
        rw [sub_mul] at h
        have h1 := Int.floor_le_floor (by linarith : b * 2 ^ n ≤ a * 2 ^ n + 1)
        have h2 := Int.floor_le_floor (by linarith : a * 2 ^ n ≤ b * 2 ^ n + 1)
        rw [Int.floor_add_one] at h1 h2
        omega
      have h1 : ‖s.1 - t.1‖ ≤ dist s t := (dist_eq_norm s.1 t.1).ge.trans (le_max_left _ _)
      have h1 := hfl _ _ ((Complex.abs_re_le_norm (s.1 - t.1)).trans h1)
      have h2 := hfl _ _ ((Complex.abs_im_le_norm (s.1 - t.1)).trans ‹_›)
      have h3 := hfl s.2 t.2 ((Real.dist_eq _ _).ge.trans (le_max_right _ _))
      have h := key (hbox hs) (e := dyadicIndex n t - dyadicIndex n s) (Finset.mem_Icc.2 ⟨⟨h1.1, h2.1, h3.1⟩, h1.2, h2.2, h3.2⟩) (by simpa using hpt hn hs h0) (by simpa using hpt hn ht h0)
      rwa [add_sub_cancel] at h
  have hL {ω} (hω : ω ∈ A) {t₀} (ht₀ : t₀ ∈ D) : ContinuousAt (fun t => limsup (fun n => Z n t ω) atTop) t₀ := by
    obtain ⟨r, hr, n₀, B, h⟩ := hZ hω ht₀
    have hθ : θ < 1 := by norm_num [θ]
    have lim t (ht : t ∈ ball t₀ r) n (hn : n₀ ≤ n) : |Z n t ω - limsup (fun n => Z n t ω) atTop| ≤ B * θ ^ n / (1 - θ) := by
      have hc n : dist (Z (n₀ + n) t ω) (Z (n₀ + n + 1) t ω) ≤ B * θ ^ n₀ * θ ^ n := by
        rw [Real.dist_eq, mul_assoc, ← pow_add]
        exact (h _ (by omega) t ht).1
      obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric θ _ hθ hc)
      rw [((tendsto_add_atTop_iff_nat (f := fun n => Z n t ω) n₀).1 (by simpa only [add_comm] using hl)).limsup_eq]
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
      have := dist_le_of_le_geometric_of_tendsto θ _ hθ hc hl m
      rwa [mul_assoc, ← pow_add, Real.dist_eq] at this
    refine Metric.continuousAt_iff.2 fun ε hε => ?_
    have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num [θ] : 0 ≤ θ) hθ).const_mul (2 * B / (1 - θ) + B)
    rw [mul_zero] at hlim
    obtain ⟨n, hn, hnε⟩ := ((eventually_ge_atTop n₀).and (hlim.eventually (gt_mem_nhds hε))).exists
    refine ⟨min r (1 / 2 ^ n), by positivity, fun {t} ht => ?_⟩
    have ht' := mem_ball.2 (ht.trans_le (min_le_left _ _))
    have h1 := abs_le.1 (lim t ht' n hn)
    have h2 := abs_le.1 (lim t₀ (mem_ball_self hr) n hn)
    have h3 := abs_le.1 ((h n hn t₀ (mem_ball_self hr)).2 t ht' (ht.le.trans (min_le_right _ _)))
    have h4 : (2 * B / (1 - θ) + B) * θ ^ n = 2 * (B * θ ^ n / (1 - θ)) + B * θ ^ n := by ring
    rw [Real.dist_eq]
    refine lt_of_le_of_lt (abs_le.2 ⟨?_, ?_⟩) hnε <;> linarith
  refine ⟨fun t ω => if ω ∈ A ∧ t ∈ D then limsup (fun n => Z n t ω) atTop else 0, ?_, fun ω => ?_, fun t ht => ?_⟩
  · refine Measurable.ite ((hA.preimage measurable_fst).inter (hD.measurableSet.preimage measurable_snd)) (Measurable.limsup fun n => ?_) measurable_const
    have h : Measurable fun p : Ω × (ℤ × ℤ × ℤ) => X (dyadicPoint n p.2) p.1 := measurable_from_prod_countable_left fun k => hm (dyadicPoint n k)
    exact h.comp (measurable_fst.prodMk (((Measurable.floor (by fun_prop)).prodMk ((Measurable.floor (by fun_prop)).prodMk (Measurable.floor (by fun_prop))) : Measurable (dyadicIndex n)).comp measurable_snd))
  · by_cases hω : ω ∈ A
    · exact ContinuousOn.congr (fun t ht => (hL hω ht).continuousWithinAt) fun t ht => by simp [hω, ht]
    · simp [hω, continuousOn_const]
  · obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.1 (hU t ht)
    obtain ⟨n₀, hn₀⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < r / 4) (by norm_num : (1 / 2 : ℝ) < 1)
    have hd n : dist (dyadicPoint (n₀ + n) (dyadicIndex (n₀ + n) t)) t ≤ 4 / 2 ^ (n₀ + n) := by
      simpa using dist_dyadicPoint_le (n₀ + n) t (e := 0) (by decide)
    have h2 n : (1 / 2 ^ (n₀ + n) : ℝ) ≤ 1 / 2 ^ n₀ := by
      gcongr <;> simp
    have h := hsum (f := fun n ω => ENNReal.ofReal (|Z (n₀ + n) t ω - X t ω| ^ 8)) (fun n => by fun_prop) (K := (|C t| * 4) ^ 4 * A₈) fun n =>
      (hmom ht (hb (mem_ball.2 ((hd n).trans_lt (by rw [div_pow, one_pow] at hn₀; rw [div_eq_mul_one_div]; linarith [h2 n])))) (mem_of_mem_nhds (hU t ht)) (hd n)).trans (ENNReal.ofReal_le_ofReal ?_)
    · filter_upwards [h, hAe] with ω h1 h2
      simp only [h2, ht, and_self, ite_true]
      have h3 : Tendsto (fun n => |Z (n₀ + n) t ω - X t ω| ^ 8) atTop (𝓝 0) :=
        ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (ENNReal.tendsto_atTop_zero_of_tsum_ne_top h1.ne)).congr fun n => ENNReal.toReal_ofReal (by positivity)
      have h4 : Tendsto (fun n => Z (n₀ + n) t ω - X t ω) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_abs_tendsto_zero]
        have := h3.rpow_const (p := ((8 : ℕ) : ℝ)⁻¹) (.inr (by positivity))
        rw [Real.zero_rpow (by norm_num)] at this
        exact this.congr fun n => Real.pow_rpow_inv_natCast (abs_nonneg _) (by norm_num)
      exact ((tendsto_add_atTop_iff_nat (f := fun n => Z n t ω) n₀).1 (by simpa [add_comm] using h4.add_const (X t ω))).limsup_eq
    · have h3 : (4 / 2 ^ (n₀ + n) : ℝ) ^ 4 = 4 ^ 4 * ((1 / 16) ^ n₀ * (1 / 16) ^ n) := by
        rw [← pow_add, div_pow, ← pow_mul, mul_comm _ 4, pow_mul, one_div, inv_pow]
        norm_num [div_eq_mul_inv]
      rw [mul_pow, h3]
      calc
        _ = (|C t| * 4) ^ 4 * A₈ * ((1 / 16) ^ n₀ * (1 / 16) ^ n) := by ring
        _ ≤ (|C t| * 4) ^ 4 * A₈ * (1 * (3 / 4) ^ n) := mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_one₀ (by norm_num) (by norm_num)) (pow_le_pow_left₀ (by norm_num) (by norm_num) n) (by positivity) zero_le_one) (by positivity)
        _ = _ := by rw [one_mul]

/-- Every L² circle representative has zero expectation. -/
theorem circleAverageL2_integral_eq_zero (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc) :
     ∫ ω, circleAverageL2 hc p ω ∂P  = 0 := by
  rw [integral_congr_ae (circleAverageL2_ae_eq p hc)]
  exact (circleAverage_isGaussianProcess P X Xc hX hc).2 p.1 p.2

/-- Jointly continuous modification of the given witness (see [KRV, §2.1]). Continuity is not
asserted for an arbitrary original witness. -/
theorem exists_continuous_circleAverage (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc) :
    ∃ Y : Ω → ℂ → ℝ → ℝ,
      IsCircleAverage P X Y ∧
      Measurable (fun p : Ω × (ℂ × ℝ) => Y p.1 p.2.1 p.2.2) ∧
      (∀ ω, Continuous (fun p : ℂ × ℝ => Y ω p.1 p.2)) ∧
      (∀ x r, (fun ω => Y ω x r) =ᵐ[P] (fun ω => Xc ω x r)) := by
  have := hX.1
  have hG := circleAverage_isGaussianProcess P X Xc hX hc
  obtain ⟨Y, hYm, hYc, hYe⟩ := exists_continuous_gaussian_modification (P := P) (X := fun t ω => Xc ω t.1 t.2)
    (fun t => circleAverage_measurable_eval X Xc hc t.1 t.2) isOpen_univ fun t _ =>
      ⟨univ ×ˢ Ioo (t.2 - 1 / 2) (t.2 + 1 / 2), (isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial, by constructor <;> linarith⟩,
        5 + 2 * Real.exp (t.2 + 1 / 2), fun p ⟨_, hp1, hp2⟩ q ⟨_, hq1, hq2⟩ => ⟨hG.1.hasGaussianLaw_fun_sub (s := p) (t := q), by
          rw [integral_sub ((hc.2.1 p.1 p.2).integrable (by norm_num)) ((hc.2.1 q.1 q.2).integrable (by norm_num)), hG.2, hG.2, sub_self], by
          have h := circleAverage_increment_variance_le p.2 q.2 hX hc p.1 q.1
          have hradius := exp_neg_relative_error_le _ _ (abs_le.2 ⟨by linarith, by linarith⟩ : |p.2 - q.2| ≤ 1)
          have h1 : ‖p.1 - q.1‖ ≤ dist p q := (dist_eq_norm p.1 q.1).ge.trans (le_max_left _ _)
          have h2 : |p.2 - q.2| ≤ dist p q := (Real.dist_eq p.2 q.2).ge.trans (le_max_right _ _)
          have hcenter : ‖p.1 - q.1‖ / Real.exp (-q.2) ≤ Real.exp (t.2 + 1 / 2) * dist p q := by
            rw [div_eq_mul_inv, ← Real.exp_neg, neg_neg, mul_comm]
            gcongr
          rw [mul_div_assoc, add_div] at h
          linarith⟩⟩
  exact ⟨fun ω x r => Y (x, r) ω, isCircleAverage_of_ae_eq hc (fun r => hYm.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))) fun x r => hYe (x, r) trivial, hYm,
    fun ω => continuousOn_univ.1 (hYc ω), fun x r => hYe (x, r) trivial⟩

end DOZZ.Proofs
