module

public import DOZZ.Correlations.SeparatedTail.SingularLimit
public import DOZZ.Correlations.Tails.ExponentialParameterTest
public import DOZZ.GFFStructure.CircleVersion
public import DOZZ.GMC.Construction.RootedMarkedL1Limit
public import DOZZ.GMC.FieldChaosConstantTrick
public import DOZZ.GMC.FieldGaussianCommonScalar
public import DOZZ.GMC.Moments.WeightedCutoffSubunit
public import DOZZ.GMC.SharpMoments.SeibergWeight
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.Statements.GMC.EquatorGFFGMCWeightedCutoffBound
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
import DOZZ.Correlations.SeparatedTail.SingularMoment
import DOZZ.Correlations.Tails.OffCenterMultiplier
import DOZZ.Correlations.Tails.WilliamsAuxiliaryLaw
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
public import Mathlib.Probability.Independence.Integration

public section

open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace Set Metric
open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Linear images of centered jointly Gaussian families. -/
theorem centeredJointlyGaussian_linear {κ ι : Type*} [Fintype κ] [Fintype ι] {Z : Ω → ι → ℝ}
    (hZ : IsCenteredJointlyGaussian P Z) (L : κ → ι → ℝ) :
    IsCenteredJointlyGaussian P fun ω k => ∑ i, L k i * Z ω i := by
  refine ⟨hZ.1, fun k => (hZ.2.2 (L k)).1.aemeasurable, fun a => ?_⟩
  have h (ω : Ω) : ∑ k, a k * ∑ i, L k i * Z ω i = ∑ i, (∑ k, a k * L k i) * Z ω i := by
    simp only [Finset.mul_sum, Finset.sum_mul, ← mul_assoc]
    exact Finset.sum_comm
  simpa only [h] using hZ.2.2 fun i => ∑ k, a k * L k i

/-- Coordinates of a centered jointly Gaussian family are centered and square integrable. -/
theorem centeredJointlyGaussian_coordinate {ι : Type*} [Fintype ι] {Z : Ω → ι → ℝ}
    (hZ : IsCenteredJointlyGaussian P Z) (i : ι) :
    MemLp (fun ω => Z ω i) 2 P ∧ ∫ ω, Z ω i ∂P = 0 := by
  classical
  obtain ⟨h, v, hv⟩ := hZ.2.2 (Pi.single i 1)
  simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h hv
  refine ⟨h, ?_⟩
  have := integral_id_gaussianReal (μ := 0) (v := v)
  rwa [← hv, integral_map (hZ.2.1 i) (by fun_prop)] at this

/-- A spatial integral of a path-continuous field is measurable for the σ-algebra of its values. -/
theorem measurable_lintegral_of_continuous {T : Type*} [TopologicalSpace T]
    [MetrizableSpace T] [SecondCountableTopology T] [MeasurableSpace T]
    [BorelSpace T] {U : T → Ω → ℝ} (hc : ∀ ω, Continuous (U · ω)) (hm : ∀ t, Measurable (U t))
    {μ : Measure T} [SFinite μ] {F : T × ℝ → ℝ≥0∞} (hF : Measurable F) :
    Measurable fun ω => ∫⁻ t, F (t, U t ω) ∂μ :=
  (hF.comp (measurable_fst.prodMk
    (measurable_uncurry_of_continuous_of_measurable hc hm))).lintegral_prod_left'

/-- Uncorrelated blocks of a path-continuous Gaussian field have independent chaos masses. -/
theorem chaos_moment_mul_of_uncorrelated {Ψ : Fin 2 → Ω → ℂ → ℝ}
    (hG : ∀ (κ : Type) [Fintype κ] (x : κ → Fin 2 × ℂ),
      IsCenteredJointlyGaussian P fun ω k => Ψ (x k).1 ω (x k).2)
    (hm : ∀ i x, Measurable fun ω => Ψ i ω x) (hc : ∀ i ω, Continuous (Ψ i ω)) {S : Fin 2 → Set ℂ}
    (hS : ∀ i, MeasurableSet (S i))
    (hcov : ∀ x ∈ S 0, ∀ y ∈ S 1, ∫ ω, Ψ 0 ω x * Ψ 1 ω y ∂P = 0) (ν : Measure ℂ) [IsFiniteMeasure ν]
    {w : Fin 2 → ℂ → ℝ≥0} (hw : ∀ i, Measurable (w i)) (γ : ℝ) (a : Fin 2 → ℝ) :
    ∫⁻ ω, fieldChaosMass P (Ψ 0) (ν.restrict (S 0)) (w 0) γ ω ^ a 0 *
        fieldChaosMass P (Ψ 1) (ν.restrict (S 1)) (w 1) γ ω ^ a 1 ∂P =
      (∫⁻ ω, fieldChaosMass P (Ψ 0) (ν.restrict (S 0)) (w 0) γ ω ^ a 0 ∂P) *
        ∫⁻ ω, fieldChaosMass P (Ψ 1) (ν.restrict (S 1)) (w 1) γ ω ^ a 1 ∂P := by
  have hP := (hG PEmpty PEmpty.elim).1
  let U i (x : S i) ω := Ψ i ω x
  have hU i x : Measurable (U i x) := hm i x
  have hUm i : Measurable fun ω x => U i x ω := measurable_pi_iff.2 (hU i)
  have hM i : Measurable[MeasurableSpace.comap (fun ω x => U i x ω) MeasurableSpace.pi]
      (fieldChaosMass P (Ψ i) (ν.restrict (S i)) (w i) γ) := by
    have hv : Measurable fun x => ∫ ω, Ψ i ω x ^ 2 ∂P := by
      have : Measurable fun p : Ω × ℂ => Ψ i p.1 p.2 :=
        (measurable_uncurry_of_continuous_of_measurable (hc i) (hm i)).comp measurable_swap
      exact ((this.pow_const 2).stronglyMeasurable.integral_prod_left' (μ := P)).measurable
    have h := @measurable_lintegral_of_continuous Ω
      (MeasurableSpace.comap (fun ω x => U i x ω) MeasurableSpace.pi) (S i) _ _ _ _ _ (U i)
      (fun ω => (hc i ω).comp continuous_subtype_val)
      (fun x => (measurable_pi_apply (X := fun _ : S i => ℝ) x).comp
        (comap_measurable fun ω x => U i x ω)) (ν.comap (↑)) inferInstance
      (fun p => (w i p.1 : ℝ≥0∞) * ENNReal.ofReal (Real.exp (γ * p.2 - γ ^ 2 / 2 * ∫ ω, Ψ i ω p.1 ^ 2 ∂P)))
      (((hw i).comp (measurable_subtype_coe.comp measurable_fst)).coe_nnreal_ennreal.mul
        ((measurable_snd.const_mul γ).sub ((hv.comp (measurable_subtype_coe.comp measurable_fst)).const_mul _)).exp.ennreal_ofReal)
    convert h using 2 with ω
    exact (lintegral_subtype_comap (hS i) _).symm
  refine lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace (hUm 0).comap_le
    (hUm 1).comap_le ?_ ((hM 0).pow_const _) ((hM 1).pow_const _)
  have h i x := centeredJointlyGaussian_coordinate (hG Unit fun _ => (i, x)) ()
  refine IsGaussianProcess.indepFun_of_covariance_eq_zero (X := U 0) (Y := U 1)
    ⟨fun I => hasGaussianLaw_pi_of_linearCombinations _ (fun i => by rcases i with ⟨i | i, _⟩ <;> exact (hU _ i).aemeasurable)
      fun b => ?_⟩ (fun x => (hU 0 x).aemeasurable) (fun x => (hU 1 x).aemeasurable) fun x y => ?_
  · let j : S 0 ⊕ S 1 → Fin 2 × ℂ := Sum.elim (fun x => (0, x)) fun y => (1, y)
    have hj k ω : Sum.elim (U 0) (U 1) k ω = Ψ (j k).1 ω (j k).2 := by rcases k with k | k <;> rfl
    obtain ⟨h, v, hv⟩ := (hG I fun k => j k).2.2 b
    simp only [Finset.restrict, hj]
    exact ⟨h.aemeasurable, by rw [hv]; infer_instance⟩
  · rw [covariance_eq_sub (h 0 x).1 (h 1 y).1, (h 0 x).2, zero_mul, sub_zero]
    exact hcov x x.2 y y.2

/-- Chaos masses over separated balls decouple at the level of moments, uniformly in the cutoff. An
independent field cancelling the cross covariance is added with both signs. -/
theorem separated_chaos_moment_le {X : Ω → Distr} {Y : Ω → ℂ → ℝ → ℝ} (hX : IsEquatorGFF P X)
    (hY : IsCircleAverage P X Y) (hYc : ∀ ω, Continuous fun p : ℂ × ℝ => Y ω p.1 p.2) {R r : ℝ}
    (hr : Real.exp (-r) ≤ 1 / 2) {c : Fin 2 → ℂ} (hcR : ∀ i, ‖c i‖ + 1 ≤ R)
    (hs : 3 ≤ ‖c 0 - c 1‖) {w : Fin 2 → ℂ → ℝ≥0} (hw : ∀ i, Measurable (w i))
    (hwb : ∀ i, ∃ b, ∀ x, w i x ≤ b) {a : Fin 2 → ℝ} (ha : ∀ i, 0 ≤ a i) (γ : ℝ) (ν : Measure ℂ)
    [IsFiniteMeasure ν] :
    let W i := fieldChaosMass P (fun ω x => Y ω x r) (ν.restrict (ball (c i) 1)) (w i) γ
    ∫⁻ ω, W 0 ω ^ a 0 * W 1 ω ^ a 1 ∂P ≤
      ENNReal.ofReal (Real.exp (γ ^ 2 * (R + 2) ^ 2 / 2 *
        (a 0 + a 1 + |a 0 ^ 2 - a 0| + |a 1 ^ 2 - a 1|))) *
        ((∫⁻ ω, W 0 ω ^ a 0 ∂P) * ∫⁻ ω, W 1 ω ^ a 1 ∂P) := by
  intro W
  have hP := hX.1
  let ℓ (x : ℂ) (s : ℝ) := circleLogPotential ‖x‖₊ ⟨Real.exp (-s), Real.exp_pos _⟩ ⟨1, by norm_num⟩
  let d (x : ℂ) := ℓ x 1 - ℓ x r
  let p (x : ℂ) : Fin 4 → ℂ × ℝ := ![(x, 1), (0, -R), (0, -(R + 1)), (0, -(R + 2))]
  let N : Fin 2 → ℂ → Fin 4 → ℝ :=
    ![fun x => ![1, -d x, d x - 1, 1], fun x => ![-1, -1, 1 - d x, d x]]
  let A (ε : ℝ) i ω x := ∑ k, ε * N i x k * Y ω (p x k).1 (p x k).2
  have hR : 0 ≤ R := by linarith [hcR 0, norm_nonneg (c 0)]
  have hxR {i x} (hx : x ∈ ball (c i) 1) : ‖x‖ ≤ R := by
    have := norm_le_norm_add_norm_sub' x (c i)
    linarith [hcR i, mem_ball_iff_norm.1 hx]
  have hN {t : ℝ} (ht : 0 ≤ t) : ℓ 0 (-t) = t := by
    simp [ℓ, circleLogPotential_zero, ht]
  have hxN {x : ℂ} {t : ℝ} (hx : ‖x‖ ≤ R) (ht : R ≤ t) :
      covariance (Y · x 1) (Y · 0 (-t)) P = ℓ x 1 := by
    rw [circleAverage_covariance x 0 hX 1 hY (-t), circleLogPotential_of_add_le]
    · change _ + ℓ x 1 + ℓ 0 (-t) = _
      rw [hN (hR.trans ht), Real.log_exp]
      ring
    · have h1 := Real.add_one_le_exp t
      have h2 := Real.exp_le_one_iff.2 (by norm_num : (-1 : ℝ) ≤ 0)
      simp
      linarith
  have hNN {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
      covariance (Y · 0 (-s)) (Y · 0 (-t)) P = min s t := by
    rw [circleAverage_covariance_integral 0 0 hX (-s) hY (-t), integral_integral_gffKernel_origin]
    grind
  have hm (q : ℂ × ℝ) (b : ℝ) : MemLp (fun ω => b * Y ω q.1 q.2) 2 P := (hY.2.1 q.1 q.2).const_mul b
  have hcov ε i j {x y} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
      covariance (A ε i · x) (A ε j · y) P = ε ^ 2 *
        (N i x 0 * N j y 0 * covariance (Y · x 1) (Y · y 1) P +
          (if i = j then d x * d y + 1 else d x + d y)) := by
    simp only [A]
    rw [covariance_fun_sum_fun_sum (fun k => hm _ _) fun k => hm _ _]
    simp only [covariance_const_mul_left, covariance_const_mul_right, Fin.sum_univ_four, p]
    have hR1 : R ≤ R + 1 := by linarith
    have hR2 : R ≤ R + 2 := by linarith
    have hNy {t : ℝ} (ht : R ≤ t) : covariance (Y · 0 (-t)) (Y · y 1) P = ℓ y 1 :=
      (covariance_comm ..).trans (hxN hy ht)
    simp only [Matrix.cons_val, hxN hx le_rfl, hxN hx hR1, hxN hx hR2, hNy le_rfl, hNy hR1, hNy hR2,
      hNN hR hR, hNN hR (hR.trans hR1), hNN hR (hR.trans hR2), hNN (hR.trans hR1) hR, hNN (hR.trans hR2) hR,
      hNN (hR.trans hR1) (hR.trans hR1), hNN (hR.trans hR1) (hR.trans hR2), hNN (hR.trans hR2) (hR.trans hR1),
      hNN (hR.trans hR2) (hR.trans hR2)]
    fin_cases i <;> fin_cases j <;> simp [N, hR1, hR2] <;> ring
  have hsep {x y} (hx : x ∈ ball (c 0) 1) (hy : y ∈ ball (c 1) 1) :
      covariance (Y · x r) (Y · y r) P = covariance (Y · x 1) (Y · y 1) P - (d x + d y) := by
    have h : 1 ≤ ‖x - y‖ := by
      have := norm_sub_norm_le (c 0 - c 1) (c 0 - c 1 - (x - y))
      have h2 := norm_sub_le (c 0 - x) (c 1 - y)
      rw [show c 0 - c 1 - (x - y) = c 0 - x - (c 1 - y) by ring, show c 0 - c 1 - (c 0 - x - (c 1 - y)) = x - y by ring] at this
      linarith [mem_ball_iff_norm'.1 hx, mem_ball_iff_norm'.1 hy]
    have h1 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le two_pos (by linarith [Real.add_one_le_exp (1 : ℝ)])
    have hL {s : ℝ} (hs : Real.exp (-s) ≤ 1 / 2) : covariance (Y · x s) (Y · y s) P =
        -Real.log ‖x - y‖ + ℓ x s + ℓ y s := by
      rw [circleAverage_covariance x y hX s hY s, circleLogPotential_of_radii_le_distance]
      · rfl
      · simp
        linarith
    rw [hL hr, hL h1]
    ring
  have hℓ (x : ℂ) (s : ℝ) : ℓ x s = Real.circleAverage (fun z => Real.log (normPlus z)) x (Real.exp (-s)) := by
    rw [← integral_circleMeasure_eq_circleAverage x s continuous_log_normPlus.measurable,
      integral_log_normPlus_circleMeasure_eq_closed]
  have hbd {x y} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
      |covariance (Y · x 1) (Y · y 1) P| + |d x * d y| + 1 ≤ (R + 2) ^ 2 := by
    have hl {x : ℂ} (hx : ‖x‖ ≤ R) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ ℓ x s ∧ ℓ x s ≤ R := by
      have h := CirclePotential.circleAverage_log_normPlus_bounds (Real.exp_le_one_iff.2 (neg_nonpos.2 hs)) hR hx (Real.exp_pos (-s))
      exact hℓ x s ▸ ⟨h.1, h.2.trans (by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + R)])⟩
    have hr0 : 0 ≤ r := neg_nonpos.1 (Real.exp_le_one_iff.1 (hr.trans (by norm_num)))
    have hd {x : ℂ} (hx : ‖x‖ ≤ R) : |d x| ≤ R := by
      have := hl hx zero_le_one
      have := hl hx hr0
      exact abs_le.2 (by constructor <;> simp only [d] <;> linarith)
    have hdd : |d x * d y| ≤ R * R := (abs_mul ..).trans_le (mul_le_mul (hd hx) (hd hy) (abs_nonneg _) hR)
    have h := abs_circleKernel_sub_log_le R hR x y hx hy 1 1 zero_le_one zero_le_one
    rw [circleAverage_covariance_integral x y hX 1 hY 1]
    change |circleKernel x 1 y 1| + _ + _ ≤ _
    set m := max ‖x - y‖ (max (Real.exp (-1)) (Real.exp (-1)))
    have hm0 : Real.exp (-1) ≤ m := (le_max_left ..).trans (le_max_right ..)
    have hm1 : -1 ≤ Real.log m := (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hm0)).2 hm0
    have hm2 : m ≤ 2 * R + 1 := max_le ((norm_sub_le x y).trans (by linarith)) (by simp; linarith [Real.exp_le_one_iff.2 (by norm_num : (-1 : ℝ) ≤ 0)])
    have hm3 := Real.log_le_sub_one_of_pos ((Real.exp_pos _).trans_le hm0)
    have h3 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
    have h4 := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + R)
    rw [one_div, Real.log_inv] at h
    have : |circleKernel x 1 y 1| ≤ 3 + 4 * R := by
      have := abs_le.1 h
      exact abs_le.2 (by constructor <;> linarith)
    nlinarith
  have hdc : Continuous d := by
    have h (s : ℝ) : Continuous (ℓ · s) := by
      simp only [hℓ, Real.circleAverage, smul_eq_mul]
      exact continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
        (f := fun x θ => Real.log (normPlus (circleMap x (Real.exp (-s)) θ)))
        (continuous_log_normPlus.comp (by unfold circleMap; fun_prop)) _ _)
    exact (h 1).sub (h r)
  have hAc ε i ω : Continuous (A ε i ω) := by
    refine continuous_finsetSum _ fun k _ => (continuous_const.mul ?_).mul ((hYc ω).comp ?_)
    · fin_cases i <;> fin_cases k <;> simp [N] <;> fun_prop
    · fin_cases k <;> simp [p] <;> constructor <;> fun_prop
  have hAG ε (κ : Type) [Fintype κ] (x : κ → Fin 2 × ℂ) :
      IsCenteredJointlyGaussian P fun ω k => A ε (x k).1 ω (x k).2 := by
    classical
    have h := centeredJointlyGaussian_linear (circleAverage_finite_family_jointly_gaussian P X hX Y hY
      fun q : κ × Fin 4 => p (x q.1).2 q.2) fun k q => if q.1 = k then ε * N (x k).1 (x k).2 q.2 else 0
    simpa [Fintype.sum_prod_type, A, ite_mul] using h
  let Ψ ε i (ω : Ω × Ω) x := Y ω.1 x r + A ε i ω.2 x
  have hYG (κ : Type) [Fintype κ] (x : κ → ℂ) : IsCenteredJointlyGaussian P fun ω k => Y ω (x k) r :=
    circleAverage_finite_family_jointly_gaussian P X hX Y hY fun k => (x k, r)
  have hΨG ε (κ : Type) [Fintype κ] (x : κ → Fin 2 × ℂ) :
      IsCenteredJointlyGaussian (P.prod P) fun ω k => Ψ ε (x k).1 ω (x k).2 :=
    isCenteredJointlyGaussian_prod_add (hYG κ fun k => (x k).2) (hAG ε κ x)
  have hΨ {ε} (hε : ε ^ 2 = 1) i j {x y} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
      ∫ ω, Ψ ε i ω x * Ψ ε j ω y ∂P.prod P = ∫ ω, Y ω x r * Y ω y r ∂P +
        (N i x 0 * N j y 0 * covariance (Y · x 1) (Y · y 1) P +
          (if i = j then d x * d y + 1 else d x + d y)) := by
    have h1 (x) := centeredJointlyGaussian_coordinate (hYG Unit fun _ => x) ()
    have h2 i x := centeredJointlyGaussian_coordinate (hAG ε Unit fun _ => (i, x)) ()
    have := hcov ε i j hx hy
    rw [hε, one_mul, covariance_eq_sub (h2 i x).1 (h2 j y).1, (h2 i x).2, zero_mul, sub_zero] at this
    rw [← this]
    exact gaussianCovariance_prod_add (h1 x).1 (h1 y).1 (h2 i x).1 (h2 j y).1 (h1 x).2 (h1 y).2
  have hY1 (x) := centeredJointlyGaussian_coordinate (hYG Unit fun _ => x) ()
  have hYY x y : ∫ ω, Y ω x r * Y ω y r ∂P = covariance (Y · x r) (Y · y r) P := by
    rw [covariance_eq_sub (hY1 x).1 (hY1 y).1, (hY1 x).2, zero_mul, sub_zero]
    rfl
  have hAm ε i x : Measurable (A ε i · x) :=
    Finset.measurable_sum _ fun k _ => (circleAverage_measurable_eval X Y hY _ _).const_mul _
  let M ε i := fieldChaosMass (P.prod P) (Ψ ε i) (ν.restrict (ball (c i) 1)) (w i) γ
  have hΦ : IsCenteredGaussianField P fun ω x => Y ω x r := ⟨hY.1 r, fun n x => hYG (Fin n) x⟩
  have hΨF ε i : IsCenteredGaussianField (P.prod P) (Ψ ε i) :=
    ⟨((hY.1 r).comp (measurable_fst.fst.prodMk measurable_snd)).add ((measurable_uncurry_of_continuous_of_measurable
      (u := fun x ω => A ε i ω x) (hAc ε i) (hAm ε i)).comp (measurable_snd.prodMk measurable_fst.snd)),
      fun n x => hΨG ε (Fin n) fun k => (i, x k)⟩
  have hNN1 i x y : N i x 0 * N i y 0 = 1 := by fin_cases i <;> simp [N]
  have hdiff {ε} (hε : ε ^ 2 = 1) i {x y} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
      |∫ ω, Ψ ε i ω x * Ψ ε i ω y ∂P.prod P - ∫ ω, Y ω x r * Y ω y r ∂P| ≤ (R + 2) ^ 2 := by
    rw [hΨ hε i i hx hy, hNN1, one_mul, ite_eq_left rfl, add_sub_cancel_left, ← add_assoc]
    exact (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) abs_one.le).trans (hbd hx hy))
  let K t := ENNReal.ofReal (Real.exp (γ ^ 2 * (R + 2) ^ 2 / 2 * t))
  let B := K |a 0 ^ 2 - a 0| * K |a 1 ^ 2 - a 1| * ((∫⁻ ω, W 0 ω ^ a 0 ∂P) * ∫⁻ ω, W 1 ω ^ a 1 ∂P)
  have hF {ε} (hε : ε ^ 2 = 1) : ∫⁻ ω, M ε 0 ω ^ a 0 * M ε 1 ω ^ a 1 ∂P.prod P ≤ B := by
    have hK i : ∫⁻ ω, M ε i ω ^ a i ∂P.prod P ≤ K |a i ^ 2 - a i| * ∫⁻ ω, W i ω ^ a i ∂P := by
      refine kahane_field_constant_trick (hΨF ε i) hΦ (hw i) (hwb i) γ (by positivity) (a i) ?_ ?_
      · rw [Measure.prod_restrict]
        filter_upwards [ae_restrict_mem (measurableSet_ball.prod measurableSet_ball)] with q hq
        exact hdiff hε i (hxR hq.1) (hxR hq.2)
      · filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
        simpa only [pow_two] using hdiff hε i (hxR hx) (hxR hx)
    refine (chaos_moment_mul_of_uncorrelated (hΨG ε)
      (fun i x => (((hY.1 r).comp (measurable_id.prodMk measurable_const)).comp measurable_fst).add ((hAm ε i x).comp measurable_snd))
      (fun i ω => ((hYc ω.1).comp (by fun_prop : Continuous fun x : ℂ => (x, r))).add (hAc ε i ω.2))
      (fun _ => measurableSet_ball) (fun x hx y hy => ?_) ν hw γ a).trans_le
      ((mul_le_mul' (hK 0) (hK 1)).trans_eq (mul_mul_mul_comm ..))
    rw [hΨ hε 0 1 (hxR hx) (hxR hy), hYY, hsep hx hy]
    simp [N]
  have hsq (b : ℝ≥0) s t : ((b : ℝ≥0∞) * ENNReal.ofReal (Real.exp s)) ^ (1 / 2 : ℝ) *
      (b * ENNReal.ofReal (Real.exp t)) ^ (1 / 2 : ℝ) = b * ENNReal.ofReal (Real.exp ((s + t) / 2)) := by
    have h2 : (0 : ℝ) ≤ 1 / 2 := by norm_num
    rw [← ENNReal.mul_rpow_of_nonneg _ _ h2, mul_mul_mul_comm, ENNReal.mul_rpow_of_nonneg _ _ h2, ← sq,
      ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add,
      ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
    norm_num [div_eq_mul_inv]
  have hCS i (ω : Ω × Ω) : W i ω.1 ≤ K 1 * (M 1 i ω ^ (1 / 2 : ℝ) * M (-1) i ω ^ (1 / 2 : ℝ)) := by
    have hm' ε : Measurable fun x => (w i x : ℝ≥0∞) * ENNReal.ofReal (Real.exp (γ * Ψ ε i ω x -
        γ ^ 2 / 2 * ∫ ω', Ψ ε i ω' x ^ 2 ∂P.prod P)) := by
      have h1 := centeredGaussianField_variance_measurable _ (hΨF ε i)
      have h2 : Measurable (Ψ ε i ω) := (hΨF ε i).1.comp measurable_prodMk_left
      exact (hw i).coe_nnreal_ennreal.mul ((h2.const_mul γ).sub ((by simpa only [gaussianVariance, gaussianCovariance, ← pow_two] using h1 :
        Measurable fun x => ∫ ω', Ψ ε i ω' x ^ 2 ∂P.prod P).const_mul _)).exp.ennreal_ofReal
    refine le_trans ?_ (mul_le_mul_right (ENNReal.lintegral_mul_norm_pow_le (hm' 1).aemeasurable (hm' (-1)).aemeasurable
      (by norm_num) (by norm_num) (by norm_num)) _)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_ball fun x hx => ?_
    rw [hsq, mul_left_comm, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    gcongr
    have h1 := hdiff (ε := 1) (by norm_num) i (hxR hx) (hxR hx)
    have h2 := hdiff (ε := -1) (by norm_num) i (hxR hx) (hxR hx)
    simp only [← pow_two] at h1 h2
    have hA : A (-1) i ω.2 x = -A 1 i ω.2 x := by simp [A]
    simp only [Ψ, hA] at h1 h2 ⊢
    have := mul_le_mul_of_nonneg_left (add_le_add (abs_le.1 h1).2 (abs_le.1 h2).2) (by positivity : 0 ≤ γ ^ 2 / 4)
    linarith
  have hWm i : Measurable (W i) := centeredGaussianField_fieldChaosMass_measurable _ hΦ _ (hw i) γ _
  have hMm ε i : Measurable (M ε i) := centeredGaussianField_fieldChaosMass_measurable _ (hΨF ε i) _ (hw i) γ _
  have h2 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hKK s t : K s * K t = K (s + t) := by
    simp only [K, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, ← mul_add]
  calc
    _ = ∫⁻ ω, W 0 ω.1 ^ a 0 * W 1 ω.1 ^ a 1 ∂P.prod P :=
      (measurePreserving_fst.lintegral_comp (((hWm 0).pow_const _).mul ((hWm 1).pow_const _))).symm
    _ ≤ ∫⁻ ω, K (a 0 + a 1) * ((M 1 0 ω ^ a 0 * M 1 1 ω ^ a 1) ^ (1 / 2 : ℝ) *
        (M (-1) 0 ω ^ a 0 * M (-1) 1 ω ^ a 1) ^ (1 / 2 : ℝ)) ∂P.prod P := lintegral_mono fun ω => by
      refine (mul_le_mul' (ENNReal.rpow_le_rpow (hCS 0 ω) (ha 0)) (ENNReal.rpow_le_rpow (hCS 1 ω) (ha 1))).trans_eq ?_
      have hK1 t : K 1 ^ t = K t := by
        simp only [K, ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul, mul_one]
      simp only [ENNReal.mul_rpow_of_nonneg _ _ (ha 0), ENNReal.mul_rpow_of_nonneg _ _ (ha 1), ENNReal.mul_rpow_of_nonneg _ _ h2,
        ← ENNReal.rpow_mul, mul_comm (1 / 2 : ℝ), hK1, ← hKK]
      ring
    _ ≤ K (a 0 + a 1) * (B ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ)) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      gcongr
      exact (ENNReal.lintegral_mul_norm_pow_le (((hMm 1 0).pow_const _).mul ((hMm 1 1).pow_const _)).aemeasurable
        (((hMm (-1) 0).pow_const _).mul ((hMm (-1) 1).pow_const _)).aemeasurable h2 h2 (by norm_num)).trans
        (mul_le_mul' (ENNReal.rpow_le_rpow (hF (by norm_num)) h2) (ENNReal.rpow_le_rpow (hF (by norm_num)) h2))
    _ = _ := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ h2 h2, add_halves, ENNReal.rpow_one, ← mul_assoc, hKK, hKK, add_assoc _ |a 0 ^ 2 - a 0|]

/-- A mixed moment bound controls the joint upper tail, even for masses which can be infinite.
This keeps the event of `DOZZ.separatedSingularMass_joint_tail` in extended values rather than
replacing it by a real-part event. -/
theorem separatedTail_joint_tail_le_of_mixed_moment [IsFiniteMeasure P] {W2 W3 : Ω → ℝ≥0∞} (hW2 : AEMeasurable W2 P) (hW3 : AEMeasurable W3 P) {a2 a3 : ℝ} (ha2 : 0 ≤ a2) (ha3 : 0 ≤ a3) {B : ℝ≥0∞} (hB : B ≠ ⊤) (hbound :  ∫⁻ ω, W2 ω ^ a2 * W3 ω ^ a3 ∂P  ≤ B) (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
    (P {ω | ENNReal.ofReal u < W2 ω ∧ ENNReal.ofReal v < W3 ω}).toReal ≤
      B.toReal * u ^ (-a2) * v ^ (-a3) := by
  let T  := ENNReal.ofReal u ^ a2 * ENNReal.ofReal v ^ a3
  have hle : T * P {ω | _ < _ ∧ _ < _} ≤ B :=
    (mul_le_mul_right (measure_mono fun ω hω =>
mul_le_mul' (ENNReal.rpow_le_rpow hω.1.le ha2) (ENNReal.rpow_le_rpow hω.2.le ha3)) T).trans ((mul_meas_ge_le_lintegral₀ ((hW2.pow_const a2).mul (hW3.pow_const a3)) T).trans hbound)
  have hreal := ENNReal.toReal_mono hB hle
  rw [ENNReal.toReal_mul] at hreal
  have hTr : T.toReal = u ^ a2 * v ^ a3 := by
    simp [T, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hu.le, ENNReal.toReal_ofReal hv.le]
  rw [hTr] at hreal
  have hr : (P _).toReal ≤
      B.toReal / (u ^ a2 * v ^ a3) := (le_div_iff₀ (mul_pos (by positivity) (by positivity))).mpr (by
    linarith)
  convert hr using 1
  grind [Real.rpow_neg]

/-- The separated two-insertion joint tail ([KRV, Lemma 7.3]): the decoupling of the cutoff moments passes to the
singular masses, and Markov's inequality applies to the mixed moment. -/
theorem separatedSingularMass_joint_tail {X : Ω → Distr} {M : Ω → Measure ℂ} {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M) {K2 K3 : Set ℂ} (hK2 : IsCompact K2) (hK3 : IsCompact K3) (hsep : ∀ z2 ∈ K2, ∀ z3 ∈ K3, 3 ≤ ‖z2 - z3‖) {A2 A3 : Set ℝ} (hA2 : IsCompact A2) (hA3 : IsCompact A3) (hα2 : ∀ α ∈ A2, γ / 2 < α ∧ α < Q γ) (hα3 : ∀ α ∈ A3, γ / 2 < α ∧ α < Q γ) {F2s F3s : ℂ → Set (ℂ → ℝ)} {radius supBound derivBound lowerBound : ℝ} (hF2 : UniformPositiveC1Family K2 F2s radius supBound derivBound lowerBound) (hF3 : UniformPositiveC1Family K3 F3s radius supBound derivBound lowerBound) {ε : ℝ} (hε : 0 < ε) (hε2 : ∀ α ∈ A2, ε < reflectionExponent γ α) (hε3 : ∀ α ∈ A3, ε < reflectionExponent γ α) :
    ∃ C , 0 ≤ C ∧
      ∀ z2 ∈ K2, ∀ z3 ∈ K3, ∀ α2 ∈ A2, ∀ α3 ∈ A3,
        ∀ F2 ∈ F2s z2, ∀ F3 ∈ F3s z3, ∀ u v , 1 ≤ u → 1 ≤ v →
          (P {ω | ENNReal.ofReal u < localSingularMass M F2 z2 γ α2 ω ∧
            ENNReal.ofReal v < localSingularMass M F3 z3 γ α3 ω}).toReal ≤
            C * Real.rpow u (-reflectionExponent γ α2 + ε) *
              Real.rpow v (-reflectionExponent γ α3 + ε) := by
  let _  := hX.1
  obtain ⟨_, hc₀, _⟩ := hM.2
  obtain ⟨Xc, hc, _, hcont, _⟩ := exists_continuous_circleAverage hX hc₀
  have hadm α (hα : α ∈ A2 ∪ A3) : γ / 2 < α ∧ α < Q γ ∧ 0 < reflectionExponent γ α - ε ∧
      reflectionExponent γ α - ε < 4 / γ ^ 2 := by
    grind [separatedTail_reflectionExponent_lt_bulk]
  obtain ⟨C0, _, hC0⟩ := DOZZ.equatorGFF_GMC_weighted_cutoff_bound hX hγ hγ2 hc
    ((hA2.union hA3).image (f := fun α => (α, reflectionExponent γ α - ε)) (by unfold reflectionExponent; fun_prop))
    (by grind [reflectionExponent]) (hK2.union hK3) 1 one_pos
  obtain ⟨Z, hZ⟩ := (hK2.union hK3).exists_bound_of_continuousOn continuous_id.continuousOn
  let B := ENNReal.ofReal (Real.exp (γ ^ 2 * (Z + 1 + 2) ^ 2 / 2 * (4 * (4 / γ ^ 2) + 2 * (4 / γ ^ 2) ^ 2))) *
    (ENNReal.ofReal C0 * ENNReal.ofReal C0)
  have hB : B < ⊤ := by finiteness
  have hbound z2 (hz2 : z2 ∈ K2) z3 (hz3 : z3 ∈ K3) α2 (hα2 : α2 ∈ A2) α3 (hα3 : α3 ∈ A3) :
      ∫⁻ ω, weightedGmcBallMass γ (M ω) α2 z2 1 ^ (reflectionExponent γ α2 - ε) *
        weightedGmcBallMass γ (M ω) α3 z3 1 ^ (reflectionExponent γ α3 - ε) ∂P ≤ B := by
    obtain ⟨h2, h2Q, ha2, hT2⟩ := hadm α2 (Or.inl hα2)
    obtain ⟨h3, h3Q, ha3, hT3⟩ := hadm α3 (Or.inr hα3)
    refine separatedTail_singular_mixed_moment_le_of_cutoff hX hγ hγ2 hM hc ha2.le ha3.le (by linarith) (by linarith)
      (separatedTail_weighted_mass_ae_finite hX hγ hγ2 hM h2Q ha2 (lt_min hT2 (by linarith)) z2)
      (separatedTail_weighted_mass_ae_finite hX hγ hγ2 hM h3Q ha3 (lt_min hT3 (by linarith)) z3) fun δ hδ hδ4 => ?_
    have := (⟨gmcReferenceMeasure_univ_ne_top.lt_top⟩ : IsFiniteMeasure gmcReferenceMeasure)
    let w (z : ℂ) (α : ℝ) (x : ℂ) := ((‖x - z‖ + δ) ^ (-γ * α)).toNNReal
    have hw z α : Measurable (w z α) := limitWeightedFatou_weight_measurable.comp (measurable_id.sub_const z)
    have heq z α ω : fieldChaosMass P (fun ω x => Xc ω x (Real.log (1 / δ))) (gmcReferenceMeasure.restrict (ball z 1))
        (w z α) γ ω = cutoffWeightedGmcBallMass P Xc γ α z 1 δ ω := by
      rw [← regularizedGMC_weighted_eq_fieldChaosMass hX γ hc _ measurableSet_ball (hw z α)]
      rfl
    have hm z (hz : z ∈ K2 ∪ K3) α (hα : α ∈ A2 ∪ A3) :
        ∫⁻ ω, cutoffWeightedGmcBallMass P Xc γ α z 1 δ ω ^ (reflectionExponent γ α - ε) ∂P ≤ ENNReal.ofReal C0 := by
      simpa using hC0 _ ⟨α, hα, rfl⟩ z hz δ 1 hδ (by linarith) le_rfl
    have h := separated_chaos_moment_le hX hc hcont (r := Real.log (1 / δ)) (R := Z + 1) (c := ![z2, z3])
      (by simp [Real.exp_log hδ]; linarith) (Fin.forall_fin_two.2 ⟨by simpa using hZ z2 (Or.inl hz2), by simpa using hZ z3 (Or.inr hz3)⟩)
      (hsep z2 hz2 z3 hz3) (w := ![w z2 α2, w z3 α3]) (Fin.forall_fin_two.2 ⟨hw .., hw ..⟩)
      (Fin.forall_fin_two.2 ⟨⟨_, fun x => limitWeightedFatou_weight_le (by nlinarith) hδ (x - z2)⟩,
        _, fun x => limitWeightedFatou_weight_le (by nlinarith) hδ (x - z3)⟩)
      (a := ![reflectionExponent γ α2 - ε, reflectionExponent γ α3 - ε]) (Fin.forall_fin_two.2 ⟨ha2.le, ha3.le⟩) γ gmcReferenceMeasure
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, heq] at h
    refine h.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ (by positivity))))
      (mul_le_mul' (hm _ (Or.inl hz2) _ (Or.inl hα2)) (hm _ (Or.inr hz3) _ (Or.inr hα3))))
    have ht {a : ℝ} (h0 : 0 < a) (h1 : a < 4 / γ ^ 2) : |a ^ 2 - a| ≤ (4 / γ ^ 2) ^ 2 + 4 / γ ^ 2 := by
      exact abs_le.2 (by constructor <;> nlinarith)
    linarith [ht ha2 hT2, ht ha3 hT3]
  let T  := 4/γ^2
  let S  := ENNReal.ofReal (max supBound 1)
  have hS : S ≠ ⊤ := ENNReal.ofReal_ne_top
  let Bfinal := S^(2*T)*B
  refine ⟨Bfinal.toReal, ENNReal.toReal_nonneg, ?_⟩
  intro z2 hz2 z3 hz3 α2 hα2mem α3 hα3mem F2 hF2mem F3 hF3mem u v hu hv
  have hf2 := hF2.2.2.2.2 z2 hz2 F2 hF2mem
  have hf3 := hF3.2.2.2.2 z3 hz3 F3 hF3mem
  have hFs2 x : ENNReal.ofReal _ ≤ S := ENNReal.ofReal_le_ofReal
    ((le_abs_self _).trans ((hf2.2.1 x).2.trans (by simp)))
  have hFs3 x : ENNReal.ofReal _ ≤ S := ENNReal.ofReal_le_ofReal
    ((le_abs_self _).trans ((hf3.2.1 x).2.trans (by simp)))
  have ha2  := (sub_pos.mpr (hε2 α2 hα2mem)).le
  have ha3  := (sub_pos.mpr (hε3 α3 hα3mem)).le
  have ht := separatedTail_joint_tail_le_of_mixed_moment (P := P) (B := Bfinal) (localSingularMass_aemeasurable (P := P) (X := X) (γ := γ) (M := M) (F := F2) z2 hX hγ hγ2 hM hf2.1 α2) (localSingularMass_aemeasurable (P := P) (X := X) (γ := γ) (M := M) (F := F3) z3 hX hγ hγ2 hM hf3.1 α3) ha2 ha3 (ENNReal.mul_lt_top
(ENNReal.rpow_ne_top_of_nonneg (by positivity) hS).lt_top hB).ne (by
      have ha2T :  reflectionExponent γ α2 - ε  ≤ T :=  by
                                                          grind [separatedTail_reflectionExponent_lt_bulk] 
      have ha3T :  reflectionExponent γ α3 - ε  ≤ T :=  by
                                                            grind [separatedTail_reflectionExponent_lt_bulk] 
      have hS1 : 1 ≤ S :=  by grind [ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal, le_max_right] 
      have hB  :=  hbound z2 hz2 z3 hz3 α2 hα2mem α3 hα3mem 
      exact LE.le.trans (by
              apply lintegral_mono
              intro ω
              exact mul_le_mul' (ENNReal.rpow_le_rpow (separatedTail_localSingularMass_le (S := S) ω M F2 z2 γ α2 hS hFs2) ha2)
                (ENNReal.rpow_le_rpow (separatedTail_localSingularMass_le (S := S) ω M F3 z3 γ α3 hS hFs3) ha3)) (Eq.trans_le (by
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ ha2, ENNReal.mul_rpow_of_nonneg _ _ ha3]
    rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (add_nonneg ha2 ha3) hS)]
    apply lintegral_congr
    intro ω
    rw [ENNReal.rpow_add _ _ (ne_of_gt (lt_of_lt_of_le zero_lt_one hS1)) hS]
    ac_rfl) (mul_le_mul' (ENNReal.rpow_le_rpow_of_exponent_le hS1
    (by linarith)) hB))) u v (by linarith) (by linarith)
  have he2 : -(reflectionExponent γ α2-ε) = -reflectionExponent γ α2+ε := by ring
  have he3 : -(reflectionExponent γ α3-ε) = -reflectionExponent γ α3+ε := by ring
  simp_all

end DOZZ.Proofs
