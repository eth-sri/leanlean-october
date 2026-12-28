module

public import DOZZ.Statements.Complex.ComplexPolydisc
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Distributions NNReal ENNReal

namespace DOZZ.Proofs

variable {G : ℝ → ℝ} {Ω : Type*} (hG : Antitone G) (hG0 : ∀ x, 0 ≤ G x) {ι : Type*}
  [MeasurableSpace Ω] (c : ℝ) {B : ℝ} [Fintype ι] {P : Measure Ω} {Z : Ω → ι → ℝ} (hc : 0 < c)
  (hZ : IsCenteredJointlyGaussian P Z) (a : ι → ℝ) (i : ι) (γ : ℝ)

include hZ

/-- A coordinate of a centered jointly Gaussian vector has the centered Gaussian law whose
variance is its covariance-form diagonal. -/
theorem coordinate_mean_variance :
    ∃ v , P.map (fun ω => Z ω i) = gaussianReal 0 v ∧
       ∫ ω, Z ω i ∂P  = 0 ∧ gaussianVariance P (fun ω => Z ω i) = v := by
  classical
  obtain ⟨v, hmap⟩ :=  show ∃ v , P.map (fun ω => Z ω i) = gaussianReal (0 : ℝ) v by
      classical
      let e : ι → ℝ := Pi.single i (1 : ℝ)
      obtain ⟨v, hv⟩ := (hZ.2.2 e).2
      simp_all [e, Pi.single_apply] 
  let Zi (ω : Ω) := Z ω i
  have hZi  := hZ.2.1 i
  have hmean :  ∫ ω, Zi ω ∂P  = 0 := by
    calc
      _ = ∫ x, x ∂P.map Zi := (integral_map hZi (by fun_prop)).symm
      _ = 0 := by rw [hmap, integral_id_gaussianReal]
  have hvarMap : Var[id; P.map Zi] = Var[Zi; P] := variance_map   
                                                     aemeasurable_id  hZi 
  have hvarP : Var[Zi; P] = (v : ℝ) := by
    change P.map Zi = _ at hmap
    simp_all
  grind [gaussianVariance, gaussianCovariance, variance_eq_integral]

/-- Each coordinate Wick exponential is integrable and has expectation one. -/
theorem wick_exponential_integrable_expectation :
    Integrable (fun ω => Real.exp (γ * Z ω i - γ ^ 2 / 2 *
      gaussianVariance P  fun ω => Z ω i )) P ∧
       ∫ ω, Real.exp (γ * Z ω i - γ ^ 2 / 2 *
        gaussianVariance P  fun ω => Z ω i ) ∂P  = 1 := by
  obtain ⟨v, hmap, _, hvar⟩ := coordinate_mean_variance hZ i
  let Zi (ω : Ω) := Z ω i
  have hZi  := hZ.2.1 i
  have hExpMap : Integrable (fun x  => Real.exp (γ * x)) (P.map Zi) := by
    rw [hmap]
    exact integrable_exp_mul_gaussianReal γ
  refine ⟨by
      convert (show Integrable _ P by
          simpa only [Function.comp_def] using
            (integrable_map_measure hExpMap.aestronglyMeasurable hZi).mp hExpMap).const_mul (Real.exp (-(γ ^ 2 / 2 * gaussianVariance P Zi))) using 1
      ext ω
      rw [show γ * Zi ω - γ ^ 2 / 2 * gaussianVariance .. =
        -(γ ^ 2 / 2 * gaussianVariance ..) + γ * Zi ω by ring, Real.exp_add], ?_⟩
  calc
    _
        = ∫ ω, Real.exp (γ * Zi ω) *
            Real.exp (-(γ ^ 2 / 2 * gaussianVariance P Zi)) ∂P := by
          apply integral_congr_ae
          filter_upwards [] with ω
          rw [show γ * Zi ω - γ ^ 2 / 2 * gaussianVariance P Zi =
            -(γ ^ 2 / 2 * gaussianVariance ..) + γ * Zi ω by ring, ← Real.exp_add]
          ring_nf
    _ = Real.exp (v * γ ^ 2 / 2 - γ ^ 2 / 2 * v) := (integral_mul_const _ _).trans (by
          rw [show (∫ ω, Real.exp _ ∂P) =
      Real.exp (v * γ ^ 2 / 2) by
              exact rfl.trans ((congrFun (mgf_id_map hZi) γ).symm.trans (by
          simp [hmap, mgf_id_gaussianReal])), hvar, ← Real.exp_add]
          rfl)
    _ = 1 := by grind [Real.exp_zero]

/-- The normalized exponential also has extended expectation one. This is the pointwise
Tonelli input for the intensity of a finite-cutoff chaos measure. -/
theorem wick_exponential_lintegral_expectation :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (γ * Z ω i - γ ^ 2 / 2 *
      gaussianVariance P  fun ω => Z ω i )) ∂P = 1 := by
  have h := wick_exponential_integrable_expectation hZ i γ
  rw [← ofReal_integral_eq_lintegral_ofReal h.1
    (ae_of_all _ fun ω => Real.exp_nonneg _), h.2]
  simp

/-- The normalized exponential at each coordinate has expectation one, so a finite chaos sum has
the deterministic first moment given by its total weight. -/
theorem finiteChaosMass_integral :
    Integrable (fun ω => finiteChaosMass P Z a γ ω) P ∧
       ∫ ω, finiteChaosMass P Z a γ ω ∂P  = ∑ i, a i := by
  classical
  let term : ι → Ω → ℝ := fun i ω => a i * Real.exp
    (γ * Z ω i - γ ^ 2 / 2 * gaussianVariance P fun ω => Z ω i)
  have hterm i : Integrable (term i) P := by
    have h := (wick_exponential_integrable_expectation hZ i γ).1
    fun_prop
  have hsumInt : Integrable (fun ω => ∑ i, term i ω) P := by
    fun_prop
  have hmass : finiteChaosMass P Z a γ = fun ω => ∑ i, term i ω := by
    rfl
  refine ⟨hmass ▸ hsumInt, ?_⟩
  rw [hmass, integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [show _ = fun ω => _ from rfl,
      integral_const_mul, (wick_exponential_integrable_expectation hZ ..).2]
    simp
  fun_prop

omit hZ

include hc in
/-- A Gaussian tail estimate for large scales. -/
theorem quadRec_gaussian_tail {A Z : ℝ} (hZ : 1 ≤ Z) (hAZ : 4 * A / c ≤ Z) :
    A * Real.exp (-(c / 2) * Z ^ 2) ≤ 1 / 2 := by
  have h1  := (div_le_iff₀ hc).1 hAZ
  have h2 : Z ≤ Z ^ 2 := by nlinarith
  have h3  := mul_le_mul_of_nonneg_left h2 (by positivity)
  have h4 : c / 2 * Z ^ 2 ≤ Real.exp (c / 2 * Z ^ 2) := by
    grind [Real.add_one_le_exp]
  have h5 : A ≤ 1 / 2 * Real.exp (c / 2 * Z ^ 2) := by linarith
  simp_all [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]

include hG hG0

/-- The inductive core: if the bound `G x ≤ exp (-d * x ^ β)` holds on `[Y, Z]` with `Y = k * Z`,
and the error terms are absorbed beyond `Z`, then it propagates to all `x ≥ Y`. -/
theorem quadRec_core (A : ℝ) {k : ℝ} (β : ℝ) {d h : ℝ} (ℓ : ℝ) {Y Z : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (hβ : 0 ≤ β) (hd : 0 < d) (hh : 0 < h) (hkβ : 2 * k ^ β = 1 + h) (hB : B * Real.exp (-ℓ) ≤ 1 / 2) (hB0 : 0 ≤ B) (hY : 0 < Y) (hYZ : k * Z = Y) (hrec : ∀ x, Y ≤ x → G x ≤ A * Real.exp (-c * x ^ 2) + B * G (k * x) ^ 2) (hGY : G Y ≤ Real.exp (-d * Z ^ β)) (hℓ : ℓ ≤ h * d * Z ^ β) (hgauss : ∀ x, Z ≤ x → A * Real.exp (-c * x ^ 2) ≤ 1 / 2 * Real.exp (-d * x ^ β)) :
    ∀ x, Y ≤ x → G x ≤ Real.exp (-d * x ^ β) := by
  have hZ0 : 0 < Z := by
    nlinarith
  have hbase x : Y ≤ x → x ≤ Z → G x ≤ Real.exp (-d * x ^ β) := by
    intro hYx hxZ
    have h2  := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hY.le.trans hYx) hxZ hβ) hd.le
    exact (hG hYx).trans (hGY.trans (Real.exp_le_exp.2 (by linarith)))
  intro x hx
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (x / Z) ((one_lt_inv₀ hk0).2 hk1)
  refine (show ∀ n : ℕ, ∀ x, Y ≤ x → x ≤ Z * k⁻¹ ^ n → G x ≤ Real.exp (-d * x ^ β) by
      intro n
      induction n with
      | zero =>
        intro x hYx hxZ
        apply hbase <;> grind
      | succ n ih =>
        intro x hYx hxZ
        by_cases hZx : x ≤ Z
        · exact hbase x hYx hZx
        · have hZx'  := (not_le.1 hZx).le
          refine (show ∀ x, Z ≤ x → G (k * x) ≤ Real.exp (-d * (k * x) ^ β) →
      G x ≤ Real.exp (-d * x ^ β) by
              intro x hZx hGkx
              have hYx  := (show Y ≤ Z by
                  grind [mul_le_of_le_one_left]).trans hZx
              have h2  :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hG0 _) hGkx 2) hB0
              have h3 : B * Real.exp (-d * (k * x) ^ β) ^ 2 ≤ 1 / 2 * Real.exp (-d * x ^ β) := by
                  have h1 : Real.exp (-d * (k * x) ^ β) ^ 2 =
                      Real.exp (-d * x ^ β) * Real.exp (-(h * d * x ^ β)) := by
                    rw [Real.mul_rpow hk0.le (hZ0.le.trans hZx), pow_two, ← Real.exp_add, ← Real.exp_add]
                    grind
                  have h2 : Real.exp (-(h * d * x ^ β)) ≤ Real.exp (-ℓ) := by
                    apply Real.exp_le_exp.2
                    have  :=
                      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hZ0.le hZx hβ) (mul_nonneg hh.le hd.le)
                    linarith
                  calc _ ≤ B * (Real.exp (-d * x ^ β) * Real.exp (-ℓ)) := Eq.trans_le (by grind) (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (Real.exp_nonneg _)) hB0)
                    _ ≤ 1 / 2 * Real.exp (-d * x ^ β) := Eq.trans_le (by ring) (mul_le_mul_of_nonneg_right hB (Real.exp_nonneg _))
              grind) x hZx' (ih (k * x) ?_ ((mul_le_mul_of_nonneg_left hxZ hk0.le).trans_eq (by
                                                rw [pow_succ]
                                                field_simp)))
          grind [mul_le_mul_of_nonneg_left]) n x hx ?_
  have := (div_lt_iff₀ hZ0).1 hn
  linarith

include hc

/-- A quadratic recursion with a Gaussian error term and contraction ratio above one half
upgrades decay to zero into stretched-exponential decay. -/
theorem quadRec_stretched_exp (hlim : Tendsto G atTop (𝓝 0)) {κ c₀ A x₀ : ℝ} (hκ : 1 / 2 < κ) (hκ1 : κ < 1) (hA : 0 ≤ A) (hB : 0 < B) (hrec : ∀ x, x₀ ≤ x → G x ≤ A * Real.exp (-c * x ^ 2) + B * G (κ * x - c₀) ^ 2) :
    ∃ C d β : ℝ, 0 < d ∧ 1 < β ∧ ∀ x, 0 ≤ x → G x ≤ C * Real.exp (-d * x ^ β) := by
  -- an intermediate contraction ratio `k` with `1 / 2 < k < κ`
  obtain ⟨k, hk_lo, hk_hi⟩ : ∃ k , 1 / 2 < k ∧ k < κ :=
    ⟨(κ + 1 / 2) / 2, by linarith, by linarith⟩
  have hk1  := lt_trans hk_hi hκ1
  obtain ⟨β, hβ1, hβ2, hβk⟩ := (show ∃ β : ℝ, 1 < β ∧ β < 2 ∧ 1 < 2 * k ^ β by
      have hk0 : 0 < k := lt_trans (by norm_num) hk_lo
      have hcont : ContinuousAt (fun β : ℝ => 2 * k ^ β) 1 :=
        continuousAt_const.mul (Real.continuousAt_const_rpow hk0.ne')
      have h1 : ∀ᶠ β in 𝓝 (1 : ℝ), 1 < 2 * k ^ β := by
        refine hcont.eventually (lt_mem_nhds ?_)
        simp
        linarith
      have h2 : ∀ᶠ β in 𝓝 (1 : ℝ), β < 2 := eventually_lt_nhds (by norm_num)
      have h3 : ∀ᶠ β in 𝓝[>] (1 : ℝ), _ ∧ 1 < β :=
        ((h1.and h2).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
      grind [h3.exists])
  obtain ⟨h, hh_def⟩ : ∃ h , h = 2 * k ^ β - 1 := ⟨_, rfl⟩
  have hh : 0 < h := by linarith
  obtain ⟨ℓ, hℓ_def⟩ : ∃ ℓ , ℓ = max 1 (2 * B) := ⟨_, rfl⟩
  have hℓ2B  := hℓ_def ▸ le_max_right _ _
  obtain ⟨Y, ⟨hY1, hY2, hY3, hY4⟩, hGY⟩ := (show ∀ᶠ Y in atTop,
      (max x₀ (|c₀| / (κ - k)) ≤ Y ∧ 1 ≤ Y ∧ 2 * ℓ / (c * h) ≤ Y ∧ 4 * A / c ≤ Y) ∧
        G Y < Real.exp (-(ℓ / h)) by
      refine Eventually.and ?_ (hlim.eventually (eventually_lt_nhds (Real.exp_pos _)))
      exact (eventually_ge_atTop _).and ((eventually_ge_atTop _).and
        ((eventually_ge_atTop _).and (eventually_ge_atTop _)))).exists
  obtain ⟨Z, hYZ⟩ : ∃ Z , k * Z = Y := ⟨Y / k, by field_simp⟩
  have hZ0 : 0 < Z := by
    nlinarith
  have hYZ' : Y ≤ Z := by
    grind [mul_le_of_le_one_left]
  have hZ1  := hY2.trans hYZ'
  have hZβ0  := Real.rpow_pos_of_pos hZ0 β
  obtain ⟨d, hd_def⟩ : ∃ d , d = ℓ / (h * Z ^ β) := ⟨_, rfl⟩
  have hd : 0 < d := hd_def ▸ div_pos (by linarith) (by positivity)
  have hcore := quadRec_core hG hG0 c A β ℓ (by positivity) hk1 (by linarith) hd hh (by grind) (by
      have h1 : _ ≤ _ := Real.add_one_le_exp ℓ
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos ℓ)]
      linarith) hB.le (by positivity) hYZ (fun x hx => (show ∀ x, max x₀ (|c₀| / (κ - k)) ≤ x → G x ≤ A * Real.exp (-c * x ^ 2) + B * G (k * x) ^ 2 by
      intro x hx
      have hxc  := (le_max_right _ _).trans hx
      have hκk  := sub_pos.2 hk_hi
      have hc₀ : c₀ ≤ (κ - k) * x := by
        have h1  := (div_le_iff₀ hκk).1 hxc
        grind
      have hle : k * x ≤ κ * x - c₀ := by linarith
      have h1  := hG hle
      have h2  := pow_le_pow_left₀ (hG0 _) h1 2
      have h3  := mul_le_mul_of_nonneg_left h2 hB.le
      grind) x (hY1.trans hx)) (by
      grind) (by
      grind [mul_assoc]) fun x hx =>
  (by
      have hβ  := hβ2.le
      have hdc : d ≤ c / 2 := (by
have h2ℓ  := (div_le_iff₀ (by positivity)).1 hY3
have h3  :=
mul_le_mul_of_nonneg_right (hYZ'.trans (Real.self_le_rpow_of_one_le hZ1 hβ1.le)) (mul_pos hc hh).le
rw [hd_def, div_le_iff₀ (mul_pos hh hZβ0)]
linarith)
      have hAZ  := (quadRec_gaussian_tail c hc hZ1 (hY4.trans hYZ'))
      have hx1  := hZ1.trans hx
      have hZ0  := zero_le_one.trans hZ1
      have h1 : x ^ β ≤ x ^ 2 := by
        have := Real.rpow_le_rpow_of_exponent_le hx1 hβ
        rwa [Real.rpow_two] at this
      have hx2  := sq_nonneg x
      have h2  :=
        (mul_le_mul_of_nonneg_left h1 hd.le).trans (mul_le_mul_of_nonneg_right hdc hx2)
      have h3  := pow_le_pow_left₀ hZ0 hx 2
      have hc  := hd.le.trans hdc
      have h3'  := mul_le_mul_of_nonneg_left h3 hc
      have h4 : Real.exp (-c * x ^ 2) ≤
          Real.exp (-(c / 2) * Z ^ 2) * Real.exp (-d * x ^ β) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.2
        linarith
      exact (mul_le_mul_of_nonneg_left h4 hA).trans (Eq.trans_le (by ring) (mul_le_mul_of_nonneg_right hAZ (Real.exp_nonneg _))))
  -- the constant `C`
  refine ⟨max 1 (G 0 * Real.exp (d * Y ^ β)), d, β, hd, hβ1, ?_⟩
  intro x hx
  by_cases hxY : Y ≤ x
  · exact (hcore x hxY).trans ((one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right (by simp) (Real.exp_nonneg _)))
  · have h1 : _ ≤ Y ^ β := Real.rpow_le_rpow hx (by linarith) (by linarith)
    have h2  := mul_le_mul_of_nonneg_left h1 hd.le
    have h4 : G 0 * Real.exp _ ≤ max 1 (_ * Real.exp (d * Y ^ β)) :=
      le_max_right _ _
    exact (hG hx).trans ((show G 0 = (G 0 * Real.exp _) * Real.exp _ by rw [mul_assoc, ← Real.exp_add, show d * Y ^ β + -d * Y ^ β = 0 by ring, Real.exp_zero, mul_one]).trans_le (mul_le_mul h4 (Real.exp_le_exp.2 (by linarith)) (Real.exp_nonneg _)
(by positivity)))

omit hc hG hG0

/-- Every real exponential of a finite linear form of a centered jointly Gaussian family is
integrable. -/
theorem centeredJointlyGaussian_linear_exp_integrable (hZ : DOZZ.IsCenteredJointlyGaussian P Z) (t : ℝ) :
    Integrable (fun ω => Real.exp (t * ∑ i, a i * Z ω i)) P := by
  obtain ⟨hLmem, ⟨v, hLmap⟩⟩ := hZ.2.2 a
  let L (ω : Ω) := ∑ i, a i * Z ω i
  have hExpMap : Integrable (fun x  => Real.exp (t * x)) (P.map L) := by
    rw [show P.map L = gaussianReal .. by assumption]
    exact integrable_exp_mul_gaussianReal t
  exact (integrable_map_measure hExpMap.aestronglyMeasurable (by exact hLmem.aemeasurable)).mp hExpMap

/-- The exponential of a weighted sum of absolute Gaussian coordinates is integrable.
The proof dominates it by the finite sum over all sign choices of Gaussian linear exponentials. -/
theorem centeredJointlyGaussian_abs_linear_exp_integrable [DecidableEq ι] (hZ : DOZZ.IsCenteredJointlyGaussian P Z) (c : ι → ℝ) :
    Integrable (fun ω => Real.exp (∑ i, c i * |Z ω i|)) P := by
  classical
  let G (s : ι → Bool) (ω : Ω) := Real.exp (∑ i, (if s i then c i else -c i) * Z ω i)
  have hG s : Integrable (G s) P := by
    simpa [G] using centeredJointlyGaussian_linear_exp_integrable (fun i => if s i then c i else -c i) hZ 1
  have hpoint ω : Real.exp (∑ i, c i * |Z ω i|) ≤ ∑ s : ι → Bool, G s ω := by
    let sω (i : ι) := decide (0 ≤ Z ω i)
    have hlinear : (∑ i, c i * |Z ω i|) =
        ∑ i, (if sω i then c i else -c i) * Z ω i := by
      apply Finset.sum_congr rfl
      intro i hi
      by_cases h : 0 ≤ Z ω i
      · simp [sω, h]
      grind
    calc
      _ =
          Real.exp (∑ i, (if sω i then c i else -c i) * Z ω i) := by grind
      _ ≤ _ := Eq.trans_le (by rfl) (Finset.single_le_sum
       
      (fun s hs => Real.exp_nonneg _) (Finset.mem_univ sω))
  have hterm i  := (continuous_abs.comp_aestronglyMeasurable
                                (hZ.2.1 i).aestronglyMeasurable).const_mul (c i)
  have hpointNorm ω :
      ‖Real.exp (∑ i, c i * |Z ω i|)‖ ≤ ∑ s : ι → Bool, G s ω := by
    simp_all
  exact (show Integrable _ P by fun_prop).mono' (by fun_prop) (ae_of_all P hpointNorm)

/-- A Gaussian coordinate times an exponential of a weighted absolute-coordinate sum is
integrable. This is the uniform derivative envelope for smooth interpolation tests. -/
theorem centeredJointlyGaussian_coordinate_mul_abs_linear_exp_integrable [DecidableEq ι] (hZ : DOZZ.IsCenteredJointlyGaussian P Z) (c : ι → ℝ) :
    Integrable (fun ω => Z ω i * Real.exp (∑ j, c j * |Z ω j|)) P := by
  have hArg : AEStronglyMeasurable
      (fun ω => ∑ j, c j * |Z ω j|) P := by
    have hterm j : AEStronglyMeasurable
        (fun ω => c j * |_|) P := (continuous_abs.comp_aestronglyMeasurable
                                  (hZ.2.1 j).aestronglyMeasurable).const_mul _
    fun_prop
  have hExpSq : Integrable
      (fun ω => Real.exp (2 * ∑ j, c j * |Z ω j|)) P := by
    have hdouble := centeredJointlyGaussian_abs_linear_exp_integrable hZ fun j => 2 * c j
    have hsum ω :
        (∑ j, 2 * c j * |Z ω j|) = 2 * ∑ j, c j * |Z ω j| := by
      rw [Finset.mul_sum]
      ring_nf
    measurability
  have hHolder : ENNReal.HolderTriple 2 2 1 := ⟨by
    simpa using ENNReal.inv_two_add_inv_two⟩
  have hprod := (show MemLp _ 2 P by
      obtain ⟨hmem, _⟩ := hZ.2.2 fun j => if j = i then 1 else 0
      measurability).mul (by
      apply (memLp_two_iff_integrable_sq (Real.continuous_exp.comp_aestronglyMeasurable hArg)).2
      have hsq ω :
          Real.exp (∑ j, c j * |Z ω j|) ^ 2 =
            Real.exp (2 * ∑ j, c j * |Z ω j|) := by
        rw [pow_two, ← Real.exp_add]
        ring_nf
      measurability) (hpqr := hHolder)
  exact memLp_one_iff_integrable.mp (by assumption)

end DOZZ.Proofs
