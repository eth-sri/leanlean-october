module

public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace RoughRegime.Cauchy
section
open Complex Metric
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- A Banach-valued first derivative Cauchy estimate obtained on complex lines. -/
theorem norm_fderiv_le_div (f : E → F) (hf : Differentiable ℂ f)
    (x R A) (hR : 0 < R)
    (hbound : ∀ y ∈ closedBall x R, ‖f y‖ ≤ A) :
    ‖fderiv ℂ f x‖ ≤ A / R := by
  apply ContinuousLinearMap.opNorm_le_bound _ (div_nonneg ((norm_nonneg _).trans (hbound x (mem_closedBall_self hR.le))) hR.le)
  intro v
  by_cases hv : v = 0
  · simp_all
  let g : ℂ → F := fun z => f (x + z • v)
  have hg : Differentiable ℂ g := by
    fun_prop
  have hd : deriv g 0 = fderiv ℂ f x v := by
    have hline : HasDerivAt (fun z : ℂ => x + z • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add x
    have hfx : HasFDerivAt f (fderiv ℂ f x) (x + (0 : ℂ) • v) := by
      simpa using (hf x).hasFDerivAt
    exact (hfx.comp_hasDerivAt 0 hline).deriv
  have hc : ‖deriv g 0‖ ≤ A / (R / ‖v‖) := by
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (div_pos hR (norm_pos_iff.mpr hv)) hg.diffContOnCl
    intro z hz
    apply hbound
    rw [mem_closedBall, dist_eq_norm]
    rw [add_sub_cancel_left, norm_smul]
    simp_all
  rw [hd] at hc
  convert hc using 1
  field_simp

/-- Iterating the first derivative estimate on equal-width nested balls. -/
theorem iteratedFDeriv_closedBall_aux {E F : Type u}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (n : ℕ) (f : E → F) (hf : AnalyticOnNhd ℂ f Set.univ)
    (x δ A) (hδ : 0 < δ)
    (hbound : ∀ y ∈ closedBall x (n * δ), ‖f y‖ ≤ A) :
    ‖iteratedFDeriv ℂ n f x‖ ≤ A / δ ^ n := by
  induction n generalizing F A with
  | zero =>
    simp_all
  | succ n ih =>
    have hdiff : Differentiable ℂ f := fun y => (hf y (Set.mem_univ y)).differentiableAt
    have h := ih (A := A / δ) (fderiv ℂ f) hf.fderiv (by
      intro y hy
      apply norm_fderiv_le_div f hdiff y δ A hδ
      intro z hz
      apply hbound
      rw [mem_closedBall] at *
      have htri := dist_triangle z y x
      grind)
    rw [norm_iteratedFDeriv_fderiv] at h
    convert h using 1
    ring

end

end RoughRegime.Cauchy

namespace RoughRegime.Upper
section
open Complex
/-- The complete cosine generating series, with its constant term corrected to one. -/
def cosineKernel (q : ℂ) (t) :=
  2 * ∑' k : ℕ, q ^ k * Real.cos (k * t) - 1

lemma cosine_geometric_hasSum (q t) (hq : ‖q‖ < 1) :
    HasSum (fun k : ℕ => q ^ k * (Real.cos (k * t) : ℂ))
      (((1 - q * Complex.exp (t * I))⁻¹ +
        (1 - q * Complex.exp (-t * I))⁻¹) / 2) := by
  have ha : ‖q * Complex.exp (t * I)‖ < 1 := by
    simp_all
  have hb : ‖q * Complex.exp (-t * I)‖ < 1 := by
    simpa [← Complex.ofReal_neg] using hq
  convert ((hasSum_geometric_of_norm_lt_one ha).add
    (hasSum_geometric_of_norm_lt_one hb)).div_const 2 using 1
  ext k
  rw [Complex.ofReal_cos, Complex.cos, mul_pow, mul_pow,
    ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  push_cast
  ring

/-- The midpoint, half-width, geometric mean, and convergence ratio of the paper. -/
def intervalCenter (lo hi : ℝ) := (hi + lo) / 2
def intervalHalfWidth (lo hi : ℝ) := (hi - lo) / 2
def intervalGeometricMean (lo hi) := Real.sqrt (lo * hi)
def intervalRho (lo hi) :=
  (Real.sqrt hi - Real.sqrt lo) / (Real.sqrt hi + Real.sqrt lo)

lemma intervalRho_pos (lo hi) (hlo : 0 < lo) (hlt : lo < hi) :
    0 < intervalRho lo hi := by
  exact div_pos (sub_pos.mpr (by gcongr))
    (by positivity)

lemma intervalRho_lt_one (lo hi) (hlo : 0 < lo) (hlt : lo < hi) :
    intervalRho lo hi < 1 := by
  have hu := Real.sqrt_pos.mpr hlo
  apply (div_lt_one (by positivity)).mpr
  linarith

/-- The normalized reciprocal cosine series in Lemma 4, without any assumed series identity. -/
theorem interval_reciprocal_angular (lo hi t) (hlo : 0 < lo) (hlt : lo < hi) :
    cosineKernel (-intervalRho lo hi) t =
      intervalGeometricMean lo hi /
        (intervalCenter lo hi + intervalHalfWidth lo hi * Real.cos t : ℝ) := by
  let ρ := intervalRho lo hi
  have hρ := intervalRho_pos lo hi hlo hlt
  have hρ1 := intervalRho_lt_one lo hi hlo hlt
  have hn : (1 - intervalRho lo hi ^ 2) * intervalCenter lo hi =
    intervalGeometricMean lo hi * (1 + intervalRho lo hi ^ 2) ∧
  (1 - intervalRho lo hi ^ 2) * intervalHalfWidth lo hi =
    2 * intervalRho lo hi * intervalGeometricMean lo hi := by
    unfold intervalRho intervalCenter intervalHalfWidth intervalGeometricMean
    rw [Real.sqrt_mul hlo.le]
    grind
  have hnonzero := ne_of_gt ((by
    have hc := Real.neg_one_le_cos t
    unfold intervalCenter intervalHalfWidth at *
    nlinarith : 0 < intervalCenter lo hi + intervalHalfWidth lo hi * Real.cos t))
  have hden :
      (1 - 2 * -ρ * Real.cos t + (-ρ) ^ 2) *
      intervalGeometricMean lo hi =
      (1 - (-(ρ : ℂ)) ^ 2) *
      (intervalCenter lo hi + intervalHalfWidth lo hi * Real.cos t : ℝ) := by
    exact_mod_cast by
      grind
  have cosineKernel_eq (q) (hq : ‖q‖ < 1) : cosineKernel q t =
    (1 - q ^ 2) / (1 - 2 * q * Real.cos t + q ^ 2) := by
    let E := Complex.exp (t * I)
    let F := Complex.exp (-t * I)
    have hEF : E * F = 1 := by
      rw [← Complex.exp_add]
      simp
    have hsum : E + F = 2 * Real.cos t := by
      rw [Complex.ofReal_cos, Complex.cos]
      ring
    have hE : 1 - q * E ≠ 0 := by
      intro h
      have : q * E = 1 := by grind
      have hnorm : ‖q * E‖ < 1 := by simpa [E] using hq
      simp_all
    have hF : 1 - q * F ≠ 0 := by
      intro h
      have : q * F = 1 := by grind
      have hnorm : ‖q * F‖ < 1 := by
        unfold F
        simpa [← Complex.ofReal_neg] using hq
      simp_all
    rw [cosineKernel, (cosine_geometric_hasSum q t hq).tsum_eq]
    grind
  rw [cosineKernel_eq _ (by simpa [ρ, abs_of_pos hρ] using hρ1)]
  apply (div_eq_div_iff (by
    have hA : 1 - ρ ^ 2 ≠ 0 := by nlinarith
    intro hz
    rw [hz, zero_mul] at hden
    have : (1 - (-(ρ : ℂ)) ^ 2) *
      (intervalCenter lo hi + intervalHalfWidth lo hi * Real.cos t : ℝ) ≠ 0 :=
      mul_ne_zero (by
      simpa using by exact_mod_cast hA) (by exact_mod_cast hnonzero)
    tauto) (by exact_mod_cast hnonzero)).mpr
  grind

open MeasureTheory ProbabilityTheory

/-- Ordered, distinct-sample lift of one monomial. The denominator is exactly `(n)_q`. -/
def monomialLift {Ω : Type*} (σ : Fin q → Fin p)
    (X : Fin n → Ω → Fin p → ℝ) (ω) :=
  (n.descFactorial q : ℝ)⁻¹ *
    ∑ e : Fin q ↪ Fin n, ∏ i : Fin q, X (e i) ω (σ i)

/-- The Chebyshev series of Lemma 4; index `k + 1` enumerates the positive integers. -/
def reciprocalSeries (lo hi) (z : ℂ) (x) :=
  1 + 2 * ∑' k : ℕ,
    (-intervalRho lo hi * z) ^ (k + 1) *
      (Polynomial.Chebyshev.T ℝ (k + 1 : ℕ)).eval
        ((x - intervalCenter lo hi) / intervalHalfWidth lo hi)

lemma reciprocalSeries_eq_cosineKernel (lo hi x z t)
    (hrep : (x - intervalCenter lo hi) / intervalHalfWidth lo hi = Real.cos t)
    (hq : ‖-(intervalRho lo hi : ℂ) * z‖ < 1) :
    reciprocalSeries lo hi z x = cosineKernel (-intervalRho lo hi * z) t := by
  let q := -intervalRho lo hi * z
  have heval k :
      (Polynomial.Chebyshev.T ℝ (k + 1 : ℕ)).eval (Real.cos t) =
        Real.cos ((k + 1 : ℕ) * t) := by
    simp
  unfold reciprocalSeries cosineKernel
  rw [hrep]
  simp_rw [heval]
  rw [((cosine_geometric_hasSum q t hq).summable).tsum_eq_zero_add]
  simp only [pow_zero, Nat.cast_zero, zero_mul, Real.cos_zero, Complex.ofReal_one, mul_one]
  ring

lemma interval_argument_mem (lo hi x) (hlo : 0 < lo) (hlt : lo < hi)
    (hx : x ∈ Set.Icc lo hi) :
    (x - intervalCenter lo hi) / intervalHalfWidth lo hi ∈ Set.Icc (-1) 1 := by
  have hd : 0 < intervalHalfWidth lo hi := by unfold intervalHalfWidth; positivity
  constructor
  · apply (le_div_iff₀ hd).mpr
    unfold intervalCenter intervalHalfWidth
    grind
  · apply (div_le_iff₀ hd).mpr
    unfold intervalCenter intervalHalfWidth
    grind

/-- Slots of an exponent vector: variable `i` occurs `α i` times. -/
def ExponentSlots (α : Fin p →₀ ℕ) := Σ i, Fin (α i)

instance {p : ℕ} (α : Fin p →₀ ℕ) : Fintype (ExponentSlots α) := by
  unfold ExponentSlots
  infer_instance

/-- A fixed ordering of the factors of a monomial. -/
def exponentCoordinates (α : Fin p →₀ ℕ) :
    Fin (Fintype.card (ExponentSlots α)) → Fin p :=
  fun j => ((Fintype.equivFin _).symm j).1

/-- The polynomial lift, explicitly replacing each monomial by its distinct-sample statistic. -/
def polynomialLift (F : MvPolynomial _ ℝ)
    (X : Fin n → Ω → Fin p → ℝ) (ω) :=
  ∑ α ∈ F.support, F.coeff α * monomialLift (exponentCoordinates α) X ω

lemma chebyshev_abs_le_one (y) (hy : y ∈ Set.Icc (-1) 1) (k) :
    |(Polynomial.Chebyshev.T ℝ (k : ℕ)).eval y| ≤ 1 := by
  rw [← Real.cos_arccos hy.1 hy.2, Polynomial.Chebyshev.T_real_cos]
  exact Real.abs_cos_le_one _

end

end RoughRegime.Upper

namespace RoughRegime.PolynomialDerivatives
def monomial (σ : Fin q → Fin p) (x : Fin p → ℝ) := ∏ i, x (σ i)

def slotMap (σ : Fin q → Fin p) : (Fin p → ℝ) →L[ℝ] Fin q → ℝ :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (σ i)

@[simp] theorem slotMap_apply (σ) (x : Fin p → ℝ) (i : Fin q) :
    slotMap σ x i = x (σ i) := rfl

theorem monomial_iteratedFDeriv (σ m) (v : Fin r → Fin p → ℝ) :
    iteratedFDeriv ℝ r (monomial σ) m v =
      ∑ a : Fin r ↪ Fin q, ∏ j : Fin q,
        if h : j ∈ Set.range a then v (a.toEquivRange.symm ⟨j, h⟩) (σ j) else m (σ j) := by
  classical
  let H := ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin q) ℝ
  have he : monomial σ = H ∘ slotMap σ := by
    rfl
  rw [he, (slotMap σ).iteratedFDeriv_comp_right H.contDiff m (le_top),
    H.iteratedFDeriv_eq]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.iteratedFDeriv, sum_apply,
    ContinuousMultilinearMap.iteratedFDerivComponent_apply, H,
    ContinuousMultilinearMap.mkPiAlgebra_apply, slotMap_apply, Pi.compRightL_apply]
  congr with a
  congr with j
  split_ifs with h
  · rcases h with ⟨k, rfl⟩
    simp
  rfl

@[fun_prop] theorem monomial_contDiff (σ : Fin q → Fin p) :
    ContDiff ℝ ⊤ (monomial σ) := by
  unfold monomial
  fun_prop

theorem monomial_iteratedFDeriv_above_degree (σ : Fin q → Fin p)
    (m v) (hr : q < r) :
    iteratedFDeriv ℝ r (monomial σ) m v = 0 := by
  classical
  let : IsEmpty (Fin r ↪ Fin q) := ⟨fun a => by
    have hc := Fintype.card_le_of_injective a a.injective
    simp at hc
    omega⟩
  simp [monomial_iteratedFDeriv]

theorem monomial_derivative_const_mul (c) (σ : Fin q → Fin p)
    (m v) :
    iteratedFDeriv ℝ r (fun x => c * monomial σ x) m v =
      c * iteratedFDeriv ℝ r (monomial σ) m v := by
  change iteratedFDeriv ℝ r (c • monomial σ) m v =
    (c • iteratedFDeriv ℝ r _ m) v
  rw [iteratedFDeriv_const_smul_apply ((monomial_contDiff σ).contDiffAt.of_le (by simp))]

theorem polynomial_eq_monomials (F : MvPolynomial (Fin p) ℝ) :
    (fun x => MvPolynomial.eval x F) =
      fun x => ∑ α ∈ F.support, F.coeff α * monomial (Upper.exponentCoordinates α) x := by
  funext x
  rw [MvPolynomial.eval_eq']
  congr with α
  rw [monomial, (by
    change ∏ j : Fin _,
      x ((Fintype.equivFin (RoughRegime.Upper.ExponentSlots α)).symm j).1 = _
    rw [Fintype.prod_equiv (Fintype.equivFin _).symm
      _
      (fun s => x s.1) (by simp)]
    unfold RoughRegime.Upper.ExponentSlots
    rw [Fintype.prod_sigma]
    simp : ∏ j, x (RoughRegime.Upper.exponentCoordinates α j) = ∏ i : Fin p, x i ^ α i)]

@[fun_prop] theorem polynomial_contDiff (F : MvPolynomial (Fin p) ℝ) :
    ContDiff ℝ ⊤ fun x => MvPolynomial.eval x F := by
  rw [polynomial_eq_monomials]
  fun_prop

theorem polynomial_iteratedFDeriv_monomial_sum (F m) (v : Fin r → Fin p → ℝ) :
    iteratedFDeriv ℝ r (fun x => MvPolynomial.eval x F) m v =
      ∑ α ∈ F.support, F.coeff α *
        iteratedFDeriv ℝ r (monomial (Upper.exponentCoordinates α)) m v := by
  rw [polynomial_eq_monomials, iteratedFDeriv_fun_sum_apply]
  · simp [monomial_derivative_const_mul]
  · intro α _
    exact (contDiff_const.mul (by fun_prop)).contDiffAt.of_le
      (by simp)

end RoughRegime.PolynomialDerivatives

namespace RoughRegime.ComplexDerivativeBridge
def complexMonomial (σ : Fin q → Fin p) (x : Fin p → ℂ) := ∏ i, x (σ i)

def complexSlotMap (σ : Fin q → Fin p) : (Fin p → ℂ) →L[ℂ] Fin q → ℂ :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (σ i)

@[simp] lemma complexSlotMap_apply (σ) (x : Fin p → ℂ) (i : Fin q) :
    complexSlotMap σ x i = x (σ i) := rfl

@[fun_prop] lemma complexMonomial_contDiff (σ : Fin q → Fin p) :
    ContDiff ℂ ⊤ (complexMonomial σ) := by unfold complexMonomial; fun_prop

lemma complexMonomial_iteratedFDeriv (σ m) (v : Fin r → Fin p → ℂ) :
    iteratedFDeriv ℂ r (complexMonomial σ) m v =
      ∑ a : Fin r ↪ Fin q, ∏ j : Fin q,
        if h : j ∈ Set.range a then v (a.toEquivRange.symm ⟨j, h⟩) (σ j) else m (σ j) := by
  classical
  let H := ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin q) ℂ
  have he : complexMonomial σ = H ∘ complexSlotMap σ := by rfl
  rw [he, (complexSlotMap σ).iteratedFDeriv_comp_right H.contDiff m
    (le_top), H.iteratedFDeriv_eq]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.iteratedFDeriv, sum_apply,
    ContinuousMultilinearMap.iteratedFDerivComponent_apply, H,
    ContinuousMultilinearMap.mkPiAlgebra_apply, complexSlotMap_apply, Pi.compRightL_apply]
  congr with a
  congr with j
  split_ifs with h
  · rcases h with ⟨k, rfl⟩
    simp
  rfl

/-- Canonical complexification of the paper's real polynomial. -/
def complexify (F : MvPolynomial (Fin p) ℝ) :=
  MvPolynomial.map Complex.ofRealHom F

lemma norm_ofReal_pi (v : Fin p → ℝ) : ‖fun j => (v j : ℂ)‖ = ‖v‖ := by
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg v)]
    intro j
    simpa using norm_le_pi_norm v j
  · rw [pi_norm_le_iff_of_nonneg (by simp)]
    intro j
    simpa using norm_le_pi_norm (fun j => (v j : ℂ)) j

/-- Actual real polynomial derivatives satisfy the source Cauchy direction bound. -/
theorem real_polynomial_derivative_bound (F m ε A) (hε : 0 < ε)
    (hbound : ∀ y, ‖y - fun j => (m j : ℂ)‖ < ε →
      ‖MvPolynomial.eval y (complexify F)‖ ≤ A)
    (hr : 0 < r) (v : Fin r → Fin p → ℝ) :
    ‖iteratedFDeriv ℝ r (fun x => MvPolynomial.eval x F) m v‖ ≤
      A * r.factorial * (Real.exp 1 / ε) ^ r * ∏ i, ‖v i‖ := by
  have polynomial_derivative_bound (x) (hbound : ∀ y, ‖y - x‖ < ε → ‖MvPolynomial.eval y (complexify F)‖ ≤ A) (v : Fin r → Fin p → ℂ) : ‖iteratedFDeriv ℂ r (fun y => MvPolynomial.eval y (complexify F)) x v‖ ≤
    A * r.factorial * (Real.exp 1 / ε) ^ r * ∏ i, ‖v i‖ := by
    have RoughRegime.Cauchy.iteratedFDeriv_direction_bound (f : (Fin p → ℂ) → ℂ) (hf : AnalyticOnNhd ℂ f Set.univ) (hbound : ∀ y ∈ Metric.ball x ε, ‖f y‖ ≤ A) : ‖iteratedFDeriv ℂ r f x v‖ ≤
      A * r.factorial * (Real.exp 1 / ε) ^ r * ∏ i, ‖v i‖ := by
      have hA : 0 ≤ A := (norm_nonneg (f x)).trans (by simp_all)
      exact (ContinuousMultilinearMap.le_opNorm _ v).trans
        (mul_le_mul_of_nonneg_right (((by
          have hnreal : 0 < (r : ℝ) := by positivity
          have hinner R (hR : 0 < R) (hRε : R < ε) :
              ‖iteratedFDeriv ℂ r f x‖ ≤ A * (r / R) ^ r := by
            have hδ := div_pos hR hnreal
            convert RoughRegime.Cauchy.iteratedFDeriv_closedBall_aux r f hf x _ A hδ (by
              intro y hy
              apply hbound
              rw [Metric.mem_closedBall] at hy
              rw [Metric.mem_ball]
              have heq : r * (R / r) = R := by field_simp
              linarith) using 1
            simp_rw [div_pow]
            field_simp
          have hc : ContinuousAt (fun R => A * (r / R) ^ r) ε := by
            fun_prop (disch := positivity)
          have hl : Filter.Tendsto _
              (nhdsWithin ε (Set.Iio ε)) _ :=
            hc.tendsto.mono_left nhdsWithin_le_nhds
          apply le_of_tendsto_of_tendsto tendsto_const_nhds hl
          filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hε),
            self_mem_nhdsWithin] with R hR hRε
          grind : ‖iteratedFDeriv ℂ r f x‖ ≤ A * (r / ε) ^ r)).trans (by
        convert mul_le_mul_of_nonneg_left ((by
          have hf : 0 < (r.factorial : ℝ) := by positivity
          have h := (div_le_iff₀ hf).mp (Real.pow_div_factorial_le_exp r (Nat.cast_nonneg r) r)
          have he : Real.exp r = Real.exp 1 ^ r := by
            simp
          grind : r ^ r ≤ r.factorial * Real.exp 1 ^ r))
          (div_nonneg hA (pow_nonneg hε.le r)) using 1 <;> rw [div_pow] <;> ring)) (by positivity))
    apply RoughRegime.Cauchy.iteratedFDeriv_direction_bound _ (AnalyticOnNhd.eval_mvPolynomial (complexify F))
    intro y hy
    exact hbound y (by simpa [dist_eq_norm] using hy)
  have hc := polynomial_derivative_bound
    _ hbound fun i j => v i j
  rw [(by
    rw [(by
      funext x
      rw [complexify, MvPolynomial.eval_map, MvPolynomial.eval₂_eq']
      have complex_exponentCoordinates_prod (α) : ∏ j, x (RoughRegime.Upper.exponentCoordinates α j) = ∏ i : Fin p, x i ^ α i := by
        change ∏ j : Fin _,
          x ((Fintype.equivFin (RoughRegime.Upper.ExponentSlots α)).symm j).1 = _
        rw [Fintype.prod_equiv (Fintype.equivFin _).symm
          _
          (fun s => x s.1) (by simp)]
        unfold RoughRegime.Upper.ExponentSlots
        rw [Fintype.prod_sigma]
        simp
      simp [complexMonomial, complex_exponentCoordinates_prod] : (fun x => MvPolynomial.eval x (complexify F)) =
      fun x => ∑ α ∈ F.support, F.coeff α *
        complexMonomial (RoughRegime.Upper.exponentCoordinates α) x), iteratedFDeriv_fun_sum_apply]
    · rw [RoughRegime.PolynomialDerivatives.polynomial_iteratedFDeriv_monomial_sum]
      simp
      congr! with α
      change iteratedFDeriv ℂ r ((F.coeff α : ℂ) • complexMonomial
        _) _ _ = _
      rw [iteratedFDeriv_const_smul_apply ((complexMonomial_contDiff _).contDiffAt.of_le (by simp)), smul_apply, smul_eq_mul, (by
        classical
        rw [complexMonomial_iteratedFDeriv, RoughRegime.PolynomialDerivatives.monomial_iteratedFDeriv]
        simp only [Complex.ofReal_sum, Complex.ofReal_prod]
        grind : iteratedFDeriv ℂ r (complexMonomial (Upper.exponentCoordinates α)) (fun j => m j)
          (fun i j => v i j) =
        iteratedFDeriv ℝ r (RoughRegime.PolynomialDerivatives.monomial (Upper.exponentCoordinates α)) m v)]
    · intro α _
      exact (contDiff_const.mul (complexMonomial_contDiff _)).contDiffAt.of_le
        (by simp) : iteratedFDeriv ℂ r (fun x => MvPolynomial.eval x (complexify F))
      (fun j => m j) (fun i j => v i j) =
    iteratedFDeriv ℝ r (fun x => MvPolynomial.eval x F) m v), Complex.norm_real] at hc
  simpa [norm_ofReal_pi] using hc

/-- The corresponding operator norm bound used in Lemma 8. -/
theorem real_polynomial_derivative_norm_bound (F m ε A) (hε : 0 < ε) (hA : 0 ≤ A)
    (hbound : ∀ y : Fin p → ℂ, ‖y - fun j => (m j : ℂ)‖ < ε →
      ‖MvPolynomial.eval y (complexify F)‖ ≤ A) (hr : 0 < r) :
    ‖iteratedFDeriv ℝ r (fun x => MvPolynomial.eval x F) m‖ ≤
      A * r.factorial * (Real.exp 1 / ε) ^ r := by
  apply ContinuousMultilinearMap.opNorm_le_bound
  · positivity
  · exact real_polynomial_derivative_bound F m ε A hε hbound hr

end RoughRegime.ComplexDerivativeBridge

namespace RoughRegime.Applications
/-- A measurable estimator on an arbitrary experiment, including an experiment
with an auxiliary random seed. -/
abbrev Estimator (Ω : Type*) [MeasurableSpace Ω] := {f : Ω → ℝ // Measurable f}

end RoughRegime.Applications

namespace RoughRegime.Lower
section
/-- A probability distribution on a finite space, with real-valued masses. -/
structure FiniteLaw (α : Type*) [Fintype α] where
  mass : α → ℝ
  nonneg : ∀ x, 0 ≤ mass x
  total : ∑ x, mass x = 1

variable {α β : Type*} [Fintype α] [Fintype β]

def FiniteLaw.prod (P : FiniteLaw α) (Q : FiniteLaw β) : FiniteLaw (α × β) where
  mass x := P.mass x.1 * Q.mass x.2
  nonneg x := mul_nonneg (P.nonneg _) (Q.nonneg _)
  total := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum]
    simp [P.total, Q.total]
end

end RoughRegime.Lower

namespace RoughRegime.GeneralTesting
/-- A normalized nonnegative integrable density on an arbitrary base measure. -/
structure DensityLaw {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) where
  density : Ω → ℝ
  measurable : Measurable density
  integrable : Integrable density μ
  nonneg : 0 ≤ᵐ[μ] density
  integral_one : (∫ x, density x ∂μ) = 1

namespace DensityLaw

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The actual measure induced by the density. -/
def measure (L : DensityLaw μ) :=
  μ.withDensity fun x => ENNReal.ofReal (L.density x)

instance isProbabilityMeasure (L : DensityLaw μ) : IsProbabilityMeasure L.measure where
  measure_univ := by
    rw [measure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal L.integrable L.nonneg, L.integral_one]
    simp

end DensityLaw

end RoughRegime.GeneralTesting

namespace RoughRegime.Rates
def rho (lo hi) :=
  (Real.sqrt hi - Real.sqrt lo) / (Real.sqrt hi + Real.sqrt lo)

def tau (lo hi) := -Real.log (rho lo hi)

end RoughRegime.Rates

namespace RoughRegime.Model
abbrev Covariate (d) := EuclideanSpace ℝ (Fin d)

def cube (d) : Set (Covariate d) := {x | ∀ j, x j ∈ Set.Icc (0 : ℝ) 1}

def cubeVolume (d) : Measure (Covariate d) := volume.restrict (cube d)

def holderOrder (t : ℝ) := Nat.ceil t - 1

def holderExponent (t) := t - holderOrder t

def coordinateDerivative (f : Covariate d → ℝ) (q)
    (σ : Fin q → Fin d) (x) :=
  iteratedFDerivWithin ℝ q f (cube d) x fun j ↦ EuclideanSpace.single (σ j) 1

def derivativeSup (f : Covariate d → ℝ) (k) :=
  ⨆ (q : ℕ) (_ : q ≤ k) (σ : Fin q → Fin d) (x : Covariate d) (_ : x ∈ cube d),
    ENNReal.ofReal |coordinateDerivative f q σ x|

def holderSeminorm (f : Covariate d → ℝ) (t) :=
  ⨆ (σ : Fin _ → Fin d) (x : Covariate d) (_ : x ∈ cube d)
    (y : Covariate d) (_ : y ∈ cube d) (_ : x ≠ y),
    ENNReal.ofReal (|coordinateDerivative f _ σ x -
      coordinateDerivative f (holderOrder t) σ y| / ‖x - y‖ ^ holderExponent t)

def holderNorm (f : Covariate d → ℝ) (t : ℝ) : ℝ≥0∞ := by
  classical
  exact if 0 < t ∧ ContDiffOn ℝ (holderOrder t) f (cube d) then
    derivativeSup f (holderOrder t) + holderSeminorm f t else ∞

def holderBall (t H : ℝ) : Set (Covariate d → ℝ) :=
  {f | holderNorm f t ≤ ENNReal.ofReal H}

structure Parameters where
  d : ℕ
  α : ℝ
  β : ℝ
  H : ℝ
  δ : ℝ
  gminus : ℝ
  gplus : ℝ
  M0 : ℝ
  hd : 1 ≤ d
  hα : 0 < α
  hβ : 0 < β
  hH : 0 < H
  hδ : 0 < δ
  hgminus : 0 < gminus
  hgplus : gminus < gplus
  hM0 : 0 < M0

def Parameters.theta (A : Parameters) := (A.α + A.β) / A.d

abbrev Observation (A : Parameters) (Z : Type*) := Covariate A.d × Z

end RoughRegime.Model

namespace RoughRegime.LowerMeasure
section
open MeasureTheory.Measure
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
end

end RoughRegime.LowerMeasure

namespace RoughRegime.UpperCovariance
def kernelSum {Ω : Type*}
    (H : ContinuousMultilinearMap ℝ (fun _ : Fin r => Fin p → ℝ) ℝ)
    (X : Fin n → Ω → Fin p → ℝ) (ω) :=
  ∑ e : Fin r ↪ Fin n, H fun i => X (e i) ω

/-- The normalization in the centered expansion of the manuscript's lift. -/
def kernelStatistic
    (H : ContinuousMultilinearMap ℝ (fun _ : Fin r => Fin p → ℝ) ℝ)
    (X : Fin n → Ω → Fin p → ℝ) (ω) :=
  (r.factorial * (n.descFactorial r : ℝ))⁻¹ * kernelSum H X ω

/-- Finite centered expansion, with the exact coefficients from the paper's Taylor lift. -/
def centeredKernelExpansion (c)
    (H : (r : Fin R) → ContinuousMultilinearMap ℝ (fun _ : Fin (r.val + 1) => Fin p → ℝ) ℝ)
    (X : Fin n → Ω → Fin p → ℝ) (ω) :=
  c + ∑ r : Fin R, kernelStatistic (H r) X ω

/-- The centered derivative expression appearing in the proof of Lemma 7. -/
def centeredDerivativeLift (R : ℕ)
    (F : MvPolynomial (Fin p) ℝ) (m : Fin p → ℝ)
    (Y : Fin n → Ω → Fin p → ℝ) : Ω → ℝ :=
  centeredKernelExpansion (MvPolynomial.eval m F)
    (fun r : Fin R => iteratedFDeriv ℝ _ (fun x => MvPolynomial.eval x F) m) Y

end RoughRegime.UpperCovariance

namespace RoughRegime.LiftTranslation

/-- Normalization cancels precisely the multiplicity of unused sample slots. -/
lemma normalized_embedding_subtype_restriction [Fintype A]
    (n) (hn : Fintype.card A ≤ n) (S : Finset A) (f : (↥S ↪ Fin n) → ℝ) :
    (n.descFactorial (Fintype.card A) : ℝ)⁻¹ *
        ∑ e : A ↪ Fin n, f ((Function.Embedding.subtype _).trans e) =
      (n.descFactorial S.card : ℝ)⁻¹ * ∑ e : ↥S ↪ Fin n, f e := by
  classical
  rw [(by
    classical
    let C := (S : Set A)ᶜ
    let E : (↥S ⊕ C ↪ Fin n) ≃ (A ↪ Fin n) :=
      Equiv.embeddingCongr (Equiv.Set.sumCompl (S : Set A)) (Equiv.refl (Fin n))
    calc
      _ = ∑ e : ↥S ⊕ C ↪ Fin n,
          f ((Function.Embedding.subtype (fun i => i ∈ S)).trans (E e)) :=
        (E.sum_comp (fun e : A ↪ Fin n =>
          f ((Function.Embedding.subtype (fun i => i ∈ S)).trans e))).symm
      _ = ∑ e : ↥S ⊕ C ↪ Fin n, f (Function.Embedding.inl.trans e) := by
        apply Finset.sum_congr rfl
        intro e _
        congr 1
        apply Function.Embedding.ext
        intro i
        change e ((Equiv.Set.sumCompl (S : Set A)).symm (i : A)) = e (Sum.inl i)
        norm_num
      _ = ((n - Fintype.card ↥S).descFactorial (Fintype.card C) : ℝ) *
          ∑ e : ↥S ↪ Fin n, f e := (by
            classical
            calc
              _ = _ := by rfl
              _ = _ := (Equiv.sumEmbeddingEquivSigmaEmbeddingRestricted (α := (↥S)) (β := (↑C)) (γ := Fin n)).sum_comp fun u => f u.1
              _ = _ := by
                rw [Fintype.sum_sigma]
                apply Finset.sum_congr rfl
                intro e _
                simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_embedding_eq]
                have hcard : Fintype.card ↥(Set.range e)ᶜ = n - Fintype.card (↥S) := by
                  change Fintype.card {j : Fin n // ¬j ∈ Set.range e} = _
                  rw [Fintype.card_subtype_compl, ← Fintype.card_congr e.toEquivRange, Fintype.card_fin]
                grind
              _ = _ := (Finset.mul_sum _ _ _).symm)
      _ = _ := by
        have hcard : Fintype.card C = Fintype.card A - S.card := by
          change Fintype.card {i : A // ¬i ∈ S} = _
          simp
        simp_all : ∑ e : A ↪ Fin n, f ((Function.Embedding.subtype _).trans e) =
    (n - S.card).descFactorial (Fintype.card A - S.card) *
      ∑ e : ↥S ↪ Fin n, f e)]
  have hq : (n.descFactorial (Fintype.card A) : ℝ) ≠ 0 := by
    simp_all
  have hprod : (n - S.card).descFactorial (Fintype.card A - S.card) *
      (n.descFactorial S.card : ℝ) = n.descFactorial (Fintype.card A) := by
    exact_mod_cast Nat.descFactorial_mul_descFactorial S.card_le_univ
  grind

lemma range_embedding_of_subset_equiv [Fintype A] [Fintype B]
    (S : Finset B) (a : A ≃ ↥S) :
    Set.range (a.toEmbedding.trans (Function.Embedding.subtype _)) = S := by
  simp

/-- An ordered injective tuple consists of its unordered range and an ordering of that range. -/
lemma sum_embeddings_by_range [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (f : (A ↪ B) → ℝ) :
    ∑ e : A ↪ B, f e =
      ∑ S : Finset B, ∑ a : A ≃ ↥S,
        f (a.toEmbedding.trans (Function.Embedding.subtype _)) := by
  classical
  let g : (Σ S : Finset B, A ≃ ↥S) → A ↪ B :=
    fun u => u.2.toEmbedding.trans (Function.Embedding.subtype _)
  calc
    _ = ∑ u : Σ S : Finset B, A ≃ ↥S, f (g u) :=
      ((Equiv.ofBijective g (by
    constructor
    · rintro ⟨S, a⟩ ⟨T, b⟩ h
      have hST : S = T := by
        grind [range_embedding_of_subset_equiv]
      subst T
      have hab : a = b := by
        apply Equiv.ext
        intro i
        apply Subtype.ext
        exact congrArg (fun e => e i) h
      grind
    · intro e
      let S := Finset.univ.map e
      let a : A ≃ ↥S := e.toEquivRange.trans (Set.equivOfEq (by grind))
      tauto)).sum_comp f).symm
    _ = _ := by rw [Fintype.sum_sigma]

lemma normalized_monomial_derivative_sample_sum (σ m) (Y : Fin n → Fin p → ℝ) (hrn : r ≤ n) :
    (r.factorial * (n.descFactorial r : ℝ))⁻¹ * ∑ e : Fin r ↪ Fin n,
      iteratedFDeriv ℝ r (RoughRegime.PolynomialDerivatives.monomial σ) m (fun i => Y (e i)) =
      ∑ S : Finset (Fin q), if S.card = r then
        (∏ j ∈ Sᶜ, m (σ j)) *
          ((n.descFactorial S.card : ℝ)⁻¹ * ∑ e : ↥S ↪ Fin n, ∏ i : ↥S, Y (e i) (σ i))
        else 0 := by
  classical
  rw [(by
    classical
    simp_rw [RoughRegime.PolynomialDerivatives.monomial_iteratedFDeriv]
    rw [Finset.sum_comm, sum_embeddings_by_range]
    apply Finset.sum_congr rfl
    intro S _
    have hsamp (a : Fin r ≃ ↥S) :
        (∑ e : Fin r ↪ Fin n,
          ∏ j : Fin q, if h : j ∈ Set.range
              _ then
            Y (e ((a.toEmbedding.trans (Function.Embedding.subtype _)).toEquivRange.symm
              ⟨j, h⟩)) (σ j) else m (σ j)) =
          (∏ j ∈ Sᶜ, m (σ j)) * ∑ e : ↥S ↪ Fin n, ∏ i : ↥S, Y (e i) (σ i) := by
      calc
        _ = _ := by
          apply Finset.sum_congr rfl
          intro e _
          have monomial_replacement_by_subset (v : Fin r → Fin p → ℝ) : (∏ j : Fin q, if h : j ∈ Set.range
              _ then
            v ((a.toEmbedding.trans (Function.Embedding.subtype _)).toEquivRange.symm ⟨j, h⟩)
              (σ j) else m (σ j)) =
            (∏ i : Fin r, v i (σ (a i))) * ∏ j ∈ Sᶜ, m (σ j) := by
            classical
            let b := a.toEmbedding.trans (Function.Embedding.subtype _)
            let f := fun j => if h : j ∈ Set.range b then v (b.toEquivRange.symm ⟨j, h⟩) (σ j)
              else m (σ j)
            have hb : Set.range (a.toEmbedding.trans (Function.Embedding.subtype _)) = S := by simp
            rw [← Finset.prod_mul_prod_compl S f]
            congr 1
            · calc
                _ = _ := (Finset.prod_coe_sort S f).symm
                _ = _ := (a.prod_comp _).symm
                _ = _ := by
                  apply Finset.prod_congr rfl
                  intro i _
                  have hi : (a i : Fin q) ∈ Set.range b := by tauto
                  simp only [f, dite_eq_left hi]
                  change v (b.toEquivRange.symm ⟨b i, _⟩) _ = _
                  simp
            · apply Finset.prod_congr rfl
              intro j hj
              have hjb : j ∉ Set.range b := by
                rw [hb]
                simpa using Finset.mem_compl.mp hj
              grind
          exact monomial_replacement_by_subset fun i => Y _
        _ = _ := by
          rw [← Finset.sum_mul, (by
            classical
            let E :=
              Equiv.embeddingCongr a (Equiv.refl (Fin n))
            calc
              _ = _ := by
                apply Finset.sum_congr rfl
                intro e _
                rw [← a.prod_comp]
                simp [E]
              _ = _ := E.sum_comp _ : ∑ e : Fin r ↪ Fin n, ∏ i : Fin r, (fun j i => Y j (σ i)) (e i) (a i) =
            ∑ e : ↥S ↪ Fin n, ∏ i : ↥S, (fun j i => Y j (σ i)) (e i) i)]
          ring
    simp_all : ∑ e : Fin r ↪ Fin n,
    iteratedFDeriv ℝ r (RoughRegime.PolynomialDerivatives.monomial σ) m (fun i => Y (e i)) =
    ∑ S : Finset (Fin q), Fintype.card (Fin r ≃ ↥S) *
      ((∏ j ∈ Sᶜ, m (σ j)) * ∑ e : ↥S ↪ Fin n, ∏ i : ↥S, Y (e i) (σ i))), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S _
  rw [(by
    classical
    split_ifs with h
    · rw [Fintype.card_equiv (Fintype.equivOfCardEq (by simp_all))]
      simp
    · have hempty : IsEmpty (Fin r ≃ ↥S) := ⟨fun a => h (by simpa using Fintype.card_congr a.symm)⟩
      simp : Fintype.card (Fin r ≃ ↥S) = if S.card = r then r.factorial else 0)]
  split_ifs with h
  · have hfac : (r.factorial : ℝ) ≠ 0 := by positivity
    grind
  simp

/-- The derivative-defined distinct-sample expression at any expansion point. -/
def derivativeLiftAt {Ω : Type*} (R f)
    (m : Fin p → ℝ) (Y : Fin n → Ω → Fin p → ℝ) (ω) :=
  ∑ r ∈ Finset.range (R + 1),
    (r.factorial * (n.descFactorial r : ℝ))⁻¹ * ∑ e : Fin r ↪ Fin n,
      iteratedFDeriv ℝ r f m fun i => Y (e i) ω

/-- A monomial lift agrees exactly with the centered derivative expansion at its degree. -/
theorem monomialLift_eq_derivativeLiftAt
    (σ : Fin q → Fin p) (Y : Fin n → Ω → Fin p → ℝ) (m)
    (hqn : q ≤ n) (ω) :
    RoughRegime.Upper.monomialLift σ (fun j ω => Y j ω + m) ω =
      derivativeLiftAt q (RoughRegime.PolynomialDerivatives.monomial σ) m Y ω := by
  classical
  rw [(by
    classical
    unfold RoughRegime.Upper.monomialLift
    simp only [Pi.add_apply]
    simp_rw [Fintype.prod_add _ _]
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S _
    have hprod (e : Fin q ↪ Fin n) :
        ∏ i ∈ S, Y (e i) ω (σ i) =
          ∏ i : ↥S, Y (e i) ω (σ i) := (Finset.prod_coe_sort S _).symm
    simp_rw [hprod]
    rw [← Finset.sum_mul]
    have h : (n.descFactorial q : ℝ)⁻¹ * ∑ e : Fin q ↪ Fin n, ∏ i : ↥S, Y (e i) ω (σ i) =
        (n.descFactorial S.card : ℝ)⁻¹ * ∑ e : ↥S ↪ Fin n, ∏ i : ↥S, Y (e i) ω (σ i) :=
      by
        simpa using normalized_embedding_subtype_restriction n (by simp_all) S
          fun e => ∏ i : ↥S, Y (e i) ω (σ i)
    grind : RoughRegime.Upper.monomialLift σ (fun j ω => Y j ω + m) ω =
    ∑ S : Finset (Fin q), (∏ i ∈ Sᶜ, m (σ i)) *
      ((n.descFactorial S.card : ℝ)⁻¹ *
        ∑ e : ↥S ↪ Fin n, ∏ i : ↥S, Y (e i) ω (σ i)))]
  have hexp r (hr : r ∈ Finset.range _) :=
    normalized_monomial_derivative_sample_sum σ m (fun j => Y j ω)
      ((Nat.le_of_lt_succ (Finset.mem_range.mp hr)).trans hqn)
  calc
    _ = ∑ r ∈ Finset.range _, ∑ S : Finset _,
        if S.card = r then (∏ j ∈ Sᶜ, m (σ j)) *
          ((n.descFactorial S.card : ℝ)⁻¹ * ∑ e : ↥S ↪ Fin n, ∏ i : ↥S, Y (e i) ω (σ i)) else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro S _
      have hS : S.card ∈ Finset.range (q + 1) := by
        apply Finset.mem_range.mpr
        have hcard := S.card_le_univ
        simp at hcard
        omega
      simp [hS]
    _ = _ := Finset.sum_congr rfl (by grind)

lemma derivativeLiftAt_monomial_stable
    (σ : Fin q → Fin p) (Y : Fin n → Ω → Fin p → ℝ) (m)
    (hqR : q ≤ R) (ω) :
    derivativeLiftAt R (RoughRegime.PolynomialDerivatives.monomial σ) m Y ω =
      derivativeLiftAt q (RoughRegime.PolynomialDerivatives.monomial σ) m Y ω := by
  classical
  symm
  apply Finset.sum_subset (by gcongr)
  intro r _ hr
  have hzero (e : Fin r ↪ Fin n) :=
    RoughRegime.PolynomialDerivatives.monomial_iteratedFDeriv_above_degree σ m
      (fun i => Y (e i) ω) (by
    grind)
  simp_all

/-- The monomial-defined unbiased lift equals the exact derivative-defined lift at
every expansion point. In particular it is invariant under centering the observations. -/
theorem polynomialLift_eq_derivativeLiftAt
    (F) (Y : Fin n → Ω → Fin p → ℝ) (m)
    (hdeg : F.totalDegree ≤ R) (hRn : R ≤ n) (ω) :
    RoughRegime.Upper.polynomialLift F (fun j ω => Y j ω + m) ω =
      derivativeLiftAt R (fun x => MvPolynomial.eval x F) m Y ω := by
  classical
  rw [(by
    classical
    unfold derivativeLiftAt
    have hstep (r : ℕ) :
        (((r.factorial : ℝ) * (n.descFactorial r : ℝ))⁻¹ * ∑ e : Fin r ↪ Fin n,
          iteratedFDeriv ℝ r (fun x => MvPolynomial.eval x F) m (fun i => Y (e i) ω)) =
        ∑ α ∈ F.support, F.coeff α *
          ((((r.factorial : ℝ) * (n.descFactorial r : ℝ))⁻¹ * ∑ e : Fin r ↪ Fin n,
            iteratedFDeriv ℝ r (RoughRegime.PolynomialDerivatives.monomial
              (RoughRegime.Upper.exponentCoordinates α)) m (fun i => Y (e i) ω))) := by
      simp_rw [RoughRegime.PolynomialDerivatives.polynomial_iteratedFDeriv_monomial_sum]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum]
      rw [Finset.mul_sum]
      ring
    simp_rw [hstep]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro α _
    exact (Finset.mul_sum _ _ _).symm : derivativeLiftAt R (fun x => MvPolynomial.eval x F) m Y ω =
    ∑ α ∈ F.support, F.coeff α * derivativeLiftAt R
      (RoughRegime.PolynomialDerivatives.monomial (RoughRegime.Upper.exponentCoordinates α)) m Y ω)]
  apply Finset.sum_congr rfl
  intro α hα
  have hqR : Fintype.card (RoughRegime.Upper.ExponentSlots α) ≤ R := by
    rw [(by simpa [RoughRegime.Upper.ExponentSlots] using (Finsupp.sum_fintype α (fun _ e => e) (fun _ => rfl)).symm : Fintype.card (RoughRegime.Upper.ExponentSlots α) = α.sum fun _ e => e)]
    exact (MvPolynomial.le_totalDegree hα).trans hdeg
  grind [derivativeLiftAt_monomial_stable, monomialLift_eq_derivativeLiftAt]

/-- Complete algebraic identity identifying the original coefficient lift with its
centered derivative expansion. The center is arbitrary; no population identity is assumed. -/
theorem polynomialLift_eq_centeredDerivativeLift
    (F) (X : Fin n → Ω → Fin p → ℝ) (m)
    (hdeg : F.totalDegree ≤ R) (hRn : R ≤ n) :
    RoughRegime.Upper.polynomialLift F X =
      RoughRegime.UpperCovariance.centeredDerivativeLift R F m fun j ω => X j ω - m := by
  funext ω
  have hX : (fun j ω => X j ω - m + m) = X := by
    simp
  rw [← (by
    classical
    unfold derivativeLiftAt RoughRegime.UpperCovariance.centeredDerivativeLift
      RoughRegime.UpperCovariance.centeredKernelExpansion
      RoughRegime.UpperCovariance.kernelStatistic RoughRegime.UpperCovariance.kernelSum
    rw [Finset.sum_range_succ']
    simp only [iteratedFDeriv_zero_apply, Nat.factorial_zero, Nat.descFactorial_zero, inv_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_embedding_eq, Fintype.card_fin, Nat.cast_one, one_mul]
    rw [add_comm]
    congr 1
    exact (Fin.sum_univ_eq_sum_range
      _ R).symm : derivativeLiftAt R (fun x => MvPolynomial.eval x F) m (fun j ω => X j ω - m) ω =
    RoughRegime.UpperCovariance.centeredDerivativeLift R F m (fun j ω => X j ω - m) ω)]
  grind [polynomialLift_eq_derivativeLiftAt]

end RoughRegime.LiftTranslation

namespace RoughRegime.Model
theorem holderExponent_pos (ht : 0 < t) : 0 < holderExponent t := by
  have hc := Nat.ceil_pos.mpr ht
  have hcast : (Nat.ceil t - 1 : ℕ) = (Nat.ceil t : ℝ) - 1 := by
    simp_all
  unfold holderExponent holderOrder
  linarith [Nat.ceil_lt_add_one ht.le]

@[simp] theorem coordinateDerivative_const_zero (c σ x) :
    coordinateDerivative (fun _ : Covariate d ↦ c) 0 σ x = c := rfl

theorem convex_cube (d) : Convex ℝ (cube d) := by
  intro x hx y hy a b ha hb hab j
  have hxj := hx j
  have hyj := hy j
  constructor
  · exact add_nonneg (mul_nonneg ha hxj.1) (mul_nonneg hb hyj.1)
  · exact (add_le_add (mul_le_mul_of_nonneg_left hxj.2 ha)
        (mul_le_mul_of_nonneg_left hyj.2 hb)).trans_eq (by nlinarith)

theorem uniqueDiffOn_cube (d) : UniqueDiffOn ℝ (cube d) :=
  uniqueDiffOn_convex (convex_cube d) ((by
    let c : Covariate d := WithLp.toLp 2 fun _ => (1 / 2 : ℝ)
    refine ⟨c, mem_interior_iff_mem_nhds.mpr ?_⟩
    apply Filter.mem_of_superset (Metric.ball_mem_nhds c (by norm_num : (0 : ℝ) < 1 / 2))
    intro x hx j
    have hcoord : |x j - 1 / 2| < 1 / 2 := by
      exact (PiLp.norm_apply_le (x - c) j).trans_lt hx
    grind))

section
open scoped ContDiff
theorem holderBall_regular (f t H)
    (hf : f ∈ holderBall t H) : 0 < t ∧ ContDiffOn ℝ (holderOrder t) f (cube d) := by
  change holderNorm f t ≤ ENNReal.ofReal H at hf
  unfold holderNorm at hf
  split_ifs at hf with hreg
  all_goals tauto

theorem holderBall_coordinate_modulus (f t H)
    (hH : 0 ≤ H) (hf : f ∈ holderBall t H) (σ x y) (hx : x ∈ cube d) (hy : y ∈ cube d) :
    |coordinateDerivative f _ σ x - coordinateDerivative f (holderOrder t) σ y| ≤
      H * ‖x - y‖ ^ holderExponent t := by
  by_cases he : x = y
  · subst y
    simpa using by positivity
  · change holderNorm f t ≤ ENNReal.ofReal H at hf
    have hsem := by
      unfold holderNorm at hf
      rw [ite_eq_left (holderBall_regular f t H hf)] at hf
      exact le_trans le_add_self hf
    have hp : ENNReal.ofReal (|coordinateDerivative f _ σ x -
        coordinateDerivative f _ σ y| / ‖x - y‖ ^ holderExponent t) ≤
        holderSeminorm f t := le_iSup_of_le σ (le_iSup_of_le x (le_iSup_of_le hx
      (le_iSup_of_le y (by simp_all))))
    exact (div_le_iff₀ (Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr he)) _)).mp ((ENNReal.ofReal_le_ofReal_iff hH).mp (hp.trans hsem))

lemma linear_norm_le_coordinate_bound (L : Covariate d →L[ℝ] ℝ)
    (H) (hH : 0 ≤ H) (hb : ∀ i, |L (EuclideanSpace.single i 1)| ≤ H) :
    ‖L‖ ≤ d * H := by
  classical
  apply L.opNorm_le_bound (by positivity)
  intro x
  have hx : x = ∑ i : Fin d, x i • EuclideanSpace.single i 1 := by
    ext j
    simp [Pi.single_apply]
  conv_lhs => rw [hx, map_sum]
  calc
    _ ≤ _ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin d, ‖x‖ * H := by
      gcongr with i
      rw [map_smul, norm_smul]
      exact mul_le_mul (PiLp.norm_apply_le x i)
        (by simp_all) (abs_nonneg _) (norm_nonneg _)
    _ = _ := by simp; ring

lemma coordinateDerivative_of_order_zero (f q) (hq : q = 0) (σ) (x : Covariate d) :
    coordinateDerivative f q σ x = f x := by
  subst q
  rfl

theorem holderBall_spatial_modulus (f t H)
    (hH : 0 ≤ H) (hf : f ∈ holderBall t H) (x y)
    (hx : x ∈ cube d) (hy : y ∈ cube d) :
    |f x - f y| ≤ (d + 1) * H * ‖x - y‖ ^ min t 1 := by
  by_cases ht : t ≤ 1
  · have hk : holderOrder t = 0 := by
      have hh : Nat.ceil t ≤ 1 := by simp_all
      unfold holderOrder
      omega
    have hb := holderBall_coordinate_modulus f t H hH hf
      (fun i => Fin.elim0 (hk ▸ i)) x y hx hy
    have hzero : ∀ σ z,
        coordinateDerivative f (holderOrder t) σ z = f z := by
      grind [coordinateDerivative_of_order_zero]
    rw [hzero, hzero] at hb
    simp [holderExponent, hk, min_eq_left ht] at hb ⊢
    exact hb.trans (mul_le_mul_of_nonneg_right
      (by nlinarith)
      (by positivity))
  · have hk : 1 ≤ holderOrder t := by
      have hh : 1 < Nat.ceil t := Nat.lt_ceil.mpr (by grind)
      unfold holderOrder
      omega
    have hdiff := (holderBall_regular f t H hf).2.differentiableOn (by positivity)
    have hbound : ∀ z ∈ cube d, ‖fderivWithin ℝ f (cube d) z‖ ≤ d * H := by
      intro z hz
      apply linear_norm_le_coordinate_bound _ H hH
      intro i
      simpa [coordinateDerivative, iteratedFDerivWithin_one_apply (uniqueDiffOn_cube d z hz)] using (by
        have hreg := holderBall_regular f t H hf
        change holderNorm f t ≤ ENNReal.ofReal H at hf
        have hp : ENNReal.ofReal |coordinateDerivative f 1 (fun _ => i) z| ≤ derivativeSup f _ :=
          le_iSup_of_le 1 (le_iSup_of_le hk (le_iSup_of_le (fun _ => i)
            (le_iSup_of_le z (by simp_all))))
        exact (ENNReal.ofReal_le_ofReal_iff hH).mp (hp.trans (by
          unfold holderNorm at hf
          rw [ite_eq_left hreg] at hf
          exact le_trans le_self_add hf)) : |coordinateDerivative f 1 (fun _ => i) z| ≤ H)
    rw [min_eq_right (le_of_not_ge ht), Real.rpow_one]
    exact ((convex_cube d).norm_image_sub_le_of_norm_fderivWithin_le hdiff hbound hy hx).trans (mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg _))
end

theorem multilinear_coordinate_expansion
    (L : ContinuousMultilinearMap ℝ _ ℝ)
    (v : Fin q → Covariate d) :
    L v = ∑ σ : Fin q → Fin d, (∏ i, v i (σ i)) *
      L fun i => EuclideanSpace.single (σ i) 1 := by
  classical
  have hv : v = fun i => ∑ j : Fin d, v i j • EuclideanSpace.single j 1 := by
    funext i
    classical
    ext j
    simp [Pi.single_apply]
  conv_lhs => rw [hv]
  change L.toMultilinearMap _ = _
  rw [L.toMultilinearMap.map_sum]
  simp only [L.toMultilinearMap.map_smul_univ]
  rfl

theorem multilinear_norm_le_coordinate_bound
    (L : ContinuousMultilinearMap ℝ (fun _ => Covariate d) ℝ)
    (H) (hH : 0 ≤ H)
    (hb : ∀ σ : Fin q → Fin d, |L fun i => EuclideanSpace.single (σ i) 1| ≤ H) :
    ‖L‖ ≤ d ^ q * H := by
  classical
  apply L.opNorm_le_bound (by positivity)
  intro v
  rw [multilinear_coordinate_expansion]
  calc
    _ ≤ _ := norm_sum_le _ _
    _ ≤ ∑ _σ : Fin q → Fin d, (∏ i, ‖v i‖) * H := by
      gcongr with σ
      rw [norm_mul, Real.norm_eq_abs, Finset.abs_prod]
      apply mul_le_mul _ (hb σ) (abs_nonneg _) (by positivity)
      exact Finset.prod_le_prod₀ (by simp)
        fun i _ => PiLp.norm_apply_le (v i) _
    _ = _ := by simp; ring

section
open MvPolynomial
def multilinearPolynomial
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin q => Covariate d) ℝ)
    (x : Covariate d) :=
  ∑ σ : Fin q → Fin d, C (L fun i => EuclideanSpace.single (σ i) 1) *
    ∏ i, (X (σ i) - C (x (σ i)))

theorem multilinearPolynomial_eval
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin q => Covariate d) ℝ)
    (x y) :
    MvPolynomial.eval (fun i => y i) (multilinearPolynomial L x) = L fun _ => y - x := by
  classical
  simp [multilinearPolynomial]
  rw [multilinear_coordinate_expansion]
  congr with σ
  simp
  ring

def holderTaylorPolynomial (f k)
    (x : Covariate d) :=
  ∑ q ∈ Finset.range (k + 1), C (q.factorial : ℝ)⁻¹ *
    multilinearPolynomial (iteratedFDerivWithin ℝ q f (cube d) x) x

theorem holderTaylorPolynomial_degree (f k)
    (x : Covariate d) : (holderTaylorPolynomial f k x).totalDegree ≤ k := by
  classical
  apply totalDegree_finsetSum_le
  intro q hq
  apply (totalDegree_mul _ _).trans
  simpa using ((by
    classical
    apply totalDegree_finsetSum_le
    intro σ _
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_C, zero_add]
    apply (totalDegree_finsetProd _ _).trans
    calc
      _ ≤ ∑ _i : Fin q, 1 := by
        gcongr with i
        exact (totalDegree_sub_C_le _ _).trans (by simp)
      _ = q := by simp : (multilinearPolynomial (iteratedFDerivWithin ℝ q f (cube d) x) x).totalDegree ≤ q)).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hq))

end

section
open scoped ContDiff
def linePath (x y : Covariate d) : ℝ →ᴬ[ℝ] Covariate d :=
  ContinuousAffineMap.lineMap x y

lemma linePath_mem_cube (x y) (hx : x ∈ cube d)
    (hy : y ∈ cube d) (z) (hz : z ∈ Icc 0 1) : linePath x y z ∈ cube d := by
  exact (convex_cube d).segment_subset hx hy (lineMap_mem_segment ℝ x y hz)

@[simp] lemma linePath_zero (x y : Covariate d) : linePath x y 0 = x := by
  simp [linePath, ContinuousAffineMap.coe_lineMap_eq]

@[simp] lemma linePath_one (x y : Covariate d) : linePath x y 1 = y := by
  simp [linePath, ContinuousAffineMap.coe_lineMap_eq]

@[simp] lemma linePath_contLinear_one (x y : Covariate d) :
    (linePath x y).contLinear 1 = y - x := by
  simp [linePath]

theorem linePath_iteratedDerivWithin {d k q : ℕ} (f : Covariate d → ℝ)
    (hf : ContDiffOn ℝ k f (cube d)) (hq : q ≤ k)
    (x y) (hx : x ∈ cube d) (hy : y ∈ cube d)
    (z) (hz : z ∈ Icc 0 1) :
    iteratedDerivWithin q (f ∘ linePath x y) (Icc 0 1) z =
      iteratedFDerivWithin ℝ q f (cube d) (linePath x y z) fun _ => y - x := by
  have he := (((hf.ftaylorSeriesWithin (uniqueDiffOn_cube d)).comp_continuousAffineMap
    _).mono fun z hz => linePath_mem_cube x y hx hy z hz).eq_iteratedFDerivWithin_of_uniqueDiffOn (m := q)
    (by gcongr) (uniqueDiffOn_Icc (by simp)) hz
  simpa [iteratedDerivWithin, ftaylorSeriesWithin] using congrArg (fun L => L fun _ => 1) he.symm

end

section
open scoped ContDiff

@[simp] lemma holderTaylorPolynomial_zero_eval (f)
    (x y : Covariate d) : MvPolynomial.eval (fun i => y i) (holderTaylorPolynomial f 0 x) = f x := by
  simp [holderTaylorPolynomial, multilinearPolynomial_eval]

theorem holderTaylorPolynomial_error (f t H) (hH : 0 ≤ H) (hf : f ∈ holderBall t H)
    (x y) (hx : x ∈ cube d) (hy : y ∈ cube d) :
    |f y - MvPolynomial.eval (fun i => y i) (holderTaylorPolynomial f (holderOrder t) x)| ≤
      d ^ holderOrder t * H / (holderOrder t).factorial * ‖y - x‖ ^ t := by
  have hreg := holderBall_regular f t H hf
  cases hk : holderOrder t with
  | zero =>
    have hh := holderBall_coordinate_modulus f t H hH hf
      (fun i => Fin.elim0 (hk ▸ i)) y x hy hx
    have coordinateDerivative_of_order_zero (q) (hq : q = 0) (σ) (x : Covariate d) : coordinateDerivative f q σ x = f x := by
      subst q
      rfl
    rw [coordinateDerivative_of_order_zero _ hk, coordinateDerivative_of_order_zero _ hk] at hh
    simpa [hk, holderExponent] using hh
  | succ n =>
    have hft : ContDiffOn ℝ (n + 1) f (cube d) := by measurability
    let F := f ∘ linePath x y
    have hF : ContDiffOn ℝ (n + 1) F _ := hft.comp (linePath x y).contDiff.contDiffOn fun z hz => linePath_mem_cube x y hx hy z hz
    have hn : (n : WithTop ℕ∞) < (n + 1 : ℕ) := by exact_mod_cast Nat.lt_succ_self n
    obtain ⟨z, hz, hrem⟩ := taylor_mean_remainder_lagrange
      (x₀ := 0) (x := 1) (by norm_num)
      (by simpa using hF.of_succ)
      (by simpa using (hF.differentiableOn_iteratedDerivWithin hn
      (uniqueDiffOn_Icc (by simp))).mono Ioo_subset_Icc_self)
    have hz' : z ∈ Icc (0 : ℝ) 1 := by
      have hzo : z ∈ Ioo 0 1 := by
        simp_all
      grind
    have hD : ‖iteratedFDerivWithin ℝ _ f (cube d) ((linePath x y) z) -
      iteratedFDerivWithin ℝ (holderOrder t) f (cube d) x‖ ≤
      d ^ holderOrder t * H * ‖((linePath x y) z) - x‖ ^ holderExponent t := by
      have hbound := multilinear_norm_le_coordinate_bound
        (iteratedFDerivWithin ℝ (holderOrder t) f _ ((linePath x y) z) -
          iteratedFDerivWithin ℝ (holderOrder t) f _ x)
        (H * ‖((linePath x y) z) - x‖ ^ holderExponent t) (by positivity) fun σ => holderBall_coordinate_modulus f t H hH hf σ ((linePath x y) z) x (linePath_mem_cube x y hx hy z hz') hx
      linarith
    rw [hk] at hD
    have hD' : ‖iteratedFDerivWithin ℝ _ f (cube d) (linePath x y z) -
        iteratedFDerivWithin ℝ (n + 1) f (cube d) x‖ ≤
        d ^ (n + 1) * H * ‖y - x‖ ^ holderExponent t := by
      apply hD.trans
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) ((by
          simp [linePath, ContinuousAffineMap.coe_lineMap_eq, AffineMap.lineMap_apply_module', norm_smul, abs_of_nonneg hz'.1]
          exact mul_le_of_le_one_left (norm_nonneg _) hz'.2))
          (holderExponent_pos hreg.1).le) (by positivity)
    have hDD : |iteratedDerivWithin (n + 1) F (Icc 0 1) z -
        iteratedDerivWithin (n + 1) F (Icc 0 1) 0| ≤
        d ^ (n + 1) * H * ‖y - x‖ ^ holderExponent t * ‖y - x‖ ^ (n + 1) := by
      rw [linePath_iteratedDerivWithin f hft le_rfl x y hx hy z hz', linePath_iteratedDerivWithin f hft le_rfl x y hx hy 0 (by simp), linePath_zero]
      have hb := (iteratedFDerivWithin ℝ _ f (cube d) (linePath x y z) -
        iteratedFDerivWithin ℝ (n + 1) f (cube d) x).le_opNorm fun _ => y - x
      have hb' : ‖iteratedFDerivWithin ℝ (n + 1) f (cube d) (linePath x y z) (fun _ => y - x) -
          iteratedFDerivWithin ℝ (n + 1) f (cube d) x fun _ => y - x‖ ≤
          ‖iteratedFDerivWithin ℝ _ f (cube d) (linePath x y z) -
            iteratedFDerivWithin ℝ (n + 1) f (cube d) x‖ * ‖y - x‖ ^ (n + 1) := by
        simp_all
      exact hb'.trans
        (by gcongr)
    have herror : f y - MvPolynomial.eval (fun i => y i) (holderTaylorPolynomial f (n + 1) x) =
        (iteratedDerivWithin (n + 1) F (Icc (0 : ℝ) 1) z -
          iteratedDerivWithin (n + 1) F (Icc (0 : ℝ) 1) 0) / (n + 1).factorial := by
      rw [← (by
        rw [taylor_within_apply, (by simp [holderTaylorPolynomial, multilinearPolynomial_eval] : MvPolynomial.eval (fun i => y i) (holderTaylorPolynomial f ((fun x1 x2 => x1 + x2) n 1) x) =
          ∑ q ∈ Finset.range (((fun x1 x2 => x1 + x2) n 1) + 1), (q.factorial : ℝ)⁻¹ *
            iteratedFDerivWithin ℝ q f (cube d) x fun _ => y - x)]
        apply Finset.sum_congr rfl
        intro q hq
        rw [linePath_iteratedDerivWithin f hft (by grind)
          x y hx hy 0 (by simp)]
        simp : taylorWithinEval (f ∘ linePath x y) ((fun x1 x2 => x1 + x2) n 1) (Icc 0 1) 0 1 =
        MvPolynomial.eval (fun i => y i) (holderTaylorPolynomial f ((fun x1 x2 => x1 + x2) n 1) x)), taylorWithinEval_succ]
      have hr : F 1 - taylorWithinEval F n (Icc 0 1) 0 1 =
          iteratedDerivWithin (n + 1) F (Icc 0 1) z / (n + 1).factorial := by
        simp_all
      have hf1 : F 1 = f y := by simp [F]
      simp only [sub_zero, one_pow, mul_one, smul_eq_mul]
      rw [Nat.factorial_succ]
      rw [Nat.factorial_succ] at hr
      grind
    rw [herror, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ↑(n + 1).factorial)]
    apply (div_le_div_of_nonneg_right hDD (by positivity)).trans_eq
    have he : holderExponent t + (n + 1 : ℕ) = t := by
      simp only [holderExponent, hk]
      ring
    have hepow : ‖y - x‖ ^ holderExponent t * ‖y - x‖ ^ (n + 1) = ‖y - x‖ ^ t := by
      rw [← Real.rpow_natCast, ← Real.rpow_add_of_nonneg (norm_nonneg _)
        (holderExponent_pos hreg.1).le (by positivity), he]
    grind
end

end RoughRegime.Model

namespace RoughRegime.MatrixUpper
section
open Polynomial RoughRegime.Upper
open scoped Matrix.Norms.L2Operator
/-- The `k`th normalized Chebyshev polynomial on the positive interval. -/
def normalizedChebyshev (lo hi : ℝ) (k : ℕ) : ℝ[X] :=
  (Polynomial.Chebyshev.T ℝ k).comp
    (C (intervalHalfWidth lo hi)⁻¹ * (X - C (intervalCenter lo hi)))

lemma normalizedChebyshev_eval (lo hi x k) :
    (normalizedChebyshev lo hi k).eval x =
      (Polynomial.Chebyshev.T ℝ k).eval
        ((x - intervalCenter lo hi) / intervalHalfWidth lo hi) := by
  simp [normalizedChebyshev, div_eq_mul_inv, mul_comm]

/-- The Chebyshev coefficient has ℓ² operator norm at most one whenever the matrix spectrum
lies in the interval, exactly the spectral bound used before Lemma 5. -/
theorem matrix_chebyshev_norm_le_one {n : Type*} [Fintype n] [DecidableEq n]
    (lo hi) (hlo : 0 < lo) (hlt : lo < hi)
    (M : Matrix n n ℝ) (hM : M.IsHermitian)
    (hSpec : spectrum ℝ M ⊆ Set.Icc lo hi) (k) :
    ‖Polynomial.aeval M (normalizedChebyshev lo hi k)‖ ≤ 1 := by
  rw [← cfc_polynomial _ M (Matrix.isHermitian_iff_isSelfAdjoint.mp hM)]
  apply norm_cfc_le (by norm_num)
  intro x hx
  simpa [normalizedChebyshev_eval] using chebyshev_abs_le_one _ (interval_argument_mem lo hi x hlo hlt (hSpec hx)) k

/-- Matrix whose entries are independent multivariate polynomial variables. -/
def variableMatrix (n) : Matrix n n (MvPolynomial (n × n) ℝ) :=
  fun i j => MvPolynomial.X (i, j)

lemma variableMatrix_power_degree [Fintype n] [DecidableEq n]
    (k i j) :
    ((variableMatrix n ^ k) i j).totalDegree ≤ k := by
  induction k generalizing i j with
  | zero =>
    simp [Matrix.one_apply]
    split_ifs <;> simp
  | succ k ih =>
    rw [pow_succ]
    apply MvPolynomial.totalDegree_finsetSum_le
    intro a _
    exact (MvPolynomial.totalDegree_mul _ _).trans
      (Nat.add_le_add (by grind) (by simp [variableMatrix]))

lemma variableMatrix_power_eval [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (k i j) :
    MvPolynomial.eval (fun ij => M ij.1 ij.2) ((variableMatrix n ^ k) i j) =
      (M ^ k) i j := by
  induction k generalizing i j with
  | zero =>
    simp only [pow_zero, Matrix.one_apply]
    simp
  | succ k ih =>
    simp [pow_succ, Matrix.mul_apply, ih]
    simp [variableMatrix]

/-- Explicit entry polynomial for a univariate polynomial in a matrix. -/
def matrixEntryPolynomial [Fintype n] [DecidableEq n]
    (q : ℝ[X]) (i j) :=
  ∑ k ∈ Finset.range (q.natDegree + 1),
    MvPolynomial.C (q.coeff k) * (variableMatrix n ^ k) i j

lemma matrixEntryPolynomial_degree [Fintype n] [DecidableEq n]
    (q) (i j : n) :
    (matrixEntryPolynomial q i j).totalDegree ≤ q.natDegree := by
  apply MvPolynomial.totalDegree_finsetSum_le
  intro k hk
  calc
    _ ≤ _ := MvPolynomial.totalDegree_mul _ _
    _ ≤ 0 + k := by simp [variableMatrix_power_degree]
    _ ≤ q.natDegree := by grind

end

end RoughRegime.MatrixUpper

namespace RoughRegime.SeriesBounds
lemma weighted_geometric_summable (ν ρ) (hp : 0 < ρ) (h1 : ρ < 1) :
    Summable fun k => ((k + 1 : ℕ) : ℝ) ^ ν * ρ ^ k := by
  have hn : ‖ρ‖ < 1 := by simpa [abs_of_pos hp] using h1
  have hraw := summable_pow_mul_geometric_of_norm_lt_one ν hn
  convert ((summable_nat_add_iff 1).mpr hraw).mul_right ρ⁻¹ using 1
  grind

/-- Combined-index Cauchy product. -/
def convolution [NonUnitalNonAssocSemiring R] (f g : ℕ → R) (k) :=
  ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k, f ij.1 * g ij.2

/-- Adding one reciprocal factor increases the polynomial coefficient weight by one.
This proves the counting estimate in Lemma 5(a) without using eigenvalue-defined polynomials. -/
theorem convolution_coefficient_bound [NormedRing R]
    (f g : ℕ → R) (ν k ρ A B) (hp : 0 < ρ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : ∀ i, ‖f i‖ ≤ A * (i + 1 : ℕ) ^ ν * ρ ^ i)
    (hg : ∀ j, ‖g j‖ ≤ B * ρ ^ j) :
    ‖convolution f g k‖ ≤ A * B * (k + 1 : ℕ) ^ (ν + 1) * ρ ^ k := by
  have hterm ij (hij : ij ∈ Finset.HasAntidiagonal.antidiagonal k) :
      ‖f ij.1 * g ij.2‖ ≤ A * B * (k + 1 : ℕ) ^ ν * ρ ^ k := by
    have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    have hle : ij.1 + 1 ≤ k + 1 := by omega
    calc
      _ ≤ _ := ((norm_mul_le _ _).trans
      (mul_le_mul (hf ij.1) (hg ij.2) (norm_nonneg _) (by positivity)))
      _ = A * B * (ij.1 + 1 : ℕ) ^ ν * ρ ^ k := by grind
      _ ≤ _ := by gcongr
  calc
    _ ≤ _ := norm_sum_le _ _
    _ ≤ _ := Finset.sum_le_sum hterm
    _ = _ := by simp only [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]; ring

/-- Exact Cauchy product identity used for the scalar factors of Lemma 5(a). -/
theorem convolution_tsum [NormedRing R] [CompleteSpace R]
    (f g : ℕ → R) (hf : Summable fun i => ‖f i‖) (hg : Summable fun i => ‖g i‖) :
    ∑' k : ℕ, convolution f g k = (∑' i : ℕ, f i) * ∑' j : ℕ, g j := (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf hg).symm

/-- Form a combined-index product, starting with a distinguished matrix-valued factor. -/
def addFactors [NonUnitalNonAssocSemiring R] (f : ℕ → R) :
    List (ℕ → R) → ℕ → R
  | [] => f
  | g :: gs => convolution (addFactors f gs) g

end RoughRegime.SeriesBounds

namespace RoughRegime.MatrixDeterminant
section
open Polynomial RoughRegime.Upper RoughRegime.MatrixUpper
open scoped Matrix.Norms.L2Operator
/-- Degree-compatible products of polynomial-valued power series. -/
theorem coeff_totalDegree_mul_le
    (f g : PowerSeries (MvPolynomial V ℝ))
    (hf : ∀ k, (PowerSeries.coeff k f).totalDegree ≤ k)
    (hg : ∀ k, (PowerSeries.coeff k g).totalDegree ≤ k) (k) :
    (PowerSeries.coeff k (f * g)).totalDegree ≤ k := by
  rw [PowerSeries.coeff_mul]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro ij hij
  exact (MvPolynomial.totalDegree_mul _ _).trans
    ((Nat.add_le_add (hf ij.1) (hg ij.2)).trans_eq
      (Finset.HasAntidiagonal.mem_antidiagonal.mp hij))

/-- Finite products preserve total degree bounded by the series index. -/
theorem coeff_totalDegree_prod_le {V I } [DecidableEq I]
    (s) (f : I → PowerSeries (MvPolynomial V ℝ))
    (hf : ∀ i ∈ s, ∀ k, (PowerSeries.coeff k (f i)).totalDegree ≤ k) (k) :
    (PowerSeries.coeff k (∏ i ∈ s, f i)).totalDegree ≤ k := by
  induction s using Finset.induction_on generalizing k with
  | empty =>
    simp
    split_ifs <;> simp
  | @insert a s ha ih =>
    grind [coeff_totalDegree_mul_le]

/-- Taking a determinant does not increase the total degree of its kth coefficient. -/
theorem determinant_coefficient_totalDegree_le {V n } [Fintype n] [DecidableEq n]
    (M : Matrix n n (PowerSeries (MvPolynomial V ℝ)))
    (hM : ∀ i j k, (PowerSeries.coeff k (M i j)).totalDegree ≤ k) (k) :
    (PowerSeries.coeff k M.det).totalDegree ≤ k := by
  rw [Matrix.det_apply, map_sum]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro σ _
  exact (MvPolynomial.totalDegree_smul_le _ _).trans
    (coeff_totalDegree_prod_le Finset.univ _ (by grind) k)

/-- Scalar Chebyshev polynomial giving the kth normalized reciprocal-kernel coefficient. -/
def kernelCoefficientPolynomial (lo hi k) :=
  C (if k = 0 then 1 else 2 * (-intervalRho lo hi) ^ k) * normalizedChebyshev lo hi k

lemma kernelCoefficientPolynomial_natDegree (lo hi k) :
    (kernelCoefficientPolynomial lo hi k).natDegree ≤ k :=
  (natDegree_C_mul_le _ _).trans ((by
    calc
      _ ≤ _ :=
        natDegree_comp_le
      _ ≤ k * 1 := by
        apply Nat.mul_le_mul
        · simp
        · exact (natDegree_C_mul_le _ _).trans (by simp)
      _ = k := by simp))

/-- Reciprocal-kernel entry series in independent matrix-entry variables. -/
def variableKernelSeries (lo hi : ℝ) [Fintype n] [DecidableEq n] :
    Matrix n n (PowerSeries (MvPolynomial (n × n) ℝ)) := fun i j =>
  PowerSeries.mk fun k => matrixEntryPolynomial (kernelCoefficientPolynomial lo hi k) i j

/-- The determinant coefficient is an actual polynomial in all the matrix entries. -/
def determinantCoefficientPolynomial (lo hi) [Fintype n] [DecidableEq n]
    (k) :=
  PowerSeries.coeff k (variableKernelSeries lo hi (n := n)).det

/-- The actual matrix kernel as a matrix of formal real power series. -/
def kernelSeries (lo hi : ℝ) [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) : Matrix n n (PowerSeries ℝ) := fun i j =>
  PowerSeries.mk fun k => Polynomial.aeval M (kernelCoefficientPolynomial lo hi k) i j

/-- Evaluation of all matrix variables produces the actual kernel entry series. -/
theorem variableKernelSeries_map_eval [Fintype n] [DecidableEq n]
    (lo hi M) :
    (PowerSeries.map (MvPolynomial.eval₂Hom (RingHom.id ℝ) fun ij => M ij.1 ij.2)).mapMatrix
      (variableKernelSeries lo hi (n := n)) = kernelSeries lo hi M := by
  ext i j k
  change PowerSeries.coeff k (PowerSeries.map
    (MvPolynomial.eval₂Hom (RingHom.id ℝ) _)
      (PowerSeries.mk _)) = _
  simpa [kernelSeries] using (by
    rw [Polynomial.aeval_eq_sum_range]
    unfold matrixEntryPolynomial
    simp [variableMatrix_power_eval, Matrix.sum_apply])

/-- Scalar series corresponding to one eigenvalue of the reciprocal kernel. -/
def scalarKernelSeries (lo hi x) :=
  PowerSeries.mk fun k => (kernelCoefficientPolynomial lo hi k).eval x

def coefficientMatrix (k : ℕ) (M : Matrix n n (PowerSeries ℝ)) :
    Matrix n n ℝ := fun i j => PowerSeries.coeff k (M i j)

theorem coefficientMatrix_constant_mul {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (M : Matrix n n _) (k) :
    coefficientMatrix k (PowerSeries.C.mapMatrix A * M) = A * coefficientMatrix k M := by
  ext i j
  simp [coefficientMatrix, Matrix.mul_apply]

theorem coefficientMatrix_mul_constant {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (M : Matrix n n _) (k) :
    coefficientMatrix k (M * PowerSeries.C.mapMatrix A) = coefficientMatrix k M * A := by
  ext i j
  simp [coefficientMatrix, Matrix.mul_apply]

theorem coefficientMatrix_diagonal [DecidableEq n]
    (d : n → PowerSeries ℝ) (k) :
    coefficientMatrix k (Matrix.diagonal d) = Matrix.diagonal fun i => PowerSeries.coeff k (d i) := by
  ext i j
  simp [coefficientMatrix, Matrix.diagonal_apply]
  grind

/-- The actual formal matrix kernel diagonalizes in the same fixed eigenbasis as its argument. -/
theorem kernelSeries_spectral {n : Type*} [Fintype n] [DecidableEq n]
    (lo hi) (M : Matrix n n ℝ) (hM : M.IsHermitian) :
    kernelSeries lo hi M =
      PowerSeries.C.mapMatrix (hM.eigenvectorUnitary : Matrix n n ℝ) *
      Matrix.diagonal (fun i => scalarKernelSeries lo hi (hM.eigenvalues i)) *
      PowerSeries.C.mapMatrix (star (hM.eigenvectorUnitary : Matrix n n ℝ)) := by
  ext i j k
  change coefficientMatrix k _ i j =
    coefficientMatrix k _ i j
  rw [coefficientMatrix_mul_constant, coefficientMatrix_constant_mul, coefficientMatrix_diagonal]
  simp [coefficientMatrix, kernelSeries, scalarKernelSeries]
  have hp := Polynomial.aeval_algHom_apply
    (Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) hM.eigenvectorUnitary)
    (Matrix.diagonal (RCLike.ofReal ∘ hM.eigenvalues))
    (kernelCoefficientPolynomial lo hi k)
  rw [← hM.spectral_theorem, (by
    change Polynomial.aeval (Matrix.diagonalAlgHom ℝ (RCLike.ofReal ∘ hM.eigenvalues)) (kernelCoefficientPolynomial lo hi k) = _
    rw [Polynomial.aeval_algHom_apply, Polynomial.aeval_pi_apply]
    rfl : Polynomial.aeval (Matrix.diagonal (RCLike.ofReal ∘ hM.eigenvalues)) (kernelCoefficientPolynomial lo hi k) = Matrix.diagonal fun i => (kernelCoefficientPolynomial lo hi k).eval ((RCLike.ofReal ∘ hM.eigenvalues) i))] at hp
  simp_all

/-- The formal determinant is exactly the product of the scalar eigenvalue reciprocal series. -/
theorem kernelSeries_det_spectral [Fintype n] [DecidableEq n]
    (lo hi) (M : Matrix n n ℝ) (hM : M.IsHermitian) :
    (kernelSeries lo hi M).det = ∏ i, scalarKernelSeries lo hi (hM.eigenvalues i) := by
  rw [kernelSeries_spectral lo hi M hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
  have hu :
      (PowerSeries.C.mapMatrix (hM.eigenvectorUnitary : Matrix n n ℝ)).det *
      (PowerSeries.C.mapMatrix (star (hM.eigenvectorUnitary : Matrix n n ℝ))).det = 1 := by
    rw [← Matrix.det_mul, ← map_mul]
    simp
  grind

/-- Scalar kernel coefficients have the same geometric bound as in the paper. -/
theorem scalarKernelSeries_coefficient_norm_le (lo hi x) (hlo : 0 < lo)
    (hlt : lo < hi) (hx : x ∈ Set.Icc lo hi) (k) :
    ‖PowerSeries.coeff k (scalarKernelSeries lo hi x)‖ ≤ 2 * intervalRho lo hi ^ k := by
  have hr := intervalRho_pos lo hi hlo hlt
  have ht : |(normalizedChebyshev lo hi k).eval x| ≤ 1 := by
    rw [normalizedChebyshev_eval]
    exact chebyshev_abs_le_one _ (interval_argument_mem lo hi x hlo hlt hx) k
  simp [scalarKernelSeries, kernelCoefficientPolynomial]
  by_cases hk : k = 0
  · subst k
    simp [normalizedChebyshev]
  · simp only [hk, ite_false, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_pow, abs_neg,
      abs_of_pos hr]
    simp_all

/-- Absolute summability of every scalar eigenvalue kernel. -/
theorem scalarKernelSeries_summable_norm (lo hi x) (hlo : 0 < lo)
    (hlt : lo < hi) (hx : x ∈ Set.Icc lo hi) :
    Summable fun k => ‖PowerSeries.coeff k (scalarKernelSeries lo hi x)‖ := Summable.of_nonneg_of_le (by simp)
    (scalarKernelSeries_coefficient_norm_le lo hi x hlo hlt hx) ((summable_geometric_of_lt_one (intervalRho_pos lo hi hlo hlt).le
    (intervalRho_lt_one lo hi hlo hlt)).mul_left 2)

/-- At z=1 the scalar formal kernel sums to the normalized reciprocal. -/
theorem scalarKernelSeries_tsum (lo hi x) (hlo : 0 < lo)
    (hlt : lo < hi) (hx : x ∈ Set.Icc lo hi) :
    ∑' k, PowerSeries.coeff k (scalarKernelSeries lo hi x) = intervalGeometricMean lo hi / x := by
  rw [((scalarKernelSeries_summable_norm lo hi x hlo hlt hx).of_norm).tsum_eq_zero_add]
  simp [scalarKernelSeries, kernelCoefficientPolynomial, normalizedChebyshev_eval]
  norm_num
  simp_rw [mul_assoc]
  rw [tsum_mul_left]
  have h : reciprocalSeries lo hi 1 x = intervalGeometricMean lo hi / x := by
    let y := (x - intervalCenter lo hi) / intervalHalfWidth lo hi
    let t := Real.arccos y
    have hy := interval_argument_mem lo hi x hlo hlt hx
    have hcos : Real.cos t = y := Real.cos_arccos hy.1 hy.2
    have hp := intervalRho_pos lo hi hlo hlt
    have hlt1 := intervalRho_lt_one lo hi hlo hlt
    rw [reciprocalSeries_eq_cosineKernel lo hi x 1 t hcos.symm (by
      simpa [abs_of_pos hp] using hlt1)]
    grind [interval_reciprocal_angular, intervalHalfWidth]
  unfold reciprocalSeries at h
  simp only [mul_one, ← Complex.ofReal_neg, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    ← Complex.ofReal_tsum, ← Complex.ofReal_ofNat, ← Complex.ofReal_div] at h
  apply Complex.ofReal_injective
  simp_all

/-- Absolute convergence is stable under the genuine finite Cauchy product. -/
theorem powerSeries_prod_summable_norm [NormedCommRing R] [DecidableEq I]
    (s) (f : I → PowerSeries R)
    (hf : ∀ i ∈ s, Summable fun k => ‖PowerSeries.coeff k (f i)‖) :
    Summable fun k => ‖PowerSeries.coeff k (∏ i ∈ s, f i)‖ := by
  induction s using Finset.induction_on with
  | empty =>
    apply summable_of_ne_finset_zero (s := {0})
    simp_all
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    convert summable_norm_sum_mul_antidiagonal_of_summable_norm
      (hf a (Finset.mem_insert_self ..))
      (ih (by simp_all)) using 1
    funext k
    rw [PowerSeries.coeff_mul]

/-- The sum of the coefficients of a finite product is the product of their sums. -/
theorem powerSeries_prod_tsum [NormedCommRing R] [CompleteSpace R] [DecidableEq I]
    (s) (f : I → PowerSeries R)
    (hf : ∀ i ∈ s, Summable fun k => ‖PowerSeries.coeff k (f i)‖) :
    ∑' k, PowerSeries.coeff k (∏ i ∈ s, f i) = ∏ i ∈ s, ∑' k, PowerSeries.coeff k (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hc : (fun k => PowerSeries.coeff k (f a * ∏ i ∈ s, f i)) =
        RoughRegime.SeriesBounds.convolution
          (fun k => PowerSeries.coeff k (f a))
          fun k => PowerSeries.coeff k (∏ i ∈ s, f i) := by
      funext k
      exact PowerSeries.coeff_mul k _ _
    rw [hc, RoughRegime.SeriesBounds.convolution_tsum]
    · simp_all
    · simp_all
    · exact powerSeries_prod_summable_norm s f
        (by simp_all)

/-- Absolute convergence of the actual formal determinant coefficients. -/
theorem kernelSeries_det_summable_norm [Fintype n] [DecidableEq n]
    (lo hi) (hlo : 0 < lo) (hlt : lo < hi) (M : Matrix n n ℝ) (hM : M.IsHermitian)
    (hSpec : spectrum ℝ M ⊆ Set.Icc lo hi) :
    Summable fun k => ‖PowerSeries.coeff k (kernelSeries lo hi M).det‖ := by
  rw [kernelSeries_det_spectral lo hi M hM]
  apply powerSeries_prod_summable_norm
  intro i _
  exact scalarKernelSeries_summable_norm lo hi _ hlo hlt
    (hSpec (hM.eigenvalues_mem_spectrum_real i))

/-- The actual determinant series sums to the normalized determinant reciprocal. -/
theorem kernelSeries_det_tsum [Fintype n] [DecidableEq n]
    (lo hi) (hlo : 0 < lo) (hlt : lo < hi) (M : Matrix n n ℝ) (hM : M.IsHermitian)
    (hSpec : spectrum ℝ M ⊆ Set.Icc lo hi) :
    ∑' k, PowerSeries.coeff k (kernelSeries lo hi M).det =
      intervalGeometricMean lo hi ^ Fintype.card n / M.det := by
  rw [kernelSeries_det_spectral lo hi M hM, powerSeries_prod_tsum]
  · simp_rw [scalarKernelSeries_tsum lo hi _ hlo hlt
      (hSpec (hM.eigenvalues_mem_spectrum_real _))]
    simp
    rw [hM.det_eq_prod_eigenvalues]
    rfl
  · intro i _
    exact scalarKernelSeries_summable_norm lo hi _ hlo hlt
      (hSpec (hM.eigenvalues_mem_spectrum_real i))
end

end RoughRegime.MatrixDeterminant

namespace RoughRegime.MatrixKernel
section
open Polynomial RoughRegime.Upper RoughRegime.MatrixUpper RoughRegime.MatrixDeterminant
open scoped Matrix.Norms.L2Operator
/-- Matrix coefficient of the normalized reciprocal kernel. -/
def matrixKernelCoefficient [Fintype n] [DecidableEq n]
    (lo hi) (M : Matrix n n ℝ) (k) :=
  Polynomial.aeval M (kernelCoefficientPolynomial lo hi k)

/-- The matrix coefficients have the paper's geometric operator norm bound. -/
theorem matrixKernelCoefficient_norm_le [Fintype n] [DecidableEq n]
    (lo hi) (hlo : 0 < lo) (hlt : lo < hi) (M : Matrix n n ℝ) (hM : M.IsHermitian)
    (hSpec : spectrum ℝ M ⊆ Set.Icc lo hi) (k) :
    ‖matrixKernelCoefficient lo hi M k‖ ≤ 2 * intervalRho lo hi ^ k := by
  have hr := intervalRho_pos lo hi hlo hlt
  have he : matrixKernelCoefficient lo hi M k =
      (if k = 0 then 1 else 2 * (-intervalRho lo hi) ^ k) •
        Polynomial.aeval M (normalizedChebyshev lo hi k) := by
    simp [matrixKernelCoefficient, kernelCoefficientPolynomial, Algebra.smul_def]
  rw [he, norm_smul]
  by_cases hk : k = 0
  · subst k
    simpa using (matrix_chebyshev_norm_le_one lo hi hlo hlt M hM hSpec 0).trans (by norm_num)
  · simp [hk, abs_of_pos hr]
    simpa using mul_le_mul_of_nonneg_left
      (matrix_chebyshev_norm_le_one lo hi hlo hlt M hM hSpec k)
      (by positivity)

end

end RoughRegime.MatrixKernel

namespace RoughRegime.CombinedPolynomial
section
open MatrixDeterminant MatrixUpper Upper
abbrev Variables (n0) (dims : Fin N → ℕ) :=
  Fin n0 × Fin n0 ⊕ (i : Fin N) × Fin (dims i) × Fin (dims i)

def inverseVariableSeries (n0) (dims : Fin N → ℕ) (lo hi : ℝ)
    (a b : Fin n0) : PowerSeries (MvPolynomial (Variables n0 dims) ℝ) :=
  PowerSeries.map (MvPolynomial.rename
    fun ab => Sum.inl ab).toRingHom
    (variableKernelSeries lo hi a b)

def determinantVariableSeries (n0) (dims : Fin N → ℕ) (lo hi : ℝ)
    (i : Fin N) : PowerSeries (MvPolynomial (Variables n0 dims) ℝ) :=
  PowerSeries.map (MvPolynomial.rename
    fun ab => Sum.inr ⟨i, ab⟩).toRingHom
    (variableKernelSeries lo hi).det

def combinedVariableSeries (n0) (dims : Fin N → ℕ) (lo hi a b) :=
  inverseVariableSeries n0 dims lo hi a b * ∏ i, determinantVariableSeries n0 dims lo hi i

def combinedCoefficientPolynomial (n0) (dims : Fin N → ℕ) (lo hi a b k) :=
  PowerSeries.coeff k (combinedVariableSeries n0 dims lo hi a b)

lemma determinantVariableSeries_degree (n0 dims lo hi)
    (i : Fin N) (k) :
    (PowerSeries.coeff k (determinantVariableSeries n0 dims lo hi i)).totalDegree ≤ k := by
  exact (MvPolynomial.totalDegree_rename_le _ _).trans
    ((by
      apply determinant_coefficient_totalDegree_le
      intro i' j t
      simpa [variableKernelSeries] using (matrixEntryPolynomial_degree _ i' j).trans (kernelCoefficientPolynomial_natDegree lo hi t)))

theorem combinedCoefficientPolynomial_degree (n0) (dims : Fin N → ℕ) (lo hi a b k) :
    (combinedCoefficientPolynomial n0 dims lo hi a b k).totalDegree ≤ k := by
  apply coeff_totalDegree_mul_le
  · have inverseVariableSeries_degree (k) : (PowerSeries.coeff k (inverseVariableSeries n0 dims lo hi a b)).totalDegree ≤ k := by
      apply (MvPolynomial.totalDegree_rename_le _ _).trans
      simpa [variableKernelSeries] using (matrixEntryPolynomial_degree _ a b).trans (kernelCoefficientPolynomial_natDegree lo hi k)
    exact inverseVariableSeries_degree
  · exact coeff_totalDegree_prod_le Finset.univ _
      (by simp [determinantVariableSeries_degree])

def truncationEntryPolynomial (n0) (dims : Fin N → ℕ) (lo hi a b m) :=
  MvPolynomial.C (intervalGeometricMean lo hi ^ (∑ i, dims i + 1))⁻¹ *
    ∑ k ∈ Finset.range (m + 1), combinedCoefficientPolynomial n0 dims lo hi a b k

def entryValuation {dims : Fin N → ℕ}
    (M0 : Matrix (Fin n0) (Fin n0) ℝ)
    (M : (i : Fin N) → Matrix (Fin (dims i)) (Fin (dims i)) ℝ) : Variables n0 dims → ℝ
  | Sum.inl ab => M0 ab.1 ab.2
  | Sum.inr ⟨i, ab⟩ => M i ab.1 ab.2

lemma eval_renamed_series {V W : Type*} (f : V → W) (values P) :
    PowerSeries.map (MvPolynomial.eval₂Hom (RingHom.id ℝ) values)
      (PowerSeries.map (MvPolynomial.rename f).toRingHom P) =
    PowerSeries.map (MvPolynomial.eval₂Hom (RingHom.id ℝ) (values ∘ f)) P := by
  ext k
  simpa using MvPolynomial.eval_rename f values _

theorem combinedCoefficientPolynomial_eval (n0 dims lo hi M0)
    (M : (i : Fin N) → Matrix (Fin (dims i)) (Fin (dims i)) ℝ) (a b k) :
    MvPolynomial.eval (entryValuation M0 M)
      (combinedCoefficientPolynomial n0 dims lo hi a b k) =
      PowerSeries.coeff k (kernelSeries lo hi M0 a b * ∏ i, (kernelSeries lo hi (M i)).det) := congrArg (PowerSeries.coeff k)
    ((by
      have determinantVariableSeries_eval (i : Fin N) : PowerSeries.map (MvPolynomial.eval₂Hom (RingHom.id ℝ) (entryValuation M0 M))
        (determinantVariableSeries n0 dims lo hi i) = (kernelSeries lo hi (M i)).det := by
        rw [determinantVariableSeries, eval_renamed_series]
        ext k
        have he := congrArg (PowerSeries.coeff k)
          ((PowerSeries.map (MvPolynomial.eval₂Hom (RingHom.id ℝ) fun ij : (Fin (dims i)) × (Fin (dims i)) => (M i) ij.1 ij.2)).map_det (variableKernelSeries lo hi))
        rw [variableKernelSeries_map_eval] at he
        exact he
      simp [combinedVariableSeries, (by
        rw [inverseVariableSeries, eval_renamed_series]
        exact congrArg (fun A => A a b) (variableKernelSeries_map_eval lo hi M0) : PowerSeries.map (MvPolynomial.eval₂Hom (RingHom.id ℝ) (entryValuation M0 M))
        (inverseVariableSeries n0 dims lo hi a b) = kernelSeries lo hi M0 a b), determinantVariableSeries_eval] : PowerSeries.map (MvPolynomial.eval₂Hom (RingHom.id ℝ) (entryValuation M0 M))
      (combinedVariableSeries n0 dims lo hi a b) =
      kernelSeries lo hi M0 a b * ∏ i, (kernelSeries lo hi (M i)).det))

end

end RoughRegime.CombinedPolynomial

namespace RoughRegime.CombinedAnalytic
section
open RoughRegime.MatrixDeterminant RoughRegime.MatrixKernel RoughRegime.SeriesBounds RoughRegime.Upper RoughRegime.CombinedPolynomial
open scoped Matrix.Norms.L2Operator
/-- Convert entrywise scalar formal series to a matrix-valued formal series. -/
def matrixSeries [Fintype n] [DecidableEq n] (K : Matrix n n _) :=
  PowerSeries.mk fun k => coefficientMatrix k K

/-- Formal coefficients of a product are the actual recursively defined combined indices. -/
theorem addFactors_eq_powerSeries_coeff [Semiring R]
    (f) (gs : List (PowerSeries R)) (k) :
    addFactors (fun j => PowerSeries.coeff j f)
      (gs.map fun g j => PowerSeries.coeff j g) k =
      PowerSeries.coeff k (f * gs.reverse.prod) := by
  induction gs generalizing k with
  | nil => simp [addFactors]
  | cons g gs ih =>
    simp [addFactors]
    rw [← mul_assoc, PowerSeries.coeff_mul]
    apply Finset.sum_congr rfl
    grind

/-- The genuine matrix/determinant combined generating series. -/
def combinedSeries {dims : Fin N → ℕ}
    (lo hi) (M0 : Matrix _ (Fin n0) ℝ)
    (M : (i : Fin N) → Matrix _ (Fin (dims i)) ℝ) :=
  matrixSeries (kernelSeries lo hi M0) *
    PowerSeries.map (Matrix.scalar _) (∏ i, (kernelSeries lo hi (M i)).det)

/-- Flatten all reciprocal eigenvalue factors, including zero-dimensional determinant blocks. -/
def eigenvalueSeriesList {dims : Fin N → ℕ}
    (lo hi) (M : (i : Fin N) → Matrix _ (Fin (dims i)) ℝ)
    (hM : ∀ i, (M i).IsHermitian) :=
  (Finset.univ : Finset ((i : Fin N) × Fin _)).toList.map
    fun ij => scalarKernelSeries lo hi ((hM ij.1).eigenvalues ij.2)

/-- Finite matrix polynomial with the exact combined-index truncation and normalization. -/
def truncationMatrix {dims : Fin N → ℕ}
    (lo hi : ℝ) (M0 : Matrix (Fin n0) (Fin n0) ℝ)
    (M : (i : Fin N) → Matrix (Fin (dims i)) (Fin (dims i)) ℝ) (m : ℕ) :
    Matrix (Fin n0) (Fin n0) ℝ :=
  fun a b => MvPolynomial.eval (entryValuation M0 M) (truncationEntryPolynomial n0 dims lo hi a b m)

/-- Exact identification of the concrete entry polynomials with the formal combined-index truncation. -/
theorem truncationMatrix_eq_scaled_sum {dims : Fin N → ℕ}
    (lo hi) (M0 : Matrix _ (Fin n0) ℝ)
    (M : (i : Fin N) → Matrix _ (Fin (dims i)) ℝ) (m) :
    truncationMatrix lo hi M0 M m =
      (intervalGeometricMean lo hi ^ (∑ i, dims i + 1))⁻¹ •
        ∑ k ∈ Finset.range (m + 1), PowerSeries.coeff k (combinedSeries lo hi M0 M) := by
  ext a b
  have combinedSeries_coefficient_entry (k) : PowerSeries.coeff k (combinedSeries lo hi M0 M) a b =
    MvPolynomial.eval (entryValuation M0 M)
      (combinedCoefficientPolynomial n0 dims lo hi a b k) := by
    have matrixSeries_scalar_mul (g) : matrixSeries (fun i j => (kernelSeries lo hi M0) i j * g) =
      matrixSeries (kernelSeries lo hi M0) * PowerSeries.map (Matrix.scalar (Fin n0)) g := by
      ext k i j
      simp [matrixSeries, coefficientMatrix, PowerSeries.coeff_mul, Matrix.sum_apply]
    rw [combinedCoefficientPolynomial_eval, combinedSeries, ← matrixSeries_scalar_mul]
    simp [matrixSeries, coefficientMatrix]
  simp [truncationMatrix, (by simp [truncationEntryPolynomial, combinedCoefficientPolynomial_eval] : MvPolynomial.eval (entryValuation M0 M) (truncationEntryPolynomial n0 dims lo hi a b m) =
    (intervalGeometricMean lo hi ^ (∑ i, dims i + 1))⁻¹ *
      ∑ k ∈ Finset.range (m + 1),
        PowerSeries.coeff k (kernelSeries lo hi M0 a b * ∏ i, (kernelSeries lo hi (M i)).det)), Matrix.sum_apply, combinedSeries_coefficient_entry, combinedCoefficientPolynomial_eval]

/-- Full Lemma 5(a): the arbitrary determinant-product approximation error in operator norm.
Together with `truncationEntryPolynomial_degree`, this proves the matrix polynomial assertion. -/
theorem matrix_determinant_truncation_error [Nonempty (Fin n0)] {dims : Fin N → ℕ}
    (lo hi) (hlo : 0 < lo) (hlt : lo < hi)
    (M0 : Matrix _ (Fin n0) ℝ) (hM0 : M0.IsHermitian)
    (hSpec0 : spectrum ℝ M0 ⊆ Set.Icc lo hi)
    (M : (i : Fin N) → Matrix _ (Fin (dims i)) ℝ)
    (hM : ∀ i, (M i).IsHermitian) (hSpec : ∀ i, spectrum ℝ (M i) ⊆ Set.Icc lo hi) (m) :
    ‖(∏ i, (M i).det)⁻¹ • M0⁻¹ - truncationMatrix lo hi M0 M m‖ ≤
      2 ^ (∑ i, dims i + 1) * (intervalGeometricMean lo hi ^ (∑ i, dims i + 1))⁻¹ *
        (m + 1 : ℕ) ^ (∑ i, dims i) * intervalRho lo hi ^ m *
        ∑' k : ℕ, (k + 1 : ℕ) ^ (∑ i, dims i) * intervalRho lo hi ^ k := by
  let ν := ∑ i, dims i
  let α := (intervalGeometricMean lo hi ^ (ν + 1))⁻¹
  have hg : intervalGeometricMean lo hi ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (by nlinarith))
  have hα : 0 ≤ α := by dsimp [α, intervalGeometricMean]; positivity
  have htarget : (∏ i, (M i).det)⁻¹ • M0⁻¹ =
      α • ∑' k, PowerSeries.coeff k (combinedSeries lo hi M0 M) := by
    rw [(by
      let D := ∏ i, (kernelSeries lo hi (M i)).det
      have hDn : Summable fun k => ‖PowerSeries.coeff k D‖ := powerSeries_prod_summable_norm Finset.univ _ fun i _ =>
          kernelSeries_det_summable_norm lo hi hlo hlt _ (hM i) (hSpec i)
      have hcoef : (fun k => PowerSeries.coeff k (combinedSeries lo hi M0 M)) =
          convolution (matrixKernelCoefficient lo hi M0)
            fun k => PowerSeries.coeff k (PowerSeries.map (Matrix.scalar _) D) := by
        funext k
        rw [combinedSeries, PowerSeries.coeff_mul]
        apply Finset.sum_congr rfl
        intro ij _
        congr 1
        ext a b
        simp [matrixSeries, coefficientMatrix, kernelSeries, matrixKernelCoefficient]
      rw [hcoef, convolution_tsum _ _
        ((by
          apply Summable.of_nonneg_of_le (by simp)
            (matrixKernelCoefficient_norm_le lo hi hlo hlt M0 hM0 hSpec0)
          exact (summable_geometric_of_lt_one (intervalRho_pos lo hi hlo hlt).le
            (intervalRho_lt_one lo hi hlo hlt)).mul_left _)) (by
        simp_all),
        (by
          have hd : Summable fun k i => PowerSeries.coeff k (scalarKernelSeries lo hi (hM0.eigenvalues i)) := by
            rw [Pi.summable]
            intro i
            exact (scalarKernelSeries_summable_norm lo hi _ hlo hlt
              (hSpec0 (hM0.eigenvalues_mem_spectrum_real i))).of_norm
          have hds : (∑' k, fun i => PowerSeries.coeff k (scalarKernelSeries lo hi (hM0.eigenvalues i))) =
              fun i => intervalGeometricMean lo hi / hM0.eigenvalues i := by
            funext i
            exact Pi.tsum_apply hd ▸ scalarKernelSeries_tsum lo hi _ hlo hlt (hSpec0 (hM0.eigenvalues_mem_spectrum_real i))
          have hdmat : Summable fun k => Matrix.diagonal
              _ := hd.matrix_diagonal
          have matrixKernelCoefficient_spectral (k) : matrixKernelCoefficient lo hi M0 k =
            hM0.eigenvectorUnitary *
            Matrix.diagonal (fun i => PowerSeries.coeff k (scalarKernelSeries lo hi (hM0.eigenvalues i))) *
            star (hM0.eigenvectorUnitary : Matrix (Fin n0) (Fin n0) ℝ) := by
            have he : matrixKernelCoefficient lo hi M0 k = coefficientMatrix k (kernelSeries lo hi M0) := by
              ext i j
              simp [matrixKernelCoefficient, coefficientMatrix, kernelSeries]
            rw [he, kernelSeries_spectral lo hi M0 hM0, coefficientMatrix_mul_constant,
              coefficientMatrix_constant_mul, coefficientMatrix_diagonal]
          simp_rw [matrixKernelCoefficient_spectral]
          rw [(hdmat.mul_left _).tsum_mul_right,
            hdmat.tsum_mul_left, ← Matrix.diagonal_tsum, hds, (by
              let U : Matrix (Fin n0) (Fin n0) ℝ := hM0.eigenvectorUnitary
              have hU := Unitary.star_mul_self_of_mem hM0.eigenvectorUnitary.property
              have hU' := Unitary.mul_star_self_of_mem hM0.eigenvectorUnitary.property
              have hM' : M0 = U * Matrix.diagonal hM0.eigenvalues * star U := hM0.spectral_theorem
              apply Matrix.inv_eq_left_inv
              conv_lhs => arg 2; rw [hM']
              calc
                _ = U * Matrix.diagonal (fun i' => (hM0.eigenvalues i')⁻¹) *
                    (star U * U) * Matrix.diagonal hM0.eigenvalues * star U := by noncomm_ring
                _ = U * (Matrix.diagonal (fun i' => (hM0.eigenvalues i')⁻¹) *
                    Matrix.diagonal hM0.eigenvalues) * star U := by grind
                _ = 1 := by
                  rw [Matrix.diagonal_mul_diagonal]
                  have hd : Matrix.diagonal (fun i' => (hM0.eigenvalues i')⁻¹ * hM0.eigenvalues i') =
                      (1 : Matrix (Fin n0) (Fin n0) ℝ) := by
                    simp only [inv_mul_cancel₀ ((fun i =>
                ne_of_gt (hlo.trans_le (hSpec0 (hM0.eigenvalues_mem_spectrum_real i)).1)) _), Matrix.diagonal_one]
                  rw [hd, mul_one, hU'] : M0⁻¹ = hM0.eigenvectorUnitary *
              Matrix.diagonal (fun i => (hM0.eigenvalues i)⁻¹) *
              star (hM0.eigenvectorUnitary : Matrix (Fin n0) (Fin n0) ℝ)), ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
          rfl : ∑' k, matrixKernelCoefficient lo hi M0 k = intervalGeometricMean lo hi • M0⁻¹)]
      simp only [PowerSeries.coeff_map]
      have scalarMatrix_tsum : ∑' k, Matrix.scalar (Fin n0) ((fun k => (PowerSeries.coeff k) D) k) = Matrix.scalar (Fin n0) (∑' k, (fun k => (PowerSeries.coeff k) D) k) := (hDn.of_norm.hasSum.map _ (by
    change Continuous fun x => Matrix.diagonal fun _ => x
    fun_prop)).tsum_eq
      rw [scalarMatrix_tsum, (by
        rw [powerSeries_prod_tsum]
        · simp_rw [kernelSeries_det_tsum lo hi hlo hlt _ (hM _) (hSpec _), Fintype.card_fin]
          rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
        · intro i _
          exact kernelSeries_det_summable_norm lo hi hlo hlt _ (hM i) (hSpec i) : ∑' k, PowerSeries.coeff k (∏ i, (kernelSeries lo hi (M i)).det) =
        intervalGeometricMean lo hi ^ (∑ i, dims i) / ∏ i, (M i).det),
        Matrix.scalar_apply, ← Matrix.smul_eq_mul_diagonal, smul_smul]
      ring : ∑' k, PowerSeries.coeff k (combinedSeries lo hi M0 M) =
      (intervalGeometricMean lo hi ^ (∑ i, dims i + 1) / ∏ i, (M i).det) • M0⁻¹), smul_smul]
    rw [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  rw [htarget, truncationMatrix_eq_scaled_sum]
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hα]
  have series_truncation_bound (f : ℕ → (Matrix (Fin n0) (Fin n0) ℝ)) (ρ A) (hp : 0 < ρ) (h1 : ρ < 1) (hA : 0 ≤ A) (hcoeff : ∀ k, ‖f k‖ ≤ A * (k + 1 : ℕ) ^ ν * ρ ^ k) : ‖∑' k : ℕ, f k - ∑ k ∈ Finset.range (m + 1), f k‖ ≤
    A * (m + 1 : ℕ) ^ ν * ρ ^ m *
      ∑' k : ℕ, (k + 1 : ℕ) ^ ν * ρ ^ k := by
    let w := fun k => (k + 1 : ℕ) ^ ν * ρ ^ k
    have hw := weighted_geometric_summable ν ρ hp h1
    have hmajor := hw.mul_left A
    have hcoeff' k : ‖f k‖ ≤ A * w k := by
      grind
    have hnorm :=
      Summable.of_nonneg_of_le (by simp) hcoeff' hmajor
    have htail : ∑' k : ℕ, f k - ∑ k ∈ Finset.range (m + 1), f k =
        ∑' k : ℕ, f (k + m + 1) := by
      have h := (hmajor.of_norm_bounded hcoeff').sum_add_tsum_nat_add (m + 1)
      grind
    have hn0 :=
      (summable_nat_add_iff m).mpr hnorm
    have hn1 :=
      (summable_nat_add_iff (m + 1)).mpr hnorm
    let Polynomial.C := A * (m + 1 : ℕ) ^ ν * ρ ^ m
    have htbound k : ‖f (k + m)‖ ≤ Polynomial.C * w k := by
      apply (hcoeff _).trans
      have hindex : (k + m + 1 : ℝ) ≤ (m + 1) * (k + 1) := by
        nlinarith
      have hpow' : (k + m + 1 : ℕ) ^ ν ≤
          (m + 1 : ℕ) ^ ν * ((k + 1 : ℕ) : ℝ) ^ ν := by
        simpa [mul_pow] using pow_le_pow_left₀ (by positivity) hindex ν
      have hmul := mul_le_mul_of_nonneg_left hpow' hA
      convert mul_le_mul_of_nonneg_right hmul (pow_nonneg hp.le (k + m)) using 1 <;> rw [pow_add] <;> ring
    rw [htail]
    calc
      _ ≤ _ := norm_tsum_le_tsum_norm hn1
      _ ≤ _ := (by
      have h := hn0.tsum_eq_zero_add
      have he : (fun k => ‖f (k + 1 + m)‖) = fun k => ‖f (k + (m + 1))‖ := by
        grind
      simp_all)
      _ ≤ _ := Summable.tsum_le_tsum htbound hn0 (hw.mul_left Polynomial.C)
      _ = _ := by rw [tsum_mul_left]
  have combinedSeries_coefficient_norm_le (k) : ‖PowerSeries.coeff k (combinedSeries lo hi M0 M)‖ ≤
    2 ^ (∑ i, dims i + 1) * (k + 1 : ℕ) ^ (∑ i, dims i) * intervalRho lo hi ^ k := by
    rw [(by
      have he := addFactors_eq_powerSeries_coeff (matrixSeries (kernelSeries lo hi M0))
        ((eigenvalueSeriesList lo hi M hM).map (PowerSeries.map (Matrix.scalar _))) k
      rw [(by rw [← List.map_reverse, ← map_list_prod, List.prod_reverse] : ((eigenvalueSeriesList lo hi M hM).map (PowerSeries.map (Matrix.scalar (Fin n0)))).reverse.prod =
        PowerSeries.map (Matrix.scalar (Fin n0)) (eigenvalueSeriesList lo hi M hM).prod), (by
          rw [eigenvalueSeriesList, Finset.prod_map_toList, Fintype.prod_sigma]
          apply Finset.prod_congr rfl
          intro i _
          exact (kernelSeries_det_spectral lo hi _ (hM i)).symm : (eigenvalueSeriesList lo hi M hM).prod = ∏ i, (kernelSeries lo hi (M i)).det)] at he
      have hf : (fun j => PowerSeries.coeff j (matrixSeries (kernelSeries lo hi M0))) =
          matrixKernelCoefficient lo hi M0 := by
        ext a b
        simp [matrixSeries, coefficientMatrix, kernelSeries, matrixKernelCoefficient]
      rw [hf] at he
      have hg : ((eigenvalueSeriesList lo hi M hM).map
          (PowerSeries.map (Matrix.scalar _))).map (fun g j => PowerSeries.coeff j g) =
          (eigenvalueSeriesList lo hi M hM).map
            fun g j => Matrix.scalar (Fin n0) (PowerSeries.coeff j g) := by
        simp
      rw [hg] at he
      exact he.symm : PowerSeries.coeff k (combinedSeries lo hi M0 M) =
      addFactors (matrixKernelCoefficient lo hi M0)
        ((eigenvalueSeriesList lo hi M hM).map
          fun g j => Matrix.scalar (Fin n0) (PowerSeries.coeff j g)) k)]
    have hg : ∀ g ∈ (eigenvalueSeriesList lo hi M hM).map
        fun g j => Matrix.scalar (Fin n0) (PowerSeries.coeff j g),
        ∀ j, ‖g j‖ ≤ 2 * intervalRho lo hi ^ j := by
      intro g hg j
      rcases List.mem_map.mp hg with ⟨q, hq, rfl⟩
      rcases List.mem_map.mp hq with ⟨ij, _, rfl⟩
      change ‖PowerSeries.coeff j (PowerSeries.map (Matrix.scalar (Fin n0))
        (scalarKernelSeries lo hi _))‖ ≤ _
      have scalarMatrix_coefficient_norm (g : PowerSeries ℝ) : ‖PowerSeries.coeff j (PowerSeries.map (Matrix.scalar (Fin n0)) g)‖ = ‖PowerSeries.coeff j g‖ := by simp
      rw [scalarMatrix_coefficient_norm]
      exact scalarKernelSeries_coefficient_norm_le lo hi _ hlo hlt
        (hSpec ij.1 ((hM ij.1).eigenvalues_mem_spectrum_real ij.2)) j
    have addFactors_coefficient_bound (gs : List (ℕ → (Matrix (Fin n0) (Fin n0) ℝ))) (hg : ∀ g ∈ gs, ∀ k, ‖g k‖ ≤ 2 * (intervalRho lo hi) ^ k) : ‖addFactors (matrixKernelCoefficient lo hi M0) gs k‖ ≤ 2 * 2 ^ gs.length * (k + 1 : ℕ) ^ gs.length * (intervalRho lo hi) ^ k := by
      induction gs generalizing k with
      | nil => simpa [addFactors] using (matrixKernelCoefficient_norm_le lo hi hlo hlt M0 hM0 hSpec0) k
      | cons g gs ih =>
        have ht : ∀ k : ℕ, ‖addFactors (matrixKernelCoefficient lo hi M0) gs k‖ ≤
            2 * 2 ^ gs.length * (k + 1 : ℕ) ^ gs.length * (intervalRho lo hi) ^ k := by
          grind
        change ‖convolution _ g k‖ ≤ _
        convert convolution_coefficient_bound _ g gs.length k (intervalRho lo hi)
          _ 2 (intervalRho_pos lo hi hlo hlt) (by positivity) (by norm_num) ht (by simp_all) using 1
        grind
    simpa [(by simp [eigenvalueSeriesList] : (eigenvalueSeriesList lo hi M hM).length = ∑ i, dims i), pow_succ, mul_comm] using addFactors_coefficient_bound
      _
       hg
  have he := series_truncation_bound
    _ _
    (2 ^ (ν + 1)) (intervalRho_pos lo hi hlo hlt) (intervalRho_lt_one lo hi hlo hlt)
    (by positivity) (combinedSeries_coefficient_norm_le)
  nlinarith
end

end RoughRegime.CombinedAnalytic
